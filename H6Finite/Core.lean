module

public import Std
public import Lean

@[expose] public section


/-! Exact arithmetic certificate for the finite H6 annulus bands.
All numbers use integers (mostly unsigned arbitrary-precision Nat). -/

namespace H6Finite

/-- Nonnegative rational arithmetic, intentionally without normalization.
Subtraction floors at zero, and clients check any essential strict positivity. -/
structure Q where
  n : Nat
  d : Nat
  deriving Inhabited

def natQ (n : Nat) : Q := ⟨n, 1⟩
def qadd (x y : Q) : Q := ⟨x.n*y.d + y.n*x.d, x.d*y.d⟩
def qsub (x y : Q) : Q := ⟨x.n*y.d - y.n*x.d, x.d*y.d⟩
def qmul (x y : Q) : Q := ⟨x.n*y.n, x.d*y.d⟩
def qdiv (x y : Q) : Q := ⟨x.n*y.d, x.d*y.n⟩
def qpow (x : Q) (k : Nat) : Q := ⟨x.n^k, x.d^k⟩
def qle (x y : Q) : Bool := decide (x.n*y.d ≤ y.n*x.d)
def qlt (x y : Q) : Bool := decide (x.n*y.d < y.n*x.d)
def qfloor (x : Q) : Nat := x.n/x.d
def qprod (xs : List Q) : Q := xs.foldl qmul (natQ 1)

def Hstar : Q := ⟨1025,1024⟩
def κ : Q := ⟨16,17⟩
def T : Q := ⟨96,17⟩
def fixedScale : Nat := 10^24
def rootScale : Nat := 10^8
def tcScale : Nat := 512

structure Band where
  rootDen : Nat
  K : Q
  α : Q
  rootNum : Nat
  billionths : Nat
  upperPows : List Nat

def one : Q := natQ 1
def binDen (b : Band) : Nat := 16*b.rootDen
def nBins (b : Band) : Nat := (b.K.n*binDen b + b.K.d - 1)/b.K.d
def αComp (b : Band) : Q := qsub one b.α
def rootQ (b : Band) : Q := ⟨b.rootNum,rootScale⟩

/-- Check each transition in the outward majorant of (1/R)^k. -/
def powChain (r u : Nat) : List Nat → Bool
  | [] => true
  | v::vs => (decide (rootScale*u ≤ r*v)) && powChain r v vs

/-- The squarefree outside-product consolidation uses this finite part only:
(1−α i/16) ≥ R^i for every i=0,…,16. -/
def bandCheck (b : Band) : Bool :=
  decide (0 < b.rootDen ∧ 0 < b.K.n ∧ 0 < b.K.d ∧
    0 < b.α.n ∧ b.α.n < b.α.d ∧ 0 < b.rootNum ∧ b.rootNum < rootScale) &&
  qle (qpow (rootQ b) 16) (αComp b) &&
  (List.range 17).all (fun i =>
    qle (qpow (rootQ b) i) (qsub one (qmul b.α ⟨i,16⟩))) &&
  decide (b.upperPows.length = nBins b) &&
  powChain b.rootNum fixedScale b.upperPows

def fact (n : Nat) : Nat := (List.range n).foldl (fun u j => u * (j+1)) 1

/-- The literal finite terminal grid (512-scaled), not imported from a producer. -/
def levels : List Nat := [16, 32, 64, 128, 256, 512].flatMap (fun d =>
  (List.range 16).filterMap (fun k => if k+16 ≤ d then some ((k+16)*(512/d)) else none))

def allowed (θ : Nat) : List Nat := levels.filter (fun l => decide (θ ≤ l))

/-- A height is 0 for no certified upper rank, or one plus a bound on the
number of earlier selected coins. The local inequalities alone certify
that every true coin list is dominated by the supplied table. -/
/- Exact natural-number table, six bits per checked height.
Only indices 0 through 512 occur in the finite validator. -/
def heightAt (d : Nat) (w : Nat) : Nat :=
  Nat.land (Nat.shiftRight d (6*w)) 63
def localEdge (d : Nat) (c w : Nat) : Bool :=
  decide (heightAt d w = 0 ∨ heightAt d w + 1 ≤ heightAt d (w+c))

def rankTableCheck (θ : Nat) (d : Nat) : Bool :=
  decide (d < 2^(6*513) ∧ heightAt d 0 ≥ 1) &&
  (allowed θ).all (fun c => (List.range (513-c)).all (localEdge d c))

/-- The domain decomposition only uses checked local transitions, not an
assumption that the table was produced by optimal dynamic programming. -/
theorem rank_sound_general (f : Nat → Nat) (coin : Nat → Prop)
    (h0 : 1 ≤ f 0)
    (step : ∀ c w, coin c → c+w ≤ 512 → 0 < f w → f w + 1 ≤ f (c+w))
    (cs : List Nat) (hc : ∀ c ∈ cs, coin c) (hw : cs.sum ≤ 512) :
    cs.length + 1 ≤ f cs.sum := by
  induction cs with
  | nil => exact h0
  | cons c cs ih =>
    have hct : ∀ t ∈ cs, coin t := fun t ht => hc t (List.mem_cons_of_mem c ht)
    have hcs : cs.sum ≤ 512 := by
      simp only [List.sum_cons] at hw
      omega
    have hit : cs.length + 1 ≤ f cs.sum := ih hct hcs
    have pos : 0 < f cs.sum := by omega
    have hCoin : coin c := hc c (by simp)
    have add := step c cs.sum hCoin (by simpa only [List.sum_cons] using hw) pos
    simp only [List.length_cons, List.sum_cons]
    omega

theorem rank_sound_of_check {j : Nat} {d : Nat}
    (check : rankTableCheck j d = true) (cs : List Nat)
    (hc : ∀ c ∈ cs, c ∈ allowed j) (hw : cs.sum ≤ 512) :
    cs.length + 1 ≤ heightAt d cs.sum := by
  simp only [rankTableCheck, Bool.and_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true] at check
  refine rank_sound_general (heightAt d) (fun c => c ∈ allowed j) check.1.2 ?_ cs hc hw
  intro c w hcoin hcap hprev
  have hw' : w ∈ List.range (513-c) := by
    rw [List.mem_range]
    omega
  have e := check.2 c hcoin w hw'
  simp only [localEdge, decide_eq_true_eq] at e
  have en : heightAt d w ≠ 0 := by omega
  simpa only [Nat.add_comm c w] using e.resolve_left en

/-- This recursion is definitionally straightforward at the inductive steps. -/
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a::_, 0 => a
  | _::as, k+1 => nth as k

theorem powChain_sound (r u : Nat) (xs : List Nat) (k : Nat)
    (hk : k < xs.length) (check : powChain r u xs = true) :
    u * rootScale^(k+1) ≤ nth xs k * r^(k+1) := by
  induction xs generalizing u k with
  | nil => simp at hk
  | cons v vs ih =>
    simp only [powChain, Bool.and_eq_true_iff, decide_eq_true_eq] at check
    cases k with
    | zero => simpa only [Nat.zero_add, Nat.pow_one, nth, Nat.mul_comm] using check.1
    | succ k =>
      have hlen : k < vs.length := by simp only [List.length_cons] at hk; omega
      have step := ih v k hlen check.2
      change u * rootScale ^ (k+1+1) ≤ nth vs k * r ^ (k+1+1)
      calc
        u * rootScale ^ (k+1+1) = (rootScale*u) * rootScale ^ (k+1) := by
          rw [Nat.pow_succ]
          ac_rfl
        _ ≤ (r*v) * rootScale ^ (k+1) := Nat.mul_le_mul_right _ check.1
        _ = r * (v * rootScale ^ (k+1)) := by ac_rfl
        _ ≤ r * (nth vs k * r ^ (k+1)) := Nat.mul_le_mul_left _ step
        _ = nth vs k * r ^ (k+1+1) := by
          rw [Nat.pow_succ r (k+1)]
          ac_rfl

/-- Finite extremization formula (10), evaluated without searching for an optimum. -/
def D (primes : List Nat) (h j : Nat) : Q :=
  qmul (natQ ((primes.take j).foldl Nat.mul 1))
    (qprod (((primes.drop j).take h).map (fun p => ⟨p-1,p⟩)))

def aScore (θ s : Q) : Q := qdiv (qsub (qadd (qsub T one) θ) s) θ
def basicHot (θ : Q) : Nat := qfloor (qdiv (qsub T (natQ 2)) θ) + 1

def moment (primes : List Nat) (θ a : Q) (h m r v : Nat) : Q :=
  qmul (qmul (qmul θ (qsub (natQ v) a)) (qpow (qdiv Hstar θ) r))
    (qmul ⟨fact (v-r), fact v⟩
      (qadd one (qdiv (natQ (2^(h-1))) (D primes h (m-r)))))

def payment (primes : List Nat) (b : Band) (h m0 : Nat) : Q :=
  qmul κ
    (qsub (qsub one (qdiv (natQ (2^h)) (D primes h m0)))
      (qmul (qadd one (qdiv (natQ (2^h)) (D primes h (m0-1))))
        (qdiv Hstar b.K)))

structure Cell where
  w : Nat
  h : Nat
  r : Nat
  outsideCeil : Nat
  deriving Inhabited

def headBinOK (b : Band) (g O k gp : Nat) : Bool :=
  let B := binDen b
  decide (512*(b.K.n*B - b.K.d*k)*gp ≤ O*b.K.n*(g*B + 512*k))

/-- Every possible bin is checked, not just a recorded maximizing bin. -/
def allBinsOK (b : Band) (g O : Nat) : Bool :=
  (b.upperPows.zipIdx).all (fun (gp,k) => headBinOK b g O k gp)

def cellCheck (primes : List Nat) (b : Band) (θgrid : Nat)
    (d : Nat) (c : Cell) : Bool :=
  let θ : Q := ⟨θgrid,tcScale⟩
  let s : Q := ⟨c.w+θgrid,tcScale⟩
  let a := aScore θ s
  let m := qfloor a + 1
  let m0 := basicHot θ
  let v := qfloor (qdiv (qmul (natQ c.r) a) (natQ (c.r-1)))
  let pay := payment primes b c.h m0
  decide (c.w ≤ tcScale ∧ tcScale < c.w+θgrid ∧ c.h = heightAt d c.w ∧
    2 ≤ c.h ∧ 2 ≤ c.r ∧ c.r ≤ m ∧ c.r ≤ v ∧
    m+c.h ≤ primes.length ∧ m0+c.h ≤ primes.length) &&
  qle (natQ (c.r-1)) a && qlt a (natQ v) &&
  qlt ⟨0,1⟩ pay &&
  allBinsOK b (c.w+θgrid-tcScale) c.outsideCeil &&
  qle (qmul (moment primes θ a c.h m c.r v) ⟨c.outsideCeil,fixedScale⟩)
    (qmul (qmul pay (qpow b.α c.h)) ⟨b.billionths,10^9⟩)

def activeMasses (j : Nat) (d : Nat) : List Nat :=
  (List.range 513).filter (fun w => decide (512 < w+j ∧ heightAt d w > 0))

def rowCheck (primes : List Nat) (b : Band) (j : Nat) (d : Nat) (cells : List Cell) : Bool :=
  decide (cells.map Cell.w = activeMasses j d) &&
    (rankTableCheck j d && cells.all (cellCheck primes b j d))

/-- Converts the computational certificate into actual coverage of every
finite preceding coin-list, including those with nonmaximal cardinality. -/
theorem row_sound {primes : List Nat} {b : Band} {j : Nat}
    {d : Nat} {cells : List Cell}
    (check : rowCheck primes b j d cells = true) (cs : List Nat)
    (hcoin : ∀ c ∈ cs, c ∈ allowed j)
    (hmass : cs.sum ≤ 512) (hcross : 512 < cs.sum+j) :
    ∃ x ∈ cells, x.w = cs.sum ∧ cs.length+1 ≤ heightAt d x.w ∧
      cellCheck primes b j d x = true := by
  simp only [rowCheck, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true] at check
  have hhi := rank_sound_of_check check.2.1 cs hcoin hmass
  have hp : cs.sum ∈ activeMasses j d := by
    simp only [activeMasses, List.mem_filter, List.mem_range, decide_eq_true_eq]
    omega
  rw [← check.1] at hp
  obtain ⟨x, hxc, hxe⟩ := List.mem_map.mp hp
  exact ⟨x, hxc, hxe, by simpa only [hxe] using hhi, check.2.2 x hxc⟩

/-- Trial divides through n−1; used only on a tiny prefix of the ordinary primes. -/
def tinyPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range (n-2)).all (fun k => decide (0 < n % (k+2)))

def denseCheck : Bool :=
  qlt one (qsub (qmul (qsub one ⟨1,30030⟩) Hstar)
    (qdiv (qpow Hstar 7) (natQ (fact 7))))

def restCheck : Bool :=
  let z := qpow ⟨9,13⟩ 32
  let w := qpow ⟨25,52⟩ 32
  qlt (qadd ⟨163,60⟩ ⟨7,4320⟩) ⟨87,32⟩ &&
  qlt (qprod [qpow ⟨39,5⟩ 34, qpow ⟨87,32⟩ 85, qpow ⟨2048,2043⟩ 34])
    (qpow ⟨7,2⟩ 124) &&
  qlt (qpow ⟨87,32⟩ 6) (qpow ⟨7,2⟩ 5) &&
  qlt (qmul (qpow ⟨5,2⟩ 2) (qpow ⟨5,3⟩ 3)) (qpow ⟨27,5⟩ 2) &&
  qlt (qmul (qpow ⟨5,2⟩ 4) (qpow ⟨5,3⟩ 3)) (qpow ⟨15,4⟩ 4) &&
  qlt ⟨12,fact 11⟩ ⟨1,10000⟩ &&
  qlt one (qmul (qmul (natQ 10) κ)
    (qsub (qsub one ⟨1,10000⟩) (qmul (qadd one ⟨1,10000⟩) (qdiv Hstar ⟨9,8⟩)))) &&
  qlt ⟨87,32⟩ (qpow ⟨52,25⟩ 2) &&
  qlt (qadd (qmul ⟨375,8⟩ (qdiv z (qsub one z)))
    (qmul ⟨104625,4⟩ (qdiv w (qsub one (qmul (natQ 2) w))))) ⟨1,2500⟩

end H6Finite
