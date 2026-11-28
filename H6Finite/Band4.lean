module

public import H6Finite.Band4Rows.Row16
public import H6Finite.Band4Rows.Row17
public import H6Finite.Band4Rows.Row18
public import H6Finite.Band4Rows.Row19
public import H6Finite.Band4Rows.Row20
public import H6Finite.Band4Rows.Row21
public import H6Finite.Band4Rows.Row22
public import H6Finite.Band4Rows.Row23
public import H6Finite.Band4Rows.Row24
public import H6Finite.Band4Rows.Row25
public import H6Finite.Band4Rows.Row26
public import H6Finite.Band4Rows.Row27
public import H6Finite.Band4Rows.Row28
public import H6Finite.Band4Rows.Row29
public import H6Finite.Band4Rows.Row30
public import H6Finite.Band4Rows.Row31

@[expose] public section


set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace H6Finite
def band4Levels : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
theorem band4Coverage : band4Levels = levels.filter (fun j => decide (16 ≤ j ∧ j < 32)) := by decide +kernel
theorem band4Exists (j : Nat) (hj : j ∈ band4Levels) :
    ∃ (d : Nat) (cells : List Cell), rowCheck primes band4 j d cells = true := by
  simp only [band4Levels, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_16_exists
  · exact row_17_exists
  · exact row_18_exists
  · exact row_19_exists
  · exact row_20_exists
  · exact row_21_exists
  · exact row_22_exists
  · exact row_23_exists
  · exact row_24_exists
  · exact row_25_exists
  · exact row_26_exists
  · exact row_27_exists
  · exact row_28_exists
  · exact row_29_exists
  · exact row_30_exists
  · exact row_31_exists
end H6Finite
