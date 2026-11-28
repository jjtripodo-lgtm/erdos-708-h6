module

public import H6Finite.Band0
public import H6Finite.Band1
public import H6Finite.Band2
public import H6Finite.Band3
public import H6Finite.Band4

@[expose] public section


set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace H6Finite
theorem finitePartition : levels.Nodup ∧ levels.length = 81 := by decide +kernel
theorem allLevelsRouted : (levels.all fun j => decide (j ∈ band0Levels ∨ j ∈ band1Levels ∨ j ∈ band2Levels ∨ j ∈ band3Levels ∨ j ∈ band4Levels)) = true := by decide +kernel
theorem certified_terminal (j : Nat) (hj : j ∈ levels) :
    ∃ (b : Band) (d : Nat) (cells : List Cell), b ∈ [band0, band1, band2, band3, band4] ∧ bandCheck b = true ∧ rowCheck primes b j d cells = true := by
  have h : j ∈ band0Levels ∨ j ∈ band1Levels ∨ j ∈ band2Levels ∨ j ∈ band3Levels ∨ j ∈ band4Levels :=
    of_decide_eq_true (List.all_eq_true.mp allLevelsRouted j hj)
  rcases h with hh | hh | hh | hh | hh
  · obtain ⟨d, cs, hc⟩ := band0Exists j hh; exact ⟨band0, d, cs, by simp, band0_checked, hc⟩
  · obtain ⟨d, cs, hc⟩ := band1Exists j hh; exact ⟨band1, d, cs, by simp, band1_checked, hc⟩
  · obtain ⟨d, cs, hc⟩ := band2Exists j hh; exact ⟨band2, d, cs, by simp, band2_checked, hc⟩
  · obtain ⟨d, cs, hc⟩ := band3Exists j hh; exact ⟨band3, d, cs, by simp, band3_checked, hc⟩
  · obtain ⟨d, cs, hc⟩ := band4Exists j hh; exact ⟨band4, d, cs, by simp, band4_checked, hc⟩
theorem finiteBudget : [band0,band1,band2,band3,band4].foldl (fun n b => n + b.billionths) 0 = 963589587 := by decide +kernel
theorem finalBudget : qlt (qadd ⟨963589587,10^9⟩ ⟨1,2500⟩) one = true := by decide +kernel
theorem denseNumerics : denseCheck = true := by decide +kernel
theorem historicalTailNumerics : restCheck = true := by decide +kernel
#print axioms row_16_checked
#print axioms row_512_checked
#print axioms rank_sound_general
#print axioms primesChecked
#print axioms band0_checked
#print axioms certified_terminal
#print axioms finitePartition
#print axioms finiteBudget
#print axioms finalBudget
#print axioms denseNumerics
#print axioms historicalTailNumerics
end H6Finite
