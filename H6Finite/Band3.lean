module

public import H6Finite.Band3Rows.Row32
public import H6Finite.Band3Rows.Row34
public import H6Finite.Band3Rows.Row36
public import H6Finite.Band3Rows.Row38
public import H6Finite.Band3Rows.Row40
public import H6Finite.Band3Rows.Row42
public import H6Finite.Band3Rows.Row44
public import H6Finite.Band3Rows.Row46
public import H6Finite.Band3Rows.Row48
public import H6Finite.Band3Rows.Row50
public import H6Finite.Band3Rows.Row52
public import H6Finite.Band3Rows.Row54
public import H6Finite.Band3Rows.Row56
public import H6Finite.Band3Rows.Row58
public import H6Finite.Band3Rows.Row60
public import H6Finite.Band3Rows.Row62

@[expose] public section


set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace H6Finite
def band3Levels : List Nat := [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62]
theorem band3Coverage : band3Levels = levels.filter (fun j => decide (32 ≤ j ∧ j < 64)) := by decide +kernel
theorem band3Exists (j : Nat) (hj : j ∈ band3Levels) :
    ∃ (d : Nat) (cells : List Cell), rowCheck primes band3 j d cells = true := by
  simp only [band3Levels, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_32_exists
  · exact row_34_exists
  · exact row_36_exists
  · exact row_38_exists
  · exact row_40_exists
  · exact row_42_exists
  · exact row_44_exists
  · exact row_46_exists
  · exact row_48_exists
  · exact row_50_exists
  · exact row_52_exists
  · exact row_54_exists
  · exact row_56_exists
  · exact row_58_exists
  · exact row_60_exists
  · exact row_62_exists
end H6Finite
