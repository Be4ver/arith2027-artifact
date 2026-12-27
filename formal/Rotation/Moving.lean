import Rotation.ChaseChecks

noncomputable section
namespace Rotation.Chase

/-- A moving row for the interval. The folding and counting slacks go
to zero with r. Unlike the fixed rows this row uses a finer mesh. -/
def moving (r : ℝ) : Row :=
  ⟨1-32*r,1-31*r,1-4*r,1+4*r,r,1+8*r,1+9*r,2-26*r,1-6*r,1,1-6*r,
    1/2,1-6*r,1+8*r,1+9*r,2-44*r,2-18*r,1+r,r,r⟩

set_option maxHeartbeats 2000000 in
theorem moving_ok {r : ℝ} (rp : 0 < r) (rs : r ≤ 1/256) :
    Checks (moving r) (r^2) r (r^2*r) := by
  have a : 0 < 1-6*r := by linarith only [rs]
  have j : 0 < 2-26*r := by linarith only [rs]
  have l2 : 0 < r^2 := by positivity
  have h2 : r^2 ≤ r^1/256 := by
    linarith only [mul_le_mul_of_nonneg_right rs (by positivity : 0 ≤ r^1)]
  have l3 : 0 < r^3 := by positivity
  have h3 : r^3 ≤ r^2/256 := by
    linarith only [mul_le_mul_of_nonneg_right rs (by positivity : 0 ≤ r^2)]
  have l4 : 0 < r^4 := by positivity
  have h4 : r^4 ≤ r^3/256 := by
    linarith only [mul_le_mul_of_nonneg_right rs (by positivity : 0 ≤ r^3)]
  have l5 : 0 < r^5 := by positivity
  have h5 : r^5 ≤ r^4/256 := by
    linarith only [mul_le_mul_of_nonneg_right rs (by positivity : 0 ≤ r^4)]
  have l6 : 0 < r^6 := by positivity
  have h6 : r^6 ≤ r^5/256 := by
    linarith only [mul_le_mul_of_nonneg_right rs (by positivity : 0 ≤ r^5)]
  have l7 : 0 < r^7 := by positivity
  have h7 : r^7 ≤ r^6/256 := by
    linarith only [mul_le_mul_of_nonneg_right rs (by positivity : 0 ≤ r^6)]
  have l8 : 0 < r^8 := by positivity
  have h8 : r^8 ≤ r^7/256 := by
    linarith only [mul_le_mul_of_nonneg_right rs (by positivity : 0 ≤ r^7)]
  constructor <;> norm_num [moving,abs_of_pos rp]
  case volume =>
    have v : 2*(1+4*r)*(1-31*r)*r/(2-26*r) ≤ 2*r := by
      apply (div_le_iff₀ j).mpr
      linarith only [rp,l2,l3]
    have le := mul_le_mul_of_nonneg_left v (show 0 ≤ (1-31*r)*(1+9*r)*(1+9*r) from
      mul_nonneg (mul_nonneg (by linarith only [rs]) (by positivity)) (by positivity))
    linarith only [le,rp,rs,l2,h2,l3,h3,l4,h4,l5,h5,l6,h6,l7,h7,l8,h8]
  case test1 =>
    have v : 4*(1-32*r)/(1-6*r) ≤ 4-80*r := by
      apply (div_le_iff₀ a).mpr
      linarith only [rp,l2]
    have le := mul_le_mul_of_nonneg_left v (show 0 ≤ (1+r)*(1+9*r) by positivity)
    linarith only [le,rp,rs,l2,h2,l3,h3,l4,h4,l5,h5,l6,h6,l7,h7,l8,h8]
  all_goals first
    | linarith only [rp,rs]
    | linarith only [rp,rs,l2,h2,l3,h3,l4,h4,l5,h5,l6,h6,l7,h7,l8,h8]

end Rotation.Chase
