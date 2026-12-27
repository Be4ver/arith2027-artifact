import Rotation.Upper

noncomputable section
namespace Rotation.CommonWeight

def pre (R : ℝ → ℝ) (q x : ℝ) := R x + q*(x-R x)
def decode (R : ℝ → ℝ) (q x y : ℝ) :=
  ((q-1)*R x*R y + R (pre R q x)*R (pre R q y))/q

variable {q u : ℝ} {R : ℝ → ℝ}

theorem preserves (pq : 0 < q) {x y : ℝ} (hx : R x = x) (hy : R y = y) :
    decode R q x y = x*y := by
  simp only [decode,pre,hx,hy,sub_self,mul_zero,add_zero]
  rw [div_eq_iff pq.ne']
  ring

theorem high_bound (h : 1 ≤ q) (acc : Accurate u R) (x : ℝ) :
    |pre R q x| ≤ (1+(q-1)*u)*|x| := by
  have eq : pre R q x = x + (q-1)*(x-R x) := by unfold pre;ring
  have low : |x-R x| ≤ u*|x| := by rw [abs_sub_comm];exact acc x
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [mul_le_mul_of_nonneg_left low (sub_nonneg.mpr h)]

/-- Relative error bound for two common words with unequal positive weights.
The working arithmetic and decoding are exact in this statement. -/
theorem common_bound (h : 1 ≤ q) (up : 0 ≤ u) (acc : Accurate u R) (x y : ℝ) :
    |decode R q x y - x*y| ≤
    ((q-1)*u^2+(2*u+u^2)/q*(1+(q-1)*u)^2)*|x*y| := by
  let X := pre R q x
  let Y := pre R q y
  have hx : |X| ≤ (1+(q-1)*u)*|x| := high_bound h acc x
  have hy : |Y| ≤ (1+(q-1)*u)*|y| := high_bound h acc y
  have dx := (acc X).trans (mul_le_mul_of_nonneg_left hx up)
  have dy := (acc Y).trans (mul_le_mul_of_nonneg_left hy up)
  have hi : |q*(q-1)*((R x-x)*(R y-y))| ≤ q*(q-1)*((u*|x|)*(u*|y|)) := by
    have p := mul_nonneg (zero_le_one.trans h) (sub_nonneg.mpr h)
    rw [abs_mul,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_left (mulAbs (acc x) (acc y)) p
  have eq : (decode R q x y-x*y)*q =
      q*(q-1)*((R x-x)*(R y-y)) + X*(R Y-Y) + Y*(R X-X) + (R X-X)*(R Y-Y) := by
    unfold decode X Y
    rw [sub_mul,div_mul_cancel₀ _ (by linarith : q ≠ 0)]
    unfold pre
    ring
  have t1 := triangle rfl hi (mulAbs hx dy)
  have t2 := triangle rfl t1 (mulAbs hy dx)
  have t3 := triangle eq t2 (mulAbs dx dy)
  have pq : 0 < q := by linarith
  rw [abs_mul,abs_of_pos pq] at t3
  apply (mul_le_mul_iff_left₀ pq).mp
  refine t3.trans (le_of_eq ?_)
  rw [abs_mul]
  field_simp
  ring

end Rotation.CommonWeight
