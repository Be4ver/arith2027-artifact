import Rotation.GridSlots
import Rotation.VectorTest

noncomputable section
namespace Rotation.Gemm

variable {k : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {s P Q T H L W U p q v w : ℝ}

def width (S : Set ℝ) (W : ℝ) := ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ W

theorem realizes.slot_add (h : realizes X K k s P Q T) (hx : band X) (hs : |s| = 1)
    (hh : H ∈ ratios X K s) (ll : L ∈ ratios X K (-s))
    (hw : width (ratios X K s) W) (hu : width (ratios X K (-s)) U)
    (z : slot X p q) :
    ∃ t : ℝ, realizes X K (k+1) s (P+p) (Q+q) (T+t) ∧
      |t-(p*H-q*L)| ≤ p*W+q*U := by
  obtain ⟨x,xx,y,yy,hz⟩ := z
  have ns : |-s| = 1 := by rwa [abs_neg]
  have xy := mul_pos (hx.pos xx) (hx.pos yy)
  have valid (r : ℝ) (hr : |r| = 1) :
      K x (r*y) = r*(x*y)*(K x (r*y)/(r*(x*y))) := by
    exact (mul_div_cancel₀ _ (mul_ne_zero (abs_ne_zero.mp (by rw [hr]; norm_num)) xy.ne')).symm
  rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let u := K x (s*y)/(s*(x*y))
    refine ⟨x*y*u,h.add (hx.first xx) (hx.second hs yy) (by ring) ?_ ?_,?_⟩
    · rw [mul_left_comm x s,abs_mul,hs,one_mul,abs_of_pos xy,add_zero]
    · exact (valid s hs).trans (by unfold u; ring)
    · simp only [zero_mul,sub_zero,add_zero,← mul_sub,abs_mul,abs_of_pos xy]
      exact mul_le_mul_of_nonneg_left (hw _ (ratio_mem hx hs xx yy) _ hh) xy.le
  · let u := K x (-s*y)/(-s*(x*y))
    refine ⟨-(x*y*u),h.add (hx.first xx) (hx.second ns yy) (by ring) ?_ ?_,?_⟩
    · rw [mul_left_comm x (-s),abs_mul,ns,one_mul,abs_of_pos xy,zero_add]
    · exact (valid (-s) ns).trans (by unfold u; ring)
    · rw [show -(x*y*u) - (0*H-x*y*L) = x*y*(L-u) by ring,abs_mul,abs_of_pos xy,
        zero_mul,zero_add]
      exact mul_le_mul_of_nonneg_left (hu _ ll _ (ratio_mem hx ns xx yy)) xy.le

theorem realizes.correct (h : realizes X K k s P Q (P*H-Q*L)) (hx : band X) (hs : |s| = 1)
    (hh : H ∈ ratios X K s) (ll : L ∈ ratios X K (-s))
    (hw : width (ratios X K s) W) (hu : width (ratios X K (-s)) U)
    (nw : 0 ≤ W) (nu : 0 ≤ U)
    (z : slot X p q) (y : slot X v w) (lp : p+v ≤ 4) (lq : q+w ≤ 4) :
    ∃ D : ℝ, realizes X K (k+2) s (P+p+v) (Q+q+w) D ∧
      |D-((P+p+v)*H-(Q+q+w)*L)| ≤ 4*W+4*U := by
  obtain ⟨t,f,a⟩ := h.slot_add hx hs hh ll hw hu z
  obtain ⟨t',f',a'⟩ := f.slot_add hx hs hh ll hw hu y
  refine ⟨_,f',?_⟩
  have c := add_le_add (mul_le_mul_of_nonneg_right lp nw) (mul_le_mul_of_nonneg_right lq nu)
  obtain ⟨d,g⟩ := abs_le.mp a
  obtain ⟨d',g'⟩ := abs_le.mp a'
  exact abs_le.mpr ⟨by linarith only [d,d',c],by linarith only [g,g',c]⟩

end Rotation.Gemm
