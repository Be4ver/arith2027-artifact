import Rotation.TwoRisk
import Rotation.TwoChoice
noncomputable section
namespace Rotation.Two
variable {u r s x : ℝ}

structure Region (C s u r x : ℝ) (g : ℕ) (A B c S : ℝ) : Prop where
  integer : g=1 ∨ g=2
  pa : 0 ≤ A
  pb : 0 ≤ B
  small : A*(1-c)^2+B ≤ C
  both : A*(1+c^2)+B*S/2 ≤ C
  dist : S*g=2*(g:ℝ)-1
  first : s*r ≤ A*x^2
  second : (3/4*g)*(2*x+4*s*u+3/4*g*u) ≤ B*(s+1)*r*x^2
  span : ∀ P, |P-x| ≤ 2*u → 1 ≤ target s x P ∧ target s x P ≤ 2*g

theorem regions (sp : 0 < s) (rp : 0 < r) (rs : r ≤ 1/45)
    (us : u ≤ 1/2048) (sq : u=r^2)
    (sl : 124/100 ≤ s*r) (sh : s*r ≤ 126/100)
    (xl : 1 ≤ x) (xh : x ≤ 2) :
    ∃ (g : ℕ) (A B c S : ℝ), Region 2 s u r x g A B c S := by
  have su : s*u ≤ 28/1000 := by
    rw [sq]
    linarith only [mul_le_mul sh rs rp.le (by norm_num)]
  have bot : 124/100*x^2 ≤ (s+1)*r*x^2 := by
    linarith only [mul_le_mul_of_nonneg_right sl (sq_nonneg x),mul_nonneg rp.le (sq_nonneg x)]
  have near {P} (h : |P-x| ≤ 2*u) :
      1 ≤ target s x P ∧ target s x P ≤ 4/3*(x+56/1000) := by
    obtain ⟨l,k⟩ := abs_le.mp h
    unfold target
    constructor
    · linarith only [su,xl,mul_le_mul_of_nonneg_left k sp.le]
    · linarith only [su,mul_le_mul_of_nonneg_left l sp.le]
  rcases le_total x (1444/1000) with lo|hi
  · refine ⟨1,126/100,128/100,1/4,1,.inl rfl,by norm_num,by norm_num,
      by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
    · linarith only [sh,xl,sq_nonneg (x-1)]
    · norm_num
      linarith only [xl,sq_nonneg (x-1),bot,us,su]
    · intro P hp
      exact ⟨(near hp).1,by norm_num;linarith only [(near hp).2,lo]⟩
  · refine ⟨2,605/1000,175/100,36/100,3/2,.inr rfl,by norm_num,by norm_num,
      by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
    · linarith only [sh,hi,sq_nonneg (x-1444/1000)]
    · norm_num
      linarith only [hi,sq_nonneg (x-1444/1000),bot,us,su]
    · intro P hp
      exact ⟨(near hp).1,by norm_num;linarith only [(near hp).2,xh]⟩

end Rotation.Two
