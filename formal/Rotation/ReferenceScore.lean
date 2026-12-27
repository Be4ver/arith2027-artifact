import Rotation.TightUpper

noncomputable section
namespace Rotation.Two.Reference
open Gemm

variable {u r s x P Q : ℝ} {m p n : ℕ}

def cap : ℝ := 961/500
def high : ℝ := 1444/1000
def aval (t : ℝ) : ℝ := (5/4)/t^2
def bval (t : ℝ) (g : ℕ) : ℝ := (3/2*g)/(5/4*t)

structure Profile (s u r x : ℝ) (g : ℕ) (a b d S : ℝ) : Prop where
  gdef : g=1 ∨ g=2
  pa : 0 ≤ a
  pb : 0 ≤ b
  small : a*(1-d)^2+b ≤ cap
  both : a*(1+d^2)+b*S/2 ≤ cap
  dist : S*g=2*(g:ℝ)-1
  first : s*r ≤ (a+r)*x^2
  second : (3/4*g)*(2*x+4*s*u+3/4*g*u) ≤ (b+9*r)*(s+1)*r*x^2
  span : ∀ P, |P-x| ≤ 2*u → 1 ≤ target s x P ∧ target s x P ≤ 2*g

theorem profiles (sp : 0 < s) (rp : 0 < r) (rs : r ≤ 1/45)
    (sq : u=r^2)
    (sl : 5/4-3/8*r ≤ s*r) (sh : s*r ≤ 5/4+3/8*r)
    (xl : 1 ≤ x) (xh : x ≤ 2) :
    ∃ (g : ℕ) (a b d S : ℝ), Profile s u r x g a b d S := by
  have su : s*u ≤ 126/100*r := by
    rw [sq]
    linarith only [mul_le_mul_of_nonneg_right
      (show s*r ≤ 126/100 by linarith only [rs,sh]) rp.le]
  have sr : 5/4 ≤ (s+1)*r := by linarith only [sl,rp]
  have bot := mul_le_mul_of_nonneg_right sr (sq_nonneg x)
  have x₂ : 1 ≤ x^2 := by nlinarith only [xl]
  have x₃ := mul_le_mul_of_nonneg_right x₂ rp.le
  have more := mul_le_mul_of_nonneg_left bot rp.le
  have ur : u ≤ r := by nlinarith only [sq,rs,rp]
  have near {P} (h : |P-x| ≤ 2*u) :
      1 ≤ target s x P ∧ target s x P ≤ 4/3*(x+56/1000) := by
    obtain ⟨l,k⟩ := abs_le.mp h
    unfold target
    constructor
    · linarith only [su,rs,xl,mul_le_mul_of_nonneg_left k sp.le]
    · linarith only [su,rs,mul_le_mul_of_nonneg_left l sp.le]
  rcases le_total x (1444/1000) with lo|hi
  · refine ⟨1,aval 1,bval 1 1,24/100,1,.inl rfl,by norm_num [aval],by norm_num [bval],
      by norm_num [aval,bval,cap],by norm_num [aval,bval,cap],by norm_num,?_,?_,?_⟩
    · unfold aval; linarith only [sh,x₂,x₃,rp]
    · norm_num [bval]
      linarith only [xl,sq_nonneg (x-1),bot,more,x₃,su,ur,rp]
    · intro P hp
      exact ⟨(near hp).1,by norm_num;linarith only [(near hp).2,lo]⟩
  · refine ⟨2,aval high,bval high 2,35/100,3/2,.inr rfl,by norm_num [aval,high],
      by norm_num [bval,high],by norm_num [aval,bval,cap,high],
      by norm_num [aval,bval,cap,high],by norm_num,?_,?_,?_⟩
    · unfold aval high
      linarith only [sh,hi,sq_nonneg (x-1444/1000),x₃,rp]
    · norm_num [bval,high]
      linarith only [hi,sq_nonneg (x-1444/1000),bot,more,x₃,su,ur,rp]
    · intro P hp
      exact ⟨(near hp).1,by norm_num;linarith only [(near hp).2,xh]⟩

theorem budget {a b d e : ℝ} (rp : 0 < r) (l : 0 ≤ d) (h : d ≤ 2)
    (k : e ≤ 1) (low : a*d^2+b*e ≤ cap) :
    (a+r)*d^2+(b+9*r)*e ≤ cap+13*r := by
  have h₁ : d^2 ≤ 4 := by nlinarith only [l,h]
  linarith only [low,mul_le_mul_of_nonneg_left h₁ rp.le,
    mul_le_mul_of_nonneg_left k rp.le]

theorem reference_word (mp : 0 < m) (bits : m=2^p) (mu : u*(2*m)=1)
    (up : 0 < u) (rp : 0 < r) (sq : u=r^2)
    (sp : 0 < s) (phase : 4/3*s=(n:ℝ)+1/2)
    (region : ∃ (g : ℕ) (A B c S : ℝ), Profile s u r x g A B c S)
    (xl : 1 ≤ x) (xh : x ≤ 2) :
    ∃ P Q, Word m P ∧ Word m Q ∧ valid (cap+13*r) s u r x P Q := by
  obtain ⟨P,pl,ph,le,ge⟩ := bracket mp bits up mu xl xh
  obtain ⟨g,A,B,c,S,reg⟩ := region
  have gp : 0 < (g:ℝ) := by
    rcases reg.gdef with eq|eq <;> rw [eq] <;> norm_num
  have left : |P-x| ≤ 2*u := abs_le.mpr ⟨by linarith,by linarith⟩
  have right : |P+2*u-x| ≤ 2*u := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨i,wi,ei⟩ := uniform mp bits up mu reg.gdef (reg.span P left).1 (reg.span P left).2
  obtain ⟨j,wj,ej⟩ := uniform mp bits up mu reg.gdef
    (reg.span (P+2*u) right).1 (reg.span (P+2*u) right).2
  let F (z : ℝ) := |z-x|/u
  let D (z : ℝ) (k : ℕ) := |(k:ℝ)*(2*u*g)-target s x z|/(g*u)
  have d : target s x P-target s x (P+2*u)=(2*(n:ℝ)+1)*u := by
    unfold target
    linarith only [congrArg (fun t : ℝ => u*t) phase]
  have add : F P+F (P+2*u)=2 := by
    unfold F
    rw [abs_of_nonpos (sub_nonpos.mpr le),abs_of_nonneg (sub_nonneg.mpr ge),← add_div]
    apply (div_eq_iff up.ne').mpr; ring
  have dl : D P i ≤ 1 := (div_le_iff₀ (mul_pos gp up)).mpr (by linarith only [ei])
  have dr : D (P+2*u) j ≤ 1 := (div_le_iff₀ (mul_pos gp up)).mpr (by linarith only [ej])
  have ds : D P i+D (P+2*u) j ≤ S := by
    unfold D
    rw [← add_div]
    apply (div_le_iff₀ (mul_pos gp up)).mpr
    rw [← mul_assoc S,reg.dist]
    exact opposed up reg.gdef d ei ej
  have al : 0 ≤ F P := div_nonneg (abs_nonneg _) up.le
  have ah : 0 ≤ F (P+2*u) := div_nonneg (abs_nonneg _) up.le
  have xp := zero_lt_one.trans_le xl
  rcases choose_score reg.pa reg.pb reg.small reg.both al ah add dl dr ds with first|last
  · exact ⟨_,_,pl,wi,score sp up rp sq xp gp reg.first reg.second left ei
      (budget rp al (by linarith only [add,ah]) dl first)⟩
  exact ⟨_,_,ph,wj,score sp up rp sq xp gp reg.first reg.second right ej
    (budget rp ah (by linarith only [add,al]) dr last)⟩

/-- The alternative 1.25 phase and fixed limiting coefficients give 1.922 + 13 r. -/
theorem reference_upper (mp : 0 < m) (bits : m=2^p) (mu : u*(2*m)=1)
    (up : 0 < u) (us : u ≤ 1/2048) (rp : 0 < r) (sq : u=r^2) :
    ∃ f g : ℝ → ℝ, ∃ w z : ℝ, 0 < w ∧ 0 < z ∧
      (∀ x, Word m (f x)) ∧ (∀ x, Word m (g x)) ∧
      ∀ x, 1 ≤ x → x ≤ 2 → ∀ y, 1 ≤ y → y ≤ 2 →
      |w*f x*f y+z*g x*g y-x*y| ≤ (cap+13*r)*(u*r)*|x*y| := by
  obtain ⟨s,n,sp,phase,sl,sh⟩ := phase_interval rp (by norm_num : (0:ℝ)<5/4)
  have sel (x : ℝ) : ∃ P Q, Word m P ∧ Word m Q ∧ (1 ≤ x → x ≤ 2 → valid (cap+13*r) s u r x P Q) := by
    by_cases h : 1 ≤ x ∧ x ≤ 2
    · obtain ⟨P,Q,a,b,d⟩ := reference_word mp bits mu up rp sq sp phase
        (profiles sp rp (by nlinarith only [sq,us,rp]) sq sl sh h.1 h.2) h.1 h.2
      exact ⟨P,Q,a,b,fun _ _ => d⟩
    exact ⟨0,0,.inl rfl,.inl rfl,fun a b => (h ⟨a,b⟩).elim⟩
  choose f g words pos ok using sel
  refine ⟨f,g,s/(s+1),(3/4)^2/(s+1),by positivity,by positivity,words,pos,?_⟩
  intro x xl xh y yl yh
  exact pair sp (zero_lt_one.trans_le xl) (zero_lt_one.trans_le yl) (ok x xl xh) (ok y yl yh)

end Rotation.Two.Reference
