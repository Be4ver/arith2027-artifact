import Rotation.ChaseBound
import Rotation.TwoRegion
noncomputable section
namespace Rotation.Two
open Gemm

variable {C u r s x : ℝ} {m p n : ℕ} {X : Set ℝ}

theorem encode (mp : 0 < m) (bits : m=2^p) (mu : u*(2*m)=1)
    (up : 0 < u) (rp : 0 < r) (sq : u=r^2)
    (sp : 0 < s) (phase : 4/3*s=(n:ℝ)+1/2)
    (region : ∃ (g : ℕ) (A B c S : ℝ), Region C s u r x g A B c S)
    (xl : 1 ≤ x) (xh : x ≤ 2) :
    ∃ P Q, Word m P ∧ Word m Q ∧ valid C s u r x P Q := by
  obtain ⟨P,pl,ph,le,ge⟩ := bracket mp bits up mu xl xh
  obtain ⟨g,A,B,c,S,reg⟩ := region
  have gp : 0 < (g:ℝ) := by
    rcases reg.integer with eq|eq <;> rw [eq] <;> norm_num
  have left : |P-x| ≤ 2*u := abs_le.mpr ⟨by linarith,by linarith⟩
  have right : |P+2*u-x| ≤ 2*u := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨i,wi,ei⟩ := uniform mp bits up mu reg.integer (reg.span P left).1 (reg.span P left).2
  obtain ⟨j,wj,ej⟩ := uniform mp bits up mu reg.integer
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
    exact opposed up reg.integer d ei ej
  have al : 0 ≤ F P := div_nonneg (abs_nonneg _) up.le
  have ah : 0 ≤ F (P+2*u) := div_nonneg (abs_nonneg _) up.le
  have xp := zero_lt_one.trans_le xl
  rcases choose_score reg.pa reg.pb reg.small reg.both al ah add dl dr ds with first|last
  · exact ⟨_,_,pl,wi,score sp up rp sq xp gp reg.first reg.second left ei first⟩
  exact ⟨_,_,ph,wj,score sp up rp sq xp gp reg.first reg.second right ej last⟩

/-- An explicit choice of two fixed positive weights achieves a factor of two
times u sqrt(u) on the full interval, with the same maps on the two sides. -/
theorem common_upper (mp : 0 < m) (bits : m=2^p) (mu : u*(2*m)=1)
    (up : 0 < u) (us : u ≤ 1/2048) (rp : 0 < r) (sq : u=r^2) :
    ∃ f g : ℝ → ℝ, ∃ w z : ℝ, 0 < w ∧ 0 < z ∧
      (∀ x, Word m (f x)) ∧ (∀ x, Word m (g x)) ∧
      ∀ x, 1 ≤ x → x ≤ 2 → ∀ y, 1 ≤ y → y ≤ 2 →
      |w*f x*f y+z*g x*g y-x*y| ≤ 2*(u*r)*|x*y| := by
  obtain ⟨s,n,sp,phase,sl,sh⟩ := set_scale rp (by nlinarith only [sq,us,rp])
  have sel (x : ℝ) : ∃ P Q, Word m P ∧ Word m Q ∧ (1 ≤ x → x ≤ 2 → valid 2 s u r x P Q) := by
    by_cases h : 1 ≤ x ∧ x ≤ 2
    · obtain ⟨P,Q,a,b,d⟩ := encode mp bits mu up rp sq sp phase
        (regions sp rp (by nlinarith only [sq,us,rp]) us sq sl sh h.1 h.2) h.1 h.2
      exact ⟨P,Q,a,b,fun _ _ => d⟩
    exact ⟨0,0,.inl rfl,.inl rfl,fun a b => (h ⟨a,b⟩).elim⟩
  choose f g words pos ok using sel
  refine ⟨f,g,s/(s+1),(3/4)^2/(s+1),by positivity,by positivity,words,pos,?_⟩
  intro x xl xh y yl yh
  exact pair sp (zero_lt_one.trans_le xl) (zero_lt_one.trans_le yl) (ok x xl xh) (ok y yl yh)

theorem minimax (mp : 0 < m) (bits : m=2^p) (mu : u*(2*m)=1)
    (up : 0 < u) (us : u ≤ 1/2048) (rp : 0 < r) (sq : u=r^2)
    (mesh : Samples X (u*r/32)) :
    7/8*(u*r) ≤ optimum m X ∧ optimum m X ≤ 2*(u*r) := by
  refine ⟨Chase.seven_eighths mp mu up us rp sq mesh,?_⟩
  obtain ⟨f,g,w,z,_,_,hf,hg,l⟩ := common_upper mp bits mu up us rp sq
  have band' : band X := ⟨⟨1,mesh.anchor⟩,mesh.bounds⟩
  apply csInf_le ⟨0,fun _ h => scalar_nn band' h⟩
  refine ⟨f,g,f,g,w,z,fun x _ => hf x,fun x _ => hg x,fun x _ => hf x,fun x _ => hg x,?_⟩
  intro x hx y hy
  exact l x (mesh.bounds _ hx).1 (mesh.bounds _ hx).2 y (mesh.bounds _ hy).1 (mesh.bounds _ hy).2

end Rotation.Two
