import Rotation.BinadeBound
noncomputable section
namespace Rotation.Two

def target (s x P : ℝ) := 4/3*(x-s*(P-x))
def miss (s x P Q : ℝ) := 3/4*(Q-target s x P)
def risk (s x D W : ℝ) :=
  2*x*|W| *(s+1)+W^2+s*((s+1)*D-W)^2
def valid (C s u r x P Q : ℝ) : Prop :=
  risk s x (P-x) (miss s x P Q) ≤ (s+1)^2*(C*(u*r))*x^2

variable {u r s x y P Q V W A B g C : ℝ}

theorem score (sp : 0 < s) (up : 0 < u) (rp : 0 < r) (sq : u=r^2)
    (xp : 0 < x) (gp : 0 < g)
    (a : s*r ≤ A*x^2)
    (b : (3/4*g)*(2*x+4*s*u+3/4*g*u) ≤ B*(s+1)*r*x^2)
    (hi : |P-x| ≤ 2*u) (low : |Q-target s x P| ≤ g*u)
    (ok : A*(|P-x|/u)^2+B*(|Q-target s x P|/(g*u)) ≤ C) :
    valid C s u r x P Q := by
  let D := P-x
  let U := miss s x P Q
  have mu : |U|=3/4*|Q-target s x P| := by
    unfold U miss
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/4)]
  have cap : |U| ≤ 3/4*g*u := by linarith only [mu,low]
  have mix : -(D*U) ≤ 2*u*|U| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  have uu : U^2 ≤ 3/4*g*u*|U| := by
    have z := mul_le_mul_of_nonneg_right cap (abs_nonneg U)
    rw [← sq_abs U]
    linarith only [z]
  have part : risk s x D U ≤ (s+1)*((s+1)*s*D^2+(2*x+4*s*u+3/4*g*u)*|U|) := by
    unfold risk
    linarith only [mul_le_mul_of_nonneg_left mix (show 0 ≤ 2*s*(s+1) by positivity),
      mul_le_mul_of_nonneg_left uu (show 0 ≤ s+1 by positivity)]
  have q₁ : (s+1)*s*D^2 ≤ (s+1)*u*r*x^2*(A*(|D|/u)^2) := by
    rw [div_pow,sq_abs]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg rp.le (sq_nonneg D)),
      congrArg (fun v : ℝ => s*v*D^2) sq]
  have q₂ : (2*x+4*s*u+3/4*g*u)*|U| ≤
      (s+1)*u*r*x^2*(B*(|Q-target s x P|/(g*u))) := by
    rw [mu]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right b (abs_nonneg (Q-target s x P))]
  have both := add_le_add q₁ q₂
  rw [← mul_add] at both
  have good := both.trans (mul_le_mul_of_nonneg_left ok (by positivity))
  exact part.trans ((mul_le_mul_of_nonneg_left good (by positivity : 0 ≤ s+1)).trans
    (le_of_eq (by ring)))

theorem pair (sp : 0 < s) (xp : 0 < x) (yp : 0 < y)
    (hx : valid C s u r x P Q) (hy : valid C s u r y V W) :
    |(s/(s+1))*P*V+((3/4)^2/(s+1))*Q*W-x*y| ≤ C*(u*r)*|x*y| := by
  let a := miss s x P Q
  let b := miss s y V W
  let c := (s+1)*(P-x)-a
  let d := (s+1)*(V-y)-b
  have e : (s+1)^2*((s/(s+1))*P*V+((3/4)^2/(s+1))*Q*W-x*y)
       = (s+1)*y*a+(s+1)*x*b+a*b+s*c*d := by
    unfold c d a b miss target
    field_simp
    ring
  have l := (triangle (by rfl) (triangle (by rfl) (triangle (by rfl)
    (le_refl |(s+1)*y*a|) (le_refl |(s+1)*x*b|)) (le_refl |a*b|)) (le_refl |s*c*d|))
  simp only [abs_mul,abs_of_pos sp,abs_of_pos xp,abs_of_pos yp,
    abs_of_pos (by positivity : 0 < s+1)] at l
  have ab := sq_nonneg (|a| *y-|b| *x)
  have cd := mul_nonneg sp.le (sq_nonneg (|c| *y-|d| *x))
  have ab' : 2*x*y*(|a| *|b|) ≤ a^2*y^2+b^2*x^2 := by
    rw [← sq_abs a,← sq_abs b]
    linarith only [ab]
  have cd' : 2*x*y*(s*|c| *|d|) ≤ s*(c^2*y^2+d^2*x^2) := by
    rw [← sq_abs c,← sq_abs d]
    linarith only [cd]
  change 2*x*|a| *(s+1)+a^2+s*c^2 ≤ _ at hx
  change 2*y*|b| *(s+1)+b^2+s*d^2 ≤ _ at hy
  rw [abs_of_pos (mul_pos xp yp)]
  apply le_of_mul_le_mul_left _ (show 0 < (s+1)^2 by positivity)
  rw [← abs_of_pos (by positivity : 0 < (s+1)^2),← abs_mul,abs_of_pos (by positivity : 0 < (s+1)^2),e]
  apply l.trans
  apply le_of_mul_le_mul_left _ (show 0 < 2*x*y by positivity)
  linarith only [ab',cd',mul_le_mul_of_nonneg_right hx (sq_nonneg y),
    mul_le_mul_of_nonneg_right hy (sq_nonneg x)]

end Rotation.Two
