import Rotation.Binade

noncomputable section
namespace Rotation.Phase

variable {X : Set ℝ} {e a b R : ℝ}

/-- A normalized 2-by-2 minor of a positive relative-error approximation. -/
theorem minor {l r t q : ℝ} (s : e ≤ 1)
    (hl : |l-1| ≤ e) (hr : |r-1| ≤ e) (ht : |t-1| ≤ e) (hq : |q-1| ≤ e) :
    |l*r-t*q| ≤ 4*e := by
  have pair {u v : ℝ} (hu : |u-1| ≤ e) (hv : |v-1| ≤ e) :
      (1-e)*(1-e) ≤ u*v ∧ u*v ≤ (1+e)*(1+e) := by
    obtain ⟨p,o⟩ := abs_le.mp hu
    obtain ⟨i,j⟩ := abs_le.mp hv
    exact ⟨mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith),
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)⟩
  obtain ⟨a,b⟩ := pair hl hr
  obtain ⟨c,d⟩ := pair ht hq
  exact abs_le.mpr ⟨by linarith only [a,d],by linarith only [b,c]⟩

def Slender (X : Set ℝ) (a R : ℝ) (W V : ℝ → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X,
    |W x*(W y+V y)-W y*(W x+V x)| ≤ a*R*x*y

theorem either_side {u : ℝ} (mesh : Samples X u)
    (f g h j : ℝ → ℝ) (w z : ℝ)
    (s : e ≤ 1) (ap : 0 < a) (rp : 0 ≤ R)
    (ha : a=w*f 1*h 1) (hb : b=z*g 1*j 1)
    (square : a*R^2=|b| *(4*e))
    (ok : ∀ x ∈ X, ∀ y ∈ X, |w*f x*h y+z*g x*j y-x*y| ≤ e*(x*y)) :
    Slender X a R (fun x => w*f x*h 1) (fun x => z*g x*j 1) ∨
    Slender X a R (fun y => w*f 1*h y) (fun y => z*g 1*j y) := by
  let K (x y : ℝ) := w*f x*h y+z*g x*j y
  have pos {x} (hx : x ∈ X) : 0 < x := lt_of_lt_of_le zero_lt_one (mesh.bounds x hx).1
  have near {x y} (hx : x ∈ X) (hy : y ∈ X) : |K x y/(x*y)-1| ≤ e := by
    have pp := mul_pos (pos hx) (pos hy)
    rw [div_sub_one pp.ne',abs_div,abs_of_pos pp]
    exact (div_le_iff₀ pp).mpr (ok x hx y hy)
  by_contra bad
  unfold Slender at bad
  push Not at bad
  obtain ⟨⟨x,hx,v,hv,lo⟩,y,hy,l,hl,hi⟩ := bad
  have xp := pos hx
  have yp := pos hy
  have vp := pos hv
  have lp := pos hl
  have m := minor s (near hx hy) (near hv hl) (near hx hl) (near hv hy)
  rw [div_mul_div_comm,div_mul_div_comm,
    show x*l*(v*y)=x*y*(v*l) by ring,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < x*y*(v*l))] at m
  have det := (div_le_iff₀ (by positivity : 0 < x*y*(v*l))).mp m
  have prod := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi.le (show 0 ≤ a*R*x*v by positivity))
    (mul_lt_mul_of_pos_right lo (lt_of_le_of_lt (by positivity) hi))
  rw [← abs_mul] at prod
  have big := mulAbs (le_refl |a*b|) det
  rw [abs_mul a b,abs_of_pos ap] at big
  rw [Local.algebra w z (h 1) (j 1) (f x) (g x) (f 1) (g 1)
    (f v) (g v) (h y) (h l) (j y) (j l),← ha,← hb] at prod
  unfold K at big
  linarith only [prod,big,congrArg (fun t : ℝ => a*x*y*v*l*t) square]

end Rotation.Phase
