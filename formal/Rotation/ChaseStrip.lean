import Rotation.ChaseReject
noncomputable section
namespace Rotation.Chase
open Lattice
variable {q : Row} {m : ℕ} {u r T a b R A : ℝ} {P V : ℝ → ℝ}

/-- The normalized values of P occupy a common interval. The bound is
a diameter from two arbitrary rows, not twice a radius from the anchor. -/
theorem strip (h : Checks q u r T) (cap : R ≤ q.rcap)
    (s : |a+b-1| ≤ q.c*T) (P L : ℝ → ℝ)
    (tie : ∀ x ∈ Set.Icc 1 2, |(a+b)*P x-L x| ≤ q.factor*R*x)
    (near : ∀ x ∈ Set.Icc 1 2, |L x-x| ≤ q.d*T*x)
    (wed : ∀ x ∈ Set.Icc 1 2, ∀ y ∈ Set.Icc 1 2,
      |P x*L y-P y*L x| ≤ q.factor*R*x*y) :
    ∃ A, q.A ≤ A ∧ A ≤ q.B ∧
      ∀ x ∈ Set.Icc 1 2, A*x ≤ P x ∧ P x ≤ (A+width q T R)*x := by
  have kp : 0 < q.factor := h.fp
  have sp : 0 < a+b := by linarith only [(abs_le.mp s).1,h.tiny]
  have dp := h.dp
  have tp := h.tp
  have bp := h.ap.trans_le h.ab
  have xp {x} (hx : x ∈ Set.Icc (1:ℝ) 2) := zero_lt_one.trans_le hx.1
  have bounds (x) (hx : x ∈ Set.Icc (1:ℝ) 2) : q.A*x ≤ P x ∧ P x ≤ q.B*x := by
    obtain ⟨lo,hi⟩ := abs_le.mp (tie x hx)
    obtain ⟨l,r⟩ := abs_le.mp (near x hx)
    have cr := mul_le_mul_of_nonneg_left cap (mul_pos kp (xp hx)).le
    constructor
    · apply le_of_mul_le_mul_left _ sp
      linarith only [lo,l,cr,mul_le_mul_of_nonneg_right h.floor (xp hx).le,
        mul_le_mul_of_nonneg_right (abs_le.mp s).2 (mul_pos h.ap (xp hx)).le]
    apply le_of_mul_le_mul_left _ sp
    linarith only [hi,r,cr,mul_le_mul_of_nonneg_right h.ceiling (xp hx).le,
      mul_le_mul_of_nonneg_right (abs_le.mp s).1 (mul_pos bp (xp hx)).le]
  have bound (x) (hx : x ∈ Set.Icc (1:ℝ) 2) : |P x| ≤ q.B*x := by
    rw [abs_of_pos ((mul_pos h.ap (xp hx)).trans_le (bounds _ hx).1)]
    exact (bounds _ hx).2
  have pair (x) (hx : x ∈ Set.Icc (1:ℝ) 2) (y) (hy : y ∈ Set.Icc (1:ℝ) 2) :
      P x/x-width q T R ≤ P y/y := by
    have p := mulAbs (bound _ hx) (near _ hy)
    have j := mulAbs (bound _ hy) (near _ hx)
    rw [le_div_iff₀ (xp hy),sub_mul,div_mul_eq_mul_div,sub_le_iff_le_add,div_le_iff₀ (xp hx)]
    unfold width
    linarith only [(abs_le.mp p).1,(abs_le.mp j).2,(abs_le.mp (wed x hx y hy)).2]
  let S := (fun x => P x/x) '' Set.Icc (1:ℝ) 2
  have nz : S.Nonempty := ⟨P 1/1,1,⟨le_rfl,by norm_num⟩,rfl⟩
  have lower : q.A ∈ lowerBounds S := by
    rintro _ ⟨x,hx,rfl⟩
    exact (le_div_iff₀ (xp hx)).mpr (bounds _ hx).1
  have constrained (x) (hx : x ∈ Set.Icc (1:ℝ) 2) : sInf S ≤ P x/x :=
    csInf_le ⟨_,lower⟩ ⟨x,hx,rfl⟩
  have one : (1:ℝ) ∈ Set.Icc (1:ℝ) 2 := ⟨le_rfl,by norm_num⟩
  refine ⟨sInf S,le_csInf nz lower,(constrained _ one).trans
    ((div_le_iff₀ zero_lt_one).mpr (bounds _ one).2),?_⟩
  intro x hx
  refine ⟨(le_div_iff₀ (xp hx)).mp (constrained _ hx),?_⟩
  apply (div_le_iff₀ (xp hx)).mp
  apply sub_le_iff_le_add.mp
  apply le_csInf nz
  rintro _ ⟨y,hy,rfl⟩
  exact pair x hx y hy

end Rotation.Chase
