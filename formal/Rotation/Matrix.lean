import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace Rotation.Gemm

abbrev Mat (a b : ℕ) := Fin a → Fin b → ℝ

variable {a b k m : ℕ} {X : Set ℝ} {e : ℝ}

def fro (C : Mat a b) : ℝ := Real.sqrt (∑ i, ∑ j, (C i j)^2)
def prod (K : ℝ → ℝ → ℝ) (A : Mat a k) (B : Mat k b) : Mat a b :=
  fun i j => ∑ l, K (A i l) (B l j)
def ref (A : Mat a k) (B : Mat k b) := prod (· * ·) A B
def mass (A : Mat a k) (B : Mat k b) := prod (fun x y => |x*y|) A B
def err (K : ℝ → ℝ → ℝ) (A : Mat a k) (B : Mat k b) :=
  fun i j => prod K A B i j - ref A B i j
def inside (A : Mat a b) (S : Set ℝ) : Prop := ∀ i j, A i j ∈ S

theorem fro_const (x : ℝ) :
    fro (fun (_ : Fin a) (_ : Fin b) => x) = Real.sqrt ((a:ℝ)*b)*|x| := by
  simp only [fro, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

theorem fro_bound {C D : Mat a b} (he : 0 ≤ e)
    (h : ∀ i j, |C i j| ≤ e * D i j) : fro C ≤ e * fro D := by
  have h' : (∑ i, ∑ j, C i j ^ 2) ≤ e^2 * (∑ i, ∑ j, D i j ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  unfold fro
  rw [← Real.sqrt_sq he, ← Real.sqrt_mul (sq_nonneg e)]
  exact Real.sqrt_le_sqrt h'

theorem transfer {K : ℝ → ℝ → ℝ} (he : 0 ≤ e)
    (h : ∀ x ∈ X, ∀ y ∈ X, |K x y - x*y| ≤ e * |x*y|)
    {A : Mat a k} {B : Mat k b} (ha : inside A X) (hb : inside B X) :
    fro (err K A B) ≤ e * fro (mass A B) := by
  apply fro_bound he
  intro i j
  simp only [err, ref, mass, prod, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun l _ => h _ (ha i l) _ (hb l j)))

def band (X : Set ℝ) : Prop := X.Nonempty ∧ ∀ x ∈ X, 1 ≤ x ∧ x ≤ 2

theorem band.pos (hx : band X) {x : ℝ} (h : x ∈ X) : 0 < x :=
  lt_of_lt_of_le zero_lt_one (hx.2 _ h).1

theorem band.pair (hx : band X) {x y : ℝ} (h : x ∈ X) (f : y ∈ X) :
    1 ≤ x*y ∧ x*y ≤ 4 := by
  obtain ⟨x1,x2⟩ := hx.2 x h
  obtain ⟨y1,y2⟩ := hx.2 y f
  constructor
  · exact one_le_mul_of_one_le_of_one_le x1 y1
  · nlinarith only [mul_le_mul x2 y2 (hx.pos f).le (by norm_num)]

theorem band.mass_eq (hx : band X) {A : Mat a k} {B : Mat k b}
    (ha : inside A X) (hb : inside B X) : mass A B = ref A B := by
  funext i j
  unfold mass ref prod
  apply Finset.sum_congr rfl
  intro l _
  exact abs_of_pos (mul_pos (hx.pos (ha i l)) (hx.pos (hb l j)))

theorem cancel_repeat (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    {K : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : fro (err K (fun (_ : Fin a) (_ : Fin k) => x) (fun (_ : Fin k) (_ : Fin b) => y))
       ≤ e * fro (ref (fun (_ : Fin a) (_ : Fin k) => x) (fun (_ : Fin k) (_ : Fin b) => y))) :
    |K x y-x*y| ≤ e*|x*y| := by
  unfold err ref prod at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sub, fro_const, abs_mul, Nat.abs_cast] at h
  have h₁ : 0 < Real.sqrt ((a:ℝ)*b) := by positivity
  have h₂ : 0 < (k:ℝ) := by positivity
  rw [mul_left_comm e, mul_le_mul_iff_right₀ h₁, mul_left_comm e, mul_le_mul_iff_right₀ h₂] at h
  simpa only [abs_mul] using h

/-- Equality of the sets of uniform bounds, including for unbounded maps. -/
theorem positive_equiv (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hx : band X) (K : ℝ → ℝ → ℝ) :
    (∀ x ∈ X, ∀ y ∈ X, |K x y - x*y| ≤ e * |x*y|) ↔
    (∀ A : Mat a k, ∀ B : Mat k b, inside A X → inside B X →
      fro (err K A B) ≤ e * fro (ref A B)) := by
  constructor
  · intro h A B hA hB
    obtain ⟨x,xx⟩ := hx.1
    have ep := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h x xx x xx))
      (abs_pos.mpr (mul_pos (hx.pos xx) (hx.pos xx)).ne')
    rw [← hx.mass_eq hA hB]
    exact transfer ep h hA hB
  · intro h x xx y yy
    exact cancel_repeat ha hb hk (h (fun _ _ => x) (fun _ _ => y) (fun _ _ => xx) (fun _ _ => yy))

end Rotation.Gemm
