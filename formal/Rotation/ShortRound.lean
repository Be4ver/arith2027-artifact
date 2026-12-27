import Rotation.ShortGrid
import Rotation.FinalRounding
noncomputable section
namespace Rotation.Gemm

variable {a b k : ℕ} {K : ℝ → ℝ → ℝ} {L h : ℝ}

theorem short_failure (ha : 0 < a) (hb : 0 < b) (hk : 11 ≤ k)
    (scheme : legal 1024 (signed binaryInputs) K)
    (l : 0 ≤ L) (below : L < floor11) (hh : 0 ≤ h) (hu : h ≤ 1) :
    ∃ A : Mat a k, ∃ B : Mat k b, inside A (signed binaryInputs) ∧
      inside B (signed binaryInputs) ∧ 0 < fro (ref A B) ∧
      fro (mass A B) ≤ 4 * fro (ref A B) ∧
      ∀ D : Mat a b, relativeRound (prod K A B) D h →
      ((1-h)*L-h)*fro (ref A B) ≤ fro (fun i j => D i j-ref A B i j) := by
  have bad : ¬ signedBound binaryInputs K a b k 4 L := by
    intro safe
    apply below.not_ge
    apply (short_moderate ha hb hk).trans
    apply csInf_le values_low
    refine ⟨l,K,scheme,?_⟩
    rintro i hi
    have eq : i = k := hi
    exact eq.symm ▸ safe
  unfold signedBound at bad
  push Not at bad
  obtain ⟨A,B,ia,ib,p,cap,loss⟩ := bad
  refine ⟨A,B,ia,ib,p,cap,?_⟩
  intro D rd
  unfold err at loss
  linarith only [one_round hh rd (ref A B),mul_le_mul_of_nonneg_left loss.le (sub_nonneg.mpr hu)]

theorem short_ten_ppm (ha : 0 < a) (hb : 0 < b) (hk : 11 ≤ k)
    (scheme : legal 1024 (signed binaryInputs) K) :
    ∃ A : Mat a k, ∃ B : Mat k b, inside A (signed binaryInputs) ∧
      inside B (signed binaryInputs) ∧ 0 < fro (ref A B) ∧
      fro (mass A B) ≤ 4 * fro (ref A B) ∧
      ∀ D : Mat a b, relativeRound (prod K A B) D (1/16777216) →
      1072997/100000000000 * fro (ref A B) < fro (fun i j => D i j-ref A B i j) := by
  obtain ⟨A,B,ia,ib,p,cap,loss⟩ :=
    short_failure ha hb hk scheme (by norm_num) ppm11.1
      (show (0:ℝ) ≤ 1/16777216 by norm_num) (by norm_num)
  refine ⟨A,B,ia,ib,p,cap,?_⟩
  intro D rd
  linarith only [loss D rd,p]

/-- The positive-input witness is a pair of constant matrices. -/
theorem nine_ppm (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (scheme : legal 1024 binaryInputs K) :
    ∃ A : Mat a k, ∃ B : Mat k b, inside A binaryInputs ∧ inside B binaryInputs ∧
      0 < fro (ref A B) ∧
      ∀ D : Mat a b, relativeRound (prod K A B) D (1/16777216) →
      938127/100000000000 * fro (ref A B) < fro (fun i j => D i j-ref A B i j) := by
  have bad : ¬ ∀ x ∈ binaryInputs, ∀ y ∈ binaryInputs,
      |K x y-x*y| ≤ 944088/100000000000*|x*y| := by
    intro good
    have cut : optimum 1024 binaryInputs ≤ 944088/100000000000 :=
      csInf_le ⟨0,fun _ h => scalar_nn input_basic h⟩ (scalar_iff.mpr ⟨K,scheme,good⟩)
    linarith only [cut,Chase.binary_floor]
  push Not at bad
  obtain ⟨x,xx,y,yy,loss⟩ := bad
  let A : Mat a k := fun _ _ => x
  let B : Mat k b := fun _ _ => y
  have pos : 0 < fro (ref A B) := by
    have xp := input_basic.pos xx
    have yp := input_basic.pos yy
    unfold ref prod A B
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,fro_const]
    positivity
  have lower : 944088/100000000000*fro (ref A B) < fro (err K A B) :=
    lt_of_not_ge fun h => loss.not_ge (cancel_repeat ha hb hk h)
  refine ⟨A,B,fun _ _ => xx,fun _ _ => yy,pos,?_⟩
  intro D rd
  unfold err at lower
  linarith only [one_round (by norm_num) rd (ref A B),lower,pos]

end Rotation.Gemm
