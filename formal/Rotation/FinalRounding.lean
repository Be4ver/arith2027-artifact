import Rotation.MassBound

noncomputable section
namespace Rotation.Gemm

variable {a b k : ℕ} {C D Y Z : Mat a b} {h L : ℝ} {K : ℝ → ℝ → ℝ}

theorem fro_triangle (eq : ∀ i j, C i j = Y i j + Z i j) : fro C ≤ fro Y + fro Z := by
  have cs : (∑ i, ∑ j, Y i j * Z i j) ≤ fro Y * fro Z := by
    unfold fro
    apply le_trans _ (Real.sum_sqrt_mul_sqrt_le Finset.univ
      (f:=fun i => ∑ j, Y i j ^ 2) (g:=fun i => ∑ j, Z i j ^ 2)
      (fun _ => by positivity) (fun _ => by positivity))
    exact Finset.sum_le_sum (fun i _ => Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (Y i) (Z i))
  have expand : (∑ i, ∑ j, C i j ^ 2) =
      (∑ i, ∑ j, Y i j ^ 2) + 2 * (∑ i, ∑ j, Y i j * Z i j) + (∑ i, ∑ j, Z i j ^ 2) := by
    simp only [eq,add_sq,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  unfold fro at cs ⊢
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [expand,add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [cs]

/-- Componentwise relative final-rounding model. No assumption is made
about the direction, independence or distribution of the perturbations. -/
def relativeRound (Y D : Mat a b) (h : ℝ) : Prop :=
  ∀ i j, |D i j-Y i j| ≤ h * |Y i j|

theorem one_round (hh : 0 ≤ h) (r : relativeRound Y D h) (C : Mat a b) :
    (1-h)*fro (fun i j => Y i j-C i j) - h*fro C ≤ fro (fun i j => D i j-C i j) := by
  have err₀ : fro (fun i j => Y i j-D i j) ≤ h * fro Y := by
    have p : fro (fun i j => Y i j-D i j) ≤ h * fro (fun i j => |Y i j|) :=
      fro_bound hh (fun i j => by rw [abs_sub_comm];exact r i j)
    simpa only [fro,sq_abs] using p
  have t := fro_triangle (C:=Y) (Y:=fun i j => Y i j-C i j) (Z:=C)
    (fun i j => by ring)
  have u := fro_triangle (C:=fun i j => Y i j-C i j)
    (Y:=fun i j => Y i j-D i j) (Z:=fun i j => D i j-C i j)
    (fun i j => by ring)
  linarith only [u,err₀,mul_le_mul_of_nonneg_left t hh]

/-- One input defeats every admissible final rounding for this code.
The input may depend on the code. -/
theorem final_failure (ha : 0 < a) (hb : 0 < b) (hk : 128 ≤ k)
    (scheme : legal 1024 (signed binaryInputs) K)
    (l : 0 ≤ L) (below : L < floor128) (hh : 0 ≤ h) (hu : h ≤ 1) :
    ∃ A : Mat a k, ∃ B : Mat k b, inside A (signed binaryInputs) ∧
      inside B (signed binaryInputs) ∧ 0 < fro (ref A B) ∧
      fro (mass A B) ≤ 4 * fro (ref A B) ∧
      ∀ D : Mat a b, relativeRound (prod K A B) D h →
      ((1-h)*L-h)*fro (ref A B) ≤ fro (fun i j => D i j-ref A B i j) := by
  have bad : ¬ signedBound binaryInputs K a b k 4 L := by
    intro safe
    apply below.not_ge
    apply (moderate ha hb hk).trans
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

theorem ten_ppm (ha : 0 < a) (hb : 0 < b) (hk : 128 ≤ k)
    (scheme : legal 1024 (signed binaryInputs) K) :
    ∃ A : Mat a k, ∃ B : Mat k b, inside A (signed binaryInputs) ∧
      inside B (signed binaryInputs) ∧ 0 < fro (ref A B) ∧
      fro (mass A B) ≤ 4 * fro (ref A B) ∧
      ∀ D : Mat a b, relativeRound (prod K A B) D (1/16777216) →
      10/1000000 * fro (ref A B) < fro (fun i j => D i j-ref A B i j) := by
  obtain ⟨A,B,ia,ib,p,cap,loss⟩ :=
    final_failure ha hb hk scheme (by norm_num) ppm128.1
      (show (0:ℝ) ≤ 1/16777216 by norm_num) (by norm_num)
  refine ⟨A,B,ia,ib,p,cap,?_⟩
  intro D rd
  linarith only [loss D rd,p]

/-- The positive-input witness is a pair of constant matrices. -/
theorem one_ppm (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (scheme : legal 1024 binaryInputs K) :
    ∃ A : Mat a k, ∃ B : Mat k b, inside A binaryInputs ∧ inside B binaryInputs ∧
      0 < fro (ref A B) ∧
      ∀ D : Mat a b, relativeRound (prod K A B) D (1/16777216) →
      1/1000000 * fro (ref A B) < fro (fun i j => D i j-ref A B i j) := by
  have bad : ¬ ∀ x ∈ binaryInputs, ∀ y ∈ binaryInputs,
      |K x y-x*y| ≤ 2864/1000000000*|x*y| := by
    intro good
    have cut : optimum 1024 binaryInputs ≤ 2864/1000000000 :=
      csInf_le ⟨0,fun _ h => scalar_nn input_basic h⟩ (scalar_iff.mpr ⟨K,scheme,good⟩)
    linarith only [cut,scalar_floor]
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
  have lower : 2864/1000000000*fro (ref A B) < fro (err K A B) :=
    lt_of_not_ge fun h => loss.not_ge (cancel_repeat ha hb hk h)
  refine ⟨A,B,fun _ _ => xx,fun _ _ => yy,pos,?_⟩
  intro D rd
  unfold err at lower
  linarith only [one_round (by norm_num) rd (ref A B),lower,pos]

end Rotation.Gemm
