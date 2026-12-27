import Rotation.SignedCode

noncomputable section
namespace Rotation.Gemm

variable {a b k m : ℕ} {X : Set ℝ} {G : ℝ}

/-- One scheme must meet the bound at every length in lengths. -/
def values (m : ℕ) (X : Set ℝ) (a b : ℕ) (G : ℝ) (lengths : Set ℕ) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ K, legal m (signed X) K ∧ ∀ k ∈ lengths, signedBound X K a b k G e}
def atLength (m : ℕ) (X : Set ℝ) (a b : ℕ) (G : ℝ) (k : ℕ) :=
  sInf (values m X a b G {k})
def uniform (m : ℕ) (X : Set ℝ) (a b : ℕ) (G : ℝ) :=
  sInf (values m X a b G {k | 0 < k})
def rates (m : ℕ) (X : Set ℝ) (a b : ℕ) (G : ℝ) :=
  {v | ∃ k : ℕ, 0 < k ∧ v = atLength m X a b G k}

variable {S : Set ℕ}

theorem values_one : 1 ∈ values m X a b G S := by
  refine ⟨zero_le_one,_,legal_zero,?_⟩
  intro k _ A B _ _ _ _
  rw [one_mul]
  have h : err (fun _ _ => 0) A B = fun i j => -ref A B i j := by
    funext i j
    simp [err,prod]
  rw [h]
  simp [fro]

theorem values_low : BddBelow (values m X a b G S) := ⟨0,fun _ hv => hv.1⟩

theorem uniform_upper (hx : band X) (hg : 1 ≤ G) :
    uniform m X a b G ≤ min 1 (G * optimum m X) := by
  refine le_min (csInf_le values_low values_one) ?_
  rw [mul_comm,← div_le_iff₀ (by linarith : 0 < G)]
  refine le_csInf ⟨_,scalar_one⟩ ?_
  intro e he
  have ep := scalar_nn hx he
  obtain ⟨K,l,h⟩ := scalar_iff.mp he
  apply (div_le_iff₀ (by linarith : 0 < G)).mpr
  exact csInf_le values_low ⟨mul_nonneg ep (by linarith),_,l.extend_code,
    fun _ _ => extend_safe ep h⟩

theorem fixed_le_uniform (hk : 0 < k) : atLength m X a b G k ≤ uniform m X a b G := by
  apply le_csInf ⟨_,values_one⟩
  rintro e ⟨ep,K,l,h⟩
  refine csInf_le values_low ⟨ep,K,l,?_⟩
  rintro i hi
  have eq : i = k := hi
  subst i
  exact h k hk

/-- Finite-length lower and upper bounds. -/
theorem signed_fixed (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hx : band X) (hg : 1 ≤ G) :
    min 1 (factor k G*optimum m X) ≤ atLength m X a b G k ∧
      atLength m X a b G k ≤ min 1 (G*optimum m X) := by
  refine ⟨le_csInf ⟨_,values_one⟩ ?_, (fixed_le_uniform hk).trans (uniform_upper hx hg)⟩
  rintro e ⟨ep,K,l,h⟩
  exact lower_signed ha hb hk hx hg l ep (h k rfl)

/-- Exact minimax value over all dot lengths. It is the same if the scheme
may be selected separately for each length, or must be fixed once for all. -/
theorem signed_sharp (ha : 0 < a) (hb : 0 < b) (hx : band X) (hg : 1 ≤ G) :
    sSup (rates m X a b G) = min 1 (G*optimum m X) ∧
      uniform m X a b G = min 1 (G*optimum m X) := by
  have rn : (rates m X a b G).Nonempty := ⟨_,1,Nat.zero_lt_one,rfl⟩
  have ur : ∀ z ∈ rates m X a b G, z ≤ uniform m X a b G := by
    rintro _ ⟨k,hk,rfl⟩
    exact fixed_le_uniform hk
  have ub := csSup_le rn ur
  have uu : uniform m X a b G ≤ min 1 (G * optimum m X) := uniform_upper hx hg
  have v (k : ℕ) (hk : 0 < k) :
      min 1 (factor k G*optimum m X) ≤ sSup (rates m X a b G) :=
    (signed_fixed ha hb hk hx hg).1.trans (le_csSup ⟨_,ur⟩ ⟨k,hk,rfl⟩)
  have lower : min 1 (G*optimum m X) ≤ sSup (rates m X a b G) := by
    let z := sSup (rates m X a b G)
    have nn : 0 ≤ z := (le_min zero_le_one
      (mul_nonneg (zero_le_one.trans (factor_ge 1 G)) (optimum_nn hx))).trans (v 1 Nat.zero_lt_one)
    by_contra! h
    obtain ⟨h1,h2⟩ := lt_min_iff.mp h
    have pp : 0 < optimum m X := pos_of_mul_pos_right (nn.trans_lt h2) (by linarith)
    have x : z / optimum m X < G := (div_lt_iff₀ pp).mpr h2
    obtain ⟨k,hk,f⟩ := factor_reaches (div_nonneg nn pp.le) x
    exact (v k hk).not_gt (lt_min h1 ((div_lt_iff₀ pp).mp f))
  exact ⟨le_antisymm (ub.trans uu) lower,le_antisymm uu (lower.trans ub)⟩

end Rotation.Gemm
