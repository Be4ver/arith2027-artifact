import Rotation.Odd

noncomputable section
namespace Rotation.Gemm

variable {a b k : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {c d e G : ℝ}

/-- A two-variable affine bound extends to supremal and infimal endpoints. -/
theorem pass_to_edges {S : Set ℝ} {u l A B R : ℝ}
    (ne : S.Nonempty) (hu : IsLUB S u) (hl : IsGLB S l)
    (na : 0 ≤ A) (nb : 0 ≤ B)
    (h : ∀ x ∈ S, ∀ y ∈ S, A*x-B*y ≤ R) : A*u-B*l ≤ R := by
  obtain ⟨v,hv⟩ := ne
  have left (y : ℝ) (hy : y ∈ S) : A*u-B*y ≤ R := by
    rcases na.eq_or_lt with eq|p
    · simpa only [← eq,zero_mul] using h v hv y hy
    have t : u ≤ (R+B*y)/A := by
      apply hu.2
      intro x hx
      rw [le_div_iff₀ p]
      linarith only [h x hx y hy]
    linarith only [(le_div_iff₀ p).mp t]
  rcases nb.eq_or_lt with eq|p
  · simpa only [← eq,zero_mul] using left v hv
  have t : (A*u-R)/B ≤ l := by
    apply hl.2
    intro y hy
    rw [div_le_iff₀ p]
    linarith only [left y hy]
  linarith only [(div_le_iff₀ p).mp t]

theorem odd_lower (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hx : band X)
    (hg : 1 ≤ G) (hc : endpoints X K c d) (safe : signedBound X (extend K) a b k G e) :
    |c|+factor k G*d ≤ e := by
  have h := safe.opposed ha hb hk hx hg abs_one
  rw [extend_ratios hx abs_one, extend_ratios hx (show |(-1:ℝ)|=1 by norm_num)] at h
  let g := factor k G
  have gg : 1 ≤ g := factor_ge k G
  have gm : 0 ≤ g-1 := by linarith
  have gp : 0 ≤ g+1 := by linarith
  have upp := pass_to_edges (hx.ratios_ne (K:=K)) hc.1 hc.2 gp gm (R:=2*e+2)
    (fun x hx' y hy => by unfold g; linarith only [(abs_le.mp (h x hx' y hy)).2])
  have low := pass_to_edges (hx.ratios_ne (K:=K)) hc.1 hc.2 gm gp (R:=2*e-2)
    (fun x hx' y hy => by unfold g; linarith only [(abs_le.mp (h y hy x hx')).1])
  change |c|+g*d ≤ e
  rw [← le_sub_iff_add_le]
  exact abs_le.mpr ⟨by linarith only [low],by linarith only [upp]⟩

/-- Exact error law over all positive reduction lengths for a fixed odd extension. -/
theorem odd_risk (ha : 0 < a) (hb : 0 < b) (hx : band X)
    (hg : 1 ≤ G) (hc : endpoints X K c d) :
    (∀ k : ℕ, 0 < k → signedBound X (extend K) a b k G e) ↔ |c|+G*d ≤ e := by
  have nd := hc.nn hx
  constructor
  · intro good
    have low (k : ℕ) (hk : 0 < k) := odd_lower ha hb hk hx hg hc (good k hk)
    have pos : 0 ≤ e-|c| := by
      linarith only [low 1 Nat.zero_lt_one,
        mul_nonneg (zero_le_one.trans (factor_ge 1 G)) nd]
    rcases nd.eq_or_lt with eq|pd
    · rw [← eq,mul_zero,add_zero]
      exact sub_nonneg.mp pos
    by_contra! bad
    have t : (e-|c|)/d < G := (div_lt_iff₀ pd).mpr (by linarith)
    obtain ⟨k,hk,f⟩ := factor_reaches (div_nonneg pos pd.le) t
    linarith only [(div_lt_iff₀ pd).mp f,low k hk]
  · intro h k _ A B s t p r
    exact (odd_upper hx hg hc A B s t p r).trans (mul_le_mul_of_nonneg_right h p.le)

/-- Exact real calibration of the two weights. The minimum is achieved at zero
or at the reciprocal center, including the equality case. -/
theorem calibrate (hc : 0 < 1+c) (hd : 0 ≤ d) (hg : 1 ≤ G) :
    let risk := fun t : ℝ => |t*(1+c)-1|+G*|t| * d
    risk 0 = 1 ∧ risk (1/(1+c)) = G*d/(1+c) ∧
      ∀ t, min (risk 0) (risk (1/(1+c))) ≤ risk t := by
  dsimp only
  have center : |1/(1+c)*(1+c)-1|+G*|1/(1+c)| * d = G*d/(1+c) := by
    rw [div_mul_cancel₀ _ hc.ne',sub_self,abs_zero,zero_add,
      abs_of_pos (by positivity : 0 < 1/(1+c))]
    ring
  have zero : |0*(1+c)-1|+G*|0| * d = 1 := by norm_num
  refine ⟨zero,center,?_⟩
  intro t
  rw [zero,center]
  have ax := abs_le.mp (le_refl |t*(1+c)-1|)
  have t0 := le_abs_self t
  have g0 : 0 ≤ G := by linarith
  rcases le_total (1+c) (G*d) with le|le
  · apply (min_le_left _ _).trans
    linarith only [ax.1,mul_le_mul_of_nonneg_left le (abs_nonneg t),
      mul_le_mul_of_nonneg_right t0 hc.le]
  · apply (min_le_right _ _).trans
    rw [div_le_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left le (abs_nonneg (t*(1+c)-1)),
      mul_le_mul_of_nonneg_right ax.1 (mul_nonneg g0 hd),
      mul_le_mul_of_nonneg_right t0 (mul_nonneg (mul_nonneg g0 hd) hc.le)]

end Rotation.Gemm
