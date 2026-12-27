import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Rotation.Gemm

def factor (k : ℕ) (G : ℝ) : ℝ :=
  max 1 (1/(1/(G+1)+25/(8*k))-1)

theorem factor_ge (k : ℕ) (G : ℝ) : 1 ≤ factor k G := le_max_left _ _

/-- Select the integer multiplicity of the smaller, opposite-signed mass.
The proof uses only products and inequalities, without analytic derivatives. -/
theorem floor_mix {k : ℕ} {G p q : ℝ} (hk : 0 < k) (hG : 1 ≤ G)
    (hp : 1 ≤ p ∧ p ≤ 4) (hq : 1 ≤ q ∧ q ≤ 4) :
    ∃ j : ℕ, j < k ∧
      let P := ((k:ℝ)-j)*p
      let Q := (j:ℝ)*q
      0 < P-Q ∧ P+Q ≤ G*(P-Q) ∧ factor k G*(P-Q) ≤ P+Q := by
  have pk : 0 < (k:ℝ) := by positivity
  have pp : 0 < p := by linarith
  have pq : 0 < q := by linarith
  have pg : 0 < G+1 := by linarith
  let r := (G-1)/(G+1)
  have r0 : 0 ≤ r := div_nonneg (by linarith) pg.le
  have r1 : r < 1 := (div_lt_iff₀ pg).mpr (by linarith)
  have e : r*(G+1) = G-1 := div_mul_cancel₀ _ pg.ne'
  let D := p*r+q
  have pd : 0 < D := by unfold D; positivity
  let y := k*p*r/D
  have py : 0 ≤ y := by unfold y; positivity
  have yk : y < k := by
    apply (div_lt_iff₀ pd).mpr
    unfold D
    nlinarith only [mul_pos pk pq]
  let j := ⌊y⌋₊
  have jy : (j:ℝ) ≤ y := Nat.floor_le py
  have jk : j < k := by exact_mod_cast (jy.trans_lt yk)
  have f₁ : (j:ℝ)*D ≤ k*p*r := (le_div_iff₀ pd).mp jy
  have f₂ : k*p*r < ((j:ℝ)+1)*D := (div_lt_iff₀ pd).mp (Nat.lt_floor_add_one y)
  let P := ((k:ℝ)-j)*p
  let Q := (j:ℝ)*q
  have posP : 0 < P := mul_pos (sub_pos.mpr (jy.trans_lt yk)) pp
  have posQ : 0 ≤ Q := mul_nonneg (by positivity) pq.le
  have h0 : 0 ≤ r*P-Q := by
    unfold P Q
    unfold D at f₁
    linarith only [f₁]
  have h1 : r*P-Q < D := by
    unfold P Q D
    unfold D at f₂
    linarith only [f₂]
  have gap : 0 < P-Q := by
    linarith only [h0,mul_lt_mul_of_pos_right r1 posP]
  have hi : P+Q ≤ G*(P-Q) := by
    linarith only [mul_nonneg h0 pg.le,congrArg (fun t => t*P) e]
  have kp : k*p*q ≤ P*D := by
    unfold P D
    unfold D at f₁
    linarith only [mul_le_mul_of_nonneg_right f₁ pp.le]
  have d1 : D ≤ p+q := by
    unfold D
    linarith only [mul_lt_mul_of_pos_left r1 pp]
  have d2 : 4*D^2 ≤ 25*p*q := by
    have h := mul_nonneg (show 0 ≤ 4*p-q by linarith) (show 0 ≤ 4*q-p by linarith)
    nlinarith only [h,pow_le_pow_left₀ pd.le d1 2]
  have dk : 4*k*D ≤ 25*P := by
    apply (mul_le_mul_iff_left₀ (mul_pos pp pq)).mp
    linarith only [mul_le_mul_of_nonneg_right kp pd.le,mul_le_mul_of_nonneg_left d2 posP.le]
  have inv : 1/(G+1) = (1-r)/2 := by
    rw [div_eq_iff pg.ne']
    linarith only [e]
  have lo : factor k G*(P-Q) ≤ P+Q := by
    unfold factor
    rw [max_mul_of_nonneg _ _ gap.le]
    refine max_le (by linarith only [posQ]) ?_
    rw [sub_mul,div_mul_eq_mul_div,one_mul]
    apply sub_le_iff_le_add.mpr
    have den : 0 < 1/(G+1)+25/(8*k) := by positivity
    apply (div_le_iff₀ den).mpr
    rw [inv]
    field_simp
    linarith only [dk,mul_lt_mul_of_pos_left h1 pk]
  exact ⟨j,jk,gap,hi,lo⟩

/-- Every strict target below G is reached at a finite length. -/
theorem factor_reaches {G b : ℝ} (hb : 0 ≤ b) (h : b < G) :
    ∃ k : ℕ, 0 < k ∧ b < factor k G := by
  have hg : 0 < G := hb.trans_lt h
  have gap : 0 < 1/(b+1)-1/(G+1) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  obtain ⟨k,gt⟩ := exists_nat_gt (25 / (8 * (1/(b+1)-1/(G+1))))
  have pk : 0 < (k:ℝ) := (show 0 < 25 / (8 * (1/(b+1)-1/(G+1))) by positivity).trans gt
  refine ⟨k,by exact_mod_cast pk,lt_max_of_lt_right ?_⟩
  have z : 25/(8*k) < 1/(b+1)-1/(G+1) := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 8*k)).mpr
    linarith only [(div_lt_iff₀ (by positivity : (0:ℝ) < 8 * (1/(b+1)-1/(G+1)))).mp gt]
  have d : 0 < 1/(G+1)+25/(8*k) := by positivity
  apply lt_sub_iff_add_lt.mpr
  apply (lt_div_iff₀ d).mpr
  rw [mul_comm]
  exact (lt_div_iff₀ (by linarith : 0 < b+1)).mp (by linarith)

end Rotation.Gemm
