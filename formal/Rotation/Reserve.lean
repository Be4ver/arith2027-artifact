import Rotation.Mixture

noncomputable section
namespace Rotation.Gemm

/-- Fill n slots with two fixed products. The residual will be corrected
by two further slots. The end cases use the same count construction. -/
theorem reserve_two {n : ℕ} {r p q : ℝ} (hn : 0 < n)
    (hr : 1/2 ≤ r) (hr' : r ≤ 1)
    (hp : 1 ≤ p ∧ p ≤ 4) (hq : 1 ≤ q ∧ q ≤ 4) :
    ∃ j : ℕ, j < n ∧
      let R := r*(((n:ℝ)-j)*p) - (j:ℝ)*q
      (-4)*r ≤ R ∧ R ≤ 4 := by
  have pn : 0 < (n:ℝ) := by positivity
  have pp : 0 < p := by linarith
  have pq : 0 < q := by linarith
  have pr : 0 < r := by linarith
  let D := p*r+q
  have pd : 0 < D := by unfold D; positivity
  let y := n*p*r/D
  have py : 0 ≤ y := by unfold y; positivity
  have yn : y < n := by
    apply (div_lt_iff₀ pd).mpr
    unfold D
    linarith only [mul_pos pn pq]
  let j := ⌊y⌋₊
  have jy : (j:ℝ) ≤ y := Nat.floor_le py
  have jn : j < n := by exact_mod_cast (jy.trans_lt yn)
  have f₁ : (j:ℝ)*D ≤ n*p*r := (le_div_iff₀ pd).mp jy
  have f₂ : n*p*r < ((j:ℝ)+1)*D := (div_lt_iff₀ pd).mp (Nat.lt_floor_add_one y)
  unfold D at f₁ f₂
  have prod : p*r ≤ 4*r := mul_le_mul_of_nonneg_right hp.2 pr.le
  by_cases small : r*(((n:ℝ)-j)*p)-(j:ℝ)*q ≤ 4
  · exact ⟨j,jn,by linarith only [f₁,pr],small⟩
  have jj : j+1 < n := by
    by_contra bad
    have eq : n = j+1 := by omega
    have eq' : (n:ℝ) = (j:ℝ)+1 := by exact_mod_cast eq
    rw [eq'] at small
    linarith only [small,prod,hr',mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) pq.le]
  refine ⟨j+1,jj,?_⟩
  dsimp only
  push_cast
  exact ⟨by linarith only [small,prod,hq.2],by linarith only [f₂]⟩

/-- The effective cancellation budget before allowing for the two added
terms' possible code errors. -/
def budget (k : ℕ) (G η : ℝ) := (k:ℝ)*G/(k+4*η*G)

def refined (k : ℕ) (G η : ℝ) := budget k G η * (1-16/(k:ℝ))

theorem reserve_cap {k : ℕ} {P Q G η r : ℝ} (hk : 0 < k) (hg : 3 ≤ G)
    (he : 0 ≤ η) (rr : r*(G+1) = G-1)
    (mass : (k:ℝ) ≤ P+Q) (res : 0 ≤ r*P-Q ∧ r*P-Q ≤ 2*η) :
    0 < P-Q ∧ P+Q ≤ G*(P-Q) ∧ budget k G η*(P-Q) ≤ P+Q := by
  have pk : 0 < (k:ℝ) := by positivity
  have pg : 0 < G := by linarith
  have eq : G*(P-Q)-(P+Q) = (r*P-Q)*(G+1) := by
    linear_combination -P*rr
  have upper : P+Q ≤ G*(P-Q) := by
    linarith only [eq,mul_nonneg res.1 (show 0 ≤ G+1 by linarith)]
  have lower : G*(P-Q) ≤ P+Q+4*η*G := by
    linarith only [eq,mul_le_mul_of_nonneg_right res.2 (show 0 ≤ G+1 by linarith),
      mul_nonneg he (show 0 ≤ G-1 by linarith)]
  refine ⟨pos_of_mul_pos_right ((pk.trans_le mass).trans_le upper) pg.le,upper,?_⟩
  rw [budget,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (k:ℝ)+4*η*G)]
  linarith only [mul_le_mul_of_nonneg_left lower pk.le,
    mul_le_mul_of_nonneg_right mass (show 0 ≤ 4*η*G by positivity)]

end Rotation.Gemm
