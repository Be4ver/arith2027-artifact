import Rotation.ChaseBound
import Rotation.BinadeBound
import Rotation.ShortTest
import Rotation.MassBound

noncomputable section
namespace Rotation.Gemm

variable {a b k m n : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {G η e s c d j f : ℝ}

theorem signedBound.oriented_short (safe : signedBound X K a b (n+2) G e)
    (ha : 0 < a) (hb : 0 < b) (hn : 11 ≤ n+2)
    (hx : band X) (grid : brackets X η) (hη : 0 ≤ η) (ht : η ≤ 1/16)
    (hg : 4 ≤ G) (he : 0 ≤ e) (hs : |s| = 1)
    (u : RatioInterval (ratios X K s) c d (optimum m X))
    (v : RatioInterval (ratios X K (-s)) j f (optimum m X)) (big : |j| ≤ |c|) :
    min 1 (shortFactor (n+2) G η * optimum m X) ≤ e := by
  have e0 : 0 ≤ optimum m X := optimum_nn hx
  have e1 : optimum m X ≤ 1 := csInf_le ⟨0,fun _ h => scalar_nn hx h⟩ scalar_one
  have test {H L : ℝ} := safe.short_test (H:=H) (L:=L) ha hb hn hx grid hη ht hg hs u.width v.width
  rcases le_total 0 c with hc|hc
  · obtain ⟨P,Q,A,B,gap,bp,pa,qb,net,ok⟩ := test u.high v.low
    apply interval_algebra he e0 e1 u.pos u.wide v.wide gap bp pa qb net
    have jc := (le_abs_self j).trans (big.trans_eq (abs_of_nonneg hc))
    rw [abs_of_nonneg hc,abs_of_nonneg (sub_nonneg.mpr jc)]
    linarith only [(abs_le.mp ok).2]
  obtain ⟨P,Q,A,B,gap,bp,pa,qb,net,ok⟩ := test u.low v.high
  apply interval_algebra he e0 e1 u.pos u.wide v.wide gap bp pa qb net
  have cj := neg_le_neg_iff.mp ((neg_le_abs j).trans (big.trans_eq (abs_of_nonpos hc)))
  rw [abs_of_nonpos hc,abs_of_nonpos (sub_nonpos.mpr cj)]
  linarith only [(abs_le.mp ok).1]

/-- Finite-grid bound for a prescribed length and arbitrary positive
matrix dimensions, allowing independent encodings of the two signs. -/
theorem short_fixed (ha : 0 < a) (hb : 0 < b) (hk : 11 ≤ k)
    (hx : band X) (fin : X.Finite) (grid : brackets X η) (hη : 0 ≤ η)
    (ht : η ≤ 1/16) (hg : 4 ≤ G) :
    min 1 (shortFactor k G η * optimum m X) ≤ atLength m X a b G k := by
  obtain ⟨n,rfl⟩ : ∃ n, k=n+2 := ⟨k-2,by omega⟩
  apply le_csInf ⟨_,values_one⟩
  rintro e ⟨he,K,scheme,h⟩
  rcases lt_or_ge e 1 with lt|ge
  · have safe := h (n+2) rfl
    have existsI {s : ℝ} := safe.interval (s:=s) ha hb (by omega) hx fin (by linarith) scheme lt
    obtain ⟨c,d,u⟩ := existsI (s:=1) abs_one
    obtain ⟨j,f,v⟩ := existsI (s:=-1) (by norm_num)
    rcases le_total |j| |c| with h₁|h₁
    · exact safe.oriented_short ha hb hk hx grid hη ht hg he abs_one u v h₁
    have u' : RatioInterval (ratios X K (- -1)) c d (optimum m X) := by
      rwa [neg_neg]
    exact safe.oriented_short ha hb hk hx grid hη ht hg he (by norm_num) v u' h₁
  exact (min_le_left _ _).trans ge

theorem binary_short (ha : 0 < a) (hb : 0 < b) (hk : 11 ≤ k) (hg : 4 ≤ G) :
    min 1 (shortFactor k G (1/8388608) * (944089/100000000000)) ≤
      atLength 1024 binaryInputs a b G k := by
  have h : 11 ≤ (k:ℝ) := by exact_mod_cast hk
  have gp : 0 < G := by linarith
  have f : 0 ≤ shortFactor k G (1/8388608) := by
    unfold shortFactor
    have : 0 ≤ (k:ℝ)-7 := by linarith
    positivity
  exact (min_le_min le_rfl (mul_le_mul_of_nonneg_left Chase.binary_floor f)).trans
    (short_fixed ha hb hk input_basic binary_finite input_brackets (by norm_num) (by norm_num) hg)

theorem short_mono {l : ℕ} (hk : l ≤ k) (hg : 4 ≤ G) (he : 0 ≤ η) :
    shortFactor l G η ≤ shortFactor k G η := by
  have g : 0 < G := by linarith
  have u : (l:ℝ) ≤ k := by exact_mod_cast hk
  rw [shortFactor,shortFactor,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ G*(10+2*η*(G+1)) by positivity)]

/-- A sufficient length, with no minimality assertion. -/
theorem saturation11 (ha : 0 < a) (hb : 0 < b) (hk : 11 ≤ k) :
    atLength 1024 binaryInputs a b (2^19) k = 1 := by
  refine le_antisymm (csInf_le values_low values_one) ?_
  apply le_trans _ (binary_short ha hb hk (show (4:ℝ) ≤ 2^19 by norm_num))
  refine le_min le_rfl ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (short_mono hk (show (4:ℝ) ≤ 2^19 by norm_num) (show (0:ℝ) ≤ 1/8388608 by norm_num))
    (show (0:ℝ) ≤ 944089/100000000000 by norm_num))
  norm_num [shortFactor]

def floor11 : ℝ := shortFactor 11 4 (1/8388608) * (944089/100000000000)

theorem short_moderate (ha : 0 < a) (hb : 0 < b) (hk : 11 ≤ k) :
    floor11 ≤ atLength 1024 binaryInputs a b 4 k := by
  apply le_trans _ (binary_short ha hb (by omega : 11 ≤ k) le_rfl)
  exact le_min (by norm_num [floor11,shortFactor])
    (mul_le_mul_of_nonneg_right (short_mono hk le_rfl (by norm_num)) (by norm_num))

theorem ppm11 : (1078958:ℝ)/100000000000 < floor11 ∧
    (1072998:ℝ)/100000000000 < (1-1/16777216)*floor11-1/16777216 := by
  norm_num [floor11,shortFactor]

theorem ppm16 (ha : 0 < a) (hb : 0 < b) (hk : 16 ≤ k) :
    (1788800:ℝ)/100000000000 < atLength 1024 binaryInputs a b 4 k := by
  have b₁ := binary_short ha hb (by omega : 11 ≤ k) (show (4:ℝ) ≤ 4 by norm_num)
  apply lt_of_lt_of_le _ b₁
  apply lt_min (by norm_num)
  exact lt_of_lt_of_le (by norm_num [shortFactor])
    (mul_le_mul_of_nonneg_right (short_mono hk (show (4:ℝ) ≤ 4 by norm_num)
      (show (0:ℝ) ≤ 1/8388608 by norm_num)) (by norm_num))
end Rotation.Gemm
