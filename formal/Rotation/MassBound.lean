import Rotation.MassIntervals
import Rotation.BinaryGrid
import Rotation.Formats

noncomputable section
namespace Rotation.Gemm

variable {a b k m n : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {G η e s c d j f : ℝ}

theorem signedBound.oriented (safe : signedBound X K a b (n+2) G e)
    (ha : 0 < a) (hb : 0 < b) (hn : 33 ≤ n+2)
    (hx : band X) (grid : brackets X η) (hη : 0 ≤ η) (ht : η ≤ 1)
    (hg : 4 ≤ G) (he : 0 ≤ e) (hs : |s| = 1)
    (u : RatioInterval (ratios X K s) c d (optimum m X))
    (v : RatioInterval (ratios X K (-s)) j f (optimum m X)) (big : |j| ≤ |c|) :
    min 1 (massFactor (n+2) G η * optimum m X) ≤ e := by
  have e0 : 0 ≤ optimum m X := optimum_nn hx
  have e1 : optimum m X ≤ 1 := csInf_le ⟨0,fun _ h => scalar_nn hx h⟩ scalar_one
  have test {H L : ℝ} := safe.mass_test (H:=H) (L:=L) ha hb hn hx grid hη ht hg hs u.width v.width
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
theorem mass_fixed (ha : 0 < a) (hb : 0 < b) (hk : 33 ≤ k)
    (hx : band X) (fin : X.Finite) (grid : brackets X η) (hη : 0 ≤ η)
    (ht : η ≤ 1) (hg : 4 ≤ G) :
    min 1 (massFactor k G η * optimum m X) ≤ atLength m X a b G k := by
  obtain ⟨n,rfl⟩ : ∃ n, k=n+2 := ⟨k-2,by omega⟩
  apply le_csInf ⟨_,values_one⟩
  rintro e ⟨he,K,scheme,h⟩
  rcases lt_or_ge e 1 with lt|ge
  · have safe := h (n+2) rfl
    have existsI {s : ℝ} := safe.interval (s:=s) ha hb (by omega) hx fin (by linarith) scheme lt
    obtain ⟨c,d,u⟩ := existsI (s:=1) abs_one
    obtain ⟨j,f,v⟩ := existsI (s:=-1) (by norm_num)
    rcases le_total |j| |c| with h₁|h₁
    · exact safe.oriented ha hb hk hx grid hη ht hg he abs_one u v h₁
    have u' : RatioInterval (ratios X K (- -1)) c d (optimum m X) := by
      rwa [neg_neg]
    exact safe.oriented ha hb hk hx grid hη ht hg he (by norm_num) v u' h₁
  exact (min_le_left _ _).trans ge

theorem binary_finite : binaryInputs.Finite :=
  (Set.finite_range Local.decode).subset fun x h => Local.every_record x h.2.2

theorem binary_mass (ha : 0 < a) (hb : 0 < b) (hk : 33 ≤ k) (hg : 4 ≤ G) :
    min 1 (massFactor k G (1/8388608) * (2865/1000000000)) ≤
      atLength 1024 binaryInputs a b G k := by
  have h : 33 ≤ (k:ℝ) := by exact_mod_cast hk
  have gp : 0 < G := by linarith
  have f : 0 ≤ massFactor k G (1/8388608) := by
    unfold massFactor
    have : 0 ≤ (k:ℝ)-8 := by linarith
    positivity
  exact (min_le_min le_rfl (mul_le_mul_of_nonneg_left scalar_floor f)).trans
    (mass_fixed ha hb hk input_basic binary_finite input_brackets (by norm_num) (by norm_num) hg)

theorem mass_mono {l : ℕ} (hk : l ≤ k) (hg : 4 ≤ G) (he : 0 ≤ η) :
    massFactor l G η ≤ massFactor k G η := by
  have g : 0 < G := by linarith
  have u : (l:ℝ) ≤ k := by exact_mod_cast hk
  rw [massFactor,massFactor,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ G*(12+2*η*(G+1)) by positivity)]

/-- A sufficient length, with no minimality assertion. -/
theorem saturation33 (ha : 0 < a) (hb : 0 < b) (hk : 33 ≤ k) :
    atLength 1024 binaryInputs a b (2^19) k = 1 := by
  refine le_antisymm (csInf_le values_low values_one) ?_
  apply le_trans _ (binary_mass ha hb hk (show (4:ℝ) ≤ 2^19 by norm_num))
  refine le_min le_rfl ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mass_mono hk (show (4:ℝ) ≤ 2^19 by norm_num) (show (0:ℝ) ≤ 1/8388608 by norm_num))
    (show (0:ℝ) ≤ 2865/1000000000 by norm_num))
  norm_num [massFactor]

def floor128 : ℝ := massFactor 128 4 (1/8388608) * (2865/1000000000)

theorem moderate (ha : 0 < a) (hb : 0 < b) (hk : 128 ≤ k) :
    floor128 ≤ atLength 1024 binaryInputs a b 4 k := by
  apply le_trans _ (binary_mass ha hb (by omega : 33 ≤ k) le_rfl)
  exact le_min (by norm_num [floor128,massFactor])
    (mul_le_mul_of_nonneg_right (mass_mono hk le_rfl (by norm_num)) (by norm_num))

theorem ppm128 : (1041818:ℝ)/100000000000 < floor128 ∧
    (1035857:ℝ)/100000000000 < (1-1/16777216)*floor128-1/16777216 := by
  norm_num [floor128,massFactor]

end Rotation.Gemm
