import Rotation.AdjustedEdges
import Rotation.SignedOpt

noncomputable section
namespace Rotation.Gemm

variable {a b k m n : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {η G e : ℝ}

theorem grid_lower (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hx : band X) (br : brackets X η) (nh : 0 ≤ η) (hg : 3 ≤ G)
    (scheme : legal m (signed X) K) (he : 0 ≤ e)
    (safe : signedBound X K a b (n+2) G e) :
    min 1 (refined (n+2) G η * optimum m X) ≤ e := by
  have smallG : 1 ≤ G := by linarith
  rcases le_total (refined (n+2) G η) 1 with easy|ge
  · have f := lower_signed ha hb (by omega) hx smallG scheme he safe
    exact le_trans (min_le_min_left 1
      (mul_le_mul_of_nonneg_right (easy.trans (factor_ge _ _)) (optimum_nn hx))) f
  have bg := budget_big hg nh ge
  by_contra! bad
  obtain ⟨e1,small⟩ := lt_min_iff.mp bad
  have sl : e/refined (n+2) G η < optimum m X := by
    rw [div_lt_iff₀ (by linarith : 0 < refined (n+2) G η),mul_comm]
    exact small
  have pair (s : ℝ) (hs : |s| = 1) :
      ∃ u l, ends (ratios X K s) u l ∧ e*(u+l) < refined (n+2) G η*(u-l) := by
    obtain ⟨x,xx⟩ := hx.1
    have ne : (ratios X K s).Nonempty := ⟨_,ratio_mem hx hs xx xx⟩
    have one {z : ℝ} (hz : z ∈ ratios X K s) := safe.single ha hb (by omega) hx smallG hs hz
    obtain ⟨u,l,p⟩ := make_ends ne (fun _ hz => one hz)
    refine ⟨u,l,p,p.strict he e1 ge ?_⟩
    apply spread ne he e1 ge
    · intro z hz
      linarith only [(abs_le.mp (one hz)).1]
    · intro c h
      exact sl.not_ge (csInf_le ⟨0,fun _ h' => scalar_nn hx h'⟩ (scheme.rescale hx hs c h))
  have hp : |(1:ℝ)| = 1 := abs_one
  have hm : |(-1:ℝ)| = 1 := by norm_num
  obtain ⟨u,l,p,ps⟩ := pair 1 hp
  obtain ⟨v,d,q,qs⟩ := pair (-1) hm
  unfold refined at ps qs
  apply adjusted_impossible he e1 bg p q ps qs
  · exact safe.adjust ha hb hn hx br nh hg hp p.width q.width p.nn q.nn bg
  · have r : width (ratios X K (-(-1))) (u-l) := by rw [neg_neg]; exact p.width
    simpa only [neg_neg] using safe.adjust ha hb hn hx br nh hg hm q.width r q.nn p.nn bg

/-- For well-spaced input grids the fractional loss from finite length
is controlled even when G is much larger than k. Requires no sign symmetry. -/
theorem grid_fixed (ha : 0 < a) (hb : 0 < b) (hk : 3 ≤ k)
    (hx : band X) (br : brackets X η) (nh : 0 ≤ η) (hg : 3 ≤ G) :
    min 1 (refined k G η * optimum m X) ≤ atLength m X a b G k ∧
      atLength m X a b G k ≤ min 1 (G*optimum m X) := by
  obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ, 0 < n ∧ k = n+2 := ⟨k-2,by omega,by omega⟩
  refine ⟨le_csInf ⟨_,values_one⟩ ?_,
    (fixed_le_uniform (by omega)).trans (uniform_upper hx (by linarith))⟩
  rintro e ⟨ep,K,l,h⟩
  exact grid_lower ha hb hn hx br nh hg l ep (h _ rfl)

end Rotation.Gemm
