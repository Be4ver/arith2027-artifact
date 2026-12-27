import Rotation.Continuum
import Rotation.ReferenceScore
import Rotation.EightGrid
import Rotation.SeventeenPPM
import Rotation.Guard
import Rotation.Bridge
import Rotation.Probe
import Rotation.Separate
import Rotation.Window
import Rotation.HalfSource
import Rotation.Boundary
import Rotation.TickTest
import Rotation.Trace
import Rotation.Panels
import Rotation.SevenSteps
import Rotation.FiniteDot
import Rotation.TwoUpper
import Rotation.FinalRounding
import Rotation.OneDiagonal
import Rotation.Saturation
import Rotation.CalibratedRisk
import Rotation.SignedOpt
import Rotation.CommonWeight
import Rotation.WeightScale
import Rotation.Minimax
import Rotation.WorkRate
import Rotation.Rounded
import Rotation.RoundedBand
import Rotation.Profile
import Rotation.Preserving
import Rotation.ExactSubset
import Rotation.DualHalf
import Rotation.Lower
import Rotation.Strong
import Rotation.Existence
import Rotation.PanelPacking

noncomputable section
namespace Rotation

/-- Uniform two-sided constants for a compact, densely sampled interval.
The lower bound permits four independent encoder functions and arbitrary fixed
weights. The upper bound uses the same two functions for both operands.
Inputs, products and sums outside the quantizer are real. -/
theorem two_products {m : ℕ} {u r : ℝ} {X : Set ℝ}
    (hm : 0 < m) (mu : u*(2*m)=1) (hr : 0 < r)
    (hr' : r ≤ 1/4) (hu : u=r^2) (sm : Samples X (u*r/32)) :
    (∀ f g h j : ℝ → ℝ, (∀ x ∈ X, Word m (f x)) → (∀ x ∈ X, Word m (g x)) →
      (∀ x ∈ X, Word m (h x)) → (∀ x ∈ X, Word m (j x)) →
      ∀ w z : ℝ, ∃ x ∈ X, ∃ y ∈ X, u*r/8 < |w*f x*h y+z*g x*j y-x*y|) ∧
    (∃ P Q : ℝ → ℝ, (∀ x, Word m (P x)) ∧ (∀ x, Word m (Q x)) ∧
      ∀ x ∈ X, ∀ y ∈ X, |P x*P y+Q x*Q y-x*y| ≤ 20*u*r) := by
  have sz : Scale u (u*r/32) := scale_of hr hr' hu rfl
  constructor
  · intro f g h j hf hg hh hj w z
    exact sharp_lower hm mu hr hr' hu sm f g h j hf hg hh hj w z
  obtain ⟨R,words,acc⟩ := choose_code hm mu sz.up
  obtain ⟨a,b,_,_,upper⟩ := rotation_upper hr hr' hu R acc
  refine ⟨high R a,low R a b,fun _ => words _,fun _ => words _,?_⟩
  have bound (x : ℝ) (hx : x ∈ X) : |x| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [(sm.bounds x hx).1],(sm.bounds x hx).2⟩
  exact fun x hx y hy => upper x y (bound x hx) (bound y hy)


/-- Constructive local theorem at binary16 precision and finer. -/
theorem small_two_products {m : ℕ} {u r : ℝ} {X : Set ℝ}
    (hm : 0 < m) (mu : u*(2*m)=1) (hr : 0 < r)
    (us : u ≤ 1/2048) (hu : u=r^2) (sm : Samples X (u*r/32)) :
    (∀ f g h j : ℝ → ℝ, (∀ x ∈ X, Word m (f x)) → (∀ x ∈ X, Word m (g x)) →
      (∀ x ∈ X, Word m (h x)) → (∀ x ∈ X, Word m (j x)) →
      ∀ w z : ℝ, ∃ x ∈ X, ∃ y ∈ X, 17/16*(u*r) < |w*f x*h y+z*g x*j y-x*y|) ∧
    (∃ P Q : ℝ → ℝ, (∀ x, Word m (P x)) ∧ (∀ x, Word m (Q x)) ∧
      ∀ x ∈ X, ∀ y ∈ X, |P x*P y+Q x*Q y-x*y| ≤ 12*(u*r)) := by
  have hp : 0 < u := by rw [hu];positivity
  constructor
  case right =>
    obtain ⟨R,words,acc⟩ := choose_code hm mu hp
    obtain ⟨a,b,_,_,_,good⟩ := balanced_upper hp us hr hu R acc
    refine ⟨high R a,low R a b,fun _ => words _,fun _ => words _,?_⟩
    have cap (x : ℝ) (hx : x ∈ X) : |x| ≤ 2 :=
      abs_le.mpr ⟨by linarith only [(sm.bounds x hx).1],(sm.bounds x hx).2⟩
    intro x hx y hy
    have e := mul_le_mul_of_nonneg_left (mulAbs (cap x hx) (cap y hy))
      (by positivity : 0 ≤ 3*(u*r))
    linarith only [good x y,e]
  obtain ⟨A,hA,near⟩ := sm.fill 2 (by norm_num) le_rfl
  have big : 1999/1000 ≤ A := by
    linarith only [(abs_le.mp near).1,(Local.regular hp us hr hu).ts]
  have band : Local.Band X A (u*r) := by
    refine ⟨hA,big,(sm.bounds A hA).2,sm.bounds,?_⟩
    intro z zl zh
    have l : 1 ≤ z := by linarith only [zl,big]
    obtain ⟨x,hx,a⟩ := sm.fill z l (zh.trans (sm.bounds A hA).2)
    exact ⟨x,hx,by linarith only [a]⟩
  exact Local.universal hm mu hp us hr hu band

#print axioms Rotation.Two.phase_interval
#print axioms Rotation.Two.tighter
#print axioms Rotation.Two.finite_190
#print axioms Rotation.Two.at_23
#print axioms Rotation.Two.limsup_190
#print axioms Rotation.Two.interval_limsup
#print axioms Rotation.Two.Reference.profiles
#print axioms Rotation.Two.Reference.budget
#print axioms Rotation.Two.Reference.reference_word
#print axioms Rotation.Two.Reference.reference_upper
#print axioms Rotation.Chase.moving_ok
#print axioms Rotation.Two.moving_lower
#print axioms Rotation.Two.interval_lower
#print axioms Rotation.Two.continuum
#print axioms Rotation.Gemm.Eight.floor_count
#print axioms Rotation.Gemm.Eight.keep
#print axioms Rotation.Gemm.Eight.reserve
#print axioms Rotation.Gemm.Eight.charge
#print axioms Rotation.Gemm.Eight.Funds.net
#print axioms Rotation.Gemm.Eight.tune
#print axioms Rotation.Gemm.signedBound.eight_test
#print axioms Rotation.Gemm.signedBound.oriented_eight
#print axioms Rotation.Gemm.eight_fixed
#print axioms Rotation.Gemm.saturation8
#print axioms Rotation.Finite.seventeen_ppm
#print axioms Rotation.Align.chop_nonexpansive_at_zero
#print axioms Rotation.Align.fresh
#print axioms Rotation.Align.Envelope.good
#print axioms Rotation.Align.Envelope.limit
#print axioms Rotation.Align.panel_mass
#print axioms Rotation.Align.both_masses
#print axioms Rotation.Align.guarded_low_first
#print axioms Rotation.Align.product
#print axioms Rotation.Align.block32
#print axioms Rotation.Align.exact_multiple
#print axioms Rotation.Align.four_groups
#print axioms Rotation.Align.uniform_failure
#print axioms Rotation.Align.Feedback.member_mass
#print axioms Rotation.Align.Feedback.bound
#print axioms Rotation.Align.Feedback.same
#print axioms Rotation.Align.Feedback.mass_budget
#print axioms Rotation.Align.Feedback.half
#print axioms Rotation.Align.Feedback.four_mass
#print axioms Rotation.Align.Feedback.single
#print axioms Rotation.Align.Feedback.repeated
#print axioms Rotation.Align.Probe.midpoint
#print axioms Rotation.Align.Probe.separates
#print axioms Rotation.Align.weighted_loss
#print axioms Rotation.Align.separate

#print axioms Rotation.Chase.chase
#print axioms Rotation.Chase.Band.steps
#print axioms Rotation.Chase.Band.volume
#print axioms Rotation.Chase.medium_ok
#print axioms Rotation.Chase.fine_ok
#print axioms Rotation.Chase.Track.jump
#print axioms Rotation.Chase.Track.volume
#print axioms Rotation.Chase.Track.scales
#print axioms Rotation.Chase.Track.test
#print axioms Rotation.Chase.Track.reject
#print axioms Rotation.Chase.strip
#print axioms Rotation.Chase.normalize
#print axioms Rotation.Chase.thin_impossible
#print axioms Rotation.Chase.obstruction
#print axioms Rotation.Chase.seven_eighths
#print axioms Rotation.Chase.two_thirds
#print axioms Rotation.Chase.binary_floor
#print axioms Rotation.Chase.bfloat_floor
#print axioms Rotation.Window.one_word
#print axioms Rotation.Window.edges
#print axioms Rotation.Gemm.ppm11
#print axioms Rotation.Ticks.box
#print axioms Rotation.Ticks.pair
#print axioms Rotation.Ticks.axis
#print axioms Rotation.Ticks.force_axis
#print axioms Rotation.Ticks.unseen
#print axioms Rotation.Ticks.seven_tests
#print axioms Rotation.Align.Boundary.sixteen
#print axioms Rotation.Align.Boundary.seventeen
#print axioms Rotation.HalfSource.select
#print axioms Rotation.HalfSource.upper
#print axioms Rotation.Phase.minor
#print axioms Rotation.Phase.either_side
#print axioms Rotation.Phase.wide_budget
#print axioms Rotation.Phase.coarse_budget
#print axioms Rotation.Phase.balance
#print axioms Rotation.Phase.change
#print axioms Rotation.Phase.overflow
#print axioms Rotation.Phase.obstruction
#print axioms Rotation.Phase.relative_half
#print axioms Rotation.Phase.relative_third
#print axioms Rotation.Phase.binary_floor
#print axioms Rotation.Phase.bfloat_floor
#print axioms Rotation.Two.set_scale
#print axioms Rotation.Two.opposed
#print axioms Rotation.Two.choose_score
#print axioms Rotation.Two.score
#print axioms Rotation.Two.pair
#print axioms Rotation.Two.regions
#print axioms Rotation.Two.encode
#print axioms Rotation.Two.common_upper
#print axioms Rotation.Two.minimax
#print axioms Rotation.Gemm.tune_short
#print axioms Rotation.Gemm.reserve_short
#print axioms Rotation.Gemm.safe_masses
#print axioms Rotation.Gemm.short_account
#print axioms Rotation.Gemm.signedBound.short_test
#print axioms Rotation.Gemm.short_fixed
#print axioms Rotation.Gemm.binary_short
#print axioms Rotation.Gemm.short_mono
#print axioms Rotation.Gemm.saturation11
#print axioms Rotation.Gemm.short_moderate
#print axioms Rotation.Gemm.ppm16
#print axioms Rotation.Gemm.short_ten_ppm
#print axioms Rotation.Gemm.nine_ppm
#print axioms Rotation.Shell.Seven.certificate
#print axioms Rotation.Shell.Seven.excluded
#print axioms Rotation.Shell.Seven.aligned
#print axioms Rotation.Shell.Seven.seven_steps
#print axioms Rotation.Finite.nearby
#print axioms Rotation.Finite.project
#print axioms Rotation.Finite.ten_ppm
#print axioms Rotation.Finite.nine_ppm
#print axioms Rotation.Align.on_grid
#print axioms Rotation.Align.step_grid
#print axioms Rotation.Align.panel_bounds
#print axioms Rotation.Align.finite_panels
#print axioms Rotation.Align.preserve
#print axioms Rotation.Align.small_tail
#print axioms Rotation.Align.low_first
#print axioms Rotation.Align.group_error
#print axioms Rotation.Align.accumulate
#print axioms Rotation.Align.composed

#print axioms Rotation.Gemm.tune_two_mass
#print axioms Rotation.Gemm.mass_account
#print axioms Rotation.Gemm.signedBound.mass_test
#print axioms Rotation.Gemm.signedBound.interval
#print axioms Rotation.Gemm.interval_algebra
#print axioms Rotation.Gemm.mass_fixed
#print axioms Rotation.Gemm.binary_mass
#print axioms Rotation.Gemm.mass_mono
#print axioms Rotation.Gemm.saturation33
#print axioms Rotation.Gemm.moderate
#print axioms Rotation.Gemm.ppm128
#print axioms Rotation.Gemm.one_round
#print axioms Rotation.Gemm.final_failure
#print axioms Rotation.Gemm.ten_ppm
#print axioms Rotation.Gemm.one_ppm
#print axioms Rotation.Shell.Nine.certificate
#print axioms Rotation.Shell.Nine.excluded
#print axioms Rotation.Shell.Nine.aligned
#print axioms Rotation.Shell.Nine.inputs
#print axioms Rotation.Shell.Nine.one_diagonal
#print axioms Rotation.Gemm.reserve_two
#print axioms Rotation.Gemm.tune_two
#print axioms Rotation.Gemm.grid_fixed
#print axioms Rotation.Gemm.binary_saturation
#print axioms Rotation.Gemm.odd_risk
#print axioms Rotation.Gemm.scaled_risk
#print axioms Rotation.Gemm.calibrate
#print axioms Rotation.Gemm.positive_equiv
#print axioms Rotation.Gemm.positive_values
#print axioms Rotation.Gemm.transfer
#print axioms Rotation.Gemm.floor_mix
#print axioms Rotation.Gemm.signed_fixed
#print axioms Rotation.Gemm.signed_sharp
#print axioms Rotation.CommonWeight.preserves
#print axioms Rotation.CommonWeight.common_bound
#print axioms Rotation.Weight.sandwich
#print axioms Rotation.Weight.rational_order
#print axioms Rotation.Weight.pell_order
#print axioms Rotation.Weight.variable_order
#print axioms Rotation.Lattice.rounded_band
#print axioms Rotation.Shell.three_anchors
#print axioms Rotation.Shell.certificate
#print axioms Rotation.Work.work_error
#print axioms Rotation.Work.rot128
#print axioms Rotation.Work.balanced
#print axioms Rotation.minimax
#print axioms Rotation.balanced_upper
#print axioms Rotation.Fixed.fixed_angle
#print axioms Rotation.Fixed.collision
#print axioms Rotation.small_two_products
#print axioms Rotation.Local.near_top
#print axioms Rotation.Local.binary16_to_binary32
#print axioms Rotation.Local.forty_eight_steps
#print axioms Rotation.two_products
#print axioms Rotation.sharp_lower
#print axioms Rotation.weighted_lower
#print axioms Rotation.rotation_upper
#print axioms Rotation.Local.rigidity
#print axioms Rotation.Dual.exact_subset
#print axioms Rotation.Dual.preservation
#print axioms Rotation.Dual.rounding_functions
#print axioms Rotation.Dual.all_half_pairs
#print axioms Rotation.Dual.one_anchor
#print axioms Rotation.Dual.preserving_upper
#print axioms Rotation.Align.Packing.parity
#print axioms Rotation.Align.Packing.even_main
#print axioms Rotation.Align.Packing.even_tail
#print axioms Rotation.Align.Packing.bound_main
#print axioms Rotation.Align.Packing.repr_even
#print axioms Rotation.Align.Packing.grid
#print axioms Rotation.Align.Packing.compact
#print axioms Rotation.Align.Packing.right_justified
#print axioms Rotation.Align.Packing.nine
#print axioms Rotation.Align.Packing.twenty
end Rotation
