import Rotation.ThreeTicks
noncomputable section
namespace Rotation.Ticks
open Lattice
variable {m : ℕ} {u a b x p q s t : ℝ}

theorem box (g : Grid m u) (h : Anchor u a b) (l : 3/2 ≤ x) (r : x ≤ 155/100)
    (ok : Test u a b x p q) (w : Word m p) : Box u a b x p q := by
  obtain ⟨v,d⟩ := close h l r ok
  have up := g.up
  have bp := h.bp
  have norm := abs_le.mp h.norm
  have us := pow_le_pow_left₀ up.le g.small 2
  have nl : 999/1000 ≤ a^2+b^2 := by linarith only [norm.1,us]
  have nu : a^2+b^2 ≤ 1001/1000 := by linarith only [norm.2,us]
  have det : |b*(p-a*x)-a*(q-b*x)| ≤ 156/100*u := by
    have t := mul_le_mul nu v (by positivity) (by norm_num)
    nlinarith only [t,sq_nonneg (a*(p-a*x)+b*(q-b*x)),up,
      sq_abs (b*(p-a*x)-a*(q-b*x)),sq_nonneg u]
  have a1 : |a| ≤ 1 := abs_le.mpr ⟨by linarith only [h.lo],h.hi⟩
  have t := triangle (by ring :
    (a^2+b^2)*(p-a*x)=a*(a*(p-a*x)+b*(q-b*x))+b*(b*(p-a*x)-a*(q-b*x)))
      (mulAbs a1 d) (mulAbs (abs_of_nonneg bp).le det)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a^2+b^2)] at t
  have pp : 1 ≤ p := by
    have hp := mul_le_mul h.lo l (by norm_num : (0:ℝ) ≤ 3/2) (by linarith only [h.lo])
    nlinarith only [hp,v,sq_nonneg (q-b*x),g.small,up,us]
  refine ⟨?_,?_,g.big w pp,?_⟩
  · linarith only [t,mul_le_mul_of_nonneg_right nl (abs_nonneg (p-a*x)),
      mul_le_mul_of_nonneg_right g.small up.le,up,mul_nonneg bp up.le]
  · nlinarith only [v,up,sq_nonneg (p-a*x),sq_abs (q-b*x)]
  exact ok.linear.trans (by linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg u),sq_nonneg u])

theorem change (g : Grid m u) (h : Anchor u a b)
    (v : Box u a b x p q) (w : Box u a b (x+2*u) s t) (pos : p < s) : s-p=2*u := by
  have u₁ : s-p < 4*u := by
    have comb : 2*a+32/10*b + 2/100 < 4 := by linarith only [h.sum,h.bh]
    linarith only [(abs_le.mp v.first).1,(abs_le.mp w.first).2,mul_lt_mul_of_pos_right comb g.up]
  obtain ⟨n,hn⟩ := w.on.sub v.on
  have n₀ : 0 < (n:ℝ) := pos_of_mul_pos_left (by linarith only [hn,pos] : 0 < (n:ℝ)*(2*u))
    (by linarith only [g.up])
  have n₂ : (n:ℝ) < 2 := lt_of_mul_lt_mul_right (by linarith only [hn,u₁] :
    (n:ℝ)*(2*u)<2*(2*u)) (by linarith only [g.up])
  have l : 0 < n := by exact_mod_cast n₀
  have u : n < 2 := by exact_mod_cast n₂
  rwa [show n=1 by omega,Int.cast_one,one_mul] at hn

theorem pair (g : Grid m u) (h : Anchor u a b) (l : 3/2 ≤ x)
    (v : Box u a b x p q) (w : Box u a b (x+2*u) s t) (pos : p < s)
    (fq : Word m q) (ft : Word m t) : 1-a < 35/10*u := by
  have up := g.up
  have bp := h.bp
  have dp := change g h v w pos
  have diff : b*(t-q) ≤ 2*(1-a)*u+78/100*u^2 := by
    linarith only [(abs_le.mp w.linear).2,(abs_le.mp v.linear).1,
      congrArg (fun z => a*z) dp]
  have rev : 2*(1-a)*u-78/100*u^2 ≤ b*(t-q) := by
    linarith only [(abs_le.mp w.linear).1,(abs_le.mp v.linear).2,
      congrArg (fun z => a*z) dp]
  rcases le_or_gt t q with down|inc
  · apply lt_of_mul_lt_mul_right _ up.le
    linarith only [rev,mul_nonpos_of_nonneg_of_nonpos bp (sub_nonpos.mpr down),sq_pos_of_pos up]
  have sep := word_spacing g.positive g.unit up (by linarith only [g.small]) fq ft
  have jump : u*(3/2*b-155/100*u) ≤ t-q := by
    have m : 3/2*b-155/100*u ≤ |q| := by
      linarith only [(abs_le.mp v.second).1,mul_le_mul_of_nonneg_left l bp,le_abs_self q]
    have step := sep.resolve_left inc.ne
    rw [abs_of_neg (sub_neg.mpr inc)] at step
    linarith only [step,mul_le_mul_of_nonneg_left m up.le]
  have c : 3/2*b^2-155/100*b*u ≤ 2*(1-a)+78/100*u := by
    apply le_of_mul_le_mul_right _ up
    linarith only [diff,mul_le_mul_of_nonneg_left jump bp]
  have a₀ : 17/10*(1-a) ≤ b^2+u^2/4 := by
    linarith only [(abs_le.mp h.norm).1,
      mul_le_mul_of_nonneg_right h.lo (sub_nonneg.mpr h.hi)]
  linarith only [a₀,c,mul_le_mul_of_nonneg_right h.bh up.le,
    mul_le_mul_of_nonneg_right g.small up.le,up]

end Rotation.Ticks
