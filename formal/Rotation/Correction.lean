import Rotation.SlotTest
import Rotation.Allowance

noncomputable section
namespace Rotation.Gemm

variable {a b n : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {s G η W U e : ℝ}

theorem signedBound.adjust (safe : signedBound X K a b (n+2) G e)
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hx : band X) (grid : brackets X η) (hη : 0 ≤ η) (hg : 3 ≤ G)
    (hs : |s| = 1) (hw : width (ratios X K s) W) (hu : width (ratios X K (-s)) U)
    (nw : 0 ≤ W) (nu : 0 ≤ U) (bg : 1 ≤ budget (n+2) G η) :
    let g := budget (n+2) G η
    ∀ H ∈ ratios X K s, ∀ L ∈ ratios X K (-s),
    |(g+1)*H-(g-1)*L-2| ≤ 2*e+8*g*((W+U)/(↑(n+2:ℕ):ℝ)) := by
  intro g H h L l
  have base := safe.single ha hb (by omega) hx (by linarith) hs h
  let r := (G-1)/(G+1)
  have gp : 0 < G+1 := by linarith
  have hr : 1/2 ≤ r := (le_div_iff₀ gp).mpr (by linarith)
  have hr' : r ≤ 1 := (div_le_iff₀ gp).mpr (by linarith)
  have rr : r*(G+1) = G-1 := div_mul_cancel₀ _ gp.ne'
  obtain ⟨x,xx,y,yy,eq⟩ := h
  obtain ⟨v,vv,w,ww,eq'⟩ := l
  obtain ⟨j,hj,r₁,r₂⟩ := reserve_two hn hr hr' (hx.pair xx yy) (hx.pair vv ww)
  let P := ((n:ℝ)-j)*(x*y)
  let Q := (j:ℝ)*(v*w)
  obtain ⟨p,q,d,f,i₁,i₂,limit,limit',low,high⟩ :=
    tune_two hx grid hη hr hr' (R:=r*P-Q) r₁ r₂
  have src := realizes.blocks hj hx hs xx yy vv ww eq eq'
  obtain ⟨Z,test,cost⟩ := src.correct hx hs ⟨x,xx,y,yy,eq⟩ ⟨v,vv,w,ww,eq'⟩
    hw hu nw nu i₁ i₂ limit limit'
  have jn : (j:ℝ) < n := by exact_mod_cast hj
  have mass : (↑(n+2:ℕ):ℝ) ≤ (P+p+d)+(Q+q+f) := by
    push_cast
    unfold P Q
    linarith only [i₁.lower hx,i₂.lower hx,
      mul_le_mul_of_nonneg_left (hx.pair xx yy).1 (sub_nonneg.mpr jn.le),
      mul_le_mul_of_nonneg_left (hx.pair vv ww).1 (Nat.cast_nonneg (α:=ℝ) j)]
  have pk : 0 < (↑(n+2:ℕ):ℝ) := by positivity
  obtain ⟨gap,top,bot⟩ := reserve_cap (by omega : 0 < n+2) hg hη rr mass
    ⟨by linarith only [low],by linarith only [high]⟩
  have result := test.check safe ha hb hs gap (pk.trans_le mass) top
  exact interpolate_allowance gap bg bot (by positivity) base
    (slot_cost pk mass nw nu result cost (le_refl _))

end Rotation.Gemm
