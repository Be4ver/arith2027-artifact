import Rotation.ShortGrid
import Rotation.EightCharge

noncomputable section
namespace Rotation.Gemm

open Eight

variable {a b n : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {s W U e H L : ℝ}

/-- Use the actual costs A W and B U in an admissible broadcast test.
The factor multiplying the signal gap is independent of the endpoints. -/
theorem signedBound.eight_test (safe : signedBound X K a b (n+2) (2^19) e)
    (ha : 0 < a) (hb : 0 < b) (hn : 8 ≤ n+2)
    (hx : band X) (grid : brackets X mesh)
    (hs : |s| = 1) (hw : width (ratios X K s) W) (hu : width (ratios X K (-s)) U)
    (h : H ∈ ratios X K s) (l : L ∈ ratios X K (-s)) :
    ∃ P Q A B : ℝ, 0 < P-Q ∧ 0 ≤ B ∧ 2*A ≤ P ∧ 2*B ≤ Q ∧
      106000 * (P-Q) ≤ (P-2*A)+(Q-2*B) ∧
      |P*H-Q*L-(P-Q)| ≤ e*(P-Q) + A*W + B*U := by
  obtain ⟨x,xx,y,yy,eq⟩ := h
  obtain ⟨v,vv,w,ww,eq'⟩ := l
  obtain ⟨j,hj,ok⟩ := Eight.reserve (by omega : 6 ≤ n) (hx.pair xx yy) (hx.pair vv ww)
  let P := ((n:ℝ)-j)*(x*y)
  let Q := (j:ℝ)*(v*w)
  obtain ⟨p,q,d,f,i₁,i₂,cost⟩ := Eight.tune hx grid ok
  have src := realizes.blocks hj hx hs xx yy vv ww eq eq'
  obtain ⟨t,test,c⟩ := src.slot_add hx hs ⟨x,xx,y,yy,eq⟩ ⟨v,vv,w,ww,eq'⟩ hw hu i₁
  obtain ⟨u,test',c'⟩ := test.slot_add hx hs ⟨x,xx,y,yy,eq⟩ ⟨v,vv,w,ww,eq'⟩ hw hu i₂
  have jn : (j:ℝ) < n := by exact_mod_cast hj
  have first : (↑(n+2:ℕ):ℝ)-2+(p+d+(q+f)) ≤ (P+p+d)+(Q+q+f) := by
    push_cast
    unfold P Q
    linarith only [mul_le_mul_of_nonneg_left (hx.pair xx yy).1 (sub_nonneg.mpr jn.le),
      mul_le_mul_of_nonneg_left (hx.pair vv ww).1 (Nat.cast_nonneg (α:=ℝ) j)]
  have mass : (↑(n+2:ℕ):ℝ) ≤ (P+p+d)+(Q+q+f) := by
    linarith only [first,i₁.lower hx,i₂.lower hx]
  have rr : rho*((2:ℝ)^19+1)=2^19-1 := by norm_num [rho]
  have low : 0 ≤ rho*(P+p+d)-(Q+q+f) := by unfold P Q; linarith only [cost.nonneg]
  have high : rho*(P+p+d)-(Q+q+f) ≤ 2*mesh := by unfold P Q; linarith only [cost.err]
  obtain ⟨gap,top,_⟩ := reserve_cap (by omega : 0 < n+2) (by norm_num)
    (show 0 ≤ mesh by norm_num [mesh]) rr mass ⟨low,high⟩
  have pa : 2*(p+d) ≤ P+p+d := by unfold P; linarith only [cost.left]
  have qb : 2*(q+f) ≤ Q+q+f := by unfold Q; linarith only [cost.right]
  have net : 106000*((P+p+d)-(Q+q+f)) ≤ ((P+p+d)-2*(p+d))+((Q+q+f)-2*(q+f)) := by
    unfold P Q
    linarith only [cost.net ok.mass]
  have pk : 0 < (↑(n+2:ℕ):ℝ) := by positivity
  have result := test'.check safe ha hb hs gap (pk.trans_le mass) top
  refine ⟨_,_,_,_,gap,add_nonneg (i₁.nonneg hx).2 (i₂.nonneg hx).2,pa,qb,net,?_⟩
  obtain ⟨cl,ch⟩ := abs_le.mp c
  obtain ⟨ul,uh⟩ := abs_le.mp c'
  obtain ⟨rl,rh⟩ := abs_le.mp result
  exact abs_le.mpr ⟨by linarith only [rl,ch,uh],by linarith only [rh,cl,ul]⟩

variable {k m : ℕ} {c d j f : ℝ}

theorem signedBound.oriented_eight (safe : signedBound X K a b (n+2) (2^19) e)
    (ha : 0 < a) (hb : 0 < b) (hn : 8 ≤ n+2)
    (hx : band X) (grid : brackets X mesh) (he : 0 ≤ e) (hs : |s| = 1)
    (u : RatioInterval (ratios X K s) c d (optimum m X))
    (v : RatioInterval (ratios X K (-s)) j f (optimum m X)) (big : |j| ≤ |c|) :
    min 1 (106000 * optimum m X) ≤ e := by
  have e0 : 0 ≤ optimum m X := optimum_nn hx
  have e1 : optimum m X ≤ 1 := csInf_le ⟨0,fun _ h => scalar_nn hx h⟩ scalar_one
  have test {H L : ℝ} := safe.eight_test (H:=H) (L:=L) ha hb hn hx grid hs u.width v.width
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
theorem eight_fixed (ha : 0 < a) (hb : 0 < b) (hk : 8 ≤ k)
    (hx : band X) (fin : X.Finite) (grid : brackets X mesh) :
    min 1 (106000 * optimum m X) ≤ atLength m X a b (2^19) k := by
  obtain ⟨n,rfl⟩ : ∃ n, k=n+2 := ⟨k-2,by omega⟩
  apply le_csInf ⟨_,values_one⟩
  rintro e ⟨he,K,scheme,h⟩
  rcases lt_or_ge e 1 with lt|ge
  · have safe := h (n+2) rfl
    have existsI {s : ℝ} := safe.interval (s:=s) ha hb (by omega) hx fin (by norm_num) scheme lt
    obtain ⟨c,d,u⟩ := existsI (s:=1) abs_one
    obtain ⟨j,f,v⟩ := existsI (s:=-1) (by norm_num)
    rcases le_total |j| |c| with h₁|h₁
    · exact safe.oriented_eight ha hb hk hx grid he abs_one u v h₁
    have u' : RatioInterval (ratios X K (- -1)) c d (optimum m X) := by
      rwa [neg_neg]
    exact safe.oriented_eight ha hb hk hx grid he (by norm_num) v u' h₁
  exact (min_le_left _ _).trans ge

/-- A sufficient length at the indicated cap and formats. No optimality claim. -/
theorem saturation8 (ha : 0 < a) (hb : 0 < b) (hk : 8 ≤ k) :
    atLength 1024 binaryInputs a b (2^19) k = 1 := by
  refine le_antisymm (csInf_le values_low values_one) ?_
  apply le_trans _ (eight_fixed ha hb hk input_basic binary_finite input_brackets)
  exact le_min le_rfl (le_trans (by norm_num : (1:ℝ) ≤ 106000*(944089/100000000000))
    (mul_le_mul_of_nonneg_left Chase.binary_floor (by norm_num)))
end Rotation.Gemm
