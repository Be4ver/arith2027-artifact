import Rotation.ShortSlots

noncomputable section
namespace Rotation.Gemm

/-- Mass 5 covers both reserved terms, with a count chosen to protect the endpoint coefficients. -/
def shortFactor (k : ℕ) (G η : ℝ) : ℝ := ((k:ℝ)-7)*G/(k+3+2*η*(G+1))

theorem short_account {k : ℕ} {P Q A B G η r : ℝ} (hk : 11 ≤ k) (hg : 4 ≤ G)
    (he : 0 ≤ η) (rr : r*(G+1) = G-1)
    (mass : (k:ℝ) ≤ P+Q) (first : (k:ℝ)-2+(A+B) ≤ P+Q)
    (cost : A+B ≤ 5)
    (res : 0 ≤ r*P-Q ∧ r*P-Q ≤ 2*η) :
    0 < P-Q ∧ P+Q ≤ G*(P-Q) ∧
    shortFactor k G η * (P-Q) ≤ (P-2*A)+(Q-2*B) := by
  have k' : 11 ≤ (k:ℝ) := by exact_mod_cast hk
  have gp : 0 < G+1 := by linarith
  obtain ⟨gap,cap,_⟩ := reserve_cap (by omega : 0 < k) (by linarith : 3 ≤ G) he rr mass res
  refine ⟨gap,cap,?_⟩
  have eq : G*(P-Q)-(P+Q) = (r*P-Q)*(G+1) := by linear_combination -P*rr
  have up : G*(P-Q) ≤ P+Q+2*η*(G+1) := by
    linarith only [eq,mul_le_mul_of_nonneg_right res.2 gp.le]
  have kp : 0 ≤ (k:ℝ)-7 := by linarith only [k']
  have loss : 0 ≤ P+Q-2*(A+B)-(k:ℝ)+7 := by linarith only [first,cost]
  rw [shortFactor,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (k:ℝ)+3+2*η*(G+1))]
  linarith only [mul_le_mul_of_nonneg_left up kp,
    mul_nonneg (show 0 ≤ 10+2*η*(G+1) by positivity) loss,
    mul_nonneg (sub_nonneg.mpr cost) kp]

variable {a b n : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {s G η W U e H L : ℝ}

/-- Use the actual costs A W and B U in an admissible broadcast test.
The factor multiplying the signal gap is independent of the endpoints. -/
theorem signedBound.short_test (safe : signedBound X K a b (n+2) G e)
    (ha : 0 < a) (hb : 0 < b) (hn : 11 ≤ n+2)
    (hx : band X) (grid : brackets X η) (hη : 0 ≤ η) (ht : η ≤ 1/16) (hg : 4 ≤ G)
    (hs : |s| = 1) (hw : width (ratios X K s) W) (hu : width (ratios X K (-s)) U)
    (h : H ∈ ratios X K s) (l : L ∈ ratios X K (-s)) :
    ∃ P Q A B : ℝ, 0 < P-Q ∧ 0 ≤ B ∧ 2*A ≤ P ∧ 2*B ≤ Q ∧
      shortFactor (n+2) G η * (P-Q) ≤ (P-2*A)+(Q-2*B) ∧
      |P*H-Q*L-(P-Q)| ≤ e*(P-Q) + A*W + B*U := by
  let r := (G-1)/(G+1)
  have gp : 0 < G+1 := by linarith
  have hr : 3/5 ≤ r := (le_div_iff₀ gp).mpr (by linarith)
  have hr' : r ≤ 1 := (div_le_iff₀ gp).mpr (by linarith)
  have rr : r*(G+1) = G-1 := div_mul_cancel₀ _ gp.ne'
  obtain ⟨x,xx,y,yy,eq⟩ := h
  obtain ⟨v,vv,w,ww,eq'⟩ := l
  obtain ⟨j,j1,hj,r₁,r₂⟩ := reserve_short (by omega : 9 ≤ n) hr hr' (hx.pair xx yy) (hx.pair vv ww)
  have rr₁ : -4*r ≤ r*(((n:ℝ)-j)*(x*y))-j*(v*w) := by
    linarith only [r₁,mul_le_mul_of_nonneg_left (hx.pair xx yy).2 (by linarith only [hr] : 0 ≤ r)]
  let P := ((n:ℝ)-j)*(x*y)
  let Q := (j:ℝ)*(v*w)
  obtain ⟨p,q,d,f,i₁,i₂,la,_,cost,caseB,low,high⟩ :=
    tune_short hx grid hη (by linarith only [hr]) hr' (R:=r*P-Q) rr₁ (r₂.trans (hx.pair vv ww).2)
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
  have ex : r*((P+p+d))-(Q+q+f) ≤ 2*η := by linarith only [high]
  obtain ⟨gap,top,net⟩ := short_account hn hg hη rr mass first cost
    ⟨by linarith only [low],ex⟩
  have opt : q+f ≤ v*w ∨ (p+d=1 ∧ q+f ≤ v*w+r ∧ q+f ≤ 2+r) := by
    rcases caseB with h|h|⟨a,b,c⟩
    · exact Or.inl (h.trans r₂)
    · exact Or.inl (h.trans (hx.pair vv ww).1)
    exact Or.inr ⟨a,b.trans (add_le_add_right r₂ r),c⟩
  obtain ⟨pa,qb⟩ := safe_masses (P:=P+p+d) (Q:=Q+q+f)
    (by omega : 9 ≤ n) hr ht (hx.pair xx yy).1 (hx.pair vv ww).1 j1 hj
    (by unfold P;ring) (by unfold Q;ring) la
    (add_nonneg (i₁.nonneg hx).2 (i₂.nonneg hx).2) opt hr' r₁ gap ex
  have pk : 0 < (↑(n+2:ℕ):ℝ) := by positivity
  have result := test'.check safe ha hb hs gap (pk.trans_le mass) top
  refine ⟨_,_,_,_,gap,add_nonneg (i₁.nonneg hx).2 (i₂.nonneg hx).2,pa,qb,net,?_⟩
  obtain ⟨cl,ch⟩ := abs_le.mp c
  obtain ⟨ul,uh⟩ := abs_le.mp c'
  obtain ⟨rl,rh⟩ := abs_le.mp result
  exact abs_le.mpr ⟨by linarith only [rl,ch,uh],by linarith only [rh,cl,ul]⟩

end Rotation.Gemm
