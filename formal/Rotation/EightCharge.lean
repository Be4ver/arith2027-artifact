import Rotation.EightCount

noncomputable section
namespace Rotation.Gemm.Eight

variable {P Q D A B : ℝ} {X : Set ℝ}

structure Funds (P Q A B : ℝ) : Prop where
  left : A ≤ P
  right : B ≤ Q
  amount : A+B ≤ 41/10
  alt : 63/10 ≤ P+Q ∨ A+B ≤ 34/10
  nonneg : 0 ≤ rho*(P+A)-(Q+B)
  err : rho*(P+A)-(Q+B) ≤ 2*mesh

theorem charge (ok : Ready P Q D)
    (cover : (D ≤ -2*rho ∧ A ≤ 4 ∧ B=0) ∨
      (-2*rho ≤ D ∧ D ≤ 1-rho ∧ B=1) ∨
      (1-rho ≤ D ∧ D ≤ 2 ∧ A=1) ∨ (2 ≤ D ∧ A=0))
    (lo : 0 ≤ D+rho*A-B) (hi : D+rho*A-B ≤ 2*mesh) :
    Funds P Q A B := by
  have eq := ok.top
  constructor
  · rcases cover with ⟨h,u,_⟩|⟨h,_,b⟩|⟨_,_,a⟩|⟨_,a⟩
    · exact u.trans (ok.left h)
    · have h' := ok.left' h
      unfold rho mesh at hi
      unfold rho at h'
      linarith only [hi,h',b]
    · linarith only [a,ok.pos]
    · linarith only [a,ok.pos]
  · rcases cover with ⟨_,_,b⟩|⟨_,_,b⟩|⟨_,h,a⟩|⟨h,a⟩
    · linarith only [b,ok.opp]
    · linarith only [b,ok.opp]
    · linarith only [lo,ok.right' h,a,congrArg (fun x => rho*x) a]
    · linarith only [lo,ok.right h,a,congrArg (fun x => rho*x) a]
  · unfold rho mesh at hi
    unfold rho at lo cover
    rcases cover with ⟨_,u,b⟩|⟨h,_,b⟩|⟨_,h,a⟩|⟨_,a⟩
    · linarith only [u,b]
    · linarith only [h,b,hi]
    · linarith only [h,a,lo]
    · linarith only [a,lo,ok.hi]
  · rcases ok.small with h|⟨l,r⟩
    · exact Or.inl h
    right
    unfold rho mesh at hi
    unfold rho at lo
    rcases cover with ⟨_,_,b⟩|⟨_,_,b⟩|⟨_,_,a⟩|⟨_,a⟩
    · linarith only [l,hi,b]
    · linarith only [l,hi,b]
    · linarith only [r,lo,a]
    · linarith only [r,lo,a]
  · linarith only [lo,eq]
  · linarith only [hi,eq]

theorem Funds.net (h : Funds P Q A B) (mass : 6 ≤ P+Q) :
    106000*((P+A)-(Q+B)) ≤ ((P+A)-2*A)+((Q+B)-2*B) := by
  have l := h.err
  unfold rho mesh at l
  rcases h.alt with i|i
  · linarith only [i,h.amount,l]
  · linarith only [i,mass,l]

theorem tune (hx : band X) (b : brackets X mesh) (ok : Ready P Q D) :
    ∃ p q v w : ℝ, slot X p q ∧ slot X v w ∧ Funds P Q (p+v) (q+w) := by
  have pr : 0 < rho := by norm_num [rho]
  have hη : 0 ≤ mesh := by norm_num [mesh]
  have rη : rho*mesh ≤ mesh := by norm_num [rho,mesh]
  have hr : 1/2 ≤ rho := by norm_num [rho]
  have hh : rho ≤ 1 := by norm_num [rho]
  rcases le_total 2 D with hi|lo
  · obtain ⟨x,xx,_,_,x₁,x₂,_,_⟩ := b.2.2 (D/2) (by linarith) (by linarith only [ok.hi])
    have t := slot.opp b.1 xx
    exact ⟨_,_,_,_,t,t,charge ok (.inr (.inr (.inr ⟨hi,by norm_num⟩))) (by linarith) (by linarith)⟩
  rcases le_total (1-rho) D with pos|neg
  · obtain ⟨a,aa,x,xx,_,_,x₁,x₂,_,_⟩ := b.product hη (t:=D+rho) (by linarith) (by linarith)
    exact ⟨_,_,_,_,slot.main b.1 b.1,slot.opp aa xx,
      charge ok (.inr (.inr (.inl ⟨pos,lo,by norm_num⟩))) (by linarith) (by linarith)⟩
  rcases le_total D (-2*rho) with low|mid
  · obtain ⟨_,_,y,yy,_,_,y₁,y₂⟩ := b.2.2 (-D/(2*rho))
      ((le_div_iff₀ (by positivity : 0 < 2*rho)).mpr (by linarith))
      ((div_le_iff₀ (by positivity : 0 < 2*rho)).mpr (by linarith only [ok.lo]))
    have t := slot.main b.1 yy
    have y₃ := (div_le_iff₀ (by positivity : 0 < 2*rho)).mp y₁
    have y₄ := (le_div_iff₀ (by positivity : 0 < 2*rho)).mp (sub_le_iff_le_add.mpr y₂)
    exact ⟨_,_,_,_,t,t,charge ok
      (.inl ⟨low,by linarith only [(hx.2 y yy).2],by norm_num⟩)
      (by linarith only [y₃]) (by linarith only [y₄,rη])⟩
  · obtain ⟨a,aa,_,_,y,yy,_,_,y₁,y₂⟩ := b.product hη (t:=(1-D)/rho)
      ((le_div_iff₀ pr).mpr (by linarith)) ((div_le_iff₀ pr).mpr (by linarith))
    have y₃ := (div_le_iff₀ pr).mp y₁
    have y₄ := (le_div_iff₀ pr).mp (sub_le_iff_le_add.mpr y₂)
    exact ⟨_,_,_,_,slot.main aa yy,slot.opp b.1 b.1,
      charge ok (.inr (.inl ⟨mid,neg,by norm_num⟩))
      (by linarith only [y₃]) (by linarith only [y₄,rη])⟩

end Rotation.Gemm.Eight
