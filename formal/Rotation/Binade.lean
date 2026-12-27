import Rotation.Fiber
import Rotation.Binary

noncomputable section
namespace Rotation.Phase

theorem shift {m : ℕ} {x : ℝ} (h : Word m x) (k : ℤ) :
    Word m (x * 2^k) := by
  rcases h with h|⟨n,i,l,r,e⟩
  · left; simp [h]
  right
  refine ⟨n,i+k,l,r,?_⟩
  rw [abs_mul,abs_of_pos (zpow_pos (by norm_num : (0:ℝ)<2) k),e,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),mul_assoc]

theorem in_binade {m : ℕ} {p : ℝ} (mp : 0 < m)
    (w : Word m (m*p)) (l : 1 ≤ p) (h : p < 2) :
    ∃ n : ℕ, (m:ℝ)*p = n := by
  have pos : (0:ℝ)<m := by exact_mod_cast mp
  have lo := mul_le_mul_of_nonneg_left l pos.le
  have hi := mul_lt_mul_of_pos_left h pos
  rcases w with z|⟨n,k,low,high,eq⟩
  · linarith only [z,lo,pos]
  have nl : (m:ℝ) ≤ n := by exact_mod_cast low
  have nh : (n:ℝ) < 2*m := by exact_mod_cast high
  rw [abs_of_pos (by nlinarith : 0 < (m:ℝ)*p)] at eq
  rcases lt_trichotomy k 0 with neg|zero|plus
  · have b := two_pow_step neg
    rw [zpow_zero] at b
    linarith only [eq,lo,nh,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) n)]
  · refine ⟨n,?_⟩
    simpa only [zero,zpow_zero,mul_one] using eq
  have b := two_pow_step plus
  rw [zpow_zero] at b
  linarith only [eq,hi,nl,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) n)]

theorem step {m : ℕ} {u x y : ℝ} (mp : 0 < m) (mu : u*(2*(m:ℝ))=1)
    (wx : Word m (m*x)) (wy : Word m (m*y))
    (lx : 1 ≤ x) (hx : x < 2) (ly : 1 ≤ y) (hy : y < 2) :
    x=y ∨ 2*u ≤ |x-y| := by
  obtain ⟨i,hi⟩ := in_binade mp wx lx hx
  obtain ⟨j,hj⟩ := in_binade mp wy ly hy
  have pos : (0:ℝ)<m := by exact_mod_cast mp
  rcases lt_trichotomy i j with lt|eq|gt
  · have h : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt lt
    right
    apply le_trans _ (neg_le_abs _)
    apply le_of_mul_le_mul_left _ pos
    linarith only [h,hi,hj,mu]
  · left
    rw [eq] at hi
    exact mul_left_cancel₀ pos.ne' (hi.trans hj.symm)
  have h : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt gt
  right
  apply le_trans _ (le_abs_self _)
  apply le_of_mul_le_mul_left _ pos
  linarith only [h,hi,hj,mu]

/-- The factor is chosen once at 1. A target extending beyond 2 can
be folded once and then lifted back with its two channel words. -/
theorem factor {m : ℕ} {x : ℝ} (mp : 0 < m) (hx : x ≠ 0) (hw : Word m x) :
    ∃ c : ℝ, 1/2 ≤ c ∧ c ≤ 1 ∧
      ∀ v : ℝ, Word m v → Word m (m*(c*(v/x))) := by
  rcases hw with z|⟨n,k,lo,hi,h⟩
  · exact (hx z).elim
  have pos : (0:ℝ)<m := by exact_mod_cast mp
  have nl : (m:ℝ) ≤ n := by exact_mod_cast lo
  have nh : (n:ℝ) < 2*m := by exact_mod_cast hi
  let c : ℝ := (n:ℝ)/(2*m)
  have cp : 0 < c := by unfold c; have : (0:ℝ)<n := lt_of_lt_of_le pos nl; positivity
  refine ⟨c,(le_div_iff₀ (by positivity)).mpr (by linarith),
    (div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  intro v hv
  have sc : |(m:ℝ)*(c*(v/x))|=|v*2^(-1-k)| := by
    rw [abs_mul,abs_of_pos pos,abs_mul,abs_of_pos cp,abs_div,h,abs_mul,
      abs_of_pos (zpow_pos (by norm_num : (0:ℝ)<2) (-1-k)),zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    have np : (0:ℝ)<n := lt_of_lt_of_le pos nl
    unfold c
    norm_num
    field_simp
  rcases shift hv (-1-k) with q|⟨i,l,il,ih,e⟩
  · exact Or.inl <| abs_eq_zero.mp (by rw [sc,q,abs_zero])
  exact Or.inr ⟨i,l,il,ih,sc.trans e⟩

theorem fold {X : Set ℝ} {T c t H : ℝ} (mesh : Samples X (T/32))
    (tp : 0 < T) (cl : 1/2 ≤ c) (ch : c ≤ 1) (tl : 1 ≤ t) (th : t ≤ H)
    (hh : H ≤ 2) :
    ∃ x ∈ X, ∃ v : ℝ, (v=c ∨ v=2*c) ∧ 0 < v ∧ |v*x-t| ≤ H*T/128 := by
  have cp : 0 < c := by linarith
  have use_v {v : ℝ} (vp : 0 < v) (low : v ≤ t) (up : t ≤ 2*v) :
      ∃ x ∈ X, |v*x-t| ≤ H*T/128 := by
    obtain ⟨x,hx,e⟩ := mesh.fill (t/v) ((le_div_iff₀ vp).mpr (by linarith))
      ((div_le_iff₀ vp).mpr up)
    have b := mul_le_mul_of_nonneg_left e vp.le
    rw [← abs_of_pos vp,← abs_mul,abs_of_pos vp,mul_sub,mul_div_cancel₀ _ vp.ne'] at b
    exact ⟨x,hx,by linarith only [b,mul_le_mul_of_nonneg_right (low.trans th) tp.le]⟩
  rcases le_total t (2*c) with h|h
  · obtain ⟨x,hx,e⟩ := use_v cp (ch.trans tl) h
    exact ⟨x,hx,c,.inl rfl,cp,e⟩
  obtain ⟨x,hx,e⟩ := use_v (by positivity : 0 < 2*c) h (by linarith)
  exact ⟨x,hx,2*c,.inr rfl,by positivity,e⟩

theorem lift_word {m : ℕ} {c v z : ℝ} (h : v=c ∨ v=2*c) (w : Word m z) :
    ∃ q, Word m q ∧ v*z=c*q := by
  rcases h with h|h
  · exact ⟨z,w,by rw [h]⟩
  exact ⟨z*2^(1:ℤ),shift w 1,by rw [h,zpow_one];ring⟩

end Rotation.Phase
