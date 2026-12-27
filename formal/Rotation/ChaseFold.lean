import Rotation.ChaseStrip
noncomputable section
namespace Rotation.Chase
open Lattice
variable {q : Row} {m : ℕ} {u r T a b R A : ℝ} {P V : ℝ → ℝ}

/-- The normalization of secondary words is fixed once, up to powers of two. -/
theorem normalize {d c : ℝ}
    (cl : 1/2 ≤ c) (ch : c ≤ 1) (dl : 1/2 ≤ d) (dh : d ≤ 1) :
    ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ ∀ w, Word m (m*(d*w)) → Word m (m*(c*w/t)) := by
  have dp : 0 < d := by linarith
  rcases le_total d c with h|h
  · refine ⟨c/d,(le_div_iff₀ dp).mpr (by linarith),
      (div_le_iff₀ dp).mpr (by linarith),?_⟩
    intro w hw
    have cp : 0 < c := by linarith
    rw [show c*w/(c/d)=d*w by field_simp]
    exact hw
  refine ⟨2*c/d,(le_div_iff₀ dp).mpr (by linarith),
    (div_le_iff₀ dp).mpr (by linarith),?_⟩
  intro w hw
  have cp : 0 < c := by linarith
  rw [show (m:ℝ)*(c*w/(2*c/d))=m*(d*w)*2^(-1:ℤ) by norm_num;field_simp]
  exact Phase.shift hw (-1)

theorem thin_impossible {X : Set ℝ} (h : Checks q u r T) (mp : 0 < m)
    (mu : u*(2*(m:ℝ))=1) (mesh : Samples X (q.δ*T/32))
    (s : |a+b-1| ≤ q.c*T) (ha : 1/3 ≤ a) (order : |b| ≤ a) (rn : 0 ≤ R)
    (eq : a*R^2=|b| * (4*(q.c*T))) (f g : ℝ → ℝ) (p v : ℝ)
    (hf : ∀ x ∈ X, Word m (f x)) (hg : ∀ x ∈ X, Word m (g x))
    (anc : a=p*f 1) (anc' : b=v*g 1)
    (ok : ∀ x ∈ X, |p*f x+v*g x-x| ≤ (q.c*T)*x)
    (thin : Phase.Slender X a R (fun x => p*f x) (fun x => v*g x)) : False := by
  have ap : 0 < a := by linarith only [ha]
  have ne : f 1 ≠ 0 := by intro e; rw [e,mul_zero] at anc;exact ap.ne' anc
  have rc : R ≤ q.rcap := by
    have le : R^2 ≤ q.rcap^2 := by
      apply le_of_mul_le_mul_left _ ap
      rw [eq]
      exact mul_le_mul order h.radius (by linarith only [mul_pos h.cp h.tp]) ap.le
    nlinarith only [le,h.rp0]
  obtain ⟨c,cl,ch,words⟩ := Phase.factor mp ne (hf 1 mesh.anchor)
  have pick (i : ℝ) (hi : i ∈ Set.Icc (1:ℝ) 2) :=
    Phase.fold mesh (mul_pos h.ds h.tp) cl ch hi.1 le_rfl hi.2
  choose! x hx d hd pos dist using pick
  let P i := d i*(f (x i)/f 1)
  let V i := d i*(v*g (x i))
  let L i := d i*(p*f (x i)+v*g (x i))
  let H := 1+q.δ*T/128
  have pre (i) : a*P i=d i*(p*f (x i)) := by unfold P;rw [anc];field_simp
  have data (i) : a*P i+V i=L i := by rw [pre];unfold V L;ring
  have low {i} (hi : i ∈ Set.Icc (1:ℝ) 2) := zero_lt_one.trans_le hi.1
  have high {i} (hi : i ∈ Set.Icc (1:ℝ) 2) : d i*x i ≤ H*i := by
    unfold H
    linarith only [(abs_le.mp (dist _ hi)).2]
  have near (i) (hi : i ∈ Set.Icc (1:ℝ) 2) : |L i-i| ≤ q.d*T*i := by
    have u₀ := mul_le_mul_of_nonneg_left (ok _ (hx i hi)) (pos _ hi).le
    rw [← abs_of_pos (pos _ hi),← abs_mul,abs_of_pos (pos _ hi),mul_sub] at u₀
    have t := triangle (by unfold L;ring :
      L i-i=(d i*(p*f (x i)+v*g (x i))-d i*x i)+(d i*x i-i)) u₀ (dist i hi)
    have b₀ := high hi
    unfold H at b₀
    linarith only [t,mul_le_mul_of_nonneg_left b₀ (mul_pos h.cp h.tp).le,
      mul_le_mul_of_nonneg_right h.enlarge (mul_pos h.tp (low hi)).le]
  have tie (i) (hi : i ∈ Set.Icc (1:ℝ) 2) : |(a+b)*P i-L i| ≤ q.factor*R*i := by
    have lo := thin _ (hx i hi) 1 mesh.anchor
    apply le_of_mul_le_mul_left _ ap
    have aux := mul_le_mul_of_nonneg_left lo (pos _ hi).le
    rw [← abs_of_pos (pos _ hi),← abs_mul,abs_of_pos (pos _ hi)] at aux
    rw [← abs_of_pos ap,← abs_mul,abs_of_pos ap]
    refine le_trans (le_trans (le_of_eq ?_) aux) ?_
    · congr 1
      rw [mul_sub,mul_left_comm a (a+b),pre]
      unfold L
      rw [anc,anc'];ring
    have hk : H ≤ q.factor := by unfold H; nlinarith only [h.k,mul_pos h.ds h.tp]
    have lim := (high hi).trans (mul_le_mul_of_nonneg_right hk (low hi).le)
    linarith only [mul_le_mul_of_nonneg_left lim (mul_nonneg ap.le rn)]
  have wed (i) (hi : i ∈ Set.Icc (1:ℝ) 2) (j) (hj : j ∈ Set.Icc (1:ℝ) 2) :
      |P i*L j-P j*L i| ≤ q.factor*R*i*j := by
    have e := thin _ (hx i hi) _ (hx j hj)
    have dd := mul_pos (pos i hi) (pos j hj)
    have aux := mul_le_mul_of_nonneg_left e dd.le
    rw [← abs_of_pos dd,← abs_mul,abs_of_pos dd] at aux
    apply le_of_mul_le_mul_left _ ap
    rw [← abs_of_pos ap,← abs_mul,abs_of_pos ap]
    refine le_trans (le_trans (le_of_eq ?_) aux) ?_
    · congr 1
      rw [mul_sub,← mul_assoc a (P i),← mul_assoc a (P j),pre i,pre j]
      unfold L
      ring
    have hp : 0 < H := by unfold H;linarith only [mul_pos h.ds h.tp]
    have xp := zero_lt_one.trans_le (mesh.bounds _ (hx _ hj)).1
    have bound := mul_le_mul (high hi) (high hj)
      (mul_pos (pos j hj) xp).le (mul_pos hp (low hi)).le
    have lim : d i*x i*(d j*x j) ≤ q.factor*i*j := by
      have x₀ : H^2 ≤ q.factor := h.k
      linarith only [bound,mul_le_mul_of_nonneg_right x₀ (mul_pos (low hi) (low hj)).le]
    linarith only [mul_le_mul_of_nonneg_left lim (mul_nonneg ap.le rn)]
  obtain ⟨A,al,au,bounds⟩ := strip h rc s P L tie near wed
  apply Track.reject (q:=q) (m:=m) (u:=u) (r:=r) (T:=T) (a:=a) (b:=b)
    (R:=R) (A:=A) (P:=P) (V:=V)
  refine ⟨h,mp,mu,by linarith only [(abs_le.mp s).1],ha,rn,rc,eq,al,au,?_,?_,?_,bounds,?_,?_⟩
  · intro i hi
    obtain ⟨z,hz,e⟩ := Phase.lift_word (hd i hi) (hf _ (hx i hi))
    rw [show P i=c*(z/f 1) by unfold P;rw [← mul_div_assoc,e,mul_div_assoc]]
    exact words z hz
  · intro i hi j hj
    obtain ⟨y,hy,ey⟩ := Phase.lift_word (hd i hi) (hg _ (hx i hi))
    obtain ⟨z,hz,ez⟩ := Phase.lift_word (hd j hj) (hg _ (hx j hj))
    have u1 : V i=(v*c)*y := by unfold V;rw [mul_left_comm,ey,mul_assoc]
    have u2 : V j=(v*c)*z := by unfold V;rw [mul_left_comm,ez,mul_assoc]
    rw [u1,u2]
    exact (sep_of_word (X:={r | Word m r}) (f:=id) mp mu h.up h.us
      (fun _ h' => h')).mul (v*c) y hy z hz
  · intro bn
    have gn : g 1 ≠ 0 := by intro e;rw [e,mul_zero] at anc';exact bn anc'
    have vn : v ≠ 0 := by intro e;rw [e,zero_mul] at anc';exact bn anc'
    obtain ⟨k,kl,kh,gw⟩ := Phase.factor mp gn (hg 1 mesh.anchor)
    obtain ⟨t,tl,th,gw'⟩ := normalize (m:=m) cl ch kl kh
    refine ⟨t,tl,th,?_⟩
    intro i hi
    obtain ⟨z,hz,ez⟩ := Phase.lift_word (hd i hi) (hg _ (hx i hi))
    have vl : V i/b=c*(z/g 1) := by
      unfold V
      rw [mul_left_comm,ez,anc']
      field_simp
    rw [vl]
    exact gw' _ (gw z hz)
  · intro i hi
    rw [show b*P i-V i=(a+b)*P i-L i by rw [← data];ring]
    exact tie i hi
  intro i hi
  rw [data]
  exact near i hi

end Rotation.Chase
