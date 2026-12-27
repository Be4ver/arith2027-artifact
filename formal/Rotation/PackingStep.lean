import Rotation.Chase

noncomputable section
namespace Rotation.Chase
open Lattice

variable {l h c F A B D w a : ℝ} {P V : ℝ → ℝ}

structure Band (P V : ℝ → ℝ) (a l h A B w c D : ℝ) : Prop where
  cp : 0 < c
  ap : 0 < A
  ab : A ≤ B
  dp : 0 < D
  wp : 0 ≤ w
  hp : 0 < h
  bounds : ∀ x ∈ Set.Icc l h, A*x ≤ P x ∧ P x ≤ (A+w)*x
  grid : ∀ x ∈ Set.Icc l h, On D (P x)
  near : ∀ x ∈ Set.Icc l h, |a*P x+V x-x| ≤ c

def Gap (V : ℝ → ℝ) (l h F : ℝ) : Prop :=
    ∀ x ∈ Set.Icc l h, ∀ y ∈ Set.Icc l h, V x=V y ∨ F ≤ |V x-V y|

private theorem card {n : ℕ} {k : ℤ} {Y : ℝ} (U : Fin (n+1) → ℝ)
    (dp : 0 < D) (on : ∀ i, On D (U i))
    (b : ∀ i, k*D < U i ∧ U i ≤ k*D+Y)
    (inj : Function.Injective U) : ((n:ℝ)+1)*D ≤ Y := by
  by_contra! bad
  choose t ht using on
  have box (i) : k < t i ∧ t i < k+n+1 := by
    obtain ⟨lo,hi⟩ := b i
    rw [ht] at lo hi
    have s := lt_of_mul_lt_mul_right lo dp.le
    have r : (t i:ℝ) < k+(n:ℝ)+1 :=
      lt_of_mul_lt_mul_right (by linarith only [hi,bad]) dp.le
    exact ⟨by exact_mod_cast s,by exact_mod_cast r⟩
  let f (i : Fin (n+1)) : Fin n :=
    ⟨(t i-k-1).toNat,by have h := box i; omega⟩
  have inject : Function.Injective f := by
    intro i j e
    have same : (t i-k-1).toNat=(t j-k-1).toNat := congrArg Fin.val e
    have u := box i
    have v := box j
    have ij : t i=t j := by omega
    apply inj
    rw [ht i,ht j,ij]
  have no := Fintype.card_le_of_injective f inject
  simp at no

theorem Band.steps (b : Band P V a l h A B w c D) {n : ℕ}
    (room : (n:ℝ)*(2*c) < F) (space : D+A*F ≤ A*(h-l))
    (gap : n=0 ∨ Gap V l h F) :
    ((n:ℝ)+1)*D ≤ w*h+B*F := by
  have dp := b.dp
  have ap := b.ap
  let k := ⌊A*l/D⌋+1
  have lo : A*l/D < k := by dsimp [k];push_cast;exact Int.lt_floor_add_one _
  have hi : (k:ℝ) ≤ A*l/D+1 := by
    dsimp [k];push_cast;exact add_le_add_right (Int.floor_le _) 1
  rw [div_lt_iff₀ dp] at lo
  have sub : (k:ℝ)-1 ≤ A*l/D := by linarith
  rw [le_div_iff₀ dp] at sub
  let z := k*D/A
  have za : A*z=k*D := mul_div_cancel₀ _ ap.ne'
  have lz : l < z := lt_of_mul_lt_mul_left (by rw [za];exact lo) ap.le
  have zh : z+F ≤ h := le_of_mul_le_mul_left (by linarith only [za,space,sub]) ap
  have inside {x : ℝ} (hx : x ∈ Set.Ioc z (z+F)) : x ∈ Set.Icc l h :=
    ⟨(lz.trans hx.1).le,hx.2.trans zh⟩
  let L := fun x => a*P x+V x
  obtain ⟨x,hx,ordered⟩ := chase (z:=z) L b.cp (fun _ h' => b.near _ (inside h')) room
  refine card (k:=k) (fun i => P (x i)) dp (fun i => b.grid _ (inside (hx i))) ?_ ?_
  · intro i
    obtain ⟨p,q⟩ := b.bounds _ (inside (hx i))
    have low := mul_lt_mul_of_pos_left (hx i).1 ap
    have high := mul_le_mul_of_nonneg_left (hx i).2 ap.le
    have aux := mul_le_mul_of_nonneg_left (inside (hx i)).2 b.wp
    have fp : 0 < F := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (by linarith only [b.cp])) room
    dsimp only
    exact ⟨by linarith only [low,za,p],
      by linarith only [za,q,high,aux,mul_le_mul_of_nonneg_right b.ab fp.le]⟩
  · have distinct (i j : Fin (n+1)) (ij : i < j) (eq : P (x i)=P (x j)) : False := by
      obtain ⟨low,up⟩ := ordered i j ij
      dsimp [L] at low up
      rw [eq] at low up
      rcases gap with hn|hg
      · omega
      rcases hg _ (inside (hx j)) _ (inside (hx i)) with h|h
      · linarith only [low,h]
      rw [abs_of_pos (by linarith only [low])] at h
      linarith only [up,h]
    intro i j eq
    rcases lt_trichotomy i j with ht|ht|ht
    · exact (distinct i j ht eq).elim
    · exact ht
    exact (distinct j i ht eq.symm).elim

theorem Band.volume (b : Band P V a l h A B w c D)
    (fp : 0 < F) (space : D+A*F ≤ A*(h-l)) (gap : Gap V l h F) :
    D*F ≤ 2*c*(w*h+B*F) := by
  let n := ⌊(w*h+B*F)/D⌋₊
  have dp := b.dp
  have pos := b.ap.trans_le b.ab
  have wp := b.wp
  have hp := b.hp
  have ge : F ≤ n*(2*c) := by
    by_contra! small
    have many := b.steps small space (.inr gap)
    have lt : (w*h+B*F)/D < (n:ℝ)+1 := Nat.lt_floor_add_one _
    exact (not_lt_of_ge many) ((div_lt_iff₀ dp).mp lt)
  have le : (n:ℝ)*D ≤ w*h+B*F := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity))
  linarith only [mul_le_mul_of_nonneg_left ge dp.le,mul_le_mul_of_nonneg_left le b.cp.le]

end Rotation.Chase
