import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # Exact finite-rank monopole Casimir index exponent as a sum of squares

The input is the supersymmetrically regulated index shift of S. Kim,
arXiv:0903.4172, eq. (B.60). It is the index grading, not a generic
unregulated Hamiltonian vacuum energy. We use the two signed integer
GNO spectra at equal rank, not necessarily matched and not assumed
nonnegative. Resolve each absolute value into thresholds. Opposite-node
weights and the two adjoint root systems cancel except for a square
of the spectral-count imbalance at each threshold. -/
namespace AdS4CFT3.D4FluxBareCasimirCuts
open Finset
abbrev Flux (N:ℕ):=Fin N→ℤ
def step (t x:ℤ):ℤ:=if t<x then 1 else 0
def above {N:ℕ} (a:Flux N) (t:ℤ):ℤ:=∑i,step t (a i)
def inWindow {N:ℕ} (a:Flux N) (L H:ℤ):Prop:=∀i,L≤a i ∧ a i≤H
def pair {N:ℕ} (a b:Flux N):ℤ:=∑i,∑j,|a i-b j|
def roots {N:ℕ} (a:Flux N):ℤ:=∑i,∑j,if i < j then |a i-a j| else 0
def epsilon {N:ℕ} (a b:Flux N):ℤ:=pair a b-roots a-roots b
def cuts {N:ℕ} (a b:Flux N) (L H:ℤ):ℤ:=∑t∈Finset.Ico L H,(above a t-above b t)^2
private theorem count_ordered {L H x y:ℤ} (lx:L≤x) (xy:x≤y) (yh:y≤H):
    |x-y|=∑t∈Finset.Ico L H,(step t x-step t y)^2 := by
  have s:Finset.Ico x y⊆Finset.Ico L H:=fun i hi=>by
    obtain ⟨a,b⟩:=Finset.mem_Ico.mp hi;exact Finset.mem_Ico.mpr ⟨le_trans lx a,lt_of_lt_of_le b yh⟩
  calc
    |x-y|=∑_t∈Finset.Ico x y,(1:ℤ):=by simp [Int.card_Ico,abs_of_nonpos (sub_nonpos.mpr xy)];omega
    _=∑t∈Finset.Ico x y,(step t x-step t y)^2:=by
      apply Finset.sum_congr rfl;intro t ht
      obtain ⟨a,b⟩:=Finset.mem_Ico.mp ht
      simp [step,not_lt.mpr a,b]
    _=_:=by
      apply Finset.sum_subset s;intro t _ h
      have e:¬(x≤t ∧ t<y):=fun q=>h (Finset.mem_Ico.mpr q)
      by_cases z:t<x
      · simp [step,z,lt_of_lt_of_le z xy]
      · have r:¬t<y:=fun q=>e ⟨le_of_not_gt z,q⟩
        simp [step,z,r]
theorem resolve_abs {L H x y:ℤ} (hx:L≤x ∧ x≤H) (hy:L≤y ∧ y≤H):
    |x-y|=∑t∈Finset.Ico L H,(step t x-step t y)^2 := by
  rcases le_total x y with h|h
  · exact count_ordered hx.1 h hy.2
  · rw [abs_sub_comm,count_ordered hy.1 h hx.2]
    apply Finset.sum_congr rfl;intro t _;ring
theorem root_pair {N:ℕ} (a:Flux N):pair a a=2*roots a := by
  have flip:(∑ i : Fin N, ∑ j : Fin N, (if j < i then |a i - a j| else 0))=roots a:=by
    unfold roots;rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;simp only [abs_sub_comm (a j) (a i)]
  calc
    pair a a=∑ i : Fin N, ∑ j : Fin N, ((if i < j then |a i-a j| else 0)+(if j < i then |a i-a j| else 0)):=by
      apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
      rcases lt_trichotomy i j with e|rfl|e
      · simp [e,not_lt_of_gt e]
      · simp
      · simp [e,not_lt_of_gt e]
    _=roots a+roots a:=by simp only [Finset.sum_add_distrib,flip,roots]
    _=_:=by ring
def cross {N:ℕ} (x y:Flux N):ℤ:=∑i,∑j,(x i-y j)^2
theorem expand_cross {N:ℕ} (x y:Flux N):
    cross x y=(N:ℤ)*(∑i,(x i)^2)+(N:ℤ)*(∑j,(y j)^2)-2*(∑i,x i)*(∑j,y j) := by
  have exp (s t:ℤ):(s-t)^2=s^2+t^2-2*s*t:=by ring
  simp only [cross,exp,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  simp [←Finset.mul_sum,←Finset.sum_mul]
theorem polarization {N:ℕ} (x y:Flux N):
    2*cross x y-cross x x-cross y y=2*((∑i,x i)-(∑i,y i))^2 := by
  simp only [expand_cross];ring
theorem decompose_pair {N:ℕ} (a b:Flux N) {L H:ℤ} (u:inWindow a L H) (v:inWindow b L H):
    pair a b=∑t∈Finset.Ico L H,cross (fun i=>step t (a i)) (fun j=>step t (b j)) := by
  calc
    pair a b=∑i,∑j,∑t∈Finset.Ico L H,(step t (a i)-step t (b j))^2:=by
      apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;exact resolve_abs (u i) (v j)
    _=∑i,∑t∈Finset.Ico L H,∑j,(step t (a i)-step t (b j))^2:=by
      apply Finset.sum_congr rfl;intro i _;exact Finset.sum_comm
    _=_:=Finset.sum_comm
theorem identity {N:ℕ} (a b:Flux N) {L H:ℤ} (u:inWindow a L H) (v:inWindow b L H):
    epsilon a b=cuts a b L H := by
  have e:2*pair a b-pair a a-pair b b=2*cuts a b L H:=by
    rw [decompose_pair a b u v,decompose_pair a a u u,decompose_pair b b v v]
    unfold cuts;rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro t _
    exact polarization (fun i=>step t (a i)) (fun j=>step t (b j))
  rw [root_pair,root_pair] at e;unfold epsilon;omega
end AdS4CFT3.D4FluxBareCasimirCuts
#print axioms AdS4CFT3.D4FluxBareCasimirCuts.identity
