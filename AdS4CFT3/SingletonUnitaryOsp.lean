import AdS4CFT3.OscillatorEvenBracket
import AdS4CFT3.SingletonParity
/-! The actual graded, positive common-domain singleton representation
has all homogeneous brackets **and** symmetric even observables, not
just adjoint odd basis elements. No assertion of global exponentiation
or essential self-adjointness of every unbounded generator is needed. -/
noncomputable section
namespace AdS4CFT3.SingletonUnitaryOsp
open SingletonKets SingletonBosons SingletonFermions SingletonQuadratures SingletonRealization SingletonParity
open OscillatorCommutator OscillatorEvenBracket OscillatorAction GradedKetModel GravitinoClifford AdSSymplectic Orthosymplectic
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
variable {I J K:Type*} [DecidableEq K]

theorem adjA {U V X Y:Op K} (hu:Adj U V) (hx:Adj X Y) : Adj (U+X) (V+Y) := by
  intro x y;change pair (U x+X x) y=pair x (V y+Y y);rw [pair_add_left,pair_add_right,hu,hx]
theorem adjM {U V X Y:Op K} (hu:Adj U V) (hx:Adj X Y) : Adj (U*X) (Y*V) := by
  intro x y;change pair (U (X x)) y=pair x (Y (V y));rw [hu,hx]
theorem adjS {U V:Op K} (hu:Adj U V) (c:ℂ) : Adj (c • U) (conj c • V) := by
  intro x y;change pair (c • U x) y=pair x (conj c • V y);rw [pair_smul_left,pair_smul_right,hu]

theorem sum_adj (s:Finset I) (U V:I→Op K) (hh:∀ i,Adj (U i) (V i)) :
    Adj (∑ i∈s,U i) (∑ i∈s,V i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>intro x y;simp
  | insert a t ha ih=>rw [Finset.sum_insert ha,Finset.sum_insert ha];exact adjA (hh a) ih

theorem weighted_adj [Fintype I] [Fintype J] (U:I→Op K) (V:J→Op K)
    (hu:∀ i,Adj (U i) (U i)) (hv:∀ j,Adj (V j) (V j)) (M:Matrix I J ℝ) :
    Adj (weighted (fun i j=>U i*V j) M) (weighted (fun j i=>V j*U i) M.transpose) := by
  rw [weightedC,weightedC,Finset.sum_comm (f:=fun j i=>(M.transpose j i:ℂ) • (V j*U i))]
  apply sum_adj;intro i;apply sum_adj;intro j
  simpa only [Complex.conj_ofReal,Matrix.transpose_apply] using adjS (adjM (hu i) (hv j)) (M i j:ℂ)

theorem even_symmetric (A:Internal Axis) (M:RMat) (ha:A.transpose= -A) (hm:IsSymplecticLie M) :
    Adj (even model (A,M)) (even model (A,M)) := by
  have hf:=adj_smul (weighted_adj ferm ferm hermitian hermitian A) (-Complex.I/4)
  have z:conj (-Complex.I/4)= -(-Complex.I/4):=by rw [map_div₀,map_neg,Complex.conj_I,map_ofNat];ring
  have fneg (c:ℂ) (t:Operator) : (-c) • (-t)=c • t:=by
    apply LinearMap.ext;intro x;apply Finsupp.ext;intro i;change (-c)*(-(t x i))=c*(t x i);ring
  rw [ha,map_neg,z,fneg] at hf
  have hb:=adj_smul (weighted_adj (u (F:=S)) u u_sym u_sym (M*Ω)) (1/2:ℂ)
  rw [symmetric_Domega M hm,show conj (1/2:ℂ)=1/2 by rw [map_div₀,map_one,map_ofNat]] at hb
  exact adj_add hf hb

theorem anti_pair {T:Type*} [Ring T] (p x y:T) (hx:p*x= -(x*p)) (hy:p*y= -(y*p)) : Commute p (x*y) := by
  change p*(x*y)=(x*y)*p;rw [←mul_assoc,hx,neg_mul,mul_assoc,hy,mul_neg,neg_neg,mul_assoc]

theorem comm_weighted {T:Type*} [Ring T] [Algebra ℂ T] [Fintype I] [Fintype J]
    (p:T) (U:I→J→T) (M:Matrix I J ℝ) (hh:∀ i j,Commute p (U i j)) : Commute p (weighted U M) := by
  rw [weightedC];apply Commute.sum_right;intro i _;apply Commute.sum_right;intro j _;exact (hh i j).smul_right _

theorem parity_even (A:Internal Axis) (M:RMat) : Commute parity (even model (A,M)) := by
  apply Commute.add_right
  · apply Commute.smul_right;apply comm_weighted;intro a b;exact anti_pair parity (ferm a) (ferm b) (p_ferm a) (p_ferm b)
  · apply Commute.smul_right;apply comm_weighted;intro i j;exact (p_u i).mul_right (p_u j)

/-- Unitized, genuine osp(6|4) representation on the dense nonzero
finite-particle core: for the real physics observables we exhibit
Hermiticity, and for the phase-converted Lie generators every bracket. -/
theorem all_brackets :
    (∀ A B:Internal Axis,∀ M N:RMat,A.transpose= -A → IsSymplecticLie M →
      superBracket false false (evenRep model A M) (evenRep model B N)=evenRep model (A*B-B*A) (M*N-N*M)) ∧
    (∀ A:Internal Axis,∀ M:RMat,∀ Q:Odd Axis,A.transpose= -A → IsSymplecticLie M →
      superBracket false true (evenRep model A M) (oddRep model Q)=oddRep model (M*Q-Q*A)) ∧
    (∀ Q P:Odd Axis,superBracket true true (oddRep model Q) (oddRep model P)=evenRep model (ri Q P) (ad Q P)) ∧
    (∀ A:Internal Axis,∀ M:RMat,A.transpose= -A → IsSymplecticLie M →
      Adj (even model (A,M)) (even model (A,M))) ∧ (∀ Q:Odd Axis,Adj (odd model Q) (odd model Q)) :=
  ⟨even_even_rep model,even_odd_rep model,odd_odd_rep model,even_symmetric,odd_symmetric⟩

end AdS4CFT3.SingletonUnitaryOsp
#print axioms AdS4CFT3.SingletonUnitaryOsp.all_brackets
