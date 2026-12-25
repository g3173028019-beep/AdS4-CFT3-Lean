import AdS4CFT3.M2AllRankMomentMap
/-! # Uniform-shift Ward identity for arbitrary polynomial insertions in the mirror gas -/
namespace AdS4CFT3.M2GasCenterShift
noncomputable section
open Finset MeasureTheory Real MvPolynomial M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2AllRankMomentMap
open scoped BigOperators
variable {n:ℕ}
def shiftAll (n:ℕ):Derivation ℝ (Pol n) (Pol n):=∑i:Fin n,shift i
lemma shiftAll_apply (P:Pol n):shiftAll n P=∑i:Fin n,shift i P:=by simp [shiftAll]
lemma shift_node (i:Fin n):shiftAll n (nodeP i)=1-(nodeP i)^2:=by
  simp only [shiftAll_apply,nodeP,shiftX,orient,d]
  simp [apply_ite C,ite_mul]
lemma shift_edge (a b:Fin n):shiftAll n (edgeP a b)=0:=by
  simp only [shiftAll_apply,edgeP,shiftX,orient,map_sub,sub_mul,sum_sub_distrib]
  simp [d,apply_ite C,ite_mul]
lemma shift_prod {ι:Type*} (s:Finset ι) (f:ι→Pol n) (h:∀i∈s,shiftAll n (f i)=0):
    shiftAll n (∏i∈s,f i)=0:=by
  classical induction s using Finset.induction_on with
  | empty=>simp
  | insert a s hn ih=>rw [prod_insert hn,Derivation.leibniz,h a (mem_insert_self ..),ih (fun i hi=>h i (mem_insert_of_mem hi))];simp
lemma shift_source (n:ℕ):shiftAll n (source n)=0:=by
  have h:shiftAll n (detP n)=0:=by unfold detP;apply shift_prod;intro i _;apply shift_prod;intro j _;exact shift_edge _ _
  simp [source,sq,Derivation.leibniz,h]
def body (n:ℕ):Pol n:=∑i:Fin n,nodeP i
theorem center_loop (P:Pol n): (∫z:Cfg n,weight z*atPoint z (source n)*
    atPoint z (shiftAll n P-body n*P))=0:=by
  let Q:=source n*P
  have e(i:Fin n):(∫z:Cfg n,weight z*atPoint z (divP i Q))=0:=by simpa only [divP,map_sub,map_mul,at_node,t] using polynomial_ibp i Q
  have h(i:Fin n):Integrable (fun z:Cfg n=>weight z*atPoint z (divP i Q)):=by simpa only [point] using weighted_int (quant (divP i Q))
  have poly:(∑i:Fin n,divP i Q)=source n*(shiftAll n P-body n*P):=by
    simp only [divP,sum_sub_distrib,←sum_mul]
    rw [←shiftAll_apply Q];dsimp only [Q];rw [Derivation.leibniz,shift_source];simp only [smul_zero,add_zero,smul_eq_mul,body];ring
  have eq(z:Cfg n):weight z*atPoint z (source n)*atPoint z (shiftAll n P-body n*P)=∑i:Fin n,weight z*atPoint z (divP i Q):=by
    rw [←mul_sum,←map_sum,poly,map_mul,mul_assoc]
  simp_rw [eq];rw [integral_finsetSum _ fun i _=>h i];simp [e]
def expected (P:Pol n):ℝ:=(∫x:Cfg n,QuantumGas.minor 1 x*atPoint (half x) P)/M2MatrixWard.den n
lemma intP (P:Pol n):Integrable (fun x:Cfg n=>QuantumGas.minor 1 x*atPoint (half x) P):=by
  let b:Cb n:=(quant P).compContinuous ⟨M2AllRankColor.scale,by unfold M2AllRankColor.scale;fun_prop⟩
  have ev(x:Cfg n):b (M2MatrixWard.coord x)=atPoint (half x) P:=by change quant P (M2AllRankColor.scale (M2MatrixWard.coord x))=_;rw [point,scale_coord]
  simpa only [ev] using M2MatrixWard.gap_integrable b
def avgP (n:ℕ):Pol n→ₗ[ℝ]ℝ where
  toFun:=expected
  map_add' P Q:=by simp [expected,map_add,mul_add,integral_add (intP P) (intP Q),add_div]
  map_smul' r P:=by
    simp only [expected,map_smul,smul_eq_mul,RingHom.id_apply]
    simp_rw [show ∀x:Cfg n,QuantumGas.minor 1 x*(r*atPoint (half x) P)=r*(QuantumGas.minor 1 x*atPoint (half x) P) by intro;ring]
    rw [integral_const_mul];ring
theorem central (P:Pol n):avgP n (shiftAll n P-body n*P)=0:=by
  let Q:=shiftAll n P-body n*P
  let f(z:Cfg n):=weight z*atPoint z (source n)*atPoint z Q
  have h0:(∫z:Cfg n,f z)=0:=center_loop P
  have eq(x:Cfg n):QuantumGas.minor 1 x*atPoint (half x) Q=(8*π)⁻¹^n*f ((1/2:ℝ) • x):=by rw [physical_weight];unfold f half;ring
  change (∫x:Cfg n,QuantumGas.minor 1 x*atPoint (half x) Q)/_=0
  simp_rw [eq];rw [integral_const_mul,Measure.integral_comp_smul volume f,h0,smul_zero,mul_zero,zero_div]
#print axioms central
end
end AdS4CFT3.M2GasCenterShift
