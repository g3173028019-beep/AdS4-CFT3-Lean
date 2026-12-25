import AdS4CFT3.M2GasLoopIBP
/-! # Exact all-rank inserted loop equation in the massless mirror probability measure -/
namespace AdS4CFT3.M2GasLoopIntegral
noncomputable section
open Real Finset MeasureTheory MvPolynomial M2GasLoopAlgebra M2GasLoopIBP M2RankThreeMeasure
open scoped BigOperators
variable {n:ℕ}
def nodeP (i:Fin n):Pol n:=X (.inl i)
def edgeP (i j:Fin n):Pol n:=X (.inr (i,j))
def detP (n:ℕ):Pol n:=∏i:Fin n,∏j∈univ.filter (i<·),edgeP i j
def source (n:ℕ):Pol n:=detP n^2
def flowP (i:Fin n):Pol n:=(∑j,edgeP i j)+C (1/2:ℝ)*((∑j,nodeP j)-nodeP i)
@[simp] lemma at_node (z:Cfg n) (i:Fin n):atPoint z (nodeP i)=t z i:=by simp [nodeP,atPoint,M2GasLoopIBP.vars,tb,t]
@[simp] lemma at_edge (z:Cfg n) (i j:Fin n):atPoint z (edgeP i j)=tij z i j:=by simp [edgeP,atPoint,M2GasLoopIBP.vars,eb];rfl
lemma at_det (z:Cfg n):atPoint z (detP n)=QuantumGas.pairProd (tij z):=by simp [detP,QuantumGas.pairProd,map_prod]
lemma at_source (z:Cfg n):atPoint z (source n)=QuantumGas.pairProd (tij z)^2:=by simp [source,at_det]
lemma at_flow (z:Cfg n) (i:Fin n):atPoint z (flowP i)=flow z i:=by
  simp only [flowP,map_add,map_sum,at_edge,map_mul,map_sub,at_node,flow,row]
  simp [atPoint];ring
lemma shift_node (z:Cfg n) (i j:Fin n):
    atPoint z (shift i (nodeP j))=d i j*(1-(t z j)^2):=by
  rw [nodeP,shiftX];simp [atPoint,orient,M2GasLoopIBP.vars,tb,t]
lemma shift_edge (z:Cfg n) (i a b:Fin n):
    atPoint z (shift i (edgeP a b))=(d i a-d i b)*(sij z a b)^2:=by
  rw [edgeP,shiftX];simp only [atPoint,map_mul,aeval_C,map_sub,map_one,map_pow,aeval_X,orient]
  change _*(1-tanh (z a-z b)^2)=_;rw [M2OrderedWickProgram.sech_sq];unfold sij;simp <;>ring
lemma shift_flow (z:Cfg n) (i:Fin n):atPoint z (shift i (flowP i))=diagonal z i:=by
  have hc (v:ℝ):shift i (C v)=0:=(shift i).map_algebraMap v
  have dsum:(∑j:Fin n,d i j*(1-(t z j)^2))=1-(t z i)^2:=by classical simp [d,ite_mul]
  have ein(j:Fin n):(d i i-d i j)*(sij z i j)^2=(if i=j then 0 else (sij z i j)^2):=by by_cases h:i=j <;>simp [d,h]
  simp only [flowP,map_add,map_sum,map_sub,Derivation.leibniz,hc,zero_smul,smul_zero,add_zero,
    smul_eq_mul,map_mul,shift_edge,shift_node,dsum,ein]
  simp [d,diagonal]
/-- Finite product differentiation without denominators; only the factor hypotheses use log derivatives. -/
lemma prod_log {α:Type*} (z:Cfg n) (i:Fin n) (s:Finset α) (f:α→Pol n) (g:α→ℝ)
    (h:∀a∈s,atPoint z (shift i (f a))=atPoint z (f a)*g a):
    atPoint z (shift i (∏a∈s,f a))=atPoint z (∏a∈s,f a)*(∑a∈s,g a):=by
  classical induction s using Finset.induction_on with
  | empty=>simp
  | insert a s ha ih=>
    rw [prod_insert ha,sum_insert ha,Derivation.leibniz,map_add,smul_eq_mul,smul_eq_mul,map_mul,map_mul,map_mul,
      h a (mem_insert_self ..),ih (fun b hb=>h b (mem_insert_of_mem hb))];ring
lemma edge_log (z:Cfg n) (hz:Function.Injective z) (i a b:Fin n) (h:a<b):
    atPoint z (shift i (edgeP a b))=atPoint z (edgeP a b)*((d i a-d i b)*kij z a b):=by
  rw [shift_edge,at_edge]
  have hv:sinh (z a-z b)≠0:=by simpa using sub_ne_zero.mpr (hz.ne h.ne)
  simp only [sij,tij,kij,tanh_eq_sinh_div_cosh,S];field_simp [hv,(cosh_pos _).ne'] <;>ring
lemma edge_sum (z:Cfg n) (i:Fin n):
    (∑a:Fin n,∑b∈univ.filter (a<·),(d i a-d i b)*kij z a b)=row (kij z) i:=by
  have v(a b:Fin n):(if a<b then (d i a-d i b)*kij z a b else 0)=
       d i a*(if a<b then kij z a b else 0)-d i b*(if a<b then kij z a b else 0):=by split_ifs <;>ring
  have dels(a:Fin n) (f:Fin n→ℝ):(∑b,d a b*f b)=f a:=by classical simp [d,ite_mul]
  simp only [sum_filter,v,Finset.sum_sub_distrib,←Finset.mul_sum,dels]
  rw [←sum_sub_distrib];apply sum_congr rfl;intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt]
  · subst j;simp
  · simp [h,h.not_gt,Kswap z i j]
lemma det_shift (z:Cfg n) (hz:Function.Injective z) (i:Fin n):
    atPoint z (shift i (detP n))=atPoint z (detP n)*row (kij z) i:=by
  rw [detP,←edge_sum]
  apply prod_log;intro a _;apply prod_log;intro b hb;exact edge_log z hz i a b (mem_filter.mp hb).2
lemma det_collision (z:Cfg n) (hz:¬Function.Injective z):atPoint z (detP n)=0:=by
  classical
  unfold Function.Injective at hz
  push_neg at hz
  obtain ⟨i,j,he,hn⟩:=hz
  have vanish (a b:Fin n) (h:a<b) (h':z a=z b):atPoint z (detP n)=0:=by
    simp only [detP,map_prod];apply prod_eq_zero (mem_univ a);apply prod_eq_zero (mem_filter.mpr ⟨mem_univ b,h⟩)
    simp [h',tij]
  rcases lt_or_gt_of_ne hn with h|h
  · exact vanish i j h he
  · exact vanish j i h he.symm
def divP (i:Fin n) (P:Pol n):Pol n:=shift i P-nodeP i*P
def cst (n:ℕ):ℝ:=(n:ℝ)*((n:ℝ)+1)/2
def adv (z:Cfg n) (P:Pol n):ℝ:=∑i,flow z i*atPoint z (shift i P)
lemma source_shift (z:Cfg n) (i:Fin n):atPoint z (shift i (source n))=
    2*(atPoint z (detP n))*(atPoint z (shift i (detP n))):=by
  simp [source,sq,Derivation.leibniz,smul_eq_mul];ring
lemma divergence (z:Cfg n) (P:Pol n):
    (∑i:Fin n,atPoint z (divP i (source n*flowP i*P)))=
    atPoint z (source n)*((cubic z-cst n)*atPoint z P+adv z P):=by
  have base (i:Fin n):atPoint z (divP i (source n*flowP i*P))=
      atPoint z (source n)*flow z i*atPoint z (shift i P)+
      (atPoint z (source n)*diagonal z i+flow z i*atPoint z (shift i (source n))-
       t z i*atPoint z (source n)*flow z i)*atPoint z P:=by
    simp [divP,Derivation.leibniz,smul_eq_mul,at_flow,shift_flow];ring
  by_cases hz:Function.Injective z
  · have h(i:Fin n):atPoint z (divP i (source n*flowP i*P))=
        atPoint z (source n)*((diagonal z i+flow z i*score z i)*atPoint z P+flow z i*atPoint z (shift i P)):=by
      rw [base,source_shift,det_shift z hz i];simp only [source,map_pow,score];ring
    simp only [h,←mul_sum,sum_add_distrib,←sum_mul,local_loop z hz,cst,adv]
  · have v:=det_collision z hz
    have v₁:atPoint z (source n)=0:=by simp [source,v]
    simp [base,source_shift,v,v₁]
/-- Full Schwinger–Dyson family, with every insertion-dependent contact retained. -/
theorem inserted (P:Pol n):
    (∫z:Cfg n,weight z*atPoint z (source n)*((cubic z-cst n)*atPoint z P+adv z P))=0:=by
  let Q(i:Fin n):=source n*flowP i*P
  have eq(i:Fin n): (∫z:Cfg n,weight z*atPoint z (divP i (Q i)))=0:=by
    simpa only [divP,map_sub,map_mul,at_node,t] using polynomial_ibp i (Q i)
  have it(i:Fin n):Integrable (fun z:Cfg n=>weight z*atPoint z (divP i (Q i))):=by
    simpa only [point] using weighted_int (quant (divP i (Q i)))
  have e (z:Cfg n):weight z*atPoint z (source n)*((cubic z-cst n)*atPoint z P+adv z P)=
      ∑i:Fin n,weight z*atPoint z (divP i (Q i)):=by
    rw [←mul_sum,mul_assoc,←divergence]
  simp_rw [e];rw [integral_finsetSum _ fun i _=>it i];simp [eq]
theorem spectral_zero (n:ℕ):
    (∫z:Cfg n,weight z*atPoint z (source n)*(cubic z-cst n))=0:=by
  simpa [adv] using inserted (n:=n) (1:Pol n)
#print axioms inserted
#print axioms spectral_zero

end
end AdS4CFT3.M2GasLoopIntegral
