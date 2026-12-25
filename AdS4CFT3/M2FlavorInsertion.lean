import AdS4CFT3.M2MassiveRadial
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Literal microscopic flavor insertions as derivatives of the full fixed-rank measure
The normally ordered flavor moment is M = Σᵢⱼ (XᵢⱼYⱼᵢ−1) in ℏ=2 units.
It is gauge invariant; no supersymmetric Ward derivative formula is postulated. -/
namespace AdS4CFT3.M2FlavorInsertion
noncomputable section
open Finset Real MeasureTheory Filter MvPolynomial M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2GaugeDiagonal M2FramingWick M2ColorTestAlgebra M2GaugeCovariants M2GaugeReduction M2MassiveWick M2MassiveRadial
open M2FramingWick.Letter
open scoped BigOperators Topology
variable {n:ℕ}
def site (s:Pair n):E n:=gen (pos s)*gen (M2GaugeDiagonal.neg s)-1
def M (n:ℕ):E n:=∑i:Fin n,∑j:Fin n,site (.inr (i,j))
lemma gauge_M (n:ℕ):M n∈gauge n:=by
  have h:tr (mulT (adjoint false) (adjoint true))∈gauge n:=(gauge_iff _).mpr (commute_trace (cov_mul (cov_adjoint false) (cov_adjoint true)))
  have e:M n=tr (mulT (adjoint false) (adjoint true))-(n:E n)*(n:E n):=by simp [M,site,pos,M2GaugeDiagonal.neg,tr,mulT,adjoint,sum_sub_distrib,nsmul_eq_mul]
  rw [e];exact (gauge n).sub_mem h ((gauge n).mul_mem ((gauge n).natCast_mem n) ((gauge n).natCast_mem n))
lemma site_rule (s:Pair n)(B:E n):val (site s*B)=X s*val B-covDer s (val B):=by
  induction B using MonoidAlgebra.induction_on with
  | of w=>
    change val (site s*mon w.toList)=X s*val (mon w.toList)-covDer s (val (mon w.toList))
    simp only [site,sub_mul,one_mul,map_sub,pre,val_mon]
    change W (pos s::M2GaugeDiagonal.neg s::w.toList)-W w.toList=X s*W w.toList-covDer s (W w.toList)
    rw [M2GaugeDiagonal.number];simp [covDer,smul_eq_mul];ring
  | add a b ha hb=>simp only [mul_add,map_add,ha,hb];ring
  | smul r a h=>rw [mul_smul_comm,map_smul,map_smul,h,Derivation.map_smul];simp [Algebra.smul_def,algebraMap_eq];ring
def sumP (n:ℕ):Pol n:=∑i:Fin n,∑j:Fin n,edgeP i j
def flowU (n:ℕ):Derivation ℝ (Pol n) (Pol n):=∑i:Fin n,∑j:Fin n,covDer (.inr (i,j))
theorem heat (B:E n):val (M n*B)=sumP n*val B-flowU n (val B):=by
  simp only [M,Finset.sum_mul,map_sum,site_rule,sum_sub_distrib,flowU,ds_sum,sumP,edgeP]
lemma flow_X (s:Pair n):flowU n (X s)=match s with
    | .inl _=>0 | .inr _=>1-X s^2:=by
  rcases s with i|⟨i,j⟩ <;>simp [flowU,ds_sum,covDer,MvPolynomial.pderiv_X,Pi.single_apply,smul_eq_mul,Prod.ext_iff,mul_ite,
    Finset.sum_ite_eq,Finset.sum_ite_irrel,ite_and]
lemma dvar (u:ℝ)(z:Cfg n)(s:Pair n):HasDerivAt (fun v=>tanh (shiftedArg v z s)) (ev u z (flowU n (X s))) u:=by
  rw [flow_X];rcases s with i|⟨i,j⟩
  · change HasDerivAt (fun _:ℝ=>tanh (z i)) (ev u z 0) u;rw [map_zero];exact hasDerivAt_const ..
  · simp only [ev,map_sub,map_one,map_pow,aeval_X,shiftedArg]
    convert (dt _).comp u ((hasDerivAt_id u).const_add (z i-z j)) using 1 <;>first|rfl|(simp [ev,shiftedArg,M2OrderedWickProgram.sech_sq] <;>ring)
theorem deriv_ev (u:ℝ)(z:Cfg n)(P:Pol n):HasDerivAt (fun v=>ev v z P) (ev u z (flowU n P)) u:=by
  induction P using MvPolynomial.induction_on with
  | C a=>
    change HasDerivAt _ (ev _ _ (flowU n (algebraMap ℝ (Pol n) a))) u
    rw [Derivation.map_algebraMap,map_zero];simpa [ev] using hasDerivAt_const u a
  | add a b ha hb=>convert ha.add hb using 1 <;>simp [map_add,Pi.add_apply] <;>rfl
  | mul_X a j ha=>
    convert ha.mul (dvar u z j) using 1 <;>simp only [ev,map_mul,Pi.mul_apply,Derivation.leibniz,map_add,smul_eq_mul,aeval_X] <;>first |rfl|ring
lemma pair_fold (g:Fin n→Fin n→ℝ): (∑i:Fin n,∑j:Fin n,g i j)=(∑i:Fin n,g i i)+QuantumGas.pairSum (fun i j=>g i j+g j i):=by
  have e(i j:Fin n):g i j=(if i=j then g i j else 0)+(if i < j then g i j else 0)+(if j < i then g i j else 0):=by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h]
    · simp [h,h.ne.symm,h.not_gt]
  have tr:(∑i:Fin n,∑j:Fin n,if j < i then g i j else 0)=(∑i:Fin n,∑j:Fin n,if i < j then g j i else 0):=sum_comm
  conv_lhs=>enter [2,i,2,j];rw [e i j]
  simp only [sum_add_distrib,tr,QuantumGas.pairSum,Finset.sum_filter,ite_add_zero,←add_assoc];simp
lemma d_pairU (u x:ℝ):HasDerivAt (fun v=>pairLog v x) (tanh (x+u)+tanh (-x+u)) u:=by
  have eq:tanh (-x+u)= -tanh (x-u):=by rw [←tanh_neg];congr 1;ring
  convert (((logC (x+u)).comp u ((hasDerivAt_id u).const_add x)).add ((logC (x-u)).comp u ((hasDerivAt_id u).const_sub x))).sub_const (2*log (cosh x)) using 1 <;>first |rfl |(simp only [eq,id_eq,mul_one,mul_neg,neg_one_mul,mul_neg_one] <;>ring)
theorem energy_deriv (u:ℝ)(z:Cfg n):HasDerivAt (fun v=>energyMass v z) (ev u z (sumP n)) u:=by
  have h:=( (logC u).const_mul (n:ℝ)).add (HasDerivAt.fun_sum (u:=univ) (fun i _=>HasDerivAt.fun_sum (u:=univ.filter (i<·)) (fun j _=>d_pairU u (z i-z j))))
  simp_rw [energy_expand];convert h using 1
  · funext s;simp only [Pi.add_apply,QuantumGas.pairSum,Pi.mul_apply]
  · simp only [sumP,ev,map_sum,edgeP,aeval_X,shiftedArg]
    rw [pair_fold (fun i j=>tanh (z i-z j+u))]
    simp [QuantumGas.pairSum,neg_sub]
#print axioms heat
#print axioms energy_deriv
def base (t:ℂ)(x:Cfg n):ℂ:=Complex.exp (-Complex.I*t*(MassGas.total x)/2)*(QuantumGas.minor 1 x:ℝ)
lemma base_form (d:ℝ)(t:ℂ)(x:Cfg n)(P:Pol n):integrand d t P x=base t x*
    ((exp (-energyMass (d/2) (M2AllRankMomentMap.half x))*ev (d/2) (M2AllRankMomentMap.half x) P:ℝ):ℂ):=by
  have sh:(2:ℝ) • M2AllRankMomentMap.half x=x:=by funext j;simp [M2AllRankMomentMap.half]
  simp only [integrand,MassGas.Double.parts (by decide:0<1),base,MassGas.RealMass.masked,MassGas.RealMass.delta_a_abs,
   energyMass,sh,Complex.ofReal_mul];ring
lemma inserted_deriv (u:ℝ)(z:Cfg n)(B:E n):
    HasDerivAt (fun v=>exp (-energyMass v z)*ev v z (val B)) (-(exp (-energyMass u z)*ev u z (val (M n*B)))) u:=by
  convert ((energy_deriv u z).neg.exp).mul (deriv_ev u z (val B)) using 1 <;>first |rfl |(simp only [heat,map_sub,map_mul,Pi.mul_apply,Pi.neg_apply];ring)
theorem point_deriv (d:ℝ)(t:ℂ)(x:Cfg n)(B:E n):
    HasDerivAt (fun s=>integrand s t (val B) x) ((-(1/2):ℂ)*integrand d t (val (M n*B)) x) d:=by
  simp_rw [base_form]
  have h:=(((inserted_deriv (d/2) (M2AllRankMomentMap.half x) B).comp d ((hasDerivAt_id d).div_const 2)).ofReal_comp).const_mul (base t x)
  convert h using 1 <;>first |rfl |(simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat];ring)
abbrev Wide (n:ℕ):=BoundedContinuousFunction (ℝ×Cfg n) ℝ
def wvar (s:Pair n):Wide n:=BoundedContinuousFunction.ofNormedAddCommGroup (fun z:ℝ×Cfg n=>tanh (shiftedArg z.1 z.2 s))
  (M2OddGapFourier.tanh_cont.comp (by cases s with | inl i=>exact (continuous_apply i).comp continuous_snd | inr ab=>exact (((continuous_apply ab.1).comp continuous_snd).sub ((continuous_apply ab.2).comp continuous_snd)).add continuous_fst)) 1
  (fun _=>M2OddGapFourier.bounded_tanh _)
def wide:Pol n→ₐ[ℝ]Wide n:=aeval wvar
lemma wide_ev (u:ℝ)(z:Cfg n)(p:Pol n):wide p (u,z)=ev u z p:=by
  induction p using MvPolynomial.induction_on with
  | C r=>simp [wide,ev]
  | add p q h k=>simp only [map_add,BoundedContinuousFunction.add_apply,h,k]
  | mul_X p j h=>simp only [map_mul,BoundedContinuousFunction.mul_apply,h];congr 1;simp [wide,ev,wvar]
lemma bound (u:ℝ)(t:ℂ)(x:Cfg n)(p:Pol n):‖integrand u t p x‖≤MassGas.Tilt.maskedMinor 1 t.im x*‖wide p‖:=by
  rw [integrand,norm_mul,fred_norm,Complex.norm_real,←wide_ev]
  have hm:0≤MassGas.Tilt.maskedMinor 1 t.im x:=mul_nonneg (exp_pos _).le (QuantumGas.minor_bounds (by decide:0<1) x).1
  have dm:MassGas.Mixed.mask t.im |u/2| 1 x≤MassGas.Tilt.maskedMinor 1 t.im x:=mul_le_of_le_one_right hm (exp_le_one_iff.mpr (neg_nonpos.mpr (MassGas.RealMass.delta_nonneg ..)))
  exact mul_le_mul dm (BoundedContinuousFunction.norm_coe_le_norm ..) (norm_nonneg _) hm
theorem raw_deriv (d:ℝ)(t:ℂ)(ht:|t.im|<1)(B:E n):HasDerivAt (fun s=>raw s t B) ((-(1/2):ℂ)*raw d t (M n*B)) d:=by
  let F(s:ℝ)(x:Cfg n):=integrand s t (val B) x
  let G(s:ℝ)(x:Cfg n):=(-(1/2):ℂ)*integrand s t (val (M n*B)) x
  let H(x:Cfg n):=MassGas.Tilt.maskedMinor 1 t.im x*(‖(-(1/2):ℂ)‖*‖wide (val (M n*B))‖)
  have hi(s:ℝ):Integrable (F s):=M2MassiveWick.absolute s ht _
  have gi(s:ℝ):Integrable (G s):=(M2MassiveWick.absolute s ht _).const_mul _
  have bi:Integrable H:=(MassGas.Tilt.mask_int (by decide:0<1) n ht).mul_const _
  have hb(x:Cfg n)(s:ℝ):‖G s x‖≤H x:=by
    rw [show G s x=(-(1/2):ℂ)*integrand s t (val (M n*B)) x from rfl,norm_mul]
    exact (mul_le_mul_of_nonneg_left (bound s t x _) (norm_nonneg _)).trans_eq (by unfold H;ring)
  have D:HasDerivAt (fun s=>∫x:Cfg n,F s x) (∫x:Cfg n,G d x) d:=by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Set.univ) (F:=F) (F':=G) (bound:=H) Filter.univ_mem
      (.of_forall fun s=>(hi s).aestronglyMeasurable) (hi d) (gi d).aestronglyMeasurable (.of_forall fun x s _=>hb x s) bi
      (.of_forall fun x s _=>point_deriv s t x B)).2
  have e:(∫x:Cfg n,G d x)=(-(1/2):ℂ)*(∫x:Cfg n,integrand d t (val (M n*B)) x):=integral_const_mul ..
  rw [e] at D;convert D.div_const (n.factorial:ℂ) using 1 <;>first |rfl |(unfold raw;ring)
theorem all_jets (t:ℂ)(ht:|t.im|<1)(B:E n)(p:ℕ):
    iteratedDeriv p (fun s:ℝ=>raw s t B)=fun s=>(-(1/2):ℂ)^p*raw s t ((M n)^p*B):=by
  induction p with
  | zero=>funext s;simp
  | succ p ih=>
    rw [iteratedDeriv_succ,ih];funext s
    rw [((raw_deriv s t ht ((M n)^p*B)).const_mul ((-(1/2):ℂ)^p)).deriv]
    rw [pow_succ' (M n),mul_assoc (M n)];ring
#print axioms raw_deriv
#print axioms all_jets

end
end AdS4CFT3.M2FlavorInsertion
