import AdS4CFT3.M2ThreeGapMoments
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
/-! # Exact finite-rank mirror Gram kernel of all color-neutral rational polynomials -/
namespace AdS4CFT3.M2RankThreeMomentField
noncomputable section
open Real MeasureTheory M2MatrixWard M2CubicPrimitive M2RankThreeCubic M2QuinticFischer
open M2RankThreeMeasure M2RankThreeIntegral M2RankThreeMixed M2ThreeGapMoments M2RationalJets MvPolynomial Finset
open scoped BigOperators
abbrev QP:=MvPolynomial (Color 3) ℚ
def realify:QP→+*P 3:=MvPolynomial.map (algebraMap ℚ ℝ)
def delta (i j:Fin 3):ℤ:=if i=j then 1 else 0
def charge (c:Color 3) (i:Fin 3):ℤ:=delta i c.1-delta i c.2
def Neutral (f:QP):Prop:=f.IsWeightedHomogeneous charge 0
lemma charge_word (w:List (Color 3)) (i:Fin 3):Finsupp.weight charge (ex w) i=
    (((w.map Prod.fst).count i:ℕ):ℤ)-((w.map Prod.snd).count i:ℕ):=by
  induction w with
  | nil=>simp [ex_nil]
  | cons c w ih=>
    rw [ex_cons,map_add,Pi.add_apply,Finsupp.weight_single,one_smul,ih]
    rcases c with ⟨a,b⟩
    by_cases ha:a=i <;>by_cases hb:b=i
    · subst a;subst b;simp [charge,delta,List.count_cons]
    · subst a;simp [charge,delta,List.count_cons,hb,Ne.symm hb];omega
    · subst b;simp [charge,delta,List.count_cons,ha,Ne.symm ha];omega
    · simp [charge,delta,List.count_cons,ha,hb,Ne.symm ha,Ne.symm hb]
lemma balanced_spine {e:Index 3} (he:Finsupp.weight charge e=0):balanced (spine e):=by
  intro i;have hi:=charge_word (spine e) i;rw [ex_spine,he] at hi
  change (0:ℤ)=(↑_)-↑_ at hi;omega
lemma prod_word (f:Color 3→ℝ) (w:List (Color 3)):(w.map f).prod=∏c,f c^(ex w c):=by
  induction w with
  | nil=>simp [ex_nil]
  | cons i w ih=>
    rw [List.map_cons,List.prod_cons,ih,ex_cons]
    simp only [Finsupp.add_apply,pow_add,prod_mul_distrib]
    congr 1
    rw [prod_eq_single i]
    · simp [Finsupp.single_apply]
    · intro b _ hn;simp [Finsupp.single_apply,hn,Ne.symm hn]
    · simp
def factorialW (e:Index 3):ℕ:=∏c:Color 3,(e c).factorial
def e01 (e:Index 3):ℕ:=e (0,1)+e (1,0)
def e12 (e:Index 3):ℕ:=e (1,2)+e (2,1)
def e02 (e:Index 3):ℕ:=e (0,2)+e (2,0)
theorem radial_mass (z:Config 3) (e:Index 3) (he:Finsupp.weight charge e=0):mass z e=
    (factorialW e:ℝ)*(sechG z 0 1)^e01 e*(sechG z 1 2)^e12 e*(sechG z 0 2)^e02 e:=by
  have hw:=edge_prod z (spine e) (balanced_spine he)
  rw [prod_word,prod_word,ex_spine] at hw
  unfold mass
  simp only [prod_mul_distrib]
  rw [←Nat.cast_prod];change (factorialW e:ℝ)*_=_ 
  rw [show (∏c:Color 3,K z (up c)^(e c))=∏c:Color 3,k z c^(e c) from rfl,hw]
  simp only [Fintype.prod_prod_type,Fin.prod_univ_succ,M2QuinticFischer.edge,show (1:Fin 2).succ=2 from rfl,e01,e12,e02,pow_add,one_pow,one_mul,mul_one,Fin.succ_zero_eq_one]
  ring
def sbc (i j:Fin 3):BC 3:=BoundedContinuousFunction.ofNormedAddCommGroup
  (fun z=>sechG z i j) (by unfold sechG arg;fun_prop (disch:=intro x;positivity)) 1
  (fun z=>by change ‖M2RankThreeMeasure.S (arg z i j)‖≤1;rw [Real.norm_of_nonneg (Sb _).1.le];exact (Sb _).2)
def mode (i j k:ℕ):BC 3:=(sbc 0 1)^i*(sbc 1 2)^j*(sbc 0 2)^k
lemma mode_at (z:Config 3) (i j k:ℕ):ev z (mode i j k)=(sechG z 0 1)^i*(sechG z 1 2)^j*(sechG z 0 2)^k:=by
  change (mode i j k) z=_;simp [mode,sbc]
lemma mode_chart (i j k:ℕ) (u v s:ℝ):ev (coord (xyz u v s)) (mode i j k)=
    (M2RankThreeMeasure.S u)^i*(M2RankThreeMeasure.S v)^j*(M2RankThreeMeasure.S (u+v))^k:=by
  have a(r t:Fin 3):arg (coord (xyz u v s)) r t=((xyz u v s) r-(xyz u v s) t)/2:=by
    unfold arg coord;field_simp [pi_pos.ne'] <;>ring
  rw [mode_at];simp only [sechG,a]
  have e₁:(xyz u v s 0-xyz u v s 1)/2= -u:=by dsimp [xyz];ring
  have e₂:(xyz u v s 0-xyz u v s 2)/2= -(u+v):=by dsimp [xyz];ring
  have e₃:(xyz u v s 1-xyz u v s 2)/2= -v:=by dsimp [xyz];ring
  rw [e₁,e₂,e₃];simp only [Real.cosh_neg,M2RankThreeMeasure.S]
theorem mean_mode (i j k:ℕ):avg (mode i j k)=realize (certificate i j k)/(12*π*(π-3)):=by
  let V:=fun x:Config 3=>(mode i j k) (coord x)
  let v:=fun u t:ℝ=>(M2RankThreeMeasure.S u)^i*(M2RankThreeMeasure.S t)^j*(M2RankThreeMeasure.S (u+t))^k
  have hm:∀u t s,V (xyz u t s)=v u t:=mode_chart i j k
  have hh:=general_average V v ((mode i j k).continuous.comp cont_coord) (gap_integrable (mode i j k)) hm
  change (∫x:Config 3,QuantumGas.minor 1 x*V x)/den 3=_
  rw [hh];dsimp only [v]
  have hp(p:ℝ×ℝ):g p.1*g p.2*g (p.1+p.2)*((M2RankThreeMeasure.S p.1)^i*(M2RankThreeMeasure.S p.2)^j*(M2RankThreeMeasure.S (p.1+p.2))^k)=
        leg i p.1*leg j p.2*leg k (p.1+p.2):=by unfold leg;ring
  simp_rw [hp];change pref*Tri (leg i) (leg j) (leg k)/den 3=_
  rw [all_moments,gas_mass,integral_ggg]
  have h:pref≠0:=by unfold pref;positivity
  have hπ:π-3≠0:=by linarith [pi_gt_three]
  field_simp [h,pi_ne_zero,hπ];ring

def factor (f g:QP) (e:Index 3):ℚ:=f.coeff e*g.coeff e*(factorialW e:ℚ)
def gramCertificate (f g:QP):Triple:=∑e∈f.support,factor f g e • certificate (e01 e) (e12 e) (e02 e)
lemma matrix_kernel (f g:QP) (hf:Neutral f):pairedBC (realify f) (realify g)=
    ∑e∈f.support,(factor f g e:ℝ) • mode (e01 e) (e12 e) (e02 e):=by
  apply BoundedContinuousFunction.ext;intro z
  change ev z (pairedBC (realify f) (realify g))=ev z _
  rw [fischer,map_sum]
  unfold realify;rw [support_map_of_injective _ (Rat.cast_injective (α:=ℝ))]
  apply sum_congr rfl;intro e he
  rw [map_smul,smul_eq_mul,mode_at,radial_mass z e (hf (mem_support_iff.mp he))]
  simp [MvPolynomial.coeff_map,factor];ring
/-- Spherical mirror integral of the two genuine separated matrix operators,
with no unknown N=3 coefficient. Only the upper color polynomial needs unchargedness. -/
theorem all_neutral (f g:QP) (hf:Neutral f):paired (realify f) (realify g)=
    realize (gramCertificate f g)/(12*π*(π-3)):=by
  rw [paired,matrix_kernel f g hf,map_sum,gramCertificate,map_sum,Finset.sum_div]
  apply sum_congr rfl;intro e he
  rw [map_smul,smul_eq_mul,mean_mode,map_smul];simp [Algebra.smul_def];ring
def PiField:=IntermediateField.adjoin ℚ ({π}:Set ℝ)
theorem field_rigidity (f g:QP) (hf:Neutral f):paired (realify f) (realify g)∈PiField:=by
  have hp:π∈PiField:=IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have rat(q:ℚ):(q:ℝ)∈PiField:=PiField.algebraMap_mem q
  have real_mem(x:Triple):realize x∈PiField:=
    PiField.add_mem (PiField.add_mem (PiField.mul_mem (rat _) (PiField.pow_mem hp 2)) (PiField.mul_mem (rat _) hp)) (rat _)
  rw [all_neutral _ _ hf];exact PiField.div_mem (real_mem _)
    (PiField.mul_mem (PiField.mul_mem (PiField.natCast_mem _) hp) (PiField.sub_mem hp (PiField.natCast_mem _)))
#print axioms mean_mode
#print axioms all_neutral
#print axioms field_rigidity

/- Explicit rational gauge-invariant matrix words. Center removal at rank three is
performed over ℚ *before* the extension to the microscopic real matrix operators. -/
def genericQ:Mat 3 QP:=fun i j=>X (i,j)
def tracelessQ:Mat 3 QP:=genericQ-(C (1/3:ℚ)*genericQ.trace) • 1
def tau (d:ℕ):QP:=(tracelessQ^d).trace
lemma ch_diag (i:Fin 3):charge (i,i)=0:=by funext k;simp [charge]
lemma ch_sum (i j k:Fin 3):charge (i,j)+charge (j,k)=charge (i,k):=by funext r;simp [charge]
lemma entry_degree (i j:Fin 3):IsWeightedHomogeneous charge (tracelessQ i j) (charge (i,j)):=by
  have hd:IsWeightedHomogeneous charge genericQ.trace 0:=by
    apply IsWeightedHomogeneous.sum;intro k _;rw [←ch_diag k]
    exact isWeightedHomogeneous_X ℚ charge (k,k)
  by_cases he:i=j
  · subst j;rw [ch_diag,tracelessQ,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    apply IsWeightedHomogeneous.sub
    · rw [←ch_diag i];exact isWeightedHomogeneous_X ℚ charge (i,i)
    · simpa only [add_zero] using (isWeightedHomogeneous_C charge (1/3:ℚ)).mul hd
  · rw [tracelessQ,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne he,smul_zero,sub_zero]
    exact isWeightedHomogeneous_X ℚ charge (i,j)
lemma matrix_degree (d:ℕ) (i j:Fin 3):IsWeightedHomogeneous charge ((tracelessQ^d) i j) (charge (i,j)):=by
  induction d generalizing i j with
  | zero=>rw [pow_zero,Matrix.one_apply];split_ifs with h
          · subst j;rw [ch_diag];exact isWeightedHomogeneous_one _ _
          · exact isWeightedHomogeneous_zero _ _ _
  | succ d ih=>
    rw [pow_succ,Matrix.mul_apply];apply IsWeightedHomogeneous.sum;intro k _
    rw [←ch_sum i k j];exact (ih i k).mul (entry_degree k j)
theorem tau_neutral (d:ℕ):Neutral (tau d):=by
  apply IsWeightedHomogeneous.sum;intro i _;simpa only [ch_diag,Matrix.diag] using matrix_degree d i i
lemma generic_real:genericQ.map realify=generic 3:=by ext i j;simp [genericQ,generic,realify]
lemma traceless_real:tracelessQ.map realify=M2CubicPrimitive.strip (generic 3):=by
  have ht:realify genericQ.trace=(generic 3).trace:=by rw [AddMonoidHom.map_trace];change (genericQ.map realify).trace=_;rw [generic_real]
  apply Matrix.ext;intro i j
  simp only [tracelessQ,M2CubicPrimitive.strip,Matrix.map_apply,Matrix.sub_apply,map_sub,Matrix.smul_apply,smul_eq_mul,map_mul,ht]
  by_cases he:i=j <;>simp [genericQ,generic,realify,Matrix.one_apply,he] <;>norm_num
theorem tau_real (d:ℕ):realify (tau d)=M2FiniteCenter.rel 3 d:=by
  unfold tau M2FiniteCenter.rel trPower;rw [AddMonoidHom.map_trace]
  change ((tracelessQ^d).map realify).trace=_
  rw [Matrix.map_pow,traceless_real]
def source: MvPolynomial ℕ ℚ→ₐ[ℚ]QP:=aeval tau
def physicalTrace: MvPolynomial ℕ ℚ→ₐ[ℚ]P 3:=aeval (M2FiniteCenter.rel 3)
lemma source_neutral (f:MvPolynomial ℕ ℚ):Neutral (source f):=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp only [source,aeval_C];exact isWeightedHomogeneous_C charge r
  | add f g h j=>rw [map_add];exact h.add j
  | mul_X f i ih=>rw [map_mul,show source (X i)=tau i from aeval_X _ _];change IsWeightedHomogeneous charge (source f*tau i) 0;simpa only [add_zero] using ih.mul (tau_neutral i)
lemma source_real (f:MvPolynomial ℕ ℚ):realify (source f)=physicalTrace f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp [source,physicalTrace,realify]
  | add f g h j=>simp only [map_add,h,j]
  | mul_X f i ih=>rw [map_mul,map_mul,map_mul,ih];congr 1;simp [source,physicalTrace,tau_real]
/-- All rational single-trace and multitrace highest-weight two-point data of interacting N=3,
not merely a selection of low-energy examples. Inputs choose the two trace polynomials. -/
theorem all_multitraces (f g:MvPolynomial ℕ ℚ):paired (physicalTrace f) (physicalTrace g)=
    realize (gramCertificate (source f) (source g))/(12*π*(π-3)):=by
  rw [←source_real,←source_real];exact all_neutral _ _ (source_neutral f)
theorem all_multitraces_field (f g:MvPolynomial ℕ ℚ):paired (physicalTrace f) (physicalTrace g)∈PiField:=by
  rw [←source_real,←source_real];exact field_rigidity _ _ (source_neutral f)
#print axioms all_multitraces
#print axioms all_multitraces_field

end
end AdS4CFT3.M2RankThreeMomentField

