import AdS4CFT3.M2FlavorInsertion
import AdS4CFT3.M2MassiveCenter
import AdS4CFT3.M2ComplexReduction
/-! # Flavor charge selection and removal of the decoupled massive U(1) current -/
namespace AdS4CFT3.M2RelativeFlavor
noncomputable section
open Finset Real MeasureTheory M2FramingWick M2GaugeDiagonal M2ColorTestAlgebra M2GaugeCovariants M2GaugeReduction M2MassiveWick M2MassiveCenter M2FlavorInsertion
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
lemma oneL (a:End n):br 1 a=0:=by simp [br]
theorem flavor_action (a:Letter n):br (rep (M n)) (op a)=(-2*flavor a) • op a:=by
  simp only [M,site,map_sum,map_sub,map_mul,rep_gen,map_one,br_sum,br_sub,oneL,sub_zero,M2GaugeCovariants.bilinear]
  cases a with
  | I k=>simp [part,pos,M2GaugeDiagonal.neg,mate,sign,flavor]
  | J k=>simp [part,pos,M2GaugeDiagonal.neg,mate,sign,flavor]
  | adj k l q=>cases q <;>simp [part,pos,M2GaugeDiagonal.neg,mate,sign,flavor,ite_and,Finset.sum_ite_irrel,eq_comm]
def charge (w:List (Letter n)):ℝ:=(w.map flavor).sum
lemma flavor_word (w:List (Letter n)):br (rep (M n)) (rep (mon w))= (-2*charge w) • rep (mon w):=by
  induction w with
  | nil=>change br (rep (M n)) (rep (1:E n))=_;simp [br,charge]
  | cons a w h=>rw [mon_cons,map_mul rep,rep_gen,br_rmul,flavor_action,h];simp [charge,mul_add,add_smul,smul_mul_assoc,mul_smul_comm]
lemma fixes_M (u:ℝ)(n:ℕ):M2MassiveWick.rotation u (M n)=M n:=by
  simp only [M,site,map_sum,map_sub,map_one,pos,M2GaugeDiagonal.neg,M2MassiveWick.rotation,M2MassiveRadial.pair_chars,weightM,flavor,mul_one,mul_neg_one,
    neg_mul_neg,←exp_add,add_neg_cancel,exp_zero,one_smul]
lemma neutral (u:ℝ)(z:M2GasLoopAlgebra.Cfg n)(v:E n):wick u z (M n*v)=wick u z (v*M n):=by
  have h:=(mass_fixed u z (⟨M n,gauge_M n⟩:gauge n) v).symm
  change wick u z (M n*v)=wick u z (v*M2MassiveWick.rotation u (M n)) at h;simpa only [fixes_M] using h
theorem selection (u:ℝ)(z:M2GasLoopAlgebra.Cfg n)(v:E n)(q:ℝ)(h:br (rep (M n)) (rep v)=(-2*q) • rep v)(hq:q≠0):wick u z v=0:=by
  have e:rep (M n*v-v*M n)=rep ((-2*q) • v):=by simp only [map_sub,map_mul,map_smul];exact h
  have k:=wick_rep u z e
  rw [map_sub,map_smul,smul_eq_mul,neutral,sub_self] at k
  exact (mul_eq_zero.mp k.symm).resolve_left (mul_ne_zero (by norm_num) hq)
theorem charged_raw (d:ℝ)(t:ℂ)(w:List (Letter n))(hq:charge w≠0):raw d t (mon w)=0:=by
  have z(x:M2GasLoopAlgebra.Cfg n):ev (d/2) (M2AllRankMomentMap.half x) (val (mon w))=0:=selection _ _ _ _ (flavor_word w) hq
  simp [raw,integrand,z]
def CM (n:ℕ):E n:=(n:ℝ)⁻¹ • (Ctr false n*Ctr true n)-1
def relativeM (n:ℕ):E n:=M n-CM n
lemma br_M (q:Bool)(n:ℕ):br (rep (M n)) (rep (Ctr q n))=(-2*sg q) • rep (Ctr q n):=by
  simp only [Ctr,tr,adjoint,map_sum,rep_gen,br_rsum,flavor_action,Finset.smul_sum];cases q <;>rfl
lemma CM_center (n:ℕ):CM n∈centerAlgebra n:=by
  have h(q:Bool):Ctr q n∈centerAlgebra n:=Algebra.subset_adjoin ⟨q,rfl⟩
  exact (centerAlgebra n).sub_mem ((centerAlgebra n).smul_mem ((centerAlgebra n).mul_mem (h false) (h true)) _) (centerAlgebra n).one_mem
lemma br_CM (q:Bool)(n:ℕ)(hn:0<n):br (rep (CM n)) (rep (Ctr q n))=(-2*sg q) • rep (Ctr q n):=by
  have h:(n:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hn
  simp only [CM,map_sub,map_smul,map_mul,map_one,br_sub,oneL,sub_zero,M2TwistedTrace.br_smulL,br_lmul,centers]
  cases q <;>simp [eps,sg,smul_mul_assoc,mul_smul_comm,smul_smul] <;>
    rw [show (n:ℝ)⁻¹*(2*n)=2 by field_simp] <;>module
theorem relative_current (n:ℕ)(hn:0<n):Relative (relativeM n):=by
  intro q;apply sub_eq_zero.mp;change br (rep (relativeM n)) (rep (Ctr q n))=0
  rw [relativeM,map_sub rep,br_sub,br_CM q n hn,br_M,sub_self]
lemma cm_value (u:ℝ)(n:ℕ)(hn:0<n):wick u (0:M2GasLoopAlgebra.Cfg n) (CM n)=tanh u:=by
  have h:=M2MassiveCenter.conditional u (0:M2GasLoopAlgebra.Cfg n) false 1 1 (1:E n) (relative_one n)
  simp only [ordered,pow_one,mul_one,Bool.not_false,value,if_true,Nat.factorial_one,Nat.cast_one,coefficient,Bool.false_eq_true,if_false,
    one_mul,wick_unit] at h
  rw [CM,map_sub,map_smul,smul_eq_mul,h,wick_unit];field_simp [show (n:ℝ)≠0 by exact_mod_cast Nat.ne_of_gt hn];ring
theorem cm_inserted (d:ℝ)(t:ℂ)(hn:0<n)(v:E n)(hv:Relative v):raw d t (CM n*v)=(tanh (d/2):ℝ)*raw d t v:=by
  rw [full_factorization d t (CM_center n) hv,cm_value _ n hn]
lemma relative_mul (a b:E n)(ha:Relative a)(hb:Relative b):Relative (a*b):=
  (mem_relative _).mp ((relatives n).mul_mem ((mem_relative _).mpr ha) ((mem_relative _).mpr hb))
def reducedRaw (d:ℝ)(t:ℂ)(v:E n):ℂ:=(cosh (d/2):ℝ)*raw d t v
theorem relative_deriv (d:ℝ)(t:ℂ)(ht:|t.im|<1)(n:ℕ)(hn:0<n)(v:E n)(hv:Relative v):
    HasDerivAt (fun s=>reducedRaw s t v) ((-(1/2):ℂ)*reducedRaw d t (relativeM n*v)) d:=by
  have h:=(((hasDerivAt_cosh (d/2)).comp d ((hasDerivAt_id d).div_const 2)).ofReal_comp).mul (raw_deriv d t ht v)
  have e:raw d t (relativeM n*v)=raw d t (M n*v)-(tanh (d/2):ℝ)*raw d t v:=by
    rw [relativeM,sub_mul,←M2ComplexReduction.rawL_apply d t ht,map_sub,M2ComplexReduction.rawL_apply,M2ComplexReduction.rawL_apply,cm_inserted d t hn v hv]
  have tc:((cosh (d/2):ℝ):ℂ)*(tanh (d/2):ℝ)=(sinh (d/2):ℝ):=by exact_mod_cast (show cosh (d/2)*tanh (d/2)=sinh (d/2) by rw [tanh_eq_sinh_div_cosh];field_simp)
  convert h using 1 <;>first |rfl |(simp only [reducedRaw,e,Pi.mul_apply,Function.comp_apply,id_eq,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat];linear_combination (raw d t v/2)*tc)
#print axioms charged_raw
#print axioms cm_inserted
#print axioms relative_deriv
lemma relative_powers (n:ℕ)(hn:0<n)(p:ℕ):Relative ((relativeM n)^p):=(mem_relative _).mp ((relatives n).pow_mem ((mem_relative _).mpr (relative_current n hn)) p)
theorem relative_jets (t:ℂ)(ht:|t.im|<1)(n:ℕ)(hn:0<n)(v:E n)(hv:Relative v)(p:ℕ):
    iteratedDeriv p (fun s:ℝ=>reducedRaw s t v)=fun s=>(-(1/2):ℂ)^p*reducedRaw s t ((relativeM n)^p*v):=by
  induction p with
  | zero=>funext s;simp
  | succ p ih=>
    rw [iteratedDeriv_succ,ih];funext s
    rw [((relative_deriv s t ht n hn ((relativeM n)^p*v) (relative_mul _ _ (relative_powers n hn p) hv)).const_mul ((-(1/2):ℂ)^p)).deriv]
    rw [pow_succ' (relativeM n),mul_assoc (relativeM n)];ring
theorem connected_factor (d:ℝ)(t:ℂ)(ht:|t.im|<1)(n:ℕ)(hn:0<n)(v:E n)(hv:Relative v):
    raw d t (M n*v)=raw d t (relativeM n*v)+(tanh (d/2):ℝ)*raw d t v:=by
  have e:M n=relativeM n+CM n:=by unfold relativeM;abel
  rw [e,add_mul,←M2ComplexReduction.rawL_apply d t ht,map_add,M2ComplexReduction.rawL_apply,M2ComplexReduction.rawL_apply,cm_inserted d t hn v hv]
#print axioms relative_jets

end
end AdS4CFT3.M2RelativeFlavor
