import AdS4CFT3.M2GasLoopAlgebra
import Mathlib.MeasureTheory.Integral.Pi
/-! # Rigorous Schwinger–Dyson integration for bounded hyperbolic polynomial insertions -/
namespace AdS4CFT3.M2GasLoopIBP
noncomputable section
open Finset MeasureTheory Real M2RankThreeMeasure M2GasLoopAlgebra MvPolynomial
open scoped BigOperators
variable {n:ℕ}
abbrev Cb (n:ℕ):=BoundedContinuousFunction (Cfg n) ℝ
lemma dt (x:ℝ):HasDerivAt tanh (S x^2) x:=by
  rw [show tanh=(fun u=>sinh u/cosh u) from funext tanh_eq_sinh_div_cosh]
  convert (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne' using 1
  unfold S;field_simp [(cosh_pos x).ne'];linear_combination -(cosh_sq_sub_sinh_sq x)
lemma ds (x:ℝ):HasDerivAt S (-(tanh x)*S x) x:=by
  unfold S;rw [tanh_eq_sinh_div_cosh];convert (hasDerivAt_cosh x).inv (cosh_pos x).ne' using 1 <;>ring
lemma scalar_int:Integrable S:=by
  have h:=major_int.comp_mul_left' (by norm_num:(2:ℝ)≠0)
  exact h.congr (.of_forall fun x=>by simp)
def weight (z:Cfg n):ℝ:=∏j,S (z j)
lemma weight_int:Integrable (weight (n:=n)):=Integrable.fin_nat_prod (fun _=>scalar_int)
lemma weight_pos (z:Cfg n):0<weight z:=Finset.prod_pos fun _ _=>(Sb _).1
lemma weight_cont:Continuous (weight (n:=n)):=by unfold weight;fun_prop (disch:=exact cont_S)
lemma weighted_int (f:Cb n):Integrable (fun z=>weight z*f z):=by
  apply (weight_int (n:=n)).mul_const ‖f‖ |>.mono' (weight_cont.mul f.continuous).aestronglyMeasurable
  exact .of_forall fun z=>by change ‖weight z*f z‖≤weight z*‖f‖;rw [norm_mul,Real.norm_of_nonneg (weight_pos z).le];exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (weight_pos z).le
lemma weight_slice (i:Fin n) (z:Cfg n) (t:ℝ):
    weight (Function.update z i t)=S t*∏j∈univ.erase i,S (z j):=by
  unfold weight
  calc _=S t*(∏j∈univ.erase i,S (Function.update z i t j)):=by rw [←Finset.mul_prod_erase _ _ (mem_univ i),Function.update_self]
       _=_:=by apply congrArg (S t*·);apply prod_congr rfl;intro j hj;rw [Function.update_of_ne (mem_erase.mp hj).1]
lemma dweight (i:Fin n) (z:Cfg n) (r:ℝ):
  HasDerivAt (fun t=>weight (Function.update z i t)) (-(tanh r)*weight (Function.update z i r)) r:=by
  simp_rw [weight_slice];convert (ds r).mul_const (∏j∈univ.erase i,S (z j)) using 1 <;>ring
/-- Rigorous coordinate integration by parts, including the improper boundaries and
all Fubini conditions, for a finite-dimensional real configuration. -/
theorem coordinate_zero (i:Fin n) (F D:Cfg n→ℝ) (hF:Integrable F) (hD:Integrable D)
    (h:∀z:Cfg n,∀r:ℝ,HasDerivAt (fun t=>F (Function.update z i t)) (D (Function.update z i r)) r):
    (∫z:Cfg n,D z)=0:=by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i
    have hp:=MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i)
    have fi:=hp.integrable_comp_of_integrable hF
    have di:=hp.integrable_comp_of_integrable hD
    rw [←hp.integral_comp' D]
    change (∫p:ℝ×Cfg n,(D ∘ e.symm) p ∂((volume:Measure ℝ).prod volume))=_
    rw [integral_prod_symm _ di];apply integral_eq_zero_of_ae
    filter_upwards [fi.prod_left_ae,di.prod_left_ae] with x f d
    apply integral_eq_zero_of_hasDerivAt_of_integrable _ d f
    intro r
    have hh:=h (i.insertNth 0 x) r
    simp_rw [Fin.update_insertNth] at hh;exact hh
def tb (i:Fin n):Cb n:=BoundedContinuousFunction.ofNormedAddCommGroup (fun z=>tanh (z i))
  (M2OddGapFourier.tanh_cont.comp (continuous_apply i)) 1 (fun z=>M2OddGapFourier.bounded_tanh _)
theorem weighted_zero (i:Fin n) (F D:Cb n)
  (h:∀z:Cfg n,∀r:ℝ,HasDerivAt (fun t=>F (Function.update z i t)) (D (Function.update z i r)) r):
    (∫z:Cfg n,weight z*(D z-tanh (z i)*F z))=0:=by
  apply coordinate_zero i (fun z=>weight z*F z) _ (weighted_int F) (weighted_int (D-tb i*F))
  intro z r;have hf:=(dweight i z r).mul (h z r)
  change HasDerivAt _ (weight (Function.update z i r)*(D (Function.update z i r)-tanh ((Function.update z i r) i)*F (Function.update z i r))) r
  rw [Function.update_self];convert hf using 1 <;>ring
abbrev Slot (n:ℕ):=Fin n⊕(Fin n×Fin n)
abbrev Pol (n:ℕ):=MvPolynomial (Slot n) ℝ
def eb (a b:Fin n):Cb n:=BoundedContinuousFunction.ofNormedAddCommGroup (fun z=>tij z a b)
  (M2OddGapFourier.tanh_cont.comp ((continuous_apply a).sub (continuous_apply b))) 1 (fun z=>M2OddGapFourier.bounded_tanh _)
def vars:Slot n→Cb n
| .inl i=>tb i
| .inr (a,b)=>eb a b
def quant:Pol n→ₐ[ℝ]Cb n:=aeval vars
def atPoint (z:Cfg n):Pol n→ₐ[ℝ]ℝ:=aeval (fun a=>vars a z)
lemma point (P:Pol n) (z:Cfg n):(quant P) z=atPoint z P:=by
  induction P using MvPolynomial.induction_on with
  | C r=>simp [quant,atPoint]
  | add a b ha hb=>simp only [map_add,BoundedContinuousFunction.add_apply,ha,hb]
  | mul_X a j ha=>simp only [map_mul,BoundedContinuousFunction.mul_apply,ha];congr 1;simp [quant,atPoint]
def d (i j:Fin n):ℝ:=if i=j then 1 else 0
def orient (i:Fin n):Slot n→ℝ
| .inl j=>d i j | .inr (a,b)=>d i a-d i b
def shift (i:Fin n):Derivation ℝ (Pol n) (Pol n):=MvPolynomial.mkDerivation ℝ (fun a=>C (orient i a)*(1-X a^2))
lemma shiftX (i:Fin n) (a:Slot n):shift i (X a)=C (orient i a)*(1-X a^2):=MvPolynomial.mkDerivation_X _ _ _
lemma coordinate (i j:Fin n) (z:Cfg n) (r:ℝ):
    HasDerivAt (fun v=>Function.update z i v j) (d i j) r:=by
  by_cases he:i=j
  · subst j;simp only [d,if_true,Function.update_self];exact hasDerivAt_id r
  · simp only [d,if_neg he,Function.update_of_ne (Ne.symm he)];exact hasDerivAt_const _ _
lemma deriv_var (i:Fin n) (a:Slot n) (z:Cfg n) (r:ℝ):
    HasDerivAt (fun v=>vars a (Function.update z i v))
      (atPoint (Function.update z i r) (shift i (X a))) r:=by
  rw [shiftX];simp only [atPoint,map_mul,aeval_C,map_sub,map_one,map_pow,aeval_X]
  cases a with
  | inl j=>
    change HasDerivAt (fun v=>tanh (Function.update z i v j)) (d i j*(1-tanh (Function.update z i r j)^2)) r
    convert (dt _).comp r (coordinate i j z r) using 1 <;>first | rfl | rw [M2OrderedWickProgram.sech_sq]; ring
  | inr ab=>
    rcases ab with ⟨a,b⟩
    change HasDerivAt (fun v=>tanh (Function.update z i v a-Function.update z i v b)) ((d i a-d i b)*(1-tanh (Function.update z i r a-Function.update z i r b)^2)) r
    convert (dt _).comp r ((coordinate i a z r).sub (coordinate i b z r)) using 1 <;>first | rfl | rw [M2OrderedWickProgram.sech_sq];simp only [Pi.sub_apply] <;> ring
theorem deriv_eval (i:Fin n) (P:Pol n) (z:Cfg n) (r:ℝ):
    HasDerivAt (fun v=>atPoint (Function.update z i v) P) (atPoint (Function.update z i r) (shift i P)) r:=by
  induction P using MvPolynomial.induction_on with
  | C a=>
    change HasDerivAt _ (atPoint _ (shift i (algebraMap ℝ (Pol n) a))) r
    rw [Derivation.map_algebraMap,map_zero];simpa [atPoint] using hasDerivAt_const r a
  | add a b ha hb=>convert ha.add hb using 1 <;>simp [map_add,Pi.add_apply] <;>rfl
  | mul_X a j ha=>
    have hh:=ha.mul (deriv_var i j z r)
    convert hh using 1 <;>simp only [atPoint,map_mul,Pi.mul_apply,Derivation.leibniz,map_add,smul_eq_mul,aeval_X] <;>first | rfl | ring
/-- Arbitrary polynomial insertion: differentiating the determinant and the bounded flow
hereafter requires no additional tail or Fubini assumptions. -/
theorem polynomial_ibp (i:Fin n) (P:Pol n):
  (∫z:Cfg n,weight z*(atPoint z (shift i P)-tanh (z i)*atPoint z P))=0:=by
  simp_rw [←point];apply weighted_zero;intro z r;simp_rw [point];exact deriv_eval _ _ _ _
#print axioms coordinate_zero
#print axioms polynomial_ibp

end
end AdS4CFT3.M2GasLoopIBP
