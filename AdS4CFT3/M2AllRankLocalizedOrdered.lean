import AdS4CFT3.M2AllRankFreeCenterCovariance
/-! # Absolutely integrable protected multitraces and center-source factorization
Finite color and Wick sums with any fixed complex polarizations are
bounded continuous probes of the genuine localized N-particle Fermi
minor. The equality after integration retains its 1/N! Weyl factor
and the original real-FI oscillatory center source. No positivity of a
general inserted complex kernel, or of its pointwise FI weight, is used. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset M2FIRankTwo.Ordered MassGas Oscillatory QuantumGas MeasureTheory
variable {N r n:ℕ}
structure Tame (F:Vec N→ℂ):Prop where
  cont:Continuous F
  bound:∃B:ℝ,0≤B∧∀x,‖F x‖≤B

theorem tame_const (z:ℂ):Tame (fun _:Vec N=>z):=⟨continuous_const,‖z‖,norm_nonneg _,fun _=>le_rfl⟩

theorem Tame.add {F G:Vec N→ℂ}(f:Tame F)(g:Tame G):Tame (fun x=>F x+G x):=by
  obtain ⟨a,ha,l⟩:=f.bound;obtain ⟨b,hb,r⟩:=g.bound
  exact ⟨f.cont.add g.cont,a+b,add_nonneg ha hb,fun x=>(norm_add_le _ _).trans (add_le_add (l x) (r x))⟩

theorem Tame.mul {F G:Vec N→ℂ}(f:Tame F)(g:Tame G):Tame (fun x=>F x*G x):=by
  obtain ⟨a,ha,l⟩:=f.bound;obtain ⟨b,hb,r⟩:=g.bound
  refine ⟨f.cont.mul g.cont,a*b,mul_nonneg ha hb,fun x=>?_⟩
  rw [norm_mul];exact mul_le_mul (l x) (r x) (norm_nonneg _) ha

theorem Tame.power {F:Vec N→ℂ}(f:Tame F)(m:ℕ):Tame (fun x=>(F x)^m):=by
  induction m with
  | zero=>simpa only [pow_zero] using (tame_const (N:=N) 1)
  | succ m ih=>simpa only [pow_succ] using ih.mul f

theorem Tame.exponential {F:Vec N→ℂ}(f:Tame F):Tame (fun x=>Complex.exp (F x)):=by
  obtain ⟨b,hb,h⟩:=f.bound
  exact ⟨Complex.continuous_exp.comp f.cont,Real.exp b,(Real.exp_pos _).le,
    fun x=>(Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (h x))⟩

theorem tame_sum {I:Type*}(S:Finset I)(F:I→Vec N→ℂ)(b:∀i∈S,Tame (F i)):
    Tame (fun x=>∑i∈S,F i x):=by
  induction S using Finset.induction_on with
  | empty=>simpa using (tame_const (N:=N) 0)
  | insert a S h ih=>
    simp_rw [Finset.sum_insert h]
    exact (b a (mem_insert_self _ _)).add (ih (fun i hi=>b i (mem_insert_of_mem hi)))

theorem tame_prod {I:Type*}(S:Finset I)(F:I→Vec N→ℂ)(b:∀i∈S,Tame (F i)):
    Tame (fun x=>∏i∈S,F i x):=by
  induction S using Finset.induction_on with
  | empty=>simpa using (tame_const (N:=N) 1)
  | insert a S h ih=>
    simp_rw [Finset.prod_insert h]
    exact (b a (mem_insert_self _ _)).mul (ih (fun i hi=>b i (mem_insert_of_mem hi)))

theorem forward_bounded (i j:Fin N):Tame (fun x:Vec N=>(forward x i j:ℂ)):=by
  constructor
  · have ct:Continuous Real.tanh:=continuous_iff_continuousAt.mpr (fun t=>(M2FIRankTwo.tanh_gap_deriv t).continuousAt)
    exact Complex.continuous_ofReal.comp (continuous_const.add (ct.comp (((continuous_apply i).sub (continuous_apply j)).div_const 2)))
  · refine ⟨2,by norm_num,fun x=>?_⟩
    rw [Complex.norm_real,Real.norm_eq_abs]
    unfold forward
    have a:=Real.neg_one_lt_tanh ((x i-x j)/2);have b:=Real.tanh_lt_one ((x i-x j)/2)
    rw [abs_of_nonneg (by linarith)];linarith

theorem kernel_bounded (y:Fin r→Spinor)(s t:Fin r)(i j:Fin N):
    Tame (fun x:Vec N=>kernel x y s t i j):=by
  unfold kernel;split_ifs
  · exact (tame_const _).mul (forward_bounded _ _)
  · exact (tame_const _).mul (forward_bounded _ _)
  · exact tame_const _

theorem wick_probe_tame (S:TraceNetwork r n)(y:Fin r→Spinor):Tame (fun x:Vec N=>fullOrdered x S y):=by
  apply tame_sum;intro m _
  apply tame_sum;intro u _
  by_cases ok:validColors S m u
  · simp only [ok,ite_true,topologicalGraph];apply tame_prod;intro i _;exact kernel_bounded _ _ _ _ _
  · simp only [ok,ite_false];exact tame_const _

theorem trace_source_tame (y:Fin r→Spinor)(s t:Fin r)(A B:ColorMatrix N):
    Tame (fun x:Vec N=>matrixPair x y s t A B):=by
  apply tame_sum;intro i _;apply tame_sum;intro j _
  exact (tame_const _).mul (kernel_bounded _ _ _ _ _)

def gasWeight (ζ:ℝ)(x:Vec N):ℂ:=twist (-ζ) x*(minor 1 x:ℂ)
def unnormalized (ζ:ℝ)(F:Vec N→ℂ):ℂ:=(N.factorial:ℂ)⁻¹*∫x:Vec N,gasWeight ζ x*F x
def normalized (ζ:ℝ)(F:Vec N→ℂ):ℂ:=unnormalized ζ F/partition 1 N (2*ζ)

theorem absolute_convergence (ζ:ℝ){F:Vec N→ℂ}(f:Tame F):Integrable (fun x=>gasWeight ζ x*F x):=by
  obtain ⟨b,hb,h⟩:=f.bound
  have c:Continuous (fun x:Vec N=>gasWeight ζ x*F x):=
    ((twist_cont _).mul (Complex.continuous_ofReal.comp (continuous_minor (k:=1) (by decide)))).mul f.cont
  apply ((minor_integrable (k:=1) (by decide)).mul_const b).mono' c.aestronglyMeasurable
  apply Filter.Eventually.of_forall;intro x
  simp only [gasWeight,norm_mul,twist_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (minor_bounds (k:=1) (by decide) x).1]
  exact mul_le_mul_of_nonneg_left (h x) (minor_bounds (k:=1) (by decide) x).1

theorem unnormalized_vacuum (ζ:ℝ):unnormalized ζ (fun _:Vec N=>(1:ℂ))=partition 1 N (2*ζ):=by
  simp only [unnormalized,gasWeight,partition,show -(2*ζ)/2= -ζ by ring,mul_one]

theorem factored_readout (ζ:ℝ)(a:ℂ)(F:Vec N→ℂ):
    normalized ζ (fun x=>a*F x)=a*normalized ζ F:=by
  have e(x:Vec N):gasWeight ζ x*(a*F x)=a*(gasWeight ζ x*F x):=by ring
  simp only [normalized,unnormalized,e,integral_const_mul];ring

theorem full_network_integrable (ζ:ℝ)(φ:Fin r→ℝ)(S:TraceNetwork r n)(y:Fin r→Spinor):
    Integrable (fun x:Vec N=>gasWeight ζ x*fullCharged x φ S y):=by
  simp_rw [all_closed_transport_drops];exact absolute_convergence ζ (wick_probe_tame S y)

theorem actual_angular_independence (ζ:ℝ)(φ ψ:Fin r→ℝ)(S:TraceNetwork r n)(y:Fin r→Spinor):
    normalized ζ (fun x:Vec N=>fullCharged x φ S y)=normalized ζ (fun x:Vec N=>fullCharged x ψ S y):=by
  simp only [all_closed_transport_drops]

variable {I:Type*}[Fintype I]
theorem exponent_tame (y:Fin r→Spinor)(site:I→Fin r)(A:I→ColorMatrix N)(z:I→ℂ):
    Tame (fun x:Vec N=>gaussianExponent x y site A z):=by
  unfold gaussianExponent;simp only [div_eq_mul_inv]
  apply Tame.mul _ (tame_const _);apply tame_sum;intro i _;apply tame_sum;intro j _
  exact (tame_const _).mul (trace_source_tame _ _ _ _ _)

theorem actual_gaussian_center (h:0<N)(ζ:ℝ)(y:Fin r→Spinor)(site:I→Fin r)(A:I→ColorMatrix N)(z:I→ℂ):
    normalized ζ (fun x=>Complex.exp (gaussianExponent x y site A z))=
    Complex.exp (freeExponent y site A z)*normalized ζ
      (fun x=>Complex.exp (gaussianExponent x y site (fun i=>traceless (A i)) z)):=by
  rw [show (fun x:Vec N=>Complex.exp (gaussianExponent x y site A z))=
    (fun x:Vec N=>Complex.exp (freeExponent y site A z)*Complex.exp (gaussianExponent x y site (fun i=>traceless (A i)) z)) from
      funext (fun x=>exact_generating_factorization h x y site A z)]
  exact factored_readout _ _ _

#print axioms full_network_integrable
#print axioms actual_angular_independence
#print axioms actual_gaussian_center
end AdS4CFT3.M2AllRankOrdered
