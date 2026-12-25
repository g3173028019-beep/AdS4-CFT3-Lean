import AdS4CFT3.RPSevenCylinderTrace
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
/-! Mellin regularization of the actual signed polynomial-mode cylinder
kernel, with the radius temporarily set to one. Subtracting its constant
term times exp(-t) gives an integrand of order t at the origin, so this
is holomorphic up to and across zero, not merely an Abel value. -/
noncomputable section
namespace AdS4CFT3.RPSevenEtaRegularization
open MeasureTheory Set Filter Asymptotics
open scoped Topology

def kernel (t:ℝ):ℝ:=(-8)*Real.exp (-(7/2:ℝ)*t)/(1+Real.exp (-t))^7
def constant :ℝ:= -1/16
def remd (t:ℝ):ℂ:=((kernel t-constant*Real.exp (-t):ℝ):ℂ)
def eta (s:ℂ):ℂ:=(constant:ℂ)+(Complex.Gamma s)⁻¹*mellin remd s

theorem series {t:ℝ} (ht:0<t):HasSum (fun d:ℕ=>(RPSevenDirac.signed 0 d:ℝ)*Real.exp (-((d:ℝ)+7/2)*t)) (kernel t):=by
  simpa [kernel] using RPSevenCylinderTrace.cylinder 1 t zero_lt_one ht

theorem kernel_smooth:Differentiable ℝ kernel:=by
  have h₁:Differentiable ℝ (fun t:ℝ=>(-8)*Real.exp (-(7/2:ℝ)*t)):=by fun_prop
  have h₂:Differentiable ℝ (fun t:ℝ=>(1+Real.exp (-t))^7):=by fun_prop
  exact h₁.div h₂ (fun _=>pow_ne_zero _ (ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))))

theorem remd_smooth:Differentiable ℝ remd:=by
  unfold remd
  exact Complex.ofRealCLM.differentiable.comp (kernel_smooth.sub ((differentiable_const constant).mul (Real.differentiable_exp.comp differentiable_neg)))

theorem bottom:remd =O[𝓝[>] (0:ℝ)] (fun t:ℝ=>t^(-(-1:ℝ))):=by
  have h:=((remd_smooth 0).isBigO_sub).mono (nhdsWithin_le_nhds (s:=Ioi 0))
  have z:remd 0=0:=by norm_num [remd,kernel,constant]
  simpa [z] using h

theorem top_bound {t:ℝ} (ht:0≤t):‖remd t‖≤9*‖Real.exp (-1*t)‖:=by
  have h₁:1≤(1+Real.exp (-t))^7:=one_le_pow₀ (by linarith [Real.exp_pos (-t)]) 
  have h₂:Real.exp (-(7/2:ℝ)*t)≤Real.exp (-t):=Real.exp_le_exp.mpr (by linarith)
  have h:|kernel t|≤8*Real.exp (-t):=by
    unfold kernel;rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤(1+Real.exp (-t))^7),abs_of_pos (Real.exp_pos _)]
    rw [show |(-8:ℝ)|=8 by norm_num]
    exact (div_le_self (by positivity) h₁).trans (by linarith)
  rw [remd,Complex.norm_real,Real.norm_eq_abs]
  have h' := abs_sub (kernel t) (constant*Real.exp (-t))
  rw [abs_mul,abs_of_pos (Real.exp_pos _)] at h'
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),neg_one_mul];norm_num [constant] at h' ⊢;linarith [Real.exp_pos (-t)]

theorem top:remd =O[atTop] (fun t:ℝ=>Real.exp (-1*t)):=isBigO_iff.mpr ⟨9,(eventually_ge_atTop 0).mono (fun _=>top_bound)⟩

theorem holomorphic {s:ℂ} (hs: -1<s.re):DifferentiableAt ℂ eta s:=by
  have hc:LocallyIntegrableOn remd (Ioi 0):=remd_smooth.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi
  exact (differentiableAt_const (constant:ℂ)).add ((Complex.differentiable_one_div_Gamma s).mul
    (mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one hc top bottom hs))

theorem at_zero:eta 0=(-1/16:ℂ):=by norm_num [eta,constant,Complex.Gamma_zero]
end AdS4CFT3.RPSevenEtaRegularization
#print axioms AdS4CFT3.RPSevenEtaRegularization.holomorphic
#print axioms AdS4CFT3.RPSevenEtaRegularization.at_zero
