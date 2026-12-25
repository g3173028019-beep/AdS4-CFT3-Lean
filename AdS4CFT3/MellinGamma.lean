import AdS4CFT3.MellinNormalization
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
/-! # Analytic master on the physical crossed-channel Mellin contour
Identity on the connected half-plane extends the real Euler computation;
no Gamma-ratio formula at complex t is postulated. -/
namespace AdS4CFT3.MellinGamma
open Real Filter Set MellinScalarTower MellinPole MellinSpin
open scoped Topology
noncomputable section

def master (s:ℂ):= -(sqrt π:ℂ)/2*Complex.Gamma ((1-s)/2)/Complex.Gamma (1-s/2)
lemma agree {s:ℝ} (hs:s<1):F (s:ℂ)=master s:=by
  rw [closed hs,master]
  rw [show (1-(s:ℂ))/2=(((1-s)/2:ℝ):ℂ) by push_cast;rfl,show 1-(s:ℂ)/2=((1-s/2:ℝ):ℂ) by push_cast;rfl,
    Complex.Gamma_ofReal,Complex.Gamma_ofReal];push_cast;rfl

theorem complex {s:ℂ} (hs:s.re<1):F s=master s:=by
  let U:Set ℂ:={z|z.re<1}
  have ho:IsOpen U:=isOpen_lt Complex.continuous_re continuous_const
  have hf:AnalyticOnNhd ℂ F U:=by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    apply (F_holomorphic ?_).differentiableWithinAt
    intro m e;change z.re<1 at hz
    rw [e,Complex.ofReal_re,pole] at hz;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hg:AnalyticOnNhd ℂ master U:=by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz;change z.re<1 at hz
    have h1:0<((1-z)/2).re:=by norm_num [Complex.div_re,Complex.sub_re] <;>linarith
    have h2:0<(1-z/2).re:=by norm_num [Complex.div_re,Complex.sub_re] <;>linarith
    have hN:= (Complex.hasDerivAt_Gamma_of_re_pos h1).differentiableAt.comp z (show DifferentiableAt ℂ (fun x:ℂ=>(1-x)/2) z by fun_prop)
    have hD:= (Complex.hasDerivAt_Gamma_of_re_pos h2).differentiableAt.comp z (show DifferentiableAt ℂ (fun x:ℂ=>1-x/2) z by fun_prop)
    exact ((hN.const_mul _).div hD (Complex.Gamma_ne_zero_of_re_pos h2)).differentiableWithinAt
  have he: (0:ℂ)∈closure ({z:ℂ|F z=master z} \ {0}):=by
    have t:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[<] 0) (𝓝 0):=by
      have q:Tendsto Complex.ofReal (𝓝[<] (0:ℝ)) (𝓝 ((0:ℝ):ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [Complex.ofReal_zero] at q;exact q
    apply mem_closure_of_tendsto t
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h:x<0:=hx
    exact ⟨agree (by linarith),by simpa using h.ne⟩
  exact hf.eqOn_of_preconnected_of_mem_closure hg (convex_halfSpace_re_lt 1).isPreconnected (by norm_num [U]) he hs
#print axioms complex
end
end AdS4CFT3.MellinGamma
