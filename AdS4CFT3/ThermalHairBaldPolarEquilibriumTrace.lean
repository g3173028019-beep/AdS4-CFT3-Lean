import AdS4CFT3.ThermalHairBaldPolarStaticAdapter
import AdS4CFT3.ThermalHairBaldPolarFundamentalMode
import AdS4CFT3.ThermalHairPolarSpectralEndTransfers

/-!
# Full equilibrium metric trace of the undivided vacuum response

Read the actual lapse, spatial-volume and shift coefficients at z=0
from the regular static master and its *derived* first normal tail.
The spatial source is proportional to the asymptotic normal momentum,
not the boundary value of the scalar master. The shear and pressure
therefore involve the reciprocal Neumann-to-Dirichlet ratio.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
open Set Filter Complex
open scoped Topology

def metricDrive (lam B : ℂ):=2*B/(lam+2)
def staticShear (lam A : ℂ):=2*lam*A/(lam+2)

theorem complete_trace {lam A B : ℂ} {u p : ℝ→ℂ} (P : Propagates lam 0 u p)
    (U : Tendsto u atTop (𝓝 A)) (N : Tendsto p atTop (𝓝 B)) :
    MetricTrace 0 (reconstruct lam 0 u p) (metricDrive lam B) (staticShear lam A) 0 :=by
  let w:=reconstruct lam 0 u p
  have pn:=static_normal_correction P U N
  have H:Tendsto (fun r : ℝ=>(r:ℂ)*w r 0) atTop (𝓝 (staticShear lam A)):=by
    apply (show Tendsto (fun r : ℝ=>(2*lam*u r-4*(p r*((r:ℂ)^2/f r)*(r:ℂ)⁻¹))/(lam+2)) atTop (𝓝 (staticShear lam A)) by
      simpa [staticShear] using ((U.const_mul (2*lam)).sub (((N.mul ratio_boundary).mul inverse_radius).const_mul 4)).div_const (lam+2)).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r er
    dsimp [w,reconstruct,decode,hCoeff,pack];field_simp [nonzero_radius er,speed_nonzero er] <;> ring
  have C:Tendsto (fun r : ℝ=>(r:ℂ)*(w r 2-metricDrive lam B)) atTop (𝓝 (-staticShear lam A/2)):=by
    have t:=((pn.const_mul 2).add (U.const_mul lam)).div_const (lam+2)
    rw [show (2* -(lam*A)+lam*A)/(lam+2)= -(staticShear lam A)/2 by dsimp [staticShear];ring] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r er
    dsimp [w,reconstruct,decode,pack,metricDrive];field_simp [nonzero_radius er] <;> ring
  apply Window.physical_metric_trace H
  · have s:=C.add (H.div_const 2)
    rw [show -(staticShear lam A)/2+staticShear lam A/2=0 by ring] at s
    exact s.congr' (Eventually.of_forall (fun r=>by ring))
  · have j (r : ℝ):w r 1=0:=by simp [w,reconstruct,decode,pack]
    simpa only [j,mul_zero,zero_mul,sub_zero] using (tendsto_const_nhds (f:=atTop) (x:=(0:ℂ)))

theorem actual_zero_metric {lam : ℝ} (lp : 0<lam) (γ : ℂ) (M : ℝ→ℂ) :
    Equations lam γ M (Euler.metric lam 0) ∧
    MetricTrace 0 (Euler.metric lam 0) (metricDrive lam (-(Euler.BUV lam 0))) (staticShear lam (Euler.AUV lam 0)) 0 :=by
  have z:(0:ℝ)≤(0:ℂ).re:=by norm_num
  have P:=Euler.actual_propagates lp z
  obtain ⟨A,B⟩:=Euler.physical_master_traces lp z
  exact ⟨inverse_static (by exact_mod_cast (show lam+2≠0 by linarith)) P γ M,complete_trace P A B⟩

theorem equilibrium_coefficients {lam : ℝ} (lp : 0<lam) :
    let m:=metricDrive lam (-Euler.BUV lam 0);let h:=staticShear lam (Euler.AUV lam 0)
    m≠0 ∧ (h/2)/m=(lam:ℂ)/4*Euler.ratio lam 0 ∧
    metricPressure lam 0 h 0/m=(lam:ℂ)*((lam:ℂ)+2)/8*Euler.ratio lam 0 :=by
  dsimp only
  obtain ⟨_,n,t⟩:=Euler.exact_UV_ratio lp (show 0≤(0:ℂ).re by norm_num)
  have ln:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  have q:Euler.AUV lam 0= -Euler.ratio lam 0/2*Euler.BUV lam 0:=(div_eq_iff n).mp t
  have mn:metricDrive lam (-(Euler.BUV lam 0))≠0:=div_ne_zero (mul_ne_zero (by norm_num) (neg_ne_zero.mpr n)) ln
  refine ⟨mn,?_,?_⟩ <;> rw [q] <;> dsimp [metricPressure,metricDrive,staticShear] <;> field_simp [n,ln] <;> ring

#print axioms actual_zero_metric
#print axioms equilibrium_coefficients
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
