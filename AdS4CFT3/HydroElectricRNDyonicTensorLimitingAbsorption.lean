import AdS4CFT3.HydroElectricRNDyonicTensorHolomorphicStress
import AdS4CFT3.ThermalHairJostClosedSlab
/-!
# Boundary values of the physical shear Green function

The outgoing optical phase can oscillate at the horizon for real ω, so
holomorphy above the real axis does not by itself give a boundary value.
Use the separately established closed-slab Jost continuity, together
with the uniform full-exterior Dirichlet and normalizable-coefficient
errors *on the closed frequency domain*. The physical retarded stress
is then continuous up to the real axis, including zero; appending an
imaginary damping and removing it agrees with the actual real-ω solution.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open UV AdS4CFT3.Scalar.Thermal

def causalDomain:Set ℂ:={z|z.re≤0}
def causalWindow (R:ℝ):Set ℂ:={z|z.re≤0 ∧‖z‖≤R}

lemma window_nhds (z:ℂ):causalWindow (‖z‖+1)∈𝓝[causalDomain]z:=by
  have near:{w:ℂ|‖w‖<‖z‖+1}∈𝓝 z:=(isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one _)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds near] with w (W:w.re≤0) b
  exact ⟨W,b.le⟩

lemma jost_closed {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r):
    ContinuousOn (fun z=>incoming hp hot z r) causalDomain ∧
    ContinuousOn (fun z=>deriv (incoming hp hot z) r) causalDomain:=by
  have maps:MapsTo (fun z:ℂ=> -z) causalDomain Jost.retardedDomain:=fun z Z=>
    show 0≤(-z).re by simpa using neg_nonneg.mpr Z
  exact ⟨(Jost.selected_continuous_spectrum (jost_background hp hot) 1 hr.le).comp continuous_neg.continuousOn maps,
    (Jost.selected_deriv_continuous_spectrum (jost_background hp hot) 1 hr).comp continuous_neg.continuousOn maps⟩

theorem closed_source_continuous {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    ContinuousOn (infinitySource hp hot) causalDomain:=by
  intro z Z;let R:=‖z‖+1
  have sub:causalWindow R⊆causalDomain:=fun _ X=>X.1
  have base:∀ᶠr:ℝ in atTop,ContinuousOn (fun w=>incoming hp hot w r) (causalWindow R):=
    (eventually_gt_atTop h).mono (fun r hr=>(jost_closed hp hot hr).1.mono sub)
  have C:ContinuousOn (infinitySource hp hot) (causalWindow R):=(source_uniform_on hp hot R).continuousOn base.frequently
  exact (C z ⟨Z,(lt_add_one _).le⟩).mono_of_mem_nhdsWithin (window_nhds z)

lemma finite_current_closed {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r):
    ContinuousOn (fun z=>remCurrent hp hot z r) causalDomain:=by
  have d:=(jost_closed hp hot hr).2
  have W:ContinuousOn (fun z:ℂ=>weight h n b z r) causalDomain:=by unfold weight;fun_prop
  have j:ContinuousOn (fun z=>J h n b z (incoming hp hot z) r) causalDomain:=
    ((W.mul continuousOn_const).mul continuousOn_const).mul d
  have S:=closed_source_continuous hp hot
  have G:=j.sub ((continuousOn_id.mul S).mul (W.mul continuousOn_const))
  apply G.congr
  intro z Z;exact dressed_at (infinitySource hp hot z) hp (incoming_spec hp hot Z).2.2.1 hr

theorem closed_coefficient_continuous {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    ContinuousOn (stressCoefficient hp hot) causalDomain:=by
  intro z Z;let R:=‖z‖+1
  have r0:0≤R:=by dsimp [R];positivity
  have sub:causalWindow R⊆causalDomain:=fun _ X=>X.1
  have U:=bounded_current_power hp hot (W:=causalWindow R) r0 (fun _ X=>X.2) (fun _ X=>X.1)
  obtain ⟨M,m,B⟩:=U
  have p:Tendsto (fun r:ℝ=>r^(-(1/2:ℝ))) atTop (𝓝 0):=tendsto_rpow_neg_atTop (by norm_num)
  have l:=p.const_mul M;rw [mul_zero] at l
  have unif:TendstoUniformlyOn (fun r z=>remCurrent hp hot z r) (stressCoefficient hp hot) atTop (causalWindow R):=by
    rw [Metric.tendstoUniformlyOn_iff];intro e ep
    filter_upwards [B,l.eventually_lt_const ep] with r A b;intro u X
    rw [dist_eq_norm,norm_sub_rev];exact (A u X).trans_lt b
  have f:∀ᶠr:ℝ in atTop,ContinuousOn (fun w=>remCurrent hp hot w r) (causalWindow R):=
    (eventually_gt_atTop h).mono (fun r hr=>(finite_current_closed hp hot hr).mono sub)
  exact (unif.continuousOn f.frequently z ⟨Z,(lt_add_one _).le⟩).mono_of_mem_nhdsWithin (window_nhds z)

theorem closed_green_continuous {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    ContinuousOn (green hp hot) causalDomain:=by
  have s:=closed_source_continuous hp hot
  exact ((closed_coefficient_continuous hp hot).add ((continuousOn_id.pow 3).mul s)).div s (fun _ Z=>infinity_source_ne hp hot Z)

theorem limiting_absorption {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (w:ℝ):
    Tendsto (fun ε:ℝ=>green hp hot (axis w-(ε:ℂ))) (𝓝[>](0:ℝ)) (𝓝 (green hp hot (axis w))):=by
  have v:axis w∈causalDomain:=by simp [causalDomain,axis,Complex.mul_re]
  apply (closed_green_continuous hp hot (axis w) v).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have q:=Complex.continuous_ofReal.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    simpa only [Complex.ofReal_zero,sub_zero] using q.const_sub (axis w)
  · filter_upwards [self_mem_nhdsWithin] with ε (E:0<ε)
    show (axis w-(ε:ℂ)).re≤0
    simp only [axis,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_sub];exact neg_nonpos.mpr E.le

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
