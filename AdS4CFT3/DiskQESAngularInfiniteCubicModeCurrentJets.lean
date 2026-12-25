import AdS4CFT3.DiskQESAngularCubicModeMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Actual regularity of the infinitely mixed source current moments

The cosine radial and sine angular cubic current moments
are actual angular integrals of the true physical mixed
current. On every compact interior strip both are
continuous; the radial moment has the actual derivative
obtained by integrating the true strong radial source
derivative against the fixed physical cosine. This gives
the coefficient regularity needed by the local classical
Sturm–Liouville reconstruction, independently of global
endpoint assumptions on the correcting Fourier series.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem infinite_cubic_mode_currents_continuous_strip {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {r s d : ℝ}
    (R : 0<r) (RS : r≤s) (SD : s<d) (D : d<1):
    ContinuousOn (fun x:ℝ×ℝ=>physicalCubicRadialCurrent (infiniteClosedGraph n α j) x.1 x.2) (Icc r s ×ˢ univ) ∧
    ContinuousOn (fun x:ℝ×ℝ=>physicalCubicAngularCurrent (infiniteClosedGraph n α j) x.1 x.2) (Icc r s ×ˢ univ) := by
  let h:=infiniteClosedGraph n α j
  let Q:=Icc r s ×ˢ (univ:Set ℝ)
  have Z:∀x∈Q,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨R.trans_le X.1.1,X.1.2.trans_lt (SD.trans D)⟩
  have ⟨U,V,_⟩:=actual_infinite_first_angular_jets_continuous_on_strip H α R RS SD D
  have P:ContinuousOn (fun x:ℝ×ℝ=>radialWeight x.1) Q:=fun x X=>
    ((jacobi_radial_weight_d (Z x X)).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have W:ContinuousOn (fun x:ℝ×ℝ=>angularWeight x.1) Q:=fun x X=>
    ((jacobi_angular_weight_d (Z x X)).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have Q0:ContinuousOn (fun x:ℝ×ℝ=>quadratic x.1 (infiniteModeR n α j x.1 x.2) (infiniteModeA n α j x.1 x.2)) Q:=
    ((P.mul (U.pow 2)).add (W.mul (V.pow 2))).div_const 2
  have K:ContinuousOn (fun x:ℝ×ℝ=>cubicWeakMultiplier h x) Q:=by
    apply ((continuous_fst.continuousOn.pow 2).mul Q0).congr
    intro x X
    change cubicWeakMultiplier h (x.1,x.2)=infiniteCubicMultiplier n α j x.1 x.2
    exact (infinite_cubic_multiplier_eq H α (Z x X) x.2).symm
  have LR:ContinuousOn (fun x:ℝ×ℝ=>linearRadial h x.1 x.2) Q:=by
    apply (P.mul U).congr
    intro x X
    change radialWeight x.1*graphRadial h x.1 x.2=radialWeight x.1*infiniteModeR n α j x.1 x.2
    rw [infinite_closed_radial_eq n α j (Z x X) x.2,infinite_radial_graph_eq H α (Z x X) x.2]
  have LA:ContinuousOn (fun x:ℝ×ℝ=>linearAngular h x.1 x.2) Q:=by
    apply (W.mul V).congr
    intro x X
    change angularWeight x.1*graphAngular h x.1 x.2=angularWeight x.1*infiniteModeA n α j x.1 x.2
    rw [infinite_closed_angular_eq n α j (Z x X) x.2,infinite_angular_graph_eq H α (Z x X) x.2]
  exact ⟨K.mul LR,K.mul LA⟩

theorem compact_periodic_integral_parameter_continuous {F : ℝ→ℝ→ℝ} {r s : ℝ}
    (C : ContinuousOn (fun x:ℝ×ℝ=>F x.1 x.2) (Icc r s ×ˢ univ)):
    ContinuousOn (fun t=>∫φ in Ioc (0:ℝ) (2*π),F t φ) (Icc r s) := by
  let K:=Icc (0:ℝ) (2*π)
  let μ:=volume.restrict (Ioc (0:ℝ) (2*π))
  obtain ⟨m,M⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (C.mono (show Icc r s ×ˢK⊆Icc r s ×ˢuniv from fun x X=>⟨X.1,mem_univ _⟩))
  have Q:∀t∈Icc r s,Continuous (F t):=fun t T=>compact_joint_angle_slice
    (C.mono (show Icc t t ×ˢ univ⊆Icc r s ×ˢ univ from
      fun x X=>⟨(show x.1=t from le_antisymm X.1.2 X.1.1).symm ▸ T,X.2⟩))
  intro t T
  change Tendsto (fun x=>∫φ,F x φ ∂μ) (𝓝[Icc r s] t) (𝓝 (∫φ,F t φ ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>m)
  · filter_upwards [self_mem_nhdsWithin] with u U
    exact (Q u U).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u U
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) (2*π)) measurableSet_Ioc] with φ X
    exact M (u,φ) ⟨U,Ioc_subset_Icc_self X⟩
  · dsimp [μ];simp
  · exact ae_of_all _ fun φ=>(compact_joint_radial_slice C φ t T).tendsto

theorem infinite_cubic_angular_sine_moment_continuous_strip {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (q : ℕ) (β : ℝ) {r s d : ℝ}
    (R : 0<r) (RS : r≤s) (SD : s<d) (D : d<1):
    ContinuousOn (cubicSourceAngularSinMoment (infiniteClosedGraph n α j) q β) (Icc r s) := by
  have C:Continuous (fun x:ℝ×ℝ=>sin ((q:ℝ)*x.2+β)):=by fun_prop
  exact compact_periodic_integral_parameter_continuous
    ((infinite_cubic_mode_currents_continuous_strip H α R RS SD D).2.mul C.continuousOn)

theorem actual_infinite_cubic_radial_cos_moment_derivative {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (q : ℕ) (β : ℝ) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (cubicSourceRadialCosMoment (infiniteClosedGraph n α j) q β)
      (∫φ in Ioc (0:ℝ) (2*π),infiniteCubicSourceR n α j t φ*cos ((q:ℝ)*φ+β)) t := by
  let h:=infiniteClosedGraph n α j
  let F:=fun u φ=>physicalCubicRadialCurrent h u φ*cos ((q:ℝ)*φ+β)
  let V:=fun u φ=>infiniteCubicSourceR n α j u φ*cos ((q:ℝ)*φ+β)
  let r:=t/2
  let s:=(t+1)/2
  let d:=(t+3)/4
  let J:=Icc r s
  let K:=Icc (0:ℝ) (2*π)
  let μ:=volume.restrict (Ioc (0:ℝ) (2*π))
  have R:0<r:=by dsimp [r];linarith only [T.1]
  have RS:r≤s:=by dsimp [r,s];linarith
  have SD:s<d:=by dsimp [s,d];linarith only [T.2]
  have D:d<1:=by dsimp [d];linarith only [T.2]
  have Z:∀u∈J,u∈Ioo (0:ℝ) 1:=fun u U=>⟨R.trans_le U.1,U.2.trans_lt (SD.trans D)⟩
  have U:J∈𝓝 t:=Icc_mem_nhds (by dsimp [r];linarith only [T.1]) (by dsimp [s];linarith only [T.2])
  have T0:t∈J:=mem_of_mem_nhds U
  have U0:∀ᶠu in 𝓝 t,u∈J:=U
  have Q:Continuous (fun x:ℝ×ℝ=>cos ((q:ℝ)*x.2+β)):=by fun_prop
  have VC:ContinuousOn (fun x:ℝ×ℝ=>V x.1 x.2) (J×ˢ univ):=
    (actual_infinite_cubic_source_continuous_on_strip H α R RS SD D).1.mul Q.continuousOn
  have FC0:ContinuousOn (fun x:ℝ×ℝ=>F x.1 x.2) (J×ˢ univ):=
    (infinite_cubic_mode_currents_continuous_strip H α R RS SD D).1.mul Q.continuousOn
  obtain ⟨m,E⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (VC.mono (show J×ˢK⊆J×ˢuniv from fun x X=>⟨X.1,mem_univ _⟩))
  have Cx:Continuous (V t):=compact_joint_angle_slice (VC.mono (show Icc t t ×ˢ univ⊆J×ˢuniv from
    fun x X=>⟨(show x.1=t from le_antisymm X.1.2 X.1.1).symm ▸ T0,X.2⟩))
  have FC:∀u∈J,Continuous (F u):=fun u U=>compact_joint_angle_slice (FC0.mono (show Icc u u ×ˢ univ⊆J×ˢuniv from
    fun x X=>⟨(show x.1=u from le_antisymm X.1.2 X.1.1).symm ▸ U,X.2⟩))
  have FI:Integrable (F t) μ:=(FC t T0).continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_Icc (a:=(0:ℝ)) (b:=2*π)) |>.mono_set Ioc_subset_Icc_self
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=V) (bound:=fun _=>m) U
    (U0.mono (fun u X=>(FC u X).aestronglyMeasurable)) FI Cx.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) (2*π)) measurableSet_Ioc] with φ X
        intro u Y;exact E (u,φ) ⟨Y,Ioc_subset_Icc_self X⟩)
    (by dsimp [μ];simp)
    (ae_of_all _ fun φ u X=>(actual_infinite_cubic_radial_current_derivative H α (Z u X) φ).mul_const _)).2

#print axioms actual_infinite_cubic_radial_cos_moment_derivative
#print axioms infinite_cubic_angular_sine_moment_continuous_strip
end AdS4CFT3.DiskQES.Angular
