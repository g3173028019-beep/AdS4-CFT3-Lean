import AdS4CFT3.ThermalHairTensorModuliOrdered
import AdS4CFT3.ThermalHairTensorModuliDriven
import AdS4CFT3.ThermalHairTensorModuliKubo
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Driven metric, canonical transport, and its actual compact saddle

The frequency derivative is within the closed physical half-plane.
No holomorphic continuation across the imaginary axis is assumed.
On normalizing a chosen compact TT section, the slope R² is per unit
canonical bulk kinetic prefactor, not automatically the viscosity of
a translation-invariant planar fluid.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open Set Filter
open scoped Topology
variable {R k D0 : ℝ} {D S τ : ℝ→ℝ}

theorem origin_value (G : Shear.ArealData R k D0 D S τ) : susceptibility G 0=0 := by
  simp [susceptibility,response,source]

theorem retarded_origin_derivative (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S)
    (pos : ∀ r,R<r → 0≤D r) :
    HasDerivWithinAt (susceptibility G) ((R:ℂ)^2) Jost.retardedDomain 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have d:Jost.retardedDomain\{(0:ℂ)}=puncturedRetarded:=by ext z;simp [puncturedRetarded]
  rw [d]
  apply (canonical_kubo G U pos).congr'
  filter_upwards with z
  simp [slope_def_field,origin_value]

def oscillatory (ω : ℝ) := (ω:ℂ)*Complex.I

lemma real_freq_filter : Tendsto oscillatory (𝓝[≠](0:ℝ)) (𝓝[puncturedRetarded](0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have d:Continuous oscillatory:=by unfold oscillatory;fun_prop
    simpa [oscillatory] using d.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ) (a:=0))
  · filter_upwards [self_mem_nhdsWithin] with w n
    change w≠0 at n
    exact ⟨by simp [Jost.retardedDomain,oscillatory],mul_ne_zero (Complex.ofReal_ne_zero.mpr n) Complex.I_ne_zero⟩

theorem spectral_slope (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S)
    (pos : ∀ r,R<r → 0≤D r) :
    Tendsto (fun ω : ℝ=>(susceptibility G (oscillatory ω)).im/ω) (𝓝[≠]0) (𝓝 (R^2)) := by
  have t:=(metric_drive_threshold G U pos).comp real_freq_filter
  have norm:=Complex.continuous_normSq.continuousAt.tendsto.comp t
  have b:=(tendsto_const_nhds (x:=R^2)).div norm (show Complex.normSq 1≠0 by simp)
  simp only [map_one,div_one] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with ω n
  change ω≠0 at n
  have zr:(oscillatory ω).re=0:=by simp [oscillatory]
  have zi:(oscillatory ω).im=ω:=by simp [oscillatory]
  have ni:(oscillatory ω).im≠0:=by rw [zi];exact n
  change R^2/Complex.normSq (source G (oscillatory ω))=(susceptibility G (oscillatory ω)).im/ω
  rw [canonical_absorption G U pos zr ni,zi]
  by_cases s:Complex.normSq (source G (oscillatory ω))=0
  · simp [s]
  · field_simp [s,n]

end AdS4CFT3.Scalar.Thermal.TensorModuli

namespace AdS4CFT3.Scalar.Thermal
open Set Filter TensorModuli
open scoped Topology

theorem actual_ordered_compact_tensor_kubo {γ : ℝ} (coupling : γ≠0) (g : ℝ)
    {Γ : Type*} {T : Γ→HorizonVector.DeckMap} {F : HorizonVector.Form} (M : Mode T F) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,
      let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let f:=qThermalHessianF g γ a
      let S:=qArealSpeed D f;let τ:=qArealTortoise R D f;let Φ:=qThermalHessianPhi g γ a
      ∃ χ : ℂ→ℂ,QCompactModuli F g γ R D S τ Φ χ ∧ χ 0=0 ∧
        ContinuousOn χ Jost.retardedDomain ∧ HasDerivWithinAt χ ((R:ℂ)^2) Jost.retardedDomain 0 ∧
        Tendsto (fun ω : ℝ=>(χ (oscillatory ω)).im/ω) (𝓝[≠]0) (𝓝 (R^2)) ∧
        ∀ (z j : ℂ),0≤z.re → z≠0 → ∃ h : ℝ→ℂ,Dirichlet R S τ z j h ∧
          Tendsto (fun r=>momentum S h r-z^2*(Shear.height R S r:ℂ)*j) atTop (𝓝 (χ z*j)) ∧
          ∀ h' : ℝ→ℂ,Dirichlet R S τ z j h' → EqOn h' h (Ioi R) := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_ordered_shear_geometry g γ),
    actual_ordered_shear_AdS_end coupling g,
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_polar_background g γ)] with a G U A
  dsimp only
  have pos:=fun (r : ℝ) (e : qTR g γ a<r)=>(A.lapse r e).le
  have zero:=retarded_origin_derivative G U pos
  refine ⟨susceptibility G,?_,origin_value G,?_,zero,spectral_slope G U pos,fun z j p n=>driven_metric G U pos p n j⟩
  · refine ⟨fun r e=>original_pressure A e,?_,fun z p=>tensor_holomorphic G U pos p,
      fun z p n=>boundary_continuous G U pos p n,constant_is_static _ _ _,M.nonzero_boundary_metric,?_⟩
    · intro z p n
      obtain ⟨W,j,u,f⟩:=tensor_readout G U pos p n
      refine ⟨_,_,_,W,fun r e y x i l=>compact_metric_einstein G W
        (fun t h=>(A.lapse t h).ne') M e y x i l,normalized_tip G p n,j,u,f,rfl,?_⟩
      intro h
      exact canonical_absorption G U pos h (fun v=>n (Complex.ext (by simpa using h) (by simpa using v)))
    · intro h a b W t v
      have eq:=finite_static_source G W t v
      exact ⟨eq,eq ▸ (finite_static_constant G W t).1⟩
  · intro z p
    by_cases e:z=0
    · subst z;exact zero.continuousWithinAt
    · exact boundary_continuous G U pos p e

#print axioms actual_ordered_compact_tensor_kubo

end AdS4CFT3.Scalar.Thermal
