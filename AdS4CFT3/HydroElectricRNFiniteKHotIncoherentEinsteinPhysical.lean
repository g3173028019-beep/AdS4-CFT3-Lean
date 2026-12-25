import AdS4CFT3.HydroElectricRNHotIsobaricDiffusionThermodynamics
import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentPolarDiffusion
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalIncoherent
/-!
# Actual radial and thermodynamic Einstein relation for the hot incoherent mode

The independently derived isobaric susceptibility of the
RN background equals the true static scaled negative-root
Robin susceptibility. The actual optical incoherent residue
is the same η=(1−γ)². Consequently σ_inc/χ_inc=D_inc
holds between genuine radial observables and independent
RN thermodynamics, rather than as a constitutive input.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HotShearHydro HomogeneousStatic HomogeneousOptical

theorem actual_hot_incoherent_static_susceptibility {ι:Type*} {l:Filter ι}
    [l.IsCountablyGenerated] {a:ℝ} (ha:0<a) (hot:a<3)
    {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)):
    Tendsto (fun i=> -(K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) 0) l
      (𝓝 (incSusceptibility a:ℂ)):=by
  have B: (0:ℂ)≠(specialScale a:ℂ):=Ne.symm (ofReal_ne_zero.mpr (specialScale_pos ha).ne')
  have T:=actual_hot_incoherent_fixed_diffusive_ray ha hot Kpos KL (ell:=0) (by simp [closedRight]) B
  have E: -(-(opticalIncoherentResidue a)/((0:ℂ)+(incoherentD a:ℂ)))=(incSusceptibility a:ℂ):=by
    unfold opticalIncoherentResidue incSusceptibility
    push_cast <;>simp [neg_div]
  have Q:=T.neg
  rw [E] at Q
  simpa only [zero_mul,neg_mul] using Q

theorem actual_hot_incoherent_optical_and_static_Einstein {ι:Type*} {l:Filter ι}
    [l.IsCountablyGenerated] {a:ℝ} (ha:0<a) (hot:a<3)
    {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)):
    Tendsto (fun i=> -(K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) 0) l
      (𝓝 (incSusceptibility a:ℂ))∧
    Tendsto (fun s=>opticalSigma a ha.le hot s-(gamma a:ℂ)/s)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 (opticalIncoherentResidue a))∧
    opticalIncoherentResidue a/(incSusceptibility a:ℂ)=(incoherentD a:ℂ):=by
  have E:(opticalIncoherentResidue a)=(((1-gamma a)^2:ℝ):ℂ):=by
    unfold opticalIncoherentResidue
    push_cast <;>rfl
  refine ⟨actual_hot_incoherent_static_susceptibility ha hot Kpos KL,?_,?_⟩
  · unfold opticalIncoherentResidue
    exact actual_hot_optical_incoherent_limit ha.le hot
  · rw [E]
    exact_mod_cast (incoherent_Einstein_relation ha hot).2

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
