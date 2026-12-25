import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentSourceProjectionLimits
import AdS4CFT3.HydroElectricRNHotIsobaricDiffusionThermodynamics
/-!
# True incoherent density diffusion at physical Fourier frequencies

On s=−i r K, r∈ℝ, the negative-root source-normalized
density response has the genuine scaled limit
η/(D_inc−i r) after the physical negative trace sign.
Its real and imaginary parts are proved directly.
The static value is exactly the independent isobaric
susceptibility, and the real normalized line shape is
χ_inc D_inc²/(D_inc²+r²).
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HomogeneousStatic

lemma incoherent_Fourier_real (a r:ℝ):
    (opticalIncoherentResidue a/(realAxis r+(incoherentD a:ℂ))).re=
      (1-gamma a)^2*incoherentD a/(incoherentD a^2+r^2):=by
  have E:opticalIncoherentResidue a=(((1-gamma a)^2:ℝ):ℂ):=by
    unfold opticalIncoherentResidue
    push_cast <;>rfl
  rw [E]
  simp [realAxis,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.normSq_apply] <;>ring

lemma incoherent_Fourier_imaginary (a r:ℝ):
    (opticalIncoherentResidue a/(realAxis r+(incoherentD a:ℂ))).im=
      (1-gamma a)^2*r/(incoherentD a^2+r^2):=by
  have E:opticalIncoherentResidue a=(((1-gamma a)^2:ℝ):ℂ):=by
    unfold opticalIncoherentResidue
    push_cast <;>rfl
  rw [E]
  simp [realAxis,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.normSq_apply] <;>ring

theorem actual_hot_incoherent_Fourier_line_shape {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a:ℝ} (ha:0<a) (hot:a<3) {K:ι→ℝ} (Kpos:∀i,0<K i)
    (KL:Tendsto K l (𝓝 0)) (r:ℝ):
    let R:=fun i=> -(K i:ℂ)*HotShearHydro.trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (realAxis (r*K i))
    Tendsto (fun i=>(R i).re) l (𝓝 (incSusceptibility a*incoherentD a^2/(incoherentD a^2+r^2)))∧
    Tendsto (fun i=>(R i).im) l (𝓝 ((1-gamma a)^2*r/(incoherentD a^2+r^2))):=by
  let R:=fun i=> -(K i:ℂ)*HotShearHydro.trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (realAxis (r*K i))
  have T:Tendsto R l (𝓝 (opticalIncoherentResidue a/(realAxis r+(incoherentD a:ℂ)))):=by
    simpa only [neg_mul,neg_div,neg_neg] using (actual_hot_incoherent_Fourier_trace ha hot Kpos KL r).neg
  have X: Tendsto (fun i=>(R i).re) l (𝓝 ((opticalIncoherentResidue a/(realAxis r+(incoherentD a:ℂ))).re)):=
    (Complex.continuous_re.tendsto _).comp T
  have Y: Tendsto (fun i=>(R i).im) l (𝓝 ((opticalIncoherentResidue a/(realAxis r+(incoherentD a:ℂ))).im)):=
    (Complex.continuous_im.tendsto _).comp T
  rw [incoherent_Fourier_real] at X
  rw [incoherent_Fourier_imaginary] at Y
  have E:= (incoherent_Einstein_relation ha hot).1
  have H:(1-gamma a)^2*incoherentD a/(incoherentD a^2+r^2)=
      incSusceptibility a*incoherentD a^2/(incoherentD a^2+r^2):=by rw [←E];ring
  rw [H] at X
  exact ⟨X,Y⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
