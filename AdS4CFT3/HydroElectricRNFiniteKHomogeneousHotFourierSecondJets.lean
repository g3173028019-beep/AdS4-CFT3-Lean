import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotMagneticSecondJets
/-!
# Measured Fourier-axis second optical jets from actual causal solutions

The previous actual complex-path remainder limits specialize
to the signed physical real-frequency axis s=−iω. The minus
sign of s² changes the dissipative and Hall second coefficients
in exactly the convention used in the separately archived
thermal Ward reconstruction. This supplies both punctured
Fourier limits without presupposing those measured jets.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open HomogeneousStatic

lemma physical_Fourier_zero:
    Tendsto (fun ω:ℝ=>realAxis ω) (𝓝[≠](0:ℝ))
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have C:Continuous (fun ω:ℝ=>realAxis ω):=by unfold realAxis;fun_prop
    simpa [realAxis] using C.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:={(0:ℝ)}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with ω W
    refine ⟨realAxis_mem ω,?_⟩
    have h:ω≠0:=by simpa using W
    exact (by
      simpa [realAxis] using (mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr h)) I_ne_zero :
        realAxis ω≠0))

theorem actual_hot_Fourier_second_jets {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0):
    Tendsto (fun ω:ℝ=>(actualMagneticLong a ha.le hot c b (realAxis ω)+
        I*(ω:ℂ)/((b:ℂ)^2*(gamma a:ℂ)))/(ω:ℂ)^2)
      (𝓝[≠](0:ℝ)) (𝓝 ((1-(gamma a:ℂ))^2/((b:ℂ)^2*(gamma a:ℂ)^2)))∧
    Tendsto (fun ω:ℝ=>(actualMagneticHall a ha.le hot c b (realAxis ω)-(c:ℂ)/(b:ℂ))/(ω:ℂ)^2)
      (𝓝[≠](0:ℝ)) (𝓝 ((c:ℂ)/((b:ℂ)^3*(gamma a:ℂ)^2))) :=by
  obtain ⟨L,H⟩:=actual_magnetic_second_jet_limits ha hot angle b0
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  have g:(gamma a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold gamma;positivity)
  have L':=(L.comp physical_Fourier_zero).neg
  have H':=(H.comp physical_Fourier_zero).neg
  simp only [neg_div,neg_neg] at L' H'
  constructor
  · apply L'.congr'
    filter_upwards [self_mem_nhdsWithin] with ω W
    have w:(ω:ℂ)≠0:=ofReal_ne_zero.mpr (by simpa using W)
    simp only [Function.comp_apply,realAxis]
    rw [mul_pow,neg_sq,I_sq]
    field_simp [w,B,g]
    ring
  · apply H'.congr'
    filter_upwards [self_mem_nhdsWithin] with ω W
    have w:(ω:ℂ)≠0:=ofReal_ne_zero.mpr (by simpa using W)
    simp only [Function.comp_apply,realAxis]
    rw [mul_pow,neg_sq,I_sq]
    field_simp [w]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
