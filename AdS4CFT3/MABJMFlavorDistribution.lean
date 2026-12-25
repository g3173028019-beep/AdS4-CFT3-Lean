import AdS4CFT3.MABJMCurrentFlux
/-! The derived STU Maxwell kinetic coefficient also multiplies the
true parity-even distributional two-point function on every
Schwartz test, not only a finite nonzero-momentum probe. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real CFT CFT.Spin CFT.Current Maxwell Maxwell.Action FourierTransform MeasureTheory
open scoped SchwartzMap FourierTransform

def flavorDistribution (t a b c:ℝ)(i j:Fin 3):𝓢'(E3,ℂ):=
  (2*(gaugeFlavorQuadratic t a b c:ℂ)/(π:ℂ)^2) • current i j

theorem flavor_distribution_ratio (a b c:ℝ)(i j:Fin 3):
    flavorDistribution warner a b c i j=
      (sqrt (3:ℝ):ℂ) • flavorDistribution 0 a b c i j:=by
  unfold flavorDistribution
  rw [gauge_uv_exact,gauge_ir_exact,←mul_smul]
  push_cast
  congr 1
  ring

theorem flavor_distribution_fourier (t a b c:ℝ)(i j:Fin 3)(f:𝓢(E3,ℂ)):
    𝓕 (flavorDistribution t a b c i j) f =
      ∫ ξ:E3, (-gaugeFlavorQuadratic t a b c*Scalar.momentumNorm (angular ξ)*projector (angular ξ) i j:ℝ) • f ξ :=by
  unfold flavorDistribution
  have h:=twoPoint_coefficient (g:=1) (by norm_num) i j f
  have e:(2*(gaugeFlavorQuadratic t a b c:ℂ)/(π:ℂ)^2) • current i j =
      (gaugeFlavorQuadratic t a b c:ℂ) • ((2/((π:ℂ)^2*(1:ℂ)^2)) • current i j):=by
    rw [←mul_smul];congr 1;ring
  rw [e,fourier_smul]
  change (gaugeFlavorQuadratic t a b c:ℂ)*𝓕 ((2/((π:ℂ)^2*(1:ℂ)^2)) • current i j) f=_
  push_cast at h
  rw [h,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  simp [Complex.real_smul]
  push_cast
  ring

#print axioms flavor_distribution_fourier
end AdS4CFT3.MABJM
