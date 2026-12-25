import AdS4CFT3.ThermalHairPolarBoundarySymplecticPair

/-!
# Metric origin of the two-dimensional density contact in the symplectic form

At a point choose an orthonormal angular frame. The infinitesimal compact
harmonic metric in that frame is 2m times the identity plus an arbitrary
trace-free 2×2 symmetric matrix with entries (a,b;b,−a). Differentiating
the actual determinant shows why shape drops out while the scalar-density
variation acquires precisely 2m times the equilibrium expectation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV.Ensemble
open Real

def angularDet (m a b t : ℝ) :=
  (1+t*(2*m+a))*(1+t*(2*m-a))-(t*b)^2

def angularVolume (m a b t : ℝ) := sqrt (angularDet m a b t)

theorem angular_det_jet (m a b : ℝ) : HasDerivAt (angularDet m a b) (4*m) 0 := by
  let x:=hasDerivAt_id' (0:ℝ)
  have p:=(x.mul_const (2*m+a)).const_add 1
  have q:=(x.mul_const (2*m-a)).const_add 1
  apply ((p.fun_mul q).fun_sub ((x.mul_const b).fun_pow 2)).congr_deriv
  ring

theorem angular_volume_jet (m a b : ℝ) : HasDerivAt (angularVolume m a b) (2*m) 0 := by
  have n:angularDet m a b 0≠0:=by simp [angularDet]
  apply ((angular_det_jet m a b).sqrt n).congr_deriv
  simp [angularDet];ring

theorem response_density_jet (m a b : ℝ) {O : ℝ→ℂ} {δO : ℂ} (J : HasDerivAt O δO 0) :
    HasDerivAt (fun t=>((angularVolume m a b t:ℝ):ℂ)*O t) (δO+2*(m:ℂ)*O 0) 0 := by
  apply ((angular_volume_jet m a b).ofReal_comp.fun_mul J).congr_deriv
  simp [angularVolume,angularDet];ring

/-- The determinant statement is local; an overall fixed angular
volume measure multiplies both sides without requiring an eigenbasis. -/
theorem integrated_density_jet (weight m a b : ℝ) {O : ℝ→ℂ} {δO : ℂ} (J : HasDerivAt O δO 0) :
    HasDerivAt (fun t=>(weight:ℂ)*(((angularVolume m a b t:ℝ):ℂ)*O t))
      ((weight:ℂ)*(δO+2*(m:ℂ)*O 0)) 0 :=
  (response_density_jet m a b J).const_mul (weight:ℂ)

#print axioms response_density_jet
end AdS4CFT3.Scalar.Thermal.Polar.UV.Ensemble

