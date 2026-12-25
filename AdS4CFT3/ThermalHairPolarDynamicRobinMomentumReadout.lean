import AdS4CFT3.ThermalHairPolarDynamicUVFramePhysicalScale

/-!
# Original scalar canonical momentum readout at a real Robin boundary

Separate the bare renormalized BF normal from all geometric and
finite-hair corrections in the true frequency-reduced scalar
momentum. This algebra is needed in addition to the abstract
Robin boundary trace limit: a real Robin mode grows logarithmically
in the weighted variable even when its raw scalar tends to zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Complex

def scalarRobinReduced (r d s Z p b g l z:ℂ) (u:Quad):ℂ:=
  scalarMomentum r d s Z p b g l
    ⟨u.grav,u.scalar,u.area,u.normal-z^2*normalFreqShift r d s Z p l*u.grav⟩+
      3*g*r*s*u.scalar

theorem scalar_robin_original_readout (r d s Z p b g l z:ℂ) (u:Quad):
    scalarRobinReduced r d s Z p b g l z u=
      2*g*(u.normal+(3/2)*r*s*(u.scalar+r*p*u.area))+
      (formK r d s Z p g l-2*g)*u.normal-
      formK r d s Z p g l*z^2*normalFreqShift r d s Z p l*u.grav-
      formD r d s Z p b g l*u.area-3*g*r^2*s*p*u.area:=by
  unfold scalarRobinReduced scalarMomentum
  ring

/-- The true Darboux deviation from the bare BF kinetic coefficient
contains P², so multiplication by a squared perturbative logarithm
remains harmless under the physical stronger BF background rate. -/
theorem original_formK_deviation (r:ℝ) (q:Data) (rn:r≠0) (tn:T q≠0):
    formK r q.d (originalS r q) (originalZ r q) (originalP r q) q.gamma q.lam-
      2*(q.gamma:ℂ)=(-4*q.gamma^2*q.F*q.P^2/T q:ℝ):=by
  rw [original_formK r q rn]
  unfold Kform
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr tn]
  unfold T
  push_cast
  ring

theorem original_normal_frequency_scale (r:ℝ) (q:Data) (rn:r≠0):
    normalFreqShift r q.d (originalS r q) (originalZ r q) (originalP r q) q.lam=
      2*(r:ℂ)*(q.P:ℂ)/(q.L:ℂ):=by
  unfold normalFreqShift
  rw [original_ell r q rn]
  unfold originalP
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

#print axioms scalar_robin_original_readout
#print axioms original_formK_deviation
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
