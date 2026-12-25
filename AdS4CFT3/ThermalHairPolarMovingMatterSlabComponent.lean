import AdS4CFT3.ThermalHairPolarMellinBackreaction
import AdS4CFT3.ThermalHairPolarMovingSlabIsometricRebase

/-! Exact ordinary physical matter values of the original canonical real
closed paths after moving-radius translation. The proof uses only literal
HorizonLimits path definitions and does not re-elaborate the original
on-shell derivation or assume any joint regularity. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R a k d₀ p₀ p₁ l B₀ U₀:ℝ} {d s p pot mass:ℝ→ℝ}

def movingMatterSlabComponent (H:HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p pot mass)
    (i:Fin 5):SlabPath R (R+a):=
  ![realClosed d H.lapseTip H.lapseCont,realClosed p H.scalarTip H.profileCont,
    realClosed (deriv p) H.scalarNormal H.secondCont,realClosed pot H.potentialTip H.slopeCont,
    realClosed mass H.massTip H.massCont] i

theorem movingMatterSlabComponent_exterior (H:HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p pot mass)
    (i:Fin 5) (t:Icc (0:ℝ) a) (tp:0<t.val):
    movingSlabPullback R a (movingMatterSlabComponent H i) t=
      ((![d (R+t.val),p (R+t.val),deriv p (R+t.val),pot (R+t.val),mass (R+t.val)]:Fin 5→ℝ) i:ℂ):=by
  let r:=(movingSlabHomeomorph R a) t
  have hr:R<r.val:=by change R<R+t.val;linarith
  fin_cases i
  · exact realClosed_out H.lapseTip H.lapseCont r hr
  · exact realClosed_out H.scalarTip H.profileCont r hr
  · exact realClosed_out H.scalarNormal H.secondCont r hr
  · exact realClosed_out H.potentialTip H.slopeCont r hr
  · exact realClosed_out H.massTip H.massCont r hr

#print axioms movingMatterSlabComponent_exterior
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
