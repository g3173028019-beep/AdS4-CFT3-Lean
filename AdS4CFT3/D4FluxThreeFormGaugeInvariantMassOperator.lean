import AdS4CFT3.D4FluxActualThreeFormGaugeQuotient

/-! # Gauge-invariant physical angular mass operator

The true curl descends to the quotient by the range of the
ambient polynomial exterior derivative. The Freund–Rubin mass
operator is the same quadratic in this descended curl. Thus the
rank-70 ground and each rank-two equal-mass subspace previously
constructed modulo exact forms carry the claimed physical operator,
independently of the representative chosen. -/
noncomputable section
namespace AdS4CFT3.D4FluxThreeFormGaugeInvariantMassOperator
open D4FluxActualAmbientExteriorForms (Form)
open D4FluxActualThreeFormFreundRubinMass (curl gauge_exact_zero massOperator)
open D4FluxActualThreeFormGaugeQuotient (exactForms gaugeProjection QuotientForm
  groundQuotient collisionQuotient)
open D4FluxAmbientGroundPhysicalScalarPair (angular both pair_mass)
open D4FluxAmbientMiddleFormHelicity (eigenspace)
open D4FluxActualThreeFormMassCollision (collision collision_mass)
open D4FluxActualSphericalThreeFormCurl (dimensionlessMass)

def physicalCurl:QuotientForm→ₗ[ℂ] QuotientForm:=
  exactForms.liftQ (gaugeProjection.comp curl) (by
    rintro _ ⟨f,rfl⟩
    change gaugeProjection (curl (D4FluxAmbientFormOscillator.exterior
      D4FluxActualAmbientExteriorForms.actual f))=0
    rw [gauge_exact_zero,map_zero])
theorem curl_projection (x:Form):
    physicalCurl (gaugeProjection x)=gaugeProjection (curl x):=rfl

def physicalMass:QuotientForm→ₗ[ℂ] QuotientForm:=
  (1/4:ℂ) • (physicalCurl.comp physicalCurl+(6:ℂ) • physicalCurl)
theorem mass_projection (x:Form):
    physicalMass (gaugeProjection x)=gaugeProjection (massOperator x):=by
  change (1/4:ℂ) • (physicalCurl (physicalCurl (gaugeProjection x))+
    (6:ℂ) • physicalCurl (gaugeProjection x))=
      gaugeProjection ((1/4:ℂ) • (curl (curl x)+(6:ℂ) • curl x))
  rw [curl_projection,curl_projection,map_smul,map_add,map_smul]

theorem mass_representative (x y:Form) (h:gaugeProjection x=gaugeProjection y):
    gaugeProjection (massOperator x)=gaugeProjection (massOperator y):=by
  rw [←mass_projection,←mass_projection,h]

theorem physical_ground (u:eigenspace false) (v:eigenspace true):
    physicalMass (groundQuotient (u,v))=
      (-2:ℂ) • gaugeProjection (angular false u)+(10:ℂ) • gaugeProjection (angular true v):=by
  change physicalMass (gaugeProjection (both (u,v)))=_
  rw [mass_projection,pair_mass,map_add,map_smul,map_smul]

theorem physical_collision (q:ℕ) (c:ℂ × ℂ):
    physicalMass (collisionQuotient q c)=
      (dimensionlessMass q true:ℂ) • collisionQuotient q c:=by
  change physicalMass (gaugeProjection (collision q c))=
    (dimensionlessMass q true:ℂ) • gaugeProjection (collision q c)
  rw [mass_projection,collision_mass,map_smul]
end AdS4CFT3.D4FluxThreeFormGaugeInvariantMassOperator
#print axioms AdS4CFT3.D4FluxThreeFormGaugeInvariantMassOperator.physical_ground
#print axioms AdS4CFT3.D4FluxThreeFormGaugeInvariantMassOperator.physical_collision
