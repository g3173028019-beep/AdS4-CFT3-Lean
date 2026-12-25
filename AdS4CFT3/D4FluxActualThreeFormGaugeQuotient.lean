import AdS4CFT3.D4FluxAmbientGroundPhysicalScalarPair
import AdS4CFT3.D4FluxActualThreeFormMassCollision

/-! # Actual angular modes survive the exact-form quotient

All 70 constructed ground spherical three-form modes remain
independent after quotienting by the entire range of the genuine
ambient polynomial exterior derivative. Likewise the rank-two
equal-mass angular subspace at every collision remains independent.
No choice of polynomial gauge representative can identify
distinct modes: curl kills the exact-form subspace, yet has no
kernel on either constructed spectral block. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualThreeFormGaugeQuotient
open D4FluxAmbientFormOscillator (exterior)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualSphericalThreeFormCurl (frequency helicity)
open D4FluxActualThreeFormFreundRubinMass (curl gauge_exact_zero frequency_ne)
open D4FluxAmbientMiddleFormHelicity (eigenspace)
open D4FluxAmbientGroundPhysicalScalarPair (angular both both_apply both_injective angular_curl)
open D4FluxActualThreeFormMassCollision (collision collision_inj mode mode_curl)

def exactForms:Submodule ℂ Form:=LinearMap.range (exterior actual)
abbrev QuotientForm:=Form⧸exactForms
def gaugeProjection:Form→ₗ[ℂ] QuotientForm:=exactForms.mkQ
theorem gaugeProjection_kernel {x:Form} (h:gaugeProjection x=0):curl x=0:=by
  have hx:x∈LinearMap.ker exactForms.mkQ:=h
  rw [Submodule.ker_mkQ] at hx
  obtain ⟨a,ha⟩:=hx
  rw [←ha,gauge_exact_zero]

theorem quotient_injective {U:Type*} [AddCommGroup U] [Module ℂ U]
    (f:U→ₗ[ℂ] Form) (h:∀u,curl (f u)=0→u=0):
    Function.Injective (gaugeProjection.comp f):=by
  intro u v E
  have D:gaugeProjection (f (u-v))=0:=by
    have E':gaugeProjection (f u)=gaugeProjection (f v):=E
    rw [map_sub,map_sub,E',sub_self]
  exact sub_eq_zero.mp (h (u-v) (gaugeProjection_kernel D))

def groundQuotient:(eigenspace false×eigenspace true)→ₗ[ℂ] QuotientForm:=
  gaugeProjection.comp both
theorem ground_inj:Function.Injective groundQuotient:=by
  apply quotient_injective
  rintro ⟨u,v⟩ H
  have D:both (frequency 0 false • u,frequency 0 true • v)=0:=by
    rw [both_apply,map_smul,map_smul]
    rw [both_apply,map_add,angular_curl,angular_curl] at H
    exact H
  have E:=both_injective (D.trans (map_zero both).symm)
  have Eu:=congrArg Prod.fst E
  have Ev:=congrArg Prod.snd E
  exact Prod.ext ((smul_eq_zero.mp Eu).resolve_left (frequency_ne 0 false))
    ((smul_eq_zero.mp Ev).resolve_left (frequency_ne 0 true))
theorem quotient_ground_rank:Module.finrank ℂ (LinearMap.range groundQuotient)=70:=by
  letI:Module.Finite ℂ (eigenspace false):=Module.finite_of_finrank_pos (by rw [D4FluxAmbientMiddleFormHelicity.rank];decide)
  letI:Module.Finite ℂ (eigenspace true):=Module.finite_of_finrank_pos (by rw [D4FluxAmbientMiddleFormHelicity.rank];decide)
  rw [LinearMap.finrank_range_of_inj ground_inj,Module.finrank_prod,
    D4FluxAmbientMiddleFormHelicity.rank,D4FluxAmbientMiddleFormHelicity.rank]
def collisionQuotient (q:ℕ):(ℂ × ℂ) →ₗ[ℂ] QuotientForm:=gaugeProjection.comp (collision q)
theorem collision_quotient_inj (q:ℕ):Function.Injective (collisionQuotient q):=by
  apply quotient_injective
  rintro ⟨a,b⟩ H
  have D:collision q (a*frequency (q+6) false,b*frequency q true)=0:=by
    change (a*frequency (q+6) false) • mode (q+6) false+
      (b*frequency q true) • mode q true=0
    change curl (a • mode (q+6) false+b • mode q true)=0 at H
    rw [map_add,map_smul,map_smul,mode_curl,mode_curl,smul_smul,smul_smul] at H
    exact H
  have E:=collision_inj q (D.trans (map_zero (collision q)).symm)
  have Ea:=congrArg Prod.fst E
  have Eb:=congrArg Prod.snd E
  exact Prod.ext ((mul_eq_zero.mp Ea).resolve_right (frequency_ne (q+6) false))
    ((mul_eq_zero.mp Eb).resolve_right (frequency_ne q true))
theorem quotient_collision_rank (q:ℕ):
    Module.finrank ℂ (LinearMap.range (collisionQuotient q))=2:=by
  rw [LinearMap.finrank_range_of_inj (collision_quotient_inj q),Module.finrank_prod]
  simp
end AdS4CFT3.D4FluxActualThreeFormGaugeQuotient
#print axioms AdS4CFT3.D4FluxActualThreeFormGaugeQuotient.quotient_ground_rank
#print axioms AdS4CFT3.D4FluxActualThreeFormGaugeQuotient.quotient_collision_rank
