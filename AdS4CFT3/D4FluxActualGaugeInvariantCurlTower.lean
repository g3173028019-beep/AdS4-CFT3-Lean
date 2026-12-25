import AdS4CFT3.D4FluxThreeFormGaugeInvariantMassOperator

/-! # All physical signed three-form frequencies in a single independent family

The explicit polynomial helicity seeds at every degree determine
nonzero classes in the true exact-form quotient. Distinct signed
curl eigenvalues imply linear independence simultaneously for the
entire infinite family, irrespective of accidental mass degeneracy.
The physical mass operator on this quotient acts on every class
with its appropriate AdS mass, including the light p=2 massless
but non-gauge scalar mode. This is an existence/independence result,
not yet an assertion that every angular field lies in the span. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualGaugeInvariantCurlTower
open D4FluxActualThreeFormGaugeQuotient (gaugeProjection gaugeProjection_kernel QuotientForm)
open D4FluxThreeFormGaugeInvariantMassOperator (physicalCurl physicalMass curl_projection mass_projection)
open D4FluxActualThreeFormMassCollision (mode mode_ne mode_curl mode_mass)
open D4FluxActualThreeFormFreundRubinMass (frequency_ne)
open D4FluxActualSphericalThreeFormCurl (frequency helicity dimensionlessMass)

def physicalMode (i:ℕ×Bool):QuotientForm:=gaugeProjection (mode i.1 i.2)
theorem true_nonzero (i:ℕ×Bool):physicalMode i≠0:=by
  intro H
  have E:=gaugeProjection_kernel H
  rw [mode_curl] at E
  exact mode_ne i.1 i.2 ((smul_eq_zero.mp E).resolve_left (frequency_ne i.1 i.2))
theorem true_curl (i:ℕ×Bool):
    physicalCurl (physicalMode i)=frequency i.1 i.2 • physicalMode i:=by
  rw [physicalMode,curl_projection,mode_curl,map_smul]
theorem true_mass (i:ℕ×Bool):
    physicalMass (physicalMode i)=(dimensionlessMass i.1 i.2:ℂ) • physicalMode i:=by
  rw [physicalMode,mass_projection,mode_mass,map_smul]
theorem frequency_inj:Function.Injective (fun i:ℕ×Bool=>frequency i.1 i.2):=by
  rintro ⟨m,h⟩ ⟨n,j⟩ H
  have E:=congrArg Complex.re H
  cases h <;> cases j <;> simp [frequency,helicity] at E
  · exact Prod.ext (by exact_mod_cast E) rfl
  · linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]
  · linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]
  · exact Prod.ext (by exact_mod_cast E) rfl
theorem all_physical_independent:LinearIndependent ℂ physicalMode:=by
  apply Module.End.eigenvectors_linearIndependent' physicalCurl _ frequency_inj
  intro i
  exact ⟨Module.End.mem_eigenspace_iff.mpr (true_curl i),true_nonzero i⟩
theorem massless_physical:
    physicalMass (physicalMode (2,false))=0 ∧ physicalMode (2,false)≠0:=by
  refine ⟨?_,true_nonzero _⟩
  rw [true_mass]
  norm_num [dimensionlessMass]
end AdS4CFT3.D4FluxActualGaugeInvariantCurlTower
#print axioms AdS4CFT3.D4FluxActualGaugeInvariantCurlTower.all_physical_independent
#print axioms AdS4CFT3.D4FluxActualGaugeInvariantCurlTower.massless_physical
