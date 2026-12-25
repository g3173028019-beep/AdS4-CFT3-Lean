import AdS4CFT3.TwistedABJMInverseNodeMirror
import AdS4CFT3.TwistedABJMStarTrueSingularBranch
/-! # Actual inverse V branch from the original reciprocal node mirror
The previously resolved V with one upper and two incident lower roots
is transformed to an inverse V with one lower and two incident upper
roots, using the actual swapped Bethe equations and the same balanced
mass deformation with sign reversed. This yields another explicit
class of genuine analytic singular competitors and preserves regularity
for every sufficiently small punctured parameter. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
theorem paired_mass_entries_nonzero {a b:ℂ}(na:a≠0)(nb:b≠0)(t:ℂ):
    ∀i,pairedMass a b t i≠0:=by
  intro i;fin_cases i <;>simp [pairedMass,na,nb,Complex.exp_ne_zero]
theorem paired_mass_product_one {a b:ℂ}(na:a≠0)(nb:b≠0)(t:ℂ):
    pairedMass a b t 0*pairedMass a b t 1*pairedMass a b t 2*pairedMass a b t 3=1:=by
  simp [pairedMass,Complex.exp_neg]
  field_simp [na,nb,Complex.exp_ne_zero t]
theorem inverse_paired_mass (a b t:ℂ):
    invertFlavor (pairedMass a b t)=pairedMass a⁻¹ b⁻¹ (-t):=by
  funext i;fin_cases i <;>simp [invertFlavor,pairedMass,Complex.exp_neg,mul_inv_rev,mul_comm]

namespace CollisionData
variable {k:ℕ}(D:CollisionData k)

theorem genuine_mirrored_inverse_star_branch {s:ℂ}(ns:s≠0)(P:s^k=D.τ):
    ∃L U:ℂ→Fin 2→ℂ,AnalyticAt ℂ L 0∧AnalyticAt ℂ U 0∧
      L 0=![s*D.y₀,s*D.z₀] ∧ U 0=![s*(D.y₀/D.a),s*(D.y₀/D.b)] ∧
      ∀ᶠt:ℂ in 𝓝[≠](0:ℂ),
        solutions k D.τ⁻¹ (pairedMass D.a⁻¹ D.b⁻¹ (-t)) (L t) (U t) ∧
        configurationRegular (pairedMass D.a⁻¹ D.b⁻¹ (-t)) (L t) (U t) ∧
        Function.Injective (L t) ∧ Function.Injective (U t):=by
  obtain ⟨G,H⟩:=D.actual_resolved_physical_germ_exists
  let p(t:ℂ):CollisionSpace:=(t,G t)
  let L(t:ℂ):Fin 2→ℂ:=mirrorLow s (D.physicalHigh (p t))
  let U(t:ℂ):Fin 2→ℂ:=mirrorHigh s (D.physicalLow (p t))
  have p0:p 0=(0,0):=by simp [p,H.1]
  have PA:AnalyticAt ℂ p 0:=analyticAt_id.prod H.2.1
  have LA:AnalyticAt ℂ (fun t=>D.physicalLow (p t)) 0:=D.physical_coordinates_analytic.1.comp_of_eq PA p0
  have UA:AnalyticAt ℂ (fun t=>D.physicalHigh (p t)) 0:=D.physical_coordinates_analytic.2.comp_of_eq PA p0
  have ml:AnalyticAt ℂ L 0:=by
    apply AnalyticAt.pi;intro i
    exact analyticAt_const.mul (analyticAt_pi_iff.mp UA i)
  have mu:AnalyticAt ℂ U 0:=by
    apply AnalyticAt.pi;intro i
    exact analyticAt_const.mul (analyticAt_pi_iff.mp LA i)
  refine ⟨L,U,ml,mu,?_,?_,?_⟩
  · unfold L p
    rw [H.1,D.actual_roots_at_origin.2]
    funext i;fin_cases i <;>rfl
  · unfold U p
    rw [H.1,D.actual_roots_at_origin.1]
    funext i;fin_cases i <;>rfl
  · filter_upwards [H.2.2] with t R
    change solutions k D.τ (pairedMass D.a D.b t) (D.physicalLow (p t)) (D.physicalHigh (p t)) ∧
      configurationRegular (pairedMass D.a D.b t) (D.physicalLow (p t)) (D.physicalHigh (p t)) ∧
      Function.Injective (D.physicalLow (p t)) ∧ Function.Injective (D.physicalHigh (p t)) at R
    have rows:=mirror_original_rows (pairedMass D.a D.b t) (paired_mass_entries_nonzero D.na D.nb t)
      (paired_mass_product_one D.na D.nb t) D.nt ns k P _ _ R.1 R.2.1
    have reg:=mirror_original_regularity (pairedMass D.a D.b t)
      (paired_mass_entries_nonzero D.na D.nb t) ns _ _ R.2.1
    rw [inverse_paired_mass] at rows reg
    exact ⟨rows,reg,mirror_weyl_distinct ns _ _ R.2.2.1 R.2.2.2⟩

#print axioms genuine_mirrored_inverse_star_branch
end CollisionData
end AdS4CFT3.Twisted.CyclicSector.Star

