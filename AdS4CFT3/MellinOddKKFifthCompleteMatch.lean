import AdS4CFT3.MellinOddKKFifthScalarRay
import AdS4CFT3.MellinOddKKFifthShellInputs
import AdS4CFT3.MellinOddKKResolvedMixingInvariants
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-!
# Full fifth radial diagonal and its independently measured optical derivative

All 21 primary cells through q+J/2=5 now follow from the fixed
22pp four-leg Mellin/Ward source at every regular rational charge.
No proposed fifth OPE weight is postulated. This includes the
inward fifth primary of the complete real-valued block expansion and
matches an independent 11D derivative, with the physical normalization
and the intervening charge-changing vertices restored. The sixth
diagonal is not promoted from its two finite physical readouts.
-/
namespace AdS4CFT3.MellinOddKKFifthCompleteMatch
open Real Filter Finset
open scoped Topology
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFifthTriangle (table scalar)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKPhysicalBlockRecovery (Expansion recovery)
open MellinOddKKFifthEdgeForecast (cft closed optical Certified)
noncomputable section

theorem complete {p:ℚ} (hp:1<p) {i j:ℕ} (d:i+j≤5):spectrum p i j=table p i j :=
  MellinOddKKFifthPrefixGeometry.realized hp (R:=5) (MellinOddKKFifthScalarRay.all_prefix hp) d (by omega)

theorem source {p:ℚ} (hp:1<p) {i j:ℕ} (d:i+j≤5):cell p (table p) i j=table p i j :=by
  rcases lt_or_eq_of_le d with low|e
  · have h:i+j≤4:=by omega
    rw [MellinOddKKHigherRowCertificate.hereditary (b:=MellinOddKKFourthTriangle.table p)
      (fun r s rs=>MellinOddKKFifthTriangle.lower p r s (rs.trans h)),
      MellinOddKKFifthPrefixGeometry.old hp h,MellinOddKKFifthTriangle.lower p i j h]
  · exact MellinOddKKFifthScalarRay.all_prefix hp i j e (by omega)

theorem expanded {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g) {q l:ℕ} (h:q+l≤5):
    g q l=(table p q l:ℝ) :=by rw [recovery hp H,complete hp h]

theorem certified:Certified:=fun b=>MellinOddKKFifthScalarRay.primary (MellinOddKKResolvedMixingInvariants.regular b)

theorem finite_edge (b:ℕ):cft b=closed ((b:ℚ)+5):=MellinOddKKFifthEdgeForecast.charge_specific (certified b)

theorem fifth_match:
    Tendsto (fun b=>(cft b:ℝ)) atTop (𝓝 (5840/231)) ∧ Tendsto optical (𝓝[<] 1) (𝓝 (5840/231)):=
  MellinOddKKFifthEdgeForecast.matched_if certified

/-- Pointwise validation on an integer source external to the sample
set used to propose the sixth row. -/
theorem sixth_held_out (i j:ℕ) (small:i+j≤6):spectrum 47 i j=MellinOddKKSixthTriangle.table 47 i j:=
  MellinOddKKSixthHeldOutCharge.higher (fun _ _ h=>source (by norm_num) h) i j small

theorem sixth_base:MellinOddKKSixthEdgeForecast.measured 0=7884217778176/2763375615 :=by
  have six:spectrum (oddCharge 0) 6 0=MellinOddKKSixthTriangle.scalar (oddCharge 0):=by
    rw [show oddCharge 0=3 by norm_num [oddCharge]]
    exact MellinOddKKSixthPhysicalSlice.complete 6 0 (by decide)
  rw [MellinOddKKSixthEdgeForecast.at_charge six (certified 1)]
  norm_num [MellinOddKKSixthEdgeForecast.closed]

theorem sixth_far:MellinOddKKSixthEdgeForecast.measured 22=17225395200000000/73843139310479 :=by
  have six:spectrum (oddCharge 22) 6 0=MellinOddKKSixthTriangle.scalar (oddCharge 22):=by
    rw [show oddCharge 22=47 by norm_num [oddCharge]]
    exact sixth_held_out 6 0 (by decide)
  rw [MellinOddKKSixthEdgeForecast.at_charge six (certified 23)]
  norm_num [MellinOddKKSixthEdgeForecast.closed]

/-- A universal sixth derivative is reduced solely to the sixth primary
ray. Its lower-order dynamical premise has been discharged unconditionally. -/
theorem next_match (h:∀b,spectrum (oddCharge b) 6 0=MellinOddKKSixthTriangle.scalar (oddCharge b)):
    Tendsto (fun b=>(MellinOddKKSixthEdgeForecast.measured b:ℝ)) atTop (𝓝 (125520/1001)) ∧
     Tendsto MellinOddKKSixthEdgeForecast.optical (𝓝[<] 1) (𝓝 (125520/1001)) :=by
  refine ⟨MellinOddKKSixthEdgeForecast.forecast.congr' (.of_forall fun b=>?_),MellinOddKKSixthEdgeForecast.independent⟩
  exact congrArg (fun t:ℚ=>(t:ℝ)) (MellinOddKKSixthEdgeForecast.at_charge (h b) (certified (b+1))).symm

#print axioms complete
#print axioms fifth_match
#print axioms sixth_far
end
end AdS4CFT3.MellinOddKKFifthCompleteMatch
