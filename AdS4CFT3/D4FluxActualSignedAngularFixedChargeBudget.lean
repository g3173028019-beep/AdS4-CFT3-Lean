import AdS4CFT3.D4FluxActualABJMChiralSignedAngularCollections
import AdS4CFT3.D4FluxSignedChargeOccupationArithmetic

/-! # Actual charge-sensitive finite-rank bound on the original signed angular sector

Apply the independent finite collection arithmetic to the verified
original mixed chiral angular degree and physical Hopf charge maps.
Neutral letters have cost at least two when k≥2, and the original
signed Gauss criterion gives divisibility. No new operator lift or
quantum product claim is required.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSignedAngularFixedChargeBudget
open D4FluxActualABJMChiralSignedAngularLetters (AngularLetter decodeRow decode_degree decode_nonempty)
open D4FluxActualABJMChiralSignedAngularCollections (AngularCollection totalDegree totalHopf)
open D4FluxActualABJMChiralSignedFockLabels (nonempty_signed_minimum)
open D4FluxActualABJMChiralSignedGaussGrades (row_degree_abs_pairs)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight)
open D4FluxActualABJMChiralPhysicalRRank (weight_degree)
open D4FluxSignedChargeOccupationArithmetic (single_budget multiset_budget gno_budget)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000
variable {k D:ℕ}

def charge (e:AngularLetter k D):ℤ:=signedWeight (e.val:Fin 4→ℕ)

theorem degree_ge_abs_charge (e:AngularLetter k D):(charge e).natAbs≤e.val.degree:=by
  have E:=row_degree_abs_pairs (e.val:Fin 4→ℕ)
  rw [weight_degree] at E
  unfold charge
  omega

theorem letter_degree_ge_two (hk:2≤k) (e:AngularLetter k D):2≤e.val.degree:=by
  rw [←decode_degree]
  exact nonempty_signed_minimum k D hk (decode_nonempty k D e) e.property.2.1

theorem letter_budget (hk:2≤k) (e:AngularLetter k D):
    2*k+(k-2)*(charge e).natAbs≤k*e.val.degree:=
  single_budget hk (letter_degree_ge_two hk e) (degree_ge_abs_charge e) e.property.2.1

theorem collection_budget (hk:2≤k) (s:Multiset (AngularLetter k D)):
    2*k*s.card+(k-2)*(totalHopf k D s).natAbs≤k*totalDegree k D s:=
  multiset_budget k hk (fun e=>e.val.degree) charge (letter_degree_ge_two hk)
    degree_ge_abs_charge (fun e=>e.property.2.1) s

theorem actual_fixed_charge_occupation_budget {Q:ℤ} {N:ℕ} (hk:2≤k)
    (s:AngularCollection k D Q N):
    2*k*s.val.card+(k-2)*Q.natAbs≤k*D:=by
  have H:=collection_budget hk s.val
  rw [s.property.1,s.property.2.1] at H
  exact H

theorem actual_GNO_occupation_budget {M:ℤ} {N:ℕ} (hk:2≤k)
    (s:AngularCollection k D ((k:ℤ)*M) N):
    2*s.val.card+(k-2)*M.natAbs≤D:=
  gno_budget hk (actual_fixed_charge_occupation_budget hk s)

end D4FluxActualSignedAngularFixedChargeBudget
#print axioms AdS4CFT3.D4FluxActualSignedAngularFixedChargeBudget.actual_GNO_occupation_budget
