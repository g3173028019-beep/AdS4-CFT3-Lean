import AdS4CFT3.TwistedABJMActualJointFlavorHolonomyContinuation
import AdS4CFT3.TwistedABJMRankOneActualFullIndexFibres
/-! # Explicit abelian chemical/topological logarithmic response

At an actual rank-one root the original unsquared gauge
factor is identically k² along every regular solution germ.
Its genuine logarithmic response therefore vanishes. The
relative root log drift in the same germ is −u/k, exactly
from the two original rows. The four complete Ramond
responses thus depend only on the true relative ratio r:
  s_a² = Y_a/r for a=0,1 and Y_a r for a=2,3,
  dlog Ramond_a = (1+s_a²)/(1−s_a²) ·
                  (h_a+u/k)/2 or (h_a−u/k)/2.
No gauge-center choice or sign of √r appears. This is a
closed exact abelian fixture for arbitrary integral genus
and flux, regular nonzero Y and τ, balanced infinitesimal
chemical source and general topological source. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOnePhysicalRamondSquare(Y:Flavors)(r:ℂ)(a:Fin 4):ℂ:=
  if a.val<2 then Y a/r else Y a*r

def rankOnePhysicalSourceRate(k:ℕ)(h:Flavors)(u:ℂ)(a:Fin 4):ℂ:=
  if a.val<2 then (h a+u/(k:ℂ))/2 else (h a-u/(k:ℂ))/2

def rankOnePhysicalOrbitalLogRate(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(Y:Flavors)(r:ℂ)(h:Flavors)(u:ℂ):ℂ:=
  ∑a:Fin 4,((1-(g:ℤ)-n a:ℤ):ℂ)*
    ((1+rankOnePhysicalRamondSquare Y r a)/(1-rankOnePhysicalRamondSquare Y r a)*
      rankOnePhysicalSourceRate k h u a)

theorem rank_one_actual_drift_relative (hk:0<k){z:CoeffPoint 1}(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(u:ℂ):
    upperTuple (actualChemicalHolonomyDrift R h u) 0-lowerTuple (actualChemicalHolonomyDrift R h u) 0=
      -u/(k:ℂ):=by
  have E:=actual_log_drift_barycenters h u (actual_chemical_holonomy_drift_solves R h u)
  simp only [Fin.sum_univ_one,Nat.cast_one,neg_one_mul] at E
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hk.ne')).mpr
  simpa only [mul_comm,lowerTuple,upperTuple] using E

theorem rank_one_actual_gauge_response_zero(ny:∀a,Y a≠0)(B:balanced Y){z:CoeffPoint 1}
    (R:ActiveOriginalVacuum k τ Y z)(h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ):
    actualPhysicalGaugeLogRate k Y z (actualChemicalHolonomyDrift R h u) h=0:=by
  let Ht:=actualExponentialChemicalSource Y h
  let τt:=actualExponentialTopologicalSource τ u
  obtain ⟨zt,z0,A,V⟩:=actual_active_exponential_source_germ_exists ny B z R h HB u
  have D:=actual_physical_gauge_log_derivative (actual_exponential_chemical_source_at_zero Y h) z0
    (actual_exponential_topological_source_at_zero τ u) ny (actual_exponential_chemical_source_derivative Y h) V R
    (A.mono (fun _ E=>E.1.2.2.2))
  have E:HasDerivAt (fun t=>physicalGaugeFactor k (τt t) (Ht t) (zt t)) 0 0:=by
    apply (hasDerivAt_const (0:ℂ) ((k:ℂ)^2)).congr_of_eventuallyEq
    filter_upwards [A] with t Active
    exact rank_one_physical_gauge_factor k (τt t) (Ht t) (zt t) Active.1.2.2.2
  exact (mul_eq_zero.mp (D.unique E)).resolve_left (active_physicalGaugeFactor_nonzero R)

theorem rank_one_actual_ramond_square (L:PhysicalHalfLift Y H){z:CoeffPoint 1}
    (R:ActiveOriginalVacuum k τ Y z)(a:Fin 4):
    (physicalHalfRatio H (chosenLowerGaugeLift z 0) (chosenUpperGaugeLift z 0) a)^2=
      rankOnePhysicalRamondSquare Y (upperTuple z 0/lowerTuple z 0) a:=by
  rw [physical_halfRatio_square L (chosenLowerGaugeLift_square z 0) (chosenUpperGaugeLift_square z 0)]
  unfold rankOnePhysicalRamondSquare
  split_ifs
  · have E:lowerTuple z 0/upperTuple z 0=(upperTuple z 0/lowerTuple z 0)⁻¹:=(inv_div _ _).symm
    rw [E];exact (div_eq_mul_inv _ _).symm
  · rfl

theorem rank_one_actual_half_letter_rate (hk:0<k){z:CoeffPoint 1}(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(u:ℂ)(a:Fin 4):
    let w:=actualChemicalHolonomyDrift R h u
    physicalHalfLetterLogRate h (lowerTuple w 0) (upperTuple w 0) a=rankOnePhysicalSourceRate k h u a:=by
  dsimp only
  have E:=rank_one_actual_drift_relative hk R h u
  unfold physicalHalfLetterLogRate rankOnePhysicalSourceRate
  split_ifs
  · linear_combination -(1/2:ℂ)*E
  · linear_combination (1/2:ℂ)*E

theorem rank_one_actual_orbital_log_rate_closed(hk:0<k)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    {z:CoeffPoint 1}(R:ActiveOriginalVacuum k τ Y z)(h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(g:ℕ)(n:Fin 4→ℤ):
    actualAllGenusOrbitalLogRate g n k Y H z (actualChemicalHolonomyDrift R h u) h=
      rankOnePhysicalOrbitalLogRate g n k Y (upperTuple z 0/lowerTuple z 0) h u:=by
  unfold actualAllGenusOrbitalLogRate rankOnePhysicalOrbitalLogRate
  rw [rank_one_actual_gauge_response_zero ny B R h HB u,mul_zero,zero_add]
  apply sum_congr rfl
  intro a _
  unfold actualRamondMatterLogRate physicalRamondLogScore
  rw [Fin.sum_univ_one,Fin.sum_univ_one,rank_one_actual_ramond_square L R,
    rank_one_actual_half_letter_rate hk R h u]

#print axioms rank_one_actual_drift_relative
#print axioms rank_one_actual_gauge_response_zero
#print axioms rank_one_actual_orbital_log_rate_closed
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
