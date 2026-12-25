import AdS4CFT3.BulkBallCartesianFirstLaw
import AdS4CFT3.BulkBallOffcenterRenormalizedRT

/-!
# Disk first law in terms of the renormalized HRT derivative and CFT stress

This statement contains no effective area variable: take the derivative
of the vacuum-subtracted induced-area functional, integrate the boundary
stress against the vacuum ball modular weight, and compare with bulk
matter energy. For every center and radius these equalities determine
the entire linearized Hamiltonian component on the slice.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS4CFT3.BulkBallGravity
open BulkBallTomography

def offcenterEntropy (L G a b R : ℝ) (A B C : Field) := renSubtracted (faceBox R 0)
  (fun q=>L^2*R^2*sin (q 0)/(4*G)) (fun q=>capPt a b R q 2)
  (fun q=>(capFields a b R A B C q).1) (fun q=>(capFields a b R A B C q).2)

theorem subtraction_is_area (L G R θ φ z a b c η : ℝ) :
    renRaw (L^2*R^2*sin θ/(4*G)) z (tanTr θ φ a b c) (tanDet θ φ a b c) η=
      (capDensity L R θ φ z a b c η-capDensity L R θ φ z a b c 0)/(4*G) := by
  simp [renRaw,capDensity,cut_gram_exact,detPolynomial]; ring

def byStress (L G : ℝ) (A C : Field) (x y : ℝ) := 3*L^2/(16*π*G)*(A x y 0+C x y 0)
def wardEnergy (L G : ℝ) (A C : Field) (a b R : ℝ) :=
  ∫q in faceBox R 1,
    (q 0)*(π/R)*(R^2-(q 0)^2)*byStress L G A C (a+q 0*cos (q 1)) (b+q 0*sin (q 1))
theorem boundary_normalization (L : ℝ) {G R : ℝ} (gp : 0<G) (rp : 0<R) (A C : Field) (a b : ℝ) :
    wardEnergy L G A C a b R=boundaryK L G A C a b R := by
  unfold wardEnergy boundaryK
  rw [←integral_const_mul]
  apply integral_congr_ae; apply ae_of_all; intro q
  unfold diskBoundary byStress; dsimp only []
  field_simp [gp.ne',rp.ne',pi_ne_zero] <;> ring

def fieldContinuous (A : Field) := Continuous (coordField A)
theorem continuous_on_cap {A : Field} (M : fieldContinuous A) (a b R : ℝ) : Continuous (onCap a b R A) := by
  have H : Continuous (capPt a b R) := by
    apply continuous_pi; intro i; fin_cases i <;> simp [capPt,location,rad] <;> fun_prop
  exact M.comp H

theorem physical_balance_iff_local {L G : ℝ} (lp : 0<L) (gp : 0<G) {A B C : Field}
    (I : SmoothJets A) (J : SmoothJets B) (K : SmoothJets C) (e : Field)
    (CA : fieldContinuous A) (CB : fieldContinuous B) (CC : fieldContinuous C)
    (H : ∀a b R,0<R→ContDiff ℝ 1 (metricCurrent a b R A B C))
    (GM : Measurable (geometricStress L G A B C)) (EM : Measurable (measuredStress e))
    (GI : Integrable (geometricStress L G A B C) cartMeasure) (EI : Integrable (measuredStress e) cartMeasure) :
    (∀a b R,0<R→wardEnergy L G A C a b R-deriv (offcenterEntropy L G a b R A B C) 0=
      modularSignal L cartMeasure (measuredStress e) a b R) ↔
    ∀ᵐ P ∂cartMeasure,fgScalar L A B C P.1 P.2.1 P.2.2=16*π*G*e P.1 P.2.1 P.2.2 := by
  have D (a b R : ℝ) (h : 0<R) : deriv (offcenterEntropy L G a b R A B C) 0=deltaRT L G A B C a b R :=
    (actual_subtracted_area_d gp h a b (continuous_on_cap CA a b R)
      (continuous_on_cap CB a b R) (continuous_on_cap CC a b R)).deriv
  rw [←all_boundary_disks_iff_local_gravity lp gp I J K e H GM EM GI EI]
  constructor <;> intro h a b R rp
  · rw [←boundary_normalization L gp rp A C a b,←D a b R rp]; exact h a b R rp
  · rw [boundary_normalization L gp rp,D a b R rp]; exact h a b R rp

#print axioms physical_balance_iff_local
end AdS4CFT3.BulkBallGravity
