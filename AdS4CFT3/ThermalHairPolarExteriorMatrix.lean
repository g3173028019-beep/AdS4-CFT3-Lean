import AdS4CFT3.ThermalHairPolarEinsteinTransport
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The physical polar evolution is a continuous operator of finite rank

The radius dependence is continuous in the *operator norm* on the whole
open exterior, not just along a trial trajectory. We build it from the five
actual columns at the coordinate polarizations. At fixed radius every
entry is polynomial in spectral frequency; the only denominators are
real background functions already shown nonzero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton
open Set Filter
open scoped Topology

def linearModel (r d s Z p V U γ lam z : ℂ) : Vec→ₗ[ℂ]Vec where
  toFun:=vectorField r d s Z p V U γ lam z
  map_add' x y:=by funext i;fin_cases i <;> dsimp [vectorField,transverseSlope] <;> ring
  map_smul' a w:=by funext i;fin_cases i <;> dsimp [vectorField,transverseSlope] <;> ring

def coordinate (i : Fin 5) : Vec→L[ℂ]ℂ:=ContinuousLinearMap.proj i
def column (i : Fin 5) : Vec→L[ℂ](Vec→L[ℂ]Vec) :=
  ContinuousLinearMap.smulRightL ℂ ℂ ℂ Vec Vec (coordinate i)

def evolutionOperator (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) : Vec→L[ℂ]Vec :=
  ∑i:Fin 5,(column i) (dyn g γ lam D S φ z r (Pi.single i 1))

set_option maxHeartbeats 700000 in
theorem original_matrix (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) (w : Vec) :
    evolutionOperator g γ lam D S φ z r w=dyn g γ lam D S φ z r w := by
  let E:=linearModel (r:ℂ) (D r) (S r) (qOrbitSlope D S r) (deriv φ r:ℝ) (qPotentialD g (φ r))
    (profileMass g (φ r)) γ lam z
  have h:(∑i:Fin 5,w i • Pi.single i (1:ℂ):Vec)=w:=by
    funext j;simp [Pi.single_apply]
  change (∑i:Fin 5,(column i) (E (Pi.single i 1))) w=E w
  change (ContinuousLinearMap.apply ℂ Vec w) (∑i:Fin 5,(column i) (E (Pi.single i 1)))=E w
  rw [map_sum]
  change (∑i:Fin 5,w i • E (Pi.single i 1))=E w
  calc
    _ = E (∑i:Fin 5,w i • Pi.single i (1:ℂ)) := by simp
    _ = E w := by rw [h]

lemma dyn_continuous_radius {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (Z : ∀ r,R<r → 0<qOrbitSlope D S r) (P : ∀ r,R<r → DifferentiableAt ℝ φ r)
    (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r) (z : ℂ) (w : Vec) :
    ContinuousOn (fun r=>dyn g γ lam D S φ z r w) (Ioi R) := by
  intro r e
  have B:=actual_background_jet A e (P r e) (PP r e)
  have d:=B.lapse.continuousAt;have s:=B.speed.continuousAt;have p:=B.scalar.continuousAt
  have v:=B.potential.continuousAt;have j:=B.redshift.continuousAt
  have u:ContinuousAt (fun t=>(profileMass g (φ t):ℂ)) r:=
    Complex.continuous_ofReal.continuousAt.comp (show Continuous (profileMass g) by unfold profileMass;fun_prop).continuousAt |>.comp (P r e).continuousAt
  have rn:=Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'
  have sn:=Complex.ofReal_ne_zero.mpr (A.speed r e).ne'
  have en:=Complex.ofReal_ne_zero.mpr (Z r e).ne'
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro i;fin_cases i <;> dsimp [dyn,vectorField,transverseSlope] <;>
    fun_prop (disch:=first | assumption | positivity | exact mul_ne_zero (pow_ne_zero 2 rn) sn)

theorem operator_continuous_radius {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (Z : ∀ r,R<r → 0<qOrbitSlope D S r) (P : ∀ r,R<r → DifferentiableAt ℝ φ r)
    (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r) (z : ℂ) :
    ContinuousOn (evolutionOperator g γ lam D S φ z) (Ioi R) := by
  apply continuousOn_finsetSum
  intro i hi
  exact (column i).continuous.comp_continuousOn (dyn_continuous_radius A Z P PP z _)

#print axioms operator_continuous_radius
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton
