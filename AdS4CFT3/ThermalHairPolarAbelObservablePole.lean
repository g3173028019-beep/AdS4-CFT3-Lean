import AdS4CFT3.ThermalHairPolarAbelUVSeparation
import AdS4CFT3.ThermalHairPolarSpectralVisiblePole
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Genuine simple poles of the coupled compact stress/scalar response

At any frequency where the two ingoing amplitude columns extend
holomorphically and are independent at an ordinary cut, a simple zero
of the physical source determinant cannot cancel in every observable.
Ordinary independence is certified by adjoining three arbitrary Cauchy
columns into one invertible five-frame: no endpoint or incoming
condition is imposed on these extra three columns. One fixed physical
drive produces a divergent response and every two-row residue minor
vanishes. This does not assume a zero exists, or locate one.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
open Set Filter Complex Matrix Window
open scoped Topology

def separates (U V : BoundaryChannels) (z : ℂ) :=
  ∀c v : ℂ,c • observations U z+v • observations V z=0 → c=0 ∧ v=0

theorem independent_outputs {Y : Fin 5→BoundaryChannels} {z : ℂ}
    (n : (Matrix.of (fun i k=>observations (Y k) z i):Five).det≠0) :
    separates (Y 0) (Y 1) z := by
  let A:Five:=fun i k=>observations (Y k) z i
  intro c v e
  let q:=pack c v 0 0 0
  have z0:A.mulVec q=A.mulVec 0:=by
    rw [Matrix.mulVec_zero];funext i
    have eq:=congrFun e i
    simpa [q,pack,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,A,mul_comm] using eq
  have k:q=0:=Matrix.mulVec_injective_of_det_ne_zero n z0
  exact ⟨congrFun k 0,congrFun k 1⟩

theorem true_output_visibility (U V : BoundaryChannels) {z : ℂ} (S : separates U V z)
    (γ lam A B κ : ℂ) (μ : ℝ) :
    (fixedMatrix U V).observable (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) z ∧
    (mixedMatrix U V κ μ).observable (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) z :=by
  constructor
  · intro c v m a o
    have h:=congrFun o 0;have j:=congrFun o 1;have b:=congrFun o 4
    dsimp [fixedMatrix] at m a
    dsimp [BoundaryChannels.dirFields,BoundaryChannels.current,BoundaryChannels.sigma,scalarDensity,BoundaryChannels.betaAt,pack] at h j b
    apply S c v;funext i;fin_cases i <;> dsimp [observations,pack]
    · linear_combination (norm:=ring) 2*h
    · linear_combination (norm:=ring) -2*j-2*z*h
    · exact m
    · linear_combination (norm:=ring) b-2*B*m-(Real.log μ:ℂ)*a
    · exact a
  · intro c v m k o
    have h:=congrFun o 0;have j:=congrFun o 1;have a:=congrFun o 4
    dsimp [mixedMatrix,BoundaryChannels.source,BoundaryChannels.betaAt] at m k
    dsimp [BoundaryChannels.mixFields,BoundaryChannels.dirFields,BoundaryChannels.current,BoundaryChannels.sigma,scalarDensity,pack] at h j a
    apply S c v;funext i;fin_cases i <;> dsimp [observations,pack]
    · linear_combination (norm:=ring) 2*h
    · linear_combination (norm:=ring) -2*j-2*z*h
    · exact m
    · linear_combination (norm:=ring) (κ-(Real.log μ:ℂ))*(a-2*A*m)-k
    · linear_combination (norm:=ring) a-2*A*m

theorem exterior_visible {a g γ lam : ℝ} {d s Z φ p : ℝ→ℝ} (H : RealExterior a d s Z φ p g)
    (D : ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p)
    {v : Fin 5→ℂ→Cell} {z : ℂ} (j : ∀k,AnalyticAt ℂ (v k) z)
    (ordinary : (Matrix.of (fun i k=>v k z i):Five).det≠0) (A B κ : ℂ) (μ : ℝ) :
    let U:=H.seedChannels γ lam (v 0);let V:=H.seedChannels γ lam (v 1)
    (fixedMatrix U V).observable (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) z ∧
    (mixedMatrix U V κ μ).observable (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) z :=
  true_output_visibility _ _ (independent_outputs (physical_boundary_matrix_nonsingular H D F j ordinary)) _ _ _ _ _ _

#print axioms exterior_visible
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
