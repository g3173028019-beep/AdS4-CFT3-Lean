import AdS4CFT3.DiskQESAngularCompactCurrentGreenIdentity
import AdS4CFT3.DiskQESAngularExactWeakAreaStrictMonotonicity
import AdS4CFT3.DiskQESAngularExactWeakQESStationarity

/-!
# Actual compact nonradial inverse-flux state model
Prescribe real physical radial/angular momenta J,K with
actual compact current regularity, pointwise half-
saturation, and actual curl-compatible inverse slopes.
The reconstructed compact-anchored graph is a genuine
physical periodic graph, and its actual area momentum
is exactly the supplied J,K. The resulting state force
is their genuine measured divergence divided by ε.
This provides a solution-specific exact finite-slope
bound for specified nonradial compatible flux data;
it is stronger than a Galerkin approximation but is
not an arbitrary state-source existence theorem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def inverseFluxRadialField (J K : ℝ→ℝ→ℝ) (t φ : ℝ):ℝ:=
  exactNonradialInverseRadial t (J t φ) (K t φ)

def inverseFluxAngularField (J K : ℝ→ℝ→ℝ) (t φ : ℝ):ℝ:=
  exactNonradialInverseAngular t (J t φ) (K t φ)

structure CompatibleNonradialFluxModel (a b : ℝ) (J K : ℝ→ℝ→ℝ):Prop where
  current : CompactPhysicalCurrentData a b J K
  halfSaturation : ∀t∈Ioo (0:ℝ) 1,∀φ,t^2*exactNonradialFluxQuad t (J t φ) (K t φ)≤1/2
  slopes : CompatibleCompactPhysicalSlopes a b (inverseFluxRadialField J K) (inverseFluxAngularField J K)

def compatibleNonradialFluxGraph (a : ℝ) (J K : ℝ→ℝ→ℝ):ℝ→ℝ→ℝ :=
  compactCompatibleSlopeGraph a (inverseFluxRadialField J K)

theorem compatible_nonradial_flux_graph_physical {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K):
    PhysicalFiniteGraph (compatibleNonradialFluxGraph a J K) :=
  compact_compatible_graph_physical S.slopes (fun t T φ=>
    (exact_nonradial_inverse_scaled_slope_half_saturation T (S.halfSaturation t T φ)).2)

theorem compatible_nonradial_flux_graph_periodic {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K):
    CirclePeriodicGraph (compatibleNonradialFluxGraph a J K) :=
  compact_compatible_graph_periodic S.slopes

theorem compatible_nonradial_flux_graph_exact_momenta {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    let h:=compatibleNonradialFluxGraph a J K
    radialMomentum t (graphRadial h t φ) (graphAngular h t φ)=J t φ ∧
      angularMomentum t (graphRadial h t φ) (graphAngular h t φ)=K t φ := by
  dsimp only
  have R:graphRadial (compatibleNonradialFluxGraph a J K) t φ=inverseFluxRadialField J K t φ:=
    (compact_compatible_graph_radial_derivative S.slopes t φ).deriv
  have A:graphAngular (compatibleNonradialFluxGraph a J K) t φ=inverseFluxAngularField J K t φ:=
    (compact_compatible_graph_angular_derivative S.slopes t φ).deriv
  rw [R,A]
  have D:0<exactNonradialFluxGap t (J t φ) (K t φ):=
    (by norm_num : (0:ℝ)<1/2).trans_le (exact_nonradial_inverse_scaled_slope_half_saturation T (S.halfSaturation t T φ)).1
  exact ⟨exact_nonradial_radial_momentum_inverse T D,exact_nonradial_angular_momentum_inverse T D⟩

def compatibleNonradialFluxSource (eps : ℝ) (J K : ℝ→ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  (compactCurrentRadialDiv J x+compactCurrentAngularDiv K x)/eps

theorem compatible_nonradial_flux_source_memLp {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (eps : ℝ):
    MemLp (compatibleNonradialFluxSource eps J K) 2 diskMeasure := by
  have H:= (S.current.radialDivL2.add S.current.angularDivL2).const_mul eps⁻¹
  have E:compatibleNonradialFluxSource eps J K=fun x=>eps⁻¹*((compactCurrentRadialDiv J+compactCurrentAngularDiv K) x):=by
    funext x
    unfold compatibleNonradialFluxSource
    rw [Pi.add_apply,div_eq_mul_inv,mul_comm]
  rw [E]
  exact H

def compatibleNonradialStateForce {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (eps : ℝ):DiskGradientL2 :=
  (compatible_nonradial_flux_source_memLp S eps).toLp (compatibleNonradialFluxSource eps J K)

def compatibleNonradialStateEntropy {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (eps : ℝ) (z : DiskGradientL2):ℝ:=
  inner ℝ (compatibleNonradialStateForce S eps) z

theorem compatible_nonradial_state_directional_force {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (eps : ℝ) (z : DiskGradientL2):
    StateDirectionalForceAt (compatibleNonradialStateEntropy S eps) z (compatibleNonradialStateForce S eps) := by
  intro w
  have E:(fun s:ℝ=>compatibleNonradialStateEntropy S eps (z+s • w))=
      fun s=>inner ℝ (compatibleNonradialStateForce S eps) z+s*inner ℝ (compatibleNonradialStateForce S eps) w:=by
    funext s
    unfold compatibleNonradialStateEntropy
    rw [inner_add_right,real_inner_smul_right]
  rw [E]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ (compatibleNonradialStateForce S eps) w)).const_add
    (inner ℝ (compatibleNonradialStateForce S eps) z)

theorem compatible_nonradial_state_entropy_convex {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (eps : ℝ):
    ConvexOn ℝ univ (compatibleNonradialStateEntropy S eps) := by
  refine ⟨convex_univ,?_⟩
  intro x X y Y c d C D CD
  unfold compatibleNonradialStateEntropy
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rfl

#print axioms compatible_nonradial_flux_graph_exact_momenta
#print axioms compatible_nonradial_state_directional_force
end AdS4CFT3.DiskQES.Angular
