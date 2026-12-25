import AdS4CFT3.MellinOddKKContinuousPrimaryAngular
import AdS4CFT3.MellinOddKKPhysicalCollinearKernel
/-!
# Absolute SL(2) collinear kernel on the whole regular charge ray

All expressions here are in the archival rational-charge Mack system
itself. The angular reduction does not interpolate from a finite
collection of external charges; the only coordinate lemmas required
are the two universal Newton basis identities.
-/
namespace AdS4CFT3.MellinOddKKContinuousCollinearColumn
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀ head₀ mag₀ mesh₀ block₀ newton₀)
open MellinOddKKMixedLegBarnesMoment (measure ordinary RisingBasis)
open MellinOddKKPrimaryColumnCollapse (single)
open MellinOddKKPrimaryBarnesOrthogonality (origin fixed derivative)
open MellinOddKKPhysicalCollinearKernel (kernel opposite normalize)
open MellinOddKKNodeKinematics (original eta tau abscissa)
noncomputable section

theorem quadrature {A:ℚ} (hA:1/2<A) (J n:ℕ) (basis:RisingBasis J):
    mesh₀ A J 0 n=origin A J*fixed A n J*((J.factorial:ℚ)*newton₀ (fun m=>poch (A+m) n) J):=by
  have f:(fun m=>original (3/2) (eta A J) (tau A 0) (abscissa A 0 m) J)=
      origin A J • (fun m:ℕ=>single J (A+m) (-(m:ℚ))):=by
    funext m;exact MellinOddKKContinuousPrimaryAngular.original_node hA J m
  unfold mesh₀;simp only [Nat.cast_zero,add_zero]
  rw [←ordinary,f,map_smul,smul_eq_mul,derivative (by linarith:0<A) n J basis];ring

theorem column {p:ℚ} (hp:1<p) (i J n:ℕ) (basis:RisingBasis J)
    (newt:∀A:ℚ,newton₀ (fun m=>poch (A+m) n) J=opposite A n J):
    block₀ p i J 0 n=head₀ p i J*kernel (a₀ p+i) J n:=by
  have H:1/2<a₀ p+(i:ℚ):=by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
  unfold block₀;dsimp only
  rw [quadrature H J n basis,newt,mul_assoc,normalize H]

#print axioms column
end
end AdS4CFT3.MellinOddKKContinuousCollinearColumn
