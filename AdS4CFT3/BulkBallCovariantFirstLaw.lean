import AdS4CFT3.BulkBallBoundaryWardModes
import AdS4CFT3.BulkBallTimeGaussProjection

/-!
# Assembling the linearized Poincaré Einstein/entanglement equivalence

The projection is now supplied by the *finite* unit-normal Gauss identity
on a differentiable family, while the radial normalization is supplied
by the actual FG momentum and trace Ward coefficients. The perturbation
may vary its extrinsic curvature at first order. These are kinematic
and boundary inputs independent of whether the bulk field equations hold.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.BulkBallGravity
open BulkBallTomography

structure GaussFamily {L G : ℝ} (s : SliceProfile L G) (P : HalfSpace) (E : Tensor) (k : Fin 6) where
  invMetric : ℝ→ThreeMatrix
  extrinsic : ℝ→ThreeMatrix
  dMetric : ThreeMatrix
  dExtrinsic : ThreeMatrix
  scalar : ℝ→ℝ
  matter : ℝ→ℝ
  normal : ℝ→ℝ
  cosmological : ℝ
  gm : ∀i j,HasDerivAt (fun η=>invMetric η i j) (dMetric i j) 0
  km : ∀i j,HasDerivAt (fun η=>extrinsic η i j) (dExtrinsic i j) 0
  backgroundK : ∀i j,extrinsic 0 i j=0
  intrinsic : HasDerivAt scalar (fgScalar L s.A s.B s.C P.1 P.2.1 P.2.2) 0
  stress : HasDerivAt matter (s.energy P.1 P.2.1 P.2.2) 0
  gauss : normal=fullNormal invMetric extrinsic scalar matter cosmological G
  projected : HasDerivAt normal (spatialProbe L (P.2.2:ℝ) E k) 0

theorem all_disks_iff_einstein_with_ward_coefficients {L G : ℝ} (lp : 0<L) (gp : 0<G) (E : Residual)
    (A : Fin 6→ℝ→SliceProfile L G) (S : ∀p,symmetric (E p))
    (regular : radialRegular E) (bianchi : divergenceFree L E) (B : BoundaryJet G E)
    (momentum : ∀p j,3*(B.momentum p j 0)/2=8*π*G*B.momentumSource p j)
    (trace : ∀p,-(3*B.trace p 0)=8*π*G*B.traceSource p)
    (C : ∀k τ,Continuous (fun P=>spatialProbe L (P.2.2:ℝ) (E (slicePoint (velocity k) τ P)) k))
    (families : ∀k τ (P : HalfSpace),0<(P.2.2:ℝ)→
      GaussFamily (A k τ) P (E (slicePoint (velocity k) τ P)) k) :
    (∀k τ,diskLaws (A k τ)) ↔ (∀p:Four,0<p 3→∀i j,E p i j=0) := by
  obtain ⟨W,V⟩:=ward_from_coefficients B momentum trace
  apply boosted_disk_atlas_iff lp gp E A S regular bianchi W V C
  intro k τ P Z; let F:=families k τ P Z
  exact normal_projection_from_gauss_family (A k τ) P _ k F.cosmological F.gm F.km F.backgroundK
    F.intrinsic F.stress F.gauss F.projected

#print axioms all_disks_iff_einstein_with_ward_coefficients
end AdS4CFT3.BulkBallGravity
