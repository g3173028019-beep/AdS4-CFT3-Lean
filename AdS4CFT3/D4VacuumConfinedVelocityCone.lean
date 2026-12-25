import AdS4CFT3.D4VacuumConsistentBlockSector

/-! # Exact tangent cones inside the unexcited cross-stack sector

Block-confined nonlinear paths have a sharp iff criterion rather than merely
a sufficient gluing rule. The positive matrix potential rules out cancellation
between adjacent stacks. Once re-embedded in the unrestricted field space,
the explicit curved/straight distinction persists even with arbitrary
finite-rank spectator vacua. -/
noncomputable section
namespace AdS4CFT3.D4VacuumConfinedVelocityCone
open Filter Topology
open ABJM (normalizedPotential)
open D4VacuumMatterVariation (Field)
open D4VacuumNonlinearStackEmbedding (embedding together)
open D4VacuumConsistentBlockSector (index block_entry)
open D4VacuumTangentCone (HasVelocity IsVelocity)
theorem inject {r s:ℕ} {Y Z:Field r} {W T:Field s} (h:together Y W=together Z T) : Y=Z ∧ W=T := by
  constructor
  · funext a;ext i j;have e:=congrArg (fun M:Field (r+s)=>M a (index (Sum.inl i)) (index (Sum.inl j))) h
    simpa only [block_entry,Matrix.fromBlocks_apply₁₁] using e
  · funext a;ext i j;have e:=congrArg (fun M:Field (r+s)=>M a (index (Sum.inr i)) (index (Sum.inr j))) h
    simpa only [block_entry,Matrix.fromBlocks_apply₂₂] using e
theorem positive {r:ℕ} (Y:Field r) : 0≤normalizedPotential Y := by
  rw [D4VacuumMatterVariation.actual_potential];apply D4VacuumMatterVariation.size_nonnegative
theorem vac_iff {r s:ℕ} (Y:Field r) (W:Field s) :
    normalizedPotential (together Y W)=0 ↔ normalizedPotential Y=0 ∧ normalizedPotential W=0 := by
  rw [D4VacuumNonlinearStackEmbedding.full_action]
  exact add_eq_zero_iff_of_nonneg (positive Y) (positive W)
theorem velocity_iff {r s:ℕ} (f:ℝ→Field r) (g:ℝ→Field s) (Z:Field r) (T:Field s) :
    HasVelocity (fun t=>together (f t) (g t)) (together Z T) ↔ HasVelocity f Z ∧ HasVelocity g T := by
  refine ⟨?_,fun ⟨a,b⟩=>D4VacuumConsistentBlockSector.velocities a b⟩
  intro h;constructor
  · intro a i j;simpa only [block_entry,Matrix.fromBlocks_apply₁₁] using h a (index (Sum.inl i)) (index (Sum.inl j))
  · intro a i j;simpa only [block_entry,Matrix.fromBlocks_apply₂₂] using h a (index (Sum.inr i)) (index (Sum.inr j))
theorem confined {r s:ℕ} (Y Z:Field r) (W T:Field s) :
    (∃f:ℝ→Field r,∃g:ℝ→Field s,together (f 0) (g 0)=together Y W ∧
      HasVelocity (fun t=>together (f t) (g t)) (together Z T) ∧
      ∀ᶠt in 𝓝[≠] (0:ℝ),normalizedPotential (together (f t) (g t))=0) ↔
      IsVelocity Y Z ∧ IsVelocity W T := by
  constructor
  · rintro ⟨f,g,h,d,v⟩;obtain ⟨f0,g0⟩:=inject h;obtain ⟨fd,gd⟩:=(velocity_iff ..).mp d
    exact ⟨⟨f,f0,fd,v.mono fun t e=>((vac_iff ..).mp e).1⟩,⟨g,g0,gd,v.mono fun t e=>((vac_iff ..).mp e).2⟩⟩
  · rintro ⟨⟨f,f0,fd,fv⟩,⟨g,g0,gd,gv⟩⟩
    refine ⟨f,g,by rw [f0,g0],D4VacuumConsistentBlockSector.velocities fd gd,?_⟩
    filter_upwards [fv,gv] with t u v;exact (vac_iff ..).mpr ⟨u,v⟩

theorem affine {r s:ℕ} (Y Z:Field r) (W T:Field s) (t:ℝ):
    together (Y+t • Z) (W+t • T)=together Y W+t • together Z T := by
  funext a
  change ((embedding r s).restrictScalars ℝ) ((Y a,W a)+t • (Z a,T a)) =
    ((embedding r s).restrictScalars ℝ) (Y a,W a)+t • ((embedding r s).restrictScalars ℝ) (Z a,T a)
  rw [map_add,map_smul]
theorem curved_with_spectator {s:ℕ} {W:Field s} (h:normalizedPotential W=0) :
    let Y:=together (D4VacuumEnhancedCommutators.axis 2) W
    let Z:=together D4VacuumCurvedNotStraight.Z (0:Field s)
    IsVelocity Y Z ∧ ∀t:ℝ,t≠0 → 0<normalizedPotential (Y+t • Z) := by
  dsimp only
  have stationary:IsVelocity W 0:=by
    refine ⟨fun _=>W,rfl,fun _ _ _=>hasDerivAt_const 0 _,Filter.Eventually.of_forall fun _=>h⟩
  refine ⟨D4VacuumConsistentBlockSector.glue D4VacuumCurvedNotStraight.integrated stationary,?_⟩
  intro t ne
  rw [←affine,smul_zero,add_zero]
  exact D4VacuumNonlinearStackEmbedding.obstruction_persists (t:=t) h ne

end AdS4CFT3.D4VacuumConfinedVelocityCone
#print axioms AdS4CFT3.D4VacuumConfinedVelocityCone.confined
#print axioms AdS4CFT3.D4VacuumConfinedVelocityCone.curved_with_spectator
