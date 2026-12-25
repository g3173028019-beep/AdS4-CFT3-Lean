import AdS4CFT3.D4MixedBlockLayout
import AdS4CFT3.D4MixedCentralFlavorCone
import AdS4CFT3.D4MixedOrbitSlice
import AdS4CFT3.D4VacuumMixedStackTangentObstruction

/-! # Reduction of arbitrary mixed velocities to their occupied and empty stacks

One block layout may have any multiplicities and any number of occupied
stacks. All different stack representatives are separated in the Hopf-phase
discriminant; the rank-zero case is admitted. The Hessian removes off-block
gauge legs. Inside an occupied block the directly derived quadratic bracket
is necessary for every unrestricted curve. Imposing the cubic empty-block
equation as well is sufficient: independent exact vacuum curves are glued
and the removed gauge orbit is restored. -/
noncomputable section
namespace AdS4CFT3.D4MixedLayoutSlice
open Matrix
open D4MixedBlockLayout (Layout Fields assemble restrictField join sameBlock)
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHiggsGram (gap)
open D4VacuumColorBlocks (diagonalField)
open D4VacuumFlatDirectionOrders (central)
open D4VacuumMatterVariation (Field tangent quadratic)
open D4VacuumTangentCone (IsVelocity)
open ABJM (normalizedPotential)
def positions {n:ℕ} (P:Layout n) (a:Fin P.count→V):Fin n→V:=fun i=>a (P.index.symm i).1
def background {n:ℕ} (P:Layout n) (a:Fin P.count→V) := assemble P (fun c=>central (n:=P.rank c) (a c))
def Distinct {n:ℕ} (P:Layout n) (a:Fin P.count→V) := ∀c d,c≠d→gap (a c) (a d)≠0
theorem slot {n:ℕ} (P:Layout n) (a:Fin P.count→V) (c:Fin P.count) (i:Fin (P.rank c)) :
    positions P a (P.index ⟨c,i⟩)=a c := by simp [positions]
theorem diagonal {n:ℕ} (P:Layout n) (a:Fin P.count→V) : background P a=diagonalField (positions P a) := by
  funext b;ext i j;obtain ⟨⟨c,i⟩,rfl⟩:=P.index.surjective i;obtain ⟨⟨d,j⟩,rfl⟩:=P.index.surjective j
  by_cases e:c=d
  · subst d;by_cases z:i=j
    · subst j;simp [background,assemble,D4MixedBlockLayout.inner,central,diagonalField,slot]
    · have ne:P.index ⟨c,i⟩≠P.index ⟨c,j⟩:=by simpa using z
      simp [background,assemble,D4MixedBlockLayout.inner,central,diagonalField,Matrix.diagonal_apply_ne _ ne,
        Matrix.diagonal_apply_ne _ z]
  · have ne:P.index ⟨c,i⟩≠P.index ⟨d,j⟩:=fun h=>e (congrArg Sigma.fst (P.index.injective h))
    simp [background,assemble,D4MixedBlockLayout.outer P _ e,diagonalField,Matrix.diagonal_apply_ne _ ne]
theorem same_iff {n:ℕ} (P:Layout n) {a:Fin P.count→V} (d:Distinct P a) (i j:Fin n) :
    gap (positions P a i) (positions P a j)=0 ↔ sameBlock P i j := by
  change gap (a _) (a _)=0 ↔ (P.index.symm i).1=(P.index.symm j).1
  constructor
  · intro h;by_contra e;exact d _ _ e h
  · intro h;rw [h,D4MixedOrbitSlice.gap_self]
theorem slice {n:ℕ} (P:Layout n) {a:Fin P.count→V} (d:Distinct P a) (Z:Field n) :
    D4MixedOrbitSlice.keep (positions P a) Z=assemble P (restrictField P Z) := by
  funext b;ext i j;rw [D4MixedBlockLayout.diagonal_cut,D4MixedOrbitSlice.keep]
  by_cases e:sameBlock P i j
  · rw [if_pos e,if_pos ((same_iff P d i j).mpr e)]
  · rw [if_neg e,if_neg (fun h=>e ((same_iff P d i j).mp h))]
theorem reduction {n:ℕ} (P:Layout n) {a:Fin P.count→V} (d:Distinct P a) (Z:Field n) :
    IsVelocity (background P a) Z ↔ quadratic (background P a) Z=0 ∧
      IsVelocity (background P a) (assemble P (restrictField P Z)) := by
  rw [diagonal];simpa only [slice P d] using D4MixedOrbitSlice.equivalent (positions P a) Z
theorem compressed_second {n:ℕ} (P:Layout n) (a:Fin P.count→V) (Z:Fields P)
    (h:IsVelocity (background P a) (assemble P Z)) (c:Fin P.count) :
    tangent (Z c) (central (a c))=0 := by
  have diag:=diagonal P a;rw [diag] at h
  funext b d e;ext i j
  have coll:gap (positions P a (P.index ⟨c,i⟩)) (positions P a (P.index ⟨c,j⟩))=0:=by
    rw [slot,slot,D4MixedOrbitSlice.gap_self]
  have q:=D4VacuumMixedStackTangentObstruction.every_collision (positions P a) h _ _ coll b d e
  rw [←diag] at q
  change tangent (assemble P Z) (assemble P (fun c=>central (a c))) b d e (P.index ⟨c,i⟩) (P.index ⟨c,j⟩)=0 at q
  rw [D4MixedBlockLayout.tangent_join,D4MixedBlockLayout.inner] at q;exact q
def LocalTests {n:ℕ} (P:Layout n) (a:Fin P.count→V) (Z:Field n):Prop := ∀c,
  if a c=0 then normalizedPotential (restrictField P Z c)=0 else tangent (restrictField P Z c) (central (a c))=0
theorem sufficient {n:ℕ} (P:Layout n) {a:Fin P.count→V} (d:Distinct P a) (Z:Field n)
    (q:quadratic (background P a) Z=0) (localTests:LocalTests P a Z) : IsVelocity (background P a) Z := by
  apply (reduction P d Z).mpr;refine ⟨q,D4MixedBlockLayout.glue P _ _ ?_⟩
  intro c;exact (D4MixedCentralFlavorCone.classification ..).mpr (localTests c)
theorem occupied_necessity {n:ℕ} (P:Layout n) {a:Fin P.count→V} (d:Distinct P a) (Z:Field n)
    (h:IsVelocity (background P a) Z) :
    quadratic (background P a) Z=0 ∧ ∀c,tangent (restrictField P Z c) (central (a c))=0 := by
  obtain ⟨q,t⟩:=(reduction P d Z).mp h;exact ⟨q,compressed_second P a _ t⟩

end AdS4CFT3.D4MixedLayoutSlice
#print axioms AdS4CFT3.D4MixedLayoutSlice.sufficient
#print axioms AdS4CFT3.D4MixedLayoutSlice.occupied_necessity
