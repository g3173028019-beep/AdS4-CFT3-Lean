import AdS4CFT3.TwistedABJMForestBoundaryRows
import AdS4CFT3.TwistedABJMForestNormalOperator
import AdS4CFT3.TwistedABJMStarRegularization
/-! # Exact desingularized microscopic coordinates on the entire forest
There is one normalized root amplitude and two independent normal
edge variables per odd path. Left-excess uses A-edge then B-edge;
right-excess uses B-edge then A-edge. Across either orientation
the primary node holonomies satisfy the same actual ratio recurrence
r_A/r_B. Secondary holonomies are reconstructed exactly, so the
chart parametrizes all physical pair constraints without redundant
variables. Different components retain their independent roots. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Filter Complex

abbrev Chart {C:Type*}(S:Shape C):=ℂ×Normals S.halfLength
namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

def leftValue(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):ℂ:=
  D.primaryLeftBoundary c j.val*Complex.exp (v ⟨c,leftLabel j⟩)

def rightValue(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):ℂ:=
  D.primaryRightBoundary c (j.val+1)*Complex.exp (v ⟨c,rightLabel j⟩)

def aNormal(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):ℂ:=
  match S.excess c with
  | .left=>D.leftValue c j v-1
  | .right=>D.rightValue c j v-1

def bNormal(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):ℂ:=
  match S.excess c with
  | .left=>1-D.rightValue c j v
  | .right=>1-D.leftValue c j v

def aRatio(c:C)(j:Fin (S.halfLength c))(p:Chart S):ℂ:=
  resolvedA P.a p.1 (D.aNormal c j p.2)
def bRatio(c:C)(j:Fin (S.halfLength c))(p:Chart S):ℂ:=
  resolvedB P.b p.1 (D.bNormal c j p.2)

def chainStep(c:C)(j:ℕ)(p:Chart S):ℂ:=
  if h:j<S.halfLength c then D.aRatio c ⟨j,h⟩ p/D.bRatio c ⟨j,h⟩ p else 1

def primarySeed(c:C)(i:ℕ):ℂ:=match S.excess c with
  | .left=>P.coordinate (D.componentAmplitude c) (i:ℤ)
  | .right=>P.b*P.coordinate (D.componentAmplitude c) ((i:ℤ)-(S.halfLength c:ℤ))

def secondarySeed(c:C)(j:ℕ):ℂ:=match S.excess c with
  | .left=>P.b*P.coordinate (D.componentAmplitude c) ((j:ℤ)+1)
  | .right=>P.coordinate (D.componentAmplitude c) ((j:ℤ)-(S.halfLength c:ℤ))

def primaryRoot(c:C)(v:Normals S.halfLength):ℂ:=
  D.primarySeed c 0*Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩/(k:ℂ))

def primaryAt(c:C)(i:ℕ)(p:Chart S):ℂ:=
  D.primaryRoot c p.2*∏j∈range i,D.chainStep c j p

def secondaryAt(c:C)(j:Fin (S.halfLength c))(p:Chart S):ℂ:=
  match S.excess c with
  | .left=>D.aRatio c j p*D.primaryAt c j.val p
  | .right=>D.primaryAt c j.val p/D.bRatio c j p

def actualLower(p:Chart S)(i:S.LowerVertices):ℂ:=
  if h:S.excess i.1=.left then D.primaryAt i.1 i.2.val p
  else D.secondaryAt i.1 ⟨i.2.val,by
    have H:=i.2.isLt
    cases E:S.excess i.1 with
    | left=>exact False.elim (h E)
    | right=>simpa [Shape.lowerSize,E] using H⟩ p

def actualUpper(p:Chart S)(j:S.UpperVertices):ℂ:=
  if h:S.excess j.1=.right then D.primaryAt j.1 j.2.val p
  else D.secondaryAt j.1 ⟨j.2.val,by
    have H:=j.2.isLt
    cases E:S.excess j.1 with
    | right=>exact False.elim (h E)
    | left=>simpa [Shape.upperSize,E] using H⟩ p

theorem leftValue_zero(c:C)(j:Fin (S.halfLength c)):D.leftValue c j 0=D.primaryLeftBoundary c j.val:=by
  simp [leftValue]
theorem rightValue_zero(c:C)(j:Fin (S.halfLength c)):D.rightValue c j 0=D.primaryRightBoundary c (j.val+1):=by
  simp [rightValue]

theorem aNormal_zero_ne(c:C)(j:Fin (S.halfLength c)):D.aNormal c j 0≠0:=by
  cases E:S.excess c
  · simp only [aNormal,E,D.leftValue_zero]
    exact sub_ne_zero.mpr (D.primaryLeft_nontrivial c j.isLt)
  · simp only [aNormal,E,D.rightValue_zero]
    exact sub_ne_zero.mpr (D.primaryRight_nontrivial c (by omega) j.isLt)
theorem bNormal_zero_ne(c:C)(j:Fin (S.halfLength c)):D.bNormal c j 0≠0:=by
  cases E:S.excess c
  · simp only [bNormal,E,D.rightValue_zero]
    exact sub_ne_zero.mpr (D.primaryRight_nontrivial c (by omega) j.isLt).symm
  · simp only [bNormal,E,D.leftValue_zero]
    exact sub_ne_zero.mpr (D.primaryLeft_nontrivial c j.isLt).symm

@[simp] theorem aRatio_zero_slice(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):
    D.aRatio c j (0,v)=P.a:=by simp [aRatio,resolvedA]
@[simp] theorem bRatio_zero_slice(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):
    D.bRatio c j (0,v)=P.b:=by simp [bRatio,resolvedB]

theorem primarySeed_nonzero(c:C)(i:ℕ):D.primarySeed c i≠0:=by
  cases E:S.excess c
  · simp only [primarySeed,E];exact P.coordinate_nonzero (D.componentAmplitude_nz c) _
  · simp only [primarySeed,E];exact mul_ne_zero P.b_ne (P.coordinate_nonzero (D.componentAmplitude_nz c) _)

theorem primarySeed_from_zero(c:C)(i:ℕ):D.primarySeed c i=D.primarySeed c 0*P.q^i:=by
  cases E:S.excess c
  · simp [primarySeed,E,Parameters.coordinate,zpow_natCast]
  · simp only [primarySeed,E,Parameters.coordinate,Nat.cast_zero,zero_sub]
    rw [zpow_sub₀ P.q_ne,zpow_neg,zpow_natCast]
    ring

theorem primaryAt_zero_slice(c:C){i:ℕ}(I:i≤S.halfLength c)(v:Normals S.halfLength):
    D.primaryAt c i (0,v)=D.primarySeed c i*Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩/(k:ℂ)):=by
  unfold primaryAt primaryRoot
  have E:(∏j∈range i,D.chainStep c j (0,v))=P.q^i:=by
    have H(j:ℕ)(J:j∈range i):D.chainStep c j (0,v)=P.q:=by
      have Lt:j<S.halfLength c:=(mem_range.mp J).trans_le I
      simp [chainStep,Lt,Parameters.q]
    rw [prod_congr rfl H,prod_const,card_range]
  rw [E,D.primarySeed_from_zero c i]
  ring

theorem secondary_seed_left_relation(c:C)(E:S.excess c=.left)(j:ℕ):
    D.secondarySeed c j=P.a*D.primarySeed c j:=by
  simp only [secondarySeed,primarySeed,E]
  rw [P.coordinate_shift,←mul_assoc]
  have H:P.b*P.q=P.a:=by unfold Parameters.q;field_simp [P.b_ne]
  rw [H]

theorem secondary_seed_right_relation(c:C)(E:S.excess c=.right)(j:ℕ):
    D.secondarySeed c j=D.primarySeed c j/P.b:=by
  simp only [secondarySeed,primarySeed,E]
  field_simp [P.b_ne]

theorem secondaryAt_zero_slice(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):
    D.secondaryAt c j (0,v)=D.secondarySeed c j.val*Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩/(k:ℂ)):=by
  cases E:S.excess c
  · simp only [secondaryAt,E,aRatio_zero_slice,D.primaryAt_zero_slice c j.isLt.le,D.secondary_seed_left_relation c E]
    ring
  · simp only [secondaryAt,E,bRatio_zero_slice,D.primaryAt_zero_slice c j.isLt.le,D.secondary_seed_right_relation c E]
    ring

theorem actualLower_zero(i:S.LowerVertices):D.actualLower (0,0) i=D.lowerRoot i:=by
  rcases i with ⟨c,i⟩
  by_cases E:S.excess c=.left
  · have I:i.val≤S.halfLength c:=by have H:=i.isLt;simp [Shape.lowerSize,E] at H;omega
    unfold actualLower lowerRoot normalizedLower
    simp only [dif_pos E,D.primaryAt_zero_slice c I,primarySeed,Shape.lowerLattice,E]
    simp
  · have R:S.excess c=.right:=by cases Z:S.excess c <;>simp_all
    unfold actualLower lowerRoot normalizedLower
    simp only [dif_neg E,secondaryAt_zero_slice,secondarySeed,Shape.lowerLattice,R]
    simp

theorem actualUpper_zero(j:S.UpperVertices):D.actualUpper (0,0) j=D.upperRoot j:=by
  rcases j with ⟨c,j⟩
  by_cases E:S.excess c=.right
  · have I:j.val≤S.halfLength c:=by have H:=j.isLt;simp [Shape.upperSize,E] at H;omega
    unfold actualUpper upperRoot normalizedUpper
    simp only [dif_pos E,D.primaryAt_zero_slice c I,primarySeed,Shape.upperLattice,E]
    simp
  · have R:S.excess c=.left:=by cases Z:S.excess c <;>simp_all
    unfold actualUpper upperRoot normalizedUpper
    simp only [dif_neg E,secondaryAt_zero_slice,secondarySeed,Shape.upperLattice,R]
    simp

theorem primaryAt_succ(c:C)(j:Fin (S.halfLength c))(p:Chart S):
    D.primaryAt c (j.val+1) p=D.primaryAt c j.val p*(D.aRatio c j p/D.bRatio c j p):=by
  unfold primaryAt
  rw [prod_range_succ,chainStep,dif_pos j.isLt,mul_assoc]

theorem left_primary_A_relation(c:C)(E:S.excess c=.left)(j:Fin (S.halfLength c))(p:Chart S)
    (H:D.primaryAt c j.val p≠0):
    D.secondaryAt c j p/D.primaryAt c j.val p=D.aRatio c j p:=by
  simp only [secondaryAt,E]
  exact mul_div_cancel_right₀ _ H

theorem left_primary_B_relation(c:C)(E:S.excess c=.left)(j:Fin (S.halfLength c))(p:Chart S)
    (H:D.primaryAt c j.val p≠0)(A:D.aRatio c j p≠0)(B:D.bRatio c j p≠0):
    D.secondaryAt c j p/D.primaryAt c (j.val+1) p=D.bRatio c j p:=by
  rw [secondaryAt,E,D.primaryAt_succ]
  field_simp [H,A,B] <;>ring

theorem right_primary_B_relation(c:C)(E:S.excess c=.right)(j:Fin (S.halfLength c))(p:Chart S)
    (H:D.primaryAt c j.val p≠0)(B:D.bRatio c j p≠0):
    D.primaryAt c j.val p/D.secondaryAt c j p=D.bRatio c j p:=by
  rw [secondaryAt,E]
  field_simp [H,B]

theorem right_primary_A_relation(c:C)(E:S.excess c=.right)(j:Fin (S.halfLength c))(p:Chart S)
    (H:D.primaryAt c j.val p≠0)(B:D.bRatio c j p≠0):
    D.primaryAt c (j.val+1) p/D.secondaryAt c j p=D.aRatio c j p:=by
  rw [secondaryAt,E,D.primaryAt_succ]
  field_simp [H,B] <;>ring

#print axioms actualLower_zero
#print axioms actualUpper_zero
#print axioms right_primary_A_relation
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

