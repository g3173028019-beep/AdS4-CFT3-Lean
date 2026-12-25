import AdS4CFT3.TwistedABJMForestPairLinks
import AdS4CFT3.TwistedABJMForestLocalRowProducts
import AdS4CFT3.TwistedABJMForestBipartiteRows
/-! # The true all-row balanced forest Bethe system
For arbitrary balanced many-component odd forests the complete
microscopic row products reduce on the reciprocal zero slice to
the exact exponential normal operator. This retains every pair
factor at nonzero transverse mass; the finite incidence product
compression is applied only to the proved reciprocal boundary
table. Thus the analytic IFT works for the actual nonlinear Bethe
system, including all interactions between different components. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Filter Complex

namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

def lowRegularized (i:S.LowerVertices)(p:Chart S):ℂ:=
  (D.actualLower p i)^k*∏j:S.UpperVertices,D.regularizedLink i j p
def highRegularized(j:S.UpperVertices)(p:Chart S):ℂ:=
  P.τ*((D.actualUpper p j)^k*∏i:S.LowerVertices,D.regularizedLink i j p)

private theorem right_of_not_left (_D:ForestSeed P S) (c:C)(H:S.excess c≠.left):S.excess c=.right:=by
  cases E:S.excess c
  · exact False.elim (H E)
  · rfl

def primaryRegularized(c:C)(i:Fin (S.halfLength c+1))(p:Chart S):ℂ:=
  if H:S.excess c=.left then D.lowRegularized (S.leftPrimary c H i) p
  else D.highRegularized (S.rightPrimary c (D.right_of_not_left c H) i) p

def secondaryRegularized(c:C)(i:Fin (S.halfLength c))(p:Chart S):ℂ:=
  if H:S.excess c=.left then D.highRegularized (S.leftSecondary c H i) p
  else D.lowRegularized (S.rightSecondary c (D.right_of_not_left c H) i) p

def physicalSystem(p:Chart S):Normals S.halfLength:=fun q=>
  match q.2 with
  | .inl _=>D.primaryRegularized q.1 0 p-1
  | .inr (.inl i)=>D.primaryRegularized q.1 i.succ p-1
  | .inr (.inr j)=>D.secondaryRegularized q.1 j p-1

private theorem finite_product_analytic {E I:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {p:E}(T:Finset I)(f:I→E→ℂ)(H:∀i∈T,AnalyticAt ℂ (f i) p):
    AnalyticAt ℂ (fun x=>∏i∈T,f i x) p:=by
  classical
  induction T using Finset.induction_on with
  | empty=>simpa only [prod_empty] using (analyticAt_const (v:=(1:ℂ)) (x:=p))
  | insert i T h ih=>
    simp only [prod_insert h]
    exact (H i (mem_insert_self _ _)).mul (ih (fun j hj=>H j (mem_insert_of_mem hj)))

theorem lowRegularized_analytic(i:S.LowerVertices):AnalyticAt ℂ (D.lowRegularized i) (0,0):=
  ((D.actualLower_analytic i).pow k).mul
    (finite_product_analytic univ (fun j=>D.regularizedLink i j) (fun j _=>D.regularizedLink_analytic i j))

theorem highRegularized_analytic(j:S.UpperVertices):AnalyticAt ℂ (D.highRegularized j) (0,0):=
  analyticAt_const.mul (((D.actualUpper_analytic j).pow k).mul
    (finite_product_analytic univ (fun i=>D.regularizedLink i j) (fun i _=>D.regularizedLink_analytic i j)))

theorem primaryRegularized_analytic(c:C)(i:Fin (S.halfLength c+1)):
    AnalyticAt ℂ (D.primaryRegularized c i) (0,0):=by
  unfold primaryRegularized
  split_ifs
  · exact D.lowRegularized_analytic _
  · exact D.highRegularized_analytic _

theorem secondaryRegularized_analytic(c:C)(j:Fin (S.halfLength c)):
    AnalyticAt ℂ (D.secondaryRegularized c j) (0,0):=by
  unfold secondaryRegularized
  split_ifs
  · exact D.highRegularized_analytic _
  · exact D.lowRegularized_analytic _

theorem physicalSystem_analytic:AnalyticAt ℂ D.physicalSystem (0,0):=by
  apply AnalyticAt.pi
  intro q
  rcases q with ⟨c,j⟩
  rcases j with j|j
  · exact (D.primaryRegularized_analytic c 0).sub analyticAt_const
  rcases j with j|j
  · exact (D.primaryRegularized_analytic c j.succ).sub analyticAt_const
  · exact (D.secondaryRegularized_analytic c j).sub analyticAt_const

theorem left_boundary_pair_product(c:C)(H:S.excess c=.left)(i:Fin (S.halfLength c+1))(v:Normals S.halfLength):
    (∏j:S.UpperVertices,D.boundaryLink (S.leftPrimary c H i) j v)=
      Shape.primaryLeftExtended (fun j=>D.leftValue c j v) i*
      Shape.primaryRightExtended (fun j=>D.rightValue c j v) i:=by
  unfold boundaryLink
  rw [compressed_lower_row _ _ S.incidence_pair_injective]
  exact S.left_primary_incidence_product c H (fun e=>D.edgeBoundary e v) i

theorem left_secondary_pair_product(c:C)(H:S.excess c=.left)(j:Fin (S.halfLength c))(v:Normals S.halfLength):
    (∏i:S.LowerVertices,D.boundaryLink i (S.leftSecondary c H j) v)=
      D.leftValue c j v*D.rightValue c j v:=by
  unfold boundaryLink
  rw [compressed_upper_row _ _ S.incidence_pair_injective]
  exact S.left_secondary_incidence_product c H (fun e=>D.edgeBoundary e v) j

theorem right_boundary_pair_product(c:C)(H:S.excess c=.right)(i:Fin (S.halfLength c+1))(v:Normals S.halfLength):
    (∏j:S.LowerVertices,D.boundaryLink j (S.rightPrimary c H i) v)=
      Shape.primaryLeftExtended (fun j=>D.leftValue c j v) i*
      Shape.primaryRightExtended (fun j=>D.rightValue c j v) i:=by
  unfold boundaryLink
  rw [compressed_upper_row _ _ S.incidence_pair_injective]
  exact S.right_primary_incidence_product c H (fun e=>D.edgeBoundary e v) i

theorem right_secondary_pair_product(c:C)(H:S.excess c=.right)(j:Fin (S.halfLength c))(v:Normals S.halfLength):
    (∏i:S.UpperVertices,D.boundaryLink (S.rightSecondary c H j) i v)=
      D.leftValue c j v*D.rightValue c j v:=by
  unfold boundaryLink
  rw [compressed_lower_row _ _ S.incidence_pair_injective]
  exact S.right_secondary_incidence_product c H (fun e=>D.edgeBoundary e v) j

theorem left_extended_boundary(c:C)(i:Fin (S.halfLength c+1))(v:Normals S.halfLength):
    Shape.primaryLeftExtended (fun j=>D.leftValue c j v) i=
      D.primaryLeftBoundary c i.val*Complex.exp (leftExtended (restrictComponent S.halfLength v c) i.val):=by
  refine Fin.lastCases ?_ (fun q=>?_) i
  · simp [Shape.primaryLeftExtended,D.primaryLeft_end,leftExtended_end]
  · simp [Shape.primaryLeftExtended,leftValue,leftExtended_apply,restrictComponent]

theorem right_extended_root_boundary(c:C)(v:Normals S.halfLength):
    Shape.primaryRightExtended (fun j=>D.rightValue c j v) (0:Fin (S.halfLength c+1))=
      D.primaryRightBoundary c 0:=by simp [Shape.primaryRightExtended,D.primaryRight_start]
theorem right_extended_succ_boundary(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):
    Shape.primaryRightExtended (fun i=>D.rightValue c i v) j.succ=
      D.primaryRightBoundary c (j.val+1)*Complex.exp (v ⟨c,rightLabel j⟩):=by rfl

include D in
theorem exp_power_rescaled(v:ℂ):Complex.exp (v/(k:ℂ))^k=Complex.exp v:=by
  rw [←Complex.exp_nat_mul]
  congr 1
  field_simp [show (k:ℂ)≠0 by exact_mod_cast P.level.ne']

theorem primary_power_slice(c:C){i:ℕ}(I:i≤S.halfLength c)(v:Normals S.halfLength):
    (D.primaryAt c i (0,v))^k=(D.primarySeed c i)^k*Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩):=by
  rw [D.primaryAt_zero_slice c I,mul_pow,D.exp_power_rescaled]

theorem secondary_power_slice(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):
    (D.secondaryAt c j (0,v))^k=(D.secondarySeed c j.val)^k*Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩):=by
  rw [D.secondaryAt_zero_slice,mul_pow,D.exp_power_rescaled]

def primaryBoundaryRow(c:C)(i:Fin (S.halfLength c+1))(v:Normals S.halfLength):ℂ:=
  if H:S.excess c=.left then (D.actualLower (0,v) (S.leftPrimary c H i))^k*
    ∏j:S.UpperVertices,D.boundaryLink (S.leftPrimary c H i) j v
  else P.τ*((D.actualUpper (0,v) (S.rightPrimary c (D.right_of_not_left c H) i))^k*
    ∏j:S.LowerVertices,D.boundaryLink j (S.rightPrimary c (D.right_of_not_left c H) i) v)

def secondaryBoundaryRow(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):ℂ:=
  if H:S.excess c=.left then P.τ*((D.actualUpper (0,v) (S.leftSecondary c H j))^k*
    ∏i:S.LowerVertices,D.boundaryLink i (S.leftSecondary c H j) v)
  else (D.actualLower (0,v) (S.rightSecondary c (D.right_of_not_left c H) j))^k*
    ∏i:S.UpperVertices,D.boundaryLink (S.rightSecondary c (D.right_of_not_left c H) j) i v

theorem primary_boundary_root(c:C)(v:Normals S.halfLength):
    D.primaryBoundaryRow c 0 v=
      Complex.exp (globalRows S.halfLength v ⟨c,rootLabel (S.halfLength c)⟩):=by
  unfold primaryBoundaryRow
  by_cases E:S.excess c=.left
  · simp only [dif_pos E,D.actualLower_leftPrimary,D.left_boundary_pair_product]
    simp only [Fin.val_zero]
    rw [D.primary_power_slice c (Nat.zero_le _),D.left_extended_boundary,D.right_extended_root_boundary]
    have K:=D.left_primary_boundary_row c E 0
    have K':(D.primarySeed c 0)^k*D.primaryLeftBoundary c 0*D.primaryRightBoundary c 0=1:=by
      simpa only [primarySeed,E] using K
    change (D.primarySeed c 0)^k*Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*
      ((D.primaryLeftBoundary c 0*Complex.exp (leftExtended (restrictComponent S.halfLength v c) 0))*
       D.primaryRightBoundary c 0)=
      Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩+leftExtended (restrictComponent S.halfLength v c) 0)
    rw [Complex.exp_add]
    linear_combination (Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*
      Complex.exp (leftExtended (restrictComponent S.halfLength v c) 0))*K'
  · simp only [dif_neg E,D.actualUpper_rightPrimary,D.right_boundary_pair_product]
    simp only [Fin.val_zero]
    rw [D.primary_power_slice c (Nat.zero_le _),D.left_extended_boundary,D.right_extended_root_boundary]
    have R:=D.right_of_not_left c E
    have K:=D.right_primary_boundary_row c R 0
    have K':P.τ*(D.primarySeed c 0)^k*D.primaryLeftBoundary c 0*D.primaryRightBoundary c 0=1:=by
      simpa only [primarySeed,R] using K
    change P.τ*((D.primarySeed c 0)^k*Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*
      ((D.primaryLeftBoundary c 0*Complex.exp (leftExtended (restrictComponent S.halfLength v c) 0))*
       D.primaryRightBoundary c 0))=
      Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩+leftExtended (restrictComponent S.halfLength v c) 0)
    rw [Complex.exp_add]
    linear_combination (Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*
      Complex.exp (leftExtended (restrictComponent S.halfLength v c) 0))*K'

theorem primary_boundary_succ(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):
    D.primaryBoundaryRow c j.succ v=
      Complex.exp (globalRows S.halfLength v ⟨c,leftLabel j⟩):=by
  unfold primaryBoundaryRow
  by_cases E:S.excess c=.left
  · simp only [dif_pos E,D.actualLower_leftPrimary,D.left_boundary_pair_product,Fin.val_succ]
    rw [D.primary_power_slice c j.isLt,D.left_extended_boundary,D.right_extended_succ_boundary]
    have K:=D.left_primary_boundary_row c E (j.val+1)
    have K':(D.primarySeed c (j.val+1))^k*D.primaryLeftBoundary c (j.val+1)*D.primaryRightBoundary c (j.val+1)=1:=by
      simpa only [primarySeed,E] using K
    change (D.primarySeed c (j.val+1))^k*Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*
      ((D.primaryLeftBoundary c (j.val+1)*Complex.exp (leftExtended (restrictComponent S.halfLength v c) (j.val+1)))*
       (D.primaryRightBoundary c (j.val+1)*Complex.exp (v ⟨c,rightLabel j⟩)))=
      Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩+v ⟨c,rightLabel j⟩+
        leftExtended (restrictComponent S.halfLength v c) (j.val+1))
    rw [Complex.exp_add,Complex.exp_add]
    linear_combination (Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*Complex.exp (v ⟨c,rightLabel j⟩)*
      Complex.exp (leftExtended (restrictComponent S.halfLength v c) (j.val+1)))*K'
  · simp only [dif_neg E,D.actualUpper_rightPrimary,D.right_boundary_pair_product,Fin.val_succ]
    rw [D.primary_power_slice c j.isLt,D.left_extended_boundary,D.right_extended_succ_boundary]
    have R:=D.right_of_not_left c E
    have K:=D.right_primary_boundary_row c R (j.val+1)
    have K':P.τ*(D.primarySeed c (j.val+1))^k*D.primaryLeftBoundary c (j.val+1)*D.primaryRightBoundary c (j.val+1)=1:=by
      simpa only [primarySeed,R] using K
    change P.τ*((D.primarySeed c (j.val+1))^k*Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*
      ((D.primaryLeftBoundary c (j.val+1)*Complex.exp (leftExtended (restrictComponent S.halfLength v c) (j.val+1)))*
       (D.primaryRightBoundary c (j.val+1)*Complex.exp (v ⟨c,rightLabel j⟩))))=
      Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩+v ⟨c,rightLabel j⟩+
        leftExtended (restrictComponent S.halfLength v c) (j.val+1))
    rw [Complex.exp_add,Complex.exp_add]
    linear_combination (Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*Complex.exp (v ⟨c,rightLabel j⟩)*
      Complex.exp (leftExtended (restrictComponent S.halfLength v c) (j.val+1)))*K'

theorem secondary_boundary(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):
    D.secondaryBoundaryRow c j v=
      Complex.exp (globalRows S.halfLength v ⟨c,rightLabel j⟩):=by
  unfold secondaryBoundaryRow
  by_cases E:S.excess c=.left
  · simp only [dif_pos E,D.actualUpper_leftSecondary,D.left_secondary_pair_product]
    rw [D.secondary_power_slice]
    have K:=D.left_secondary_boundary_row c E j.val
    have K':P.τ*(D.secondarySeed c j.val)^k*D.primaryLeftBoundary c j.val*D.primaryRightBoundary c (j.val+1)=1:=by
      simpa only [secondarySeed,E] using K
    change P.τ*((D.secondarySeed c j.val)^k*Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*
      ((D.primaryLeftBoundary c j.val*Complex.exp (v ⟨c,leftLabel j⟩))*
       (D.primaryRightBoundary c (j.val+1)*Complex.exp (v ⟨c,rightLabel j⟩))))=
      Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩+v ⟨c,leftLabel j⟩+v ⟨c,rightLabel j⟩)
    rw [Complex.exp_add,Complex.exp_add]
    linear_combination (Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*Complex.exp (v ⟨c,leftLabel j⟩)*
      Complex.exp (v ⟨c,rightLabel j⟩))*K'
  · simp only [dif_neg E,D.actualLower_rightSecondary,D.right_secondary_pair_product]
    rw [D.secondary_power_slice]
    have R:=D.right_of_not_left c E
    have K:=D.right_secondary_boundary_row c R j.val
    have K':(D.secondarySeed c j.val)^k*D.primaryLeftBoundary c j.val*D.primaryRightBoundary c (j.val+1)=1:=by
      simpa only [secondarySeed,R] using K
    change (D.secondarySeed c j.val)^k*Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*
      ((D.primaryLeftBoundary c j.val*Complex.exp (v ⟨c,leftLabel j⟩))*
       (D.primaryRightBoundary c (j.val+1)*Complex.exp (v ⟨c,rightLabel j⟩)))=
      Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩+v ⟨c,leftLabel j⟩+v ⟨c,rightLabel j⟩)
    rw [Complex.exp_add,Complex.exp_add]
    linear_combination (Complex.exp (v ⟨c,rootLabel (S.halfLength c)⟩)*Complex.exp (v ⟨c,leftLabel j⟩)*
      Complex.exp (v ⟨c,rightLabel j⟩))*K'

theorem actual_forest_boundary_operator:
    (fun v:Normals S.halfLength=>D.physicalSystem (0,v))=ᶠ[𝓝 0] boundaryRows S.halfLength:=by
  filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (D.regularizedLink_zero_slice i))] with v E
  have L(c:C)(i:Fin (S.halfLength c+1)):D.primaryRegularized c i (0,v)=D.primaryBoundaryRow c i v:=by
    unfold primaryRegularized primaryBoundaryRow
    by_cases H:S.excess c=.left
    · simp only [dif_pos H,lowRegularized,E]
    · simp only [dif_neg H,highRegularized,E]
  have U(c:C)(j:Fin (S.halfLength c)):D.secondaryRegularized c j (0,v)=D.secondaryBoundaryRow c j v:=by
    unfold secondaryRegularized secondaryBoundaryRow
    by_cases H:S.excess c=.left
    · simp only [dif_pos H,highRegularized,E]
    · simp only [dif_neg H,lowRegularized,E]
  funext q
  rcases q with ⟨c,j⟩
  rcases j with j|j
  · cases j
    change D.primaryRegularized c 0 (0,v)-1=Complex.exp (globalRows S.halfLength v ⟨c,rootLabel (S.halfLength c)⟩)-1
    rw [L,D.primary_boundary_root]
  rcases j with j|j
  · change D.primaryRegularized c j.succ (0,v)-1=Complex.exp (globalRows S.halfLength v ⟨c,leftLabel j⟩)-1
    rw [L,D.primary_boundary_succ]
  · change D.secondaryRegularized c j (0,v)-1=Complex.exp (globalRows S.halfLength v ⟨c,rightLabel j⟩)-1
    rw [U,D.secondary_boundary]

theorem actual_analytic_forest_system:
    ∃G:ℂ→Normals S.halfLength,G 0=0∧AnalyticAt ℂ G 0∧
      (∀ᶠt:ℂ in 𝓝 0,D.physicalSystem (t,G t)=0):=
  analytic_forest_resolution S.halfLength D.physicalSystem D.physicalSystem_analytic D.actual_forest_boundary_operator

#print axioms actual_forest_boundary_operator
#print axioms actual_analytic_forest_system
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

