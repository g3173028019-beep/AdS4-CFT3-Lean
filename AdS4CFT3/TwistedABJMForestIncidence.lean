import AdS4CFT3.TwistedABJMForestPhysicalSeed
/-! # Exact edge incidence of a physical alternating forest
Each component has two adjacency edges per secondary vertex,
numbered left and right along its primary path. At a left-excess
component the left edge is an a-pole; at right-excess it is a
b-pole. This finite incidence table characterizes precisely all
actual seed chiral divisors. Its edge-to-pair map is injective
even when different components have identical lengths. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Complex

namespace Shape
variable {C:Type*}[Fintype C](S:Shape C)

def leftPrimary(c:C)(H:S.excess c=.left)(i:Fin (S.halfLength c+1)):S.LowerVertices:=
  ⟨c,⟨i.val,by simpa [lowerSize,H] using i.isLt⟩⟩
def leftSecondary(c:C)(H:S.excess c=.left)(j:Fin (S.halfLength c)):S.UpperVertices:=
  ⟨c,⟨j.val,by simpa [upperSize,H] using j.isLt⟩⟩
def rightPrimary(c:C)(H:S.excess c=.right)(i:Fin (S.halfLength c+1)):S.UpperVertices:=
  ⟨c,⟨i.val,by simpa [upperSize,H] using i.isLt⟩⟩
def rightSecondary(c:C)(H:S.excess c=.right)(j:Fin (S.halfLength c)):S.LowerVertices:=
  ⟨c,⟨j.val,by simpa [lowerSize,H] using j.isLt⟩⟩

private theorem right_of_not_left (c:C)(H:S.excess c≠.left):S.excess c=.right:=by
  cases E:S.excess c
  · exact False.elim (H E)
  · rfl

def edgeLower (e:S.EdgeVertices):S.LowerVertices:=
  if h:S.excess e.1=.left then match e.2 with
    | .inl j=>S.leftPrimary e.1 h j.castSucc
    | .inr j=>S.leftPrimary e.1 h j.succ
  else match e.2 with
    | .inl j=>S.rightSecondary e.1 (S.right_of_not_left e.1 h) j
    | .inr j=>S.rightSecondary e.1 (S.right_of_not_left e.1 h) j

def edgeUpper(e:S.EdgeVertices):S.UpperVertices:=
  if h:S.excess e.1=.left then match e.2 with
    | .inl j=>S.leftSecondary e.1 h j
    | .inr j=>S.leftSecondary e.1 h j
  else match e.2 with
    | .inl j=>S.rightPrimary e.1 (S.right_of_not_left e.1 h) j.castSucc
    | .inr j=>S.rightPrimary e.1 (S.right_of_not_left e.1 h) j.succ

def isAEdge(e:S.EdgeVertices):Prop:=
    (S.excess e.1=.left∧∃j,e.2=Sum.inl j)∨
      (S.excess e.1=.right∧∃j,e.2=Sum.inr j)

theorem edge_lower_component(e:S.EdgeVertices):(S.edgeLower e).1=e.1:=by
  rcases e with ⟨c,j⟩
  cases E:S.excess c <;>rcases j with j|j <;>
    simp [edgeLower,E,leftPrimary,rightSecondary]
theorem edge_upper_component(e:S.EdgeVertices):(S.edgeUpper e).1=e.1:=by
  rcases e with ⟨c,j⟩
  cases E:S.excess c <;>rcases j with j|j <;>
    simp [edgeUpper,E,leftSecondary,rightPrimary]

theorem edgeLowerA_of_left(c:C)(H:S.excess c=.left)(j:Fin (S.halfLength c)):
    S.edgeLower ⟨c,Sum.inl j⟩=S.leftPrimary c H j.castSucc:=by simp [edgeLower,H]
theorem edgeUpperA_of_left(c:C)(H:S.excess c=.left)(j:Fin (S.halfLength c)):
    S.edgeUpper ⟨c,Sum.inl j⟩=S.leftSecondary c H j:=by simp [edgeUpper,H]
theorem edgeLowerB_of_left(c:C)(H:S.excess c=.left)(j:Fin (S.halfLength c)):
    S.edgeLower ⟨c,Sum.inr j⟩=S.leftPrimary c H j.succ:=by simp [edgeLower,H]
theorem edgeUpperB_of_left(c:C)(H:S.excess c=.left)(j:Fin (S.halfLength c)):
    S.edgeUpper ⟨c,Sum.inr j⟩=S.leftSecondary c H j:=by simp [edgeUpper,H]

theorem edgeLowerB_of_right(c:C)(H:S.excess c=.right)(j:Fin (S.halfLength c)):
    S.edgeLower ⟨c,Sum.inl j⟩=S.rightSecondary c H j:=by simp [edgeLower,H]
theorem edgeUpperB_of_right(c:C)(H:S.excess c=.right)(j:Fin (S.halfLength c)):
    S.edgeUpper ⟨c,Sum.inl j⟩=S.rightPrimary c H j.castSucc:=by simp [edgeUpper,H]
theorem edgeLowerA_of_right(c:C)(H:S.excess c=.right)(j:Fin (S.halfLength c)):
    S.edgeLower ⟨c,Sum.inr j⟩=S.rightSecondary c H j:=by simp [edgeLower,H]
theorem edgeUpperA_of_right(c:C)(H:S.excess c=.right)(j:Fin (S.halfLength c)):
    S.edgeUpper ⟨c,Sum.inr j⟩=S.rightPrimary c H j.succ:=by simp [edgeUpper,H]

theorem incidence_pair_injective:
    Function.Injective (fun e:S.EdgeVertices=>(S.edgeLower e,S.edgeUpper e)):=by
  intro e f H
  have L:=congrArg Prod.fst H
  have U:=congrArg Prod.snd H
  have E:e.1=f.1:=by
    have Z:=congrArg Sigma.fst L
    simpa only [edge_lower_component] using Z
  rcases e with ⟨c,j⟩
  rcases f with ⟨d,i⟩
  change c=d at E
  subst d
  change S.edgeLower ⟨c,j⟩=S.edgeLower ⟨c,i⟩ at L
  change S.edgeUpper ⟨c,j⟩=S.edgeUpper ⟨c,i⟩ at U
  cases SX:S.excess c
  · rcases i with i|i <;>rcases j with j|j <;>
      simp only [S.edgeLowerA_of_left c SX,S.edgeUpperA_of_left c SX,
        S.edgeLowerB_of_left c SX,S.edgeUpperB_of_left c SX] at L U
    all_goals
      have lv:=congrArg (fun z:S.LowerVertices=>z.2.val) L
      have uv:=congrArg (fun z:S.UpperVertices=>z.2.val) U
      simp [leftPrimary,leftSecondary] at lv uv
    all_goals first
      | exfalso;omega
      | have E:i=j:=Fin.ext (by omega);subst j;rfl
  · rcases i with i|i <;>rcases j with j|j <;>
      simp only [S.edgeLowerA_of_right c SX,S.edgeUpperA_of_right c SX,
        S.edgeLowerB_of_right c SX,S.edgeUpperB_of_right c SX] at L U
    all_goals
      have lv:=congrArg (fun z:S.LowerVertices=>z.2.val) L
      have uv:=congrArg (fun z:S.UpperVertices=>z.2.val) U
      simp [rightPrimary,rightSecondary] at lv uv
    all_goals first
      | exfalso;omega
      | have E:i=j:=Fin.ext (by omega);subst j;rfl

theorem exact_A_edge_lattice(e:S.EdgeVertices)(H:S.isAEdge e):
    S.upperLattice (S.edgeUpper e).1 (S.edgeUpper e).2=
      S.lowerLattice (S.edgeLower e).1 (S.edgeLower e).2+1:=by
  rcases e with ⟨c,j⟩
  cases E:S.excess c <;> rcases j with j|j <;>
    simp [isAEdge,E] at H
  · rw [S.edgeUpperA_of_left c E j,S.edgeLowerA_of_left c E j]
    simp [leftPrimary,leftSecondary,upperLattice,lowerLattice,E]
  · rw [S.edgeUpperA_of_right c E j,S.edgeLowerA_of_right c E j]
    simp [rightPrimary,rightSecondary,upperLattice,lowerLattice,E]
    omega

theorem exact_B_edge_lattice(e:S.EdgeVertices)(H:¬S.isAEdge e):
    S.upperLattice (S.edgeUpper e).1 (S.edgeUpper e).2=
      S.lowerLattice (S.edgeLower e).1 (S.edgeLower e).2:=by
  rcases e with ⟨c,j⟩
  cases E:S.excess c <;> rcases j with j|j <;>
    simp [isAEdge,E] at H
  · rw [S.edgeUpperB_of_left c E j,S.edgeLowerB_of_left c E j]
    simp [leftPrimary,leftSecondary,upperLattice,lowerLattice,E]
  · rw [S.edgeUpperB_of_right c E j,S.edgeLowerB_of_right c E j]
    simp [rightPrimary,rightSecondary,upperLattice,lowerLattice,E]

theorem exists_A_edge_of_neighbor(c:C)(i:Fin (S.lowerSize c))(j:Fin (S.upperSize c))
    (H:S.upperLattice c j=S.lowerLattice c i+1):
    ∃e:S.EdgeVertices,S.isAEdge e∧S.edgeLower e=⟨c,i⟩∧S.edgeUpper e=⟨c,j⟩:=by
  cases E:S.excess c
  · have I:i.val=j.val:=by simp [upperLattice,lowerLattice,E] at H;omega
    have J:j.val<S.halfLength c:=by simpa [upperSize,E] using j.isLt
    let z:Fin (S.halfLength c):=⟨j.val,J⟩
    refine ⟨⟨c,Sum.inl z⟩,by simp [isAEdge,E],?_,?_⟩
    · rw [S.edgeLowerA_of_left c E z]
      exact Sigma.ext rfl (by apply heq_of_eq;apply Fin.ext;exact I.symm)
    · rw [S.edgeUpperA_of_left c E z]
      exact Sigma.ext rfl (by apply heq_of_eq;apply Fin.ext;rfl)
  · have I:j.val=i.val+1:=by simp [upperLattice,lowerLattice,E] at H;omega
    have J:i.val<S.halfLength c:=by simpa [lowerSize,E] using i.isLt
    let z:Fin (S.halfLength c):=⟨i.val,J⟩
    refine ⟨⟨c,Sum.inr z⟩,by simp [isAEdge,E],?_,?_⟩
    · rw [S.edgeLowerA_of_right c E z]
      exact Sigma.ext rfl (by apply heq_of_eq;apply Fin.ext;rfl)
    · rw [S.edgeUpperA_of_right c E z]
      exact Sigma.ext rfl (by apply heq_of_eq;apply Fin.ext;exact I.symm)

theorem exists_B_edge_of_neighbor(c:C)(i:Fin (S.lowerSize c))(j:Fin (S.upperSize c))
    (H:S.upperLattice c j=S.lowerLattice c i):
    ∃e:S.EdgeVertices,¬S.isAEdge e∧S.edgeLower e=⟨c,i⟩∧S.edgeUpper e=⟨c,j⟩:=by
  cases E:S.excess c
  · have I:i.val=j.val+1:=by simp [upperLattice,lowerLattice,E] at H;omega
    have J:j.val<S.halfLength c:=by simpa [upperSize,E] using j.isLt
    let z:Fin (S.halfLength c):=⟨j.val,J⟩
    refine ⟨⟨c,Sum.inr z⟩,by simp [isAEdge,E],?_,?_⟩
    · rw [S.edgeLowerB_of_left c E z]
      exact Sigma.ext rfl (by apply heq_of_eq;apply Fin.ext;exact I.symm)
    · rw [S.edgeUpperB_of_left c E z]
      exact Sigma.ext rfl (by apply heq_of_eq;apply Fin.ext;rfl)
  · have I:j.val=i.val:=by simp [upperLattice,lowerLattice,E] at H;omega
    have J:i.val<S.halfLength c:=by simpa [lowerSize,E] using i.isLt
    let z:Fin (S.halfLength c):=⟨i.val,J⟩
    refine ⟨⟨c,Sum.inl z⟩,by simp [isAEdge,E],?_,?_⟩
    · rw [S.edgeLowerB_of_right c E z]
      exact Sigma.ext rfl (by apply heq_of_eq;apply Fin.ext;rfl)
    · rw [S.edgeUpperB_of_right c E z]
      exact Sigma.ext rfl (by apply heq_of_eq;apply Fin.ext;exact I.symm)

end Shape
namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

theorem actual_A_divisor_exists_edge(i:S.LowerVertices)(j:S.UpperVertices)
    (H:D.upperRoot j=P.a*D.lowerRoot i):
    ∃e:S.EdgeVertices,S.isAEdge e∧S.edgeLower e=i∧S.edgeUpper e=j:=by
  have E:i.1=j.1:=by
    by_contra Z;exact (D.unequal_component_no_poles i j Z).1 H
  rcases i with ⟨c,i⟩;rcases j with ⟨d,j⟩
  change c=d at E;subst d
  exact S.exists_A_edge_of_neighbor c i j ((D.same_component_A_iff c i j).mp H)

theorem actual_B_divisor_exists_edge(i:S.LowerVertices)(j:S.UpperVertices)
    (H:D.upperRoot j=P.b*D.lowerRoot i):
    ∃e:S.EdgeVertices,¬S.isAEdge e∧S.edgeLower e=i∧S.edgeUpper e=j:=by
  have E:i.1=j.1:=by
    by_contra Z;exact (D.unequal_component_no_poles i j Z).2 H
  rcases i with ⟨c,i⟩;rcases j with ⟨d,j⟩
  change c=d at E;subst d
  exact S.exists_B_edge_of_neighbor c i j ((D.same_component_B_iff c i j).mp H)

theorem nonedge_all_divisors_avoided(i:S.LowerVertices)(j:S.UpperVertices)
    (H:¬∃e:S.EdgeVertices,S.edgeLower e=i∧S.edgeUpper e=j):
    D.upperRoot j≠P.a*D.lowerRoot i∧D.upperRoot j≠P.b*D.lowerRoot i:=by
  constructor
  · intro E;obtain ⟨e,_,L,U⟩:=D.actual_A_divisor_exists_edge i j E
    exact H ⟨e,L,U⟩
  · intro E;obtain ⟨e,_,L,U⟩:=D.actual_B_divisor_exists_edge i j E
    exact H ⟨e,L,U⟩

#print axioms Shape.incidence_pair_injective
#print axioms nonedge_all_divisors_avoided
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

