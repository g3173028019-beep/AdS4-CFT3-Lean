import AdS4CFT3.M2AllRankProtectedStressEightSlotColorSum
/-! The actual color delta constraints for canonical stress shape 5.
Each connected component carries one ordered pair of matrix colors;
all eight index constraints and the literal leader product are kept. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot.Canonical5
open Finset M2AllRankOrdered M2FIRankTwo.Ordered
variable {N:ℕ}

def assign (p:BoxColor N×BoxColor N):Coloring N 8:=![p.1.1,p.1.2,p.2.1,p.2.2,p.2.1,p.2.2,p.1.1,p.1.2]
def extract (u:Coloring N 8):BoxColor N×BoxColor N:=((u 0,u 1),(u 2,u 3))

lemma assign_valid (p:BoxColor N×BoxColor N):validColors stressNetwork (canonicalSewing 5) (assign p):=by
  intro i;fin_cases i <;> constructor <;> rfl

lemma extract_inverse (u:Coloring N 8) (H:validColors stressNetwork (canonicalSewing 5) u):
    u=assign (extract u):=by
  have h4:u 4=u 2:=(H 4).1
  have h5:u 5=u 3:=(H 5).1
  have h6:u 6=u 0:=(H 6).1
  have h7:u 7=u 1:=(H 7).1
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact h4
  · exact h5
  · exact h6
  · exact h7

def colorEquiv : (BoxColor N×BoxColor N)≃ValidColoring N (canonicalSewing 5) where
  toFun p:=⟨assign p,assign_valid p⟩
  invFun u:=extract u.val
  left_inv p:=by cases p; rfl
  right_inv u:=Subtype.ext (extract_inverse u.val u.property).symm

lemma canonical_leaders:leaders (canonicalSewing 5)=({0,1,2,3}:Finset (Fin 8)):=by
  ext i;fin_cases i <;> decide

theorem graph_exact (x:Fin N→ℝ) (y:Fin 4→Spinor) (p:BoxColor N×BoxColor N):
    topologicalGraph x stressNetwork y (canonicalSewing 5) (assign p)=pairEdges x y 0 3 p.1*pairEdges x y 1 2 p.2:=by
  rw [topologicalGraph,canonical_leaders]
  rw [prod_insert (by decide : (0:Fin 8) ∉ ({1,2,3}:Finset (Fin 8)))]
  rw [prod_insert (by decide : (1:Fin 8) ∉ ({2,3}:Finset (Fin 8)))]
  rw [prod_insert (by decide : (2:Fin 8) ∉ ({3}:Finset (Fin 8)))]
  rw [prod_singleton]
  have a0:stressNetwork.site 0=0:=rfl
  have b0:stressNetwork.site ((canonicalSewing 5).val 0)=3:=rfl
  have u0:assign p 0=p.1.1:=rfl
  have v0:assign p (stressNetwork.loop 0)=p.1.2:=rfl
  have a1:stressNetwork.site 1=0:=rfl
  have b1:stressNetwork.site ((canonicalSewing 5).val 1)=3:=rfl
  have u1:assign p 1=p.1.2:=rfl
  have v1:assign p (stressNetwork.loop 1)=p.1.1:=rfl
  have a2:stressNetwork.site 2=1:=rfl
  have b2:stressNetwork.site ((canonicalSewing 5).val 2)=2:=rfl
  have u2:assign p 2=p.2.1:=rfl
  have v2:assign p (stressNetwork.loop 2)=p.2.2:=rfl
  have a3:stressNetwork.site 3=1:=rfl
  have b3:stressNetwork.site ((canonicalSewing 5).val 3)=2:=rfl
  have u3:assign p 3=p.2.2:=rfl
  have v3:assign p (stressNetwork.loop 3)=p.2.1:=rfl
  simp only [a0,b0,u0,v0,a1,b1,u1,v1,a2,b2,u2,v2,a3,b3,u3,v3]
  unfold pairEdges
  rw [kernel_reverse x y 0 3 p.1.2 p.1.1]
  rw [kernel_reverse x y 1 2 p.2.2 p.2.1]
  ac_rfl

theorem weight_exact (x:Fin N→ℝ) (y:Fin 4→Spinor):
    sewingWeight x y (canonicalSewing 5)=(quadraticWick x:ℂ)^2*crossC y^2/4:=by
  rw [sewing_weight_valid_colors x y (canonicalSewing 5) colorEquiv]
  change (∑p:BoxColor N×BoxColor N,topologicalGraph x stressNetwork y (canonicalSewing 5) (assign p))=_
  simp_rw [graph_exact]
  exact double_edges_sum x y 0 3 1 2 (by decide) (by decide)

end AdS4CFT3.M2AllRankProtectedStressEightSlot.Canonical5
