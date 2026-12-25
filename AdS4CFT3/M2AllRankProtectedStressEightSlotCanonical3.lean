import AdS4CFT3.M2AllRankProtectedStressEightSlotColorSum
/-! The actual color delta constraints for canonical stress shape 3.
Each connected component carries one ordered pair of matrix colors;
all eight index constraints and the literal leader product are kept. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot.Canonical3
open Finset M2AllRankOrdered M2FIRankTwo.Ordered
variable {N:ℕ}

def assign (p:BoxColor N×BoxColor N):Coloring N 8:=![p.1.1,p.1.2,p.1.1,p.1.2,p.2.1,p.2.2,p.2.1,p.2.2]
def extract (u:Coloring N 8):BoxColor N×BoxColor N:=((u 0,u 1),(u 4,u 5))

lemma assign_valid (p:BoxColor N×BoxColor N):validColors stressNetwork (canonicalSewing 3) (assign p):=by
  intro i;fin_cases i <;> constructor <;> rfl

lemma extract_inverse (u:Coloring N 8) (H:validColors stressNetwork (canonicalSewing 3) u):
    u=assign (extract u):=by
  have h2:u 2=u 0:=(H 2).1
  have h3:u 3=u 1:=(H 3).1
  have h6:u 6=u 4:=(H 6).1
  have h7:u 7=u 5:=(H 7).1
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact h2
  · exact h3
  · rfl
  · rfl
  · exact h6
  · exact h7

def colorEquiv : (BoxColor N×BoxColor N)≃ValidColoring N (canonicalSewing 3) where
  toFun p:=⟨assign p,assign_valid p⟩
  invFun u:=extract u.val
  left_inv p:=by cases p; rfl
  right_inv u:=Subtype.ext (extract_inverse u.val u.property).symm

lemma canonical_leaders:leaders (canonicalSewing 3)=({0,1,4,5}:Finset (Fin 8)):=by
  ext i;fin_cases i <;> decide

theorem graph_exact (x:Fin N→ℝ) (y:Fin 4→Spinor) (p:BoxColor N×BoxColor N):
    topologicalGraph x stressNetwork y (canonicalSewing 3) (assign p)=pairEdges x y 0 1 p.1*pairEdges x y 2 3 p.2:=by
  rw [topologicalGraph,canonical_leaders]
  rw [prod_insert (by decide : (0:Fin 8) ∉ ({1,4,5}:Finset (Fin 8)))]
  rw [prod_insert (by decide : (1:Fin 8) ∉ ({4,5}:Finset (Fin 8)))]
  rw [prod_insert (by decide : (4:Fin 8) ∉ ({5}:Finset (Fin 8)))]
  rw [prod_singleton]
  have a0:stressNetwork.site 0=0:=rfl
  have b0:stressNetwork.site ((canonicalSewing 3).val 0)=1:=rfl
  have u0:assign p 0=p.1.1:=rfl
  have v0:assign p (stressNetwork.loop 0)=p.1.2:=rfl
  have a1:stressNetwork.site 1=0:=rfl
  have b1:stressNetwork.site ((canonicalSewing 3).val 1)=1:=rfl
  have u1:assign p 1=p.1.2:=rfl
  have v1:assign p (stressNetwork.loop 1)=p.1.1:=rfl
  have a4:stressNetwork.site 4=2:=rfl
  have b4:stressNetwork.site ((canonicalSewing 3).val 4)=3:=rfl
  have u4:assign p 4=p.2.1:=rfl
  have v4:assign p (stressNetwork.loop 4)=p.2.2:=rfl
  have a5:stressNetwork.site 5=2:=rfl
  have b5:stressNetwork.site ((canonicalSewing 3).val 5)=3:=rfl
  have u5:assign p 5=p.2.2:=rfl
  have v5:assign p (stressNetwork.loop 5)=p.2.1:=rfl
  simp only [a0,b0,u0,v0,a1,b1,u1,v1,a4,b4,u4,v4,a5,b5,u5,v5]
  unfold pairEdges
  rw [kernel_reverse x y 0 1 p.1.2 p.1.1]
  rw [kernel_reverse x y 2 3 p.2.2 p.2.1]
  ac_rfl

theorem weight_exact (x:Fin N→ℝ) (y:Fin 4→Spinor):
    sewingWeight x y (canonicalSewing 3)=(quadraticWick x:ℂ)^2*crossA y^2/4:=by
  rw [sewing_weight_valid_colors x y (canonicalSewing 3) colorEquiv]
  change (∑p:BoxColor N×BoxColor N,topologicalGraph x stressNetwork y (canonicalSewing 3) (assign p))=_
  simp_rw [graph_exact]
  exact double_edges_sum x y 0 1 2 3 (by decide) (by decide)

end AdS4CFT3.M2AllRankProtectedStressEightSlot.Canonical3
