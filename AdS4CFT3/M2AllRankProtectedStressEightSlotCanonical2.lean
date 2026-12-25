import AdS4CFT3.M2AllRankProtectedStressEightSlotColorSum
/-! The actual color delta constraints for canonical stress shape 2.
Each connected component carries one ordered pair of matrix colors;
all eight index constraints and the literal leader product are kept. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot.Canonical2
open Finset M2AllRankOrdered M2FIRankTwo.Ordered
variable {N:ℕ}

def assign (p:BoxColor N):Coloring N 8:=![p.1,p.2,p.1,p.2,p.1,p.2,p.1,p.2]
def extract (u:Coloring N 8):BoxColor N:=(u 0,u 1)

lemma assign_valid (p:BoxColor N):validColors stressNetwork (canonicalSewing 2) (assign p):=by
  intro i;fin_cases i <;> constructor <;> rfl

lemma extract_inverse (u:Coloring N 8) (H:validColors stressNetwork (canonicalSewing 2) u):
    u=assign (extract u):=by
  have h2:u 2=u 6:=(H 2).1
  have h6:u 6=u 0:=(H 6).1
  have h3:u 3=u 5:=(H 3).1
  have h5:u 5=u 1:=(H 5).1
  have h4:u 4=u 2:=(H 4).1
  have h7:u 7=u 3:=(H 7).1
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact h2.trans (h6)
  · exact h3.trans (h5)
  · exact h4.trans (h2.trans (h6))
  · exact h5
  · exact h6
  · exact h7.trans (h3.trans (h5))

def colorEquiv : (BoxColor N)≃ValidColoring N (canonicalSewing 2) where
  toFun p:=⟨assign p,assign_valid p⟩
  invFun u:=extract u.val
  left_inv p:=by cases p; rfl
  right_inv u:=Subtype.ext (extract_inverse u.val u.property).symm

lemma canonical_leaders:leaders (canonicalSewing 2)=({0,1,2,3}:Finset (Fin 8)):=by
  ext i;fin_cases i <;> decide

theorem graph_exact (x:Fin N→ℝ) (y:Fin 4→Spinor) (p:BoxColor N):
    topologicalGraph x stressNetwork y (canonicalSewing 2) (assign p)=boxEdges x y orderC p:=by
  rw [topologicalGraph,canonical_leaders]
  rw [prod_insert (by decide : (0:Fin 8) ∉ ({1,2,3}:Finset (Fin 8)))]
  rw [prod_insert (by decide : (1:Fin 8) ∉ ({2,3}:Finset (Fin 8)))]
  rw [prod_insert (by decide : (2:Fin 8) ∉ ({3}:Finset (Fin 8)))]
  rw [prod_singleton]
  have a0:stressNetwork.site 0=0:=rfl
  have b0:stressNetwork.site ((canonicalSewing 2).val 0)=2:=rfl
  have u0:assign p 0=p.1:=rfl
  have v0:assign p (stressNetwork.loop 0)=p.2:=rfl
  have a1:stressNetwork.site 1=0:=rfl
  have b1:stressNetwork.site ((canonicalSewing 2).val 1)=3:=rfl
  have u1:assign p 1=p.2:=rfl
  have v1:assign p (stressNetwork.loop 1)=p.1:=rfl
  have a2:stressNetwork.site 2=1:=rfl
  have b2:stressNetwork.site ((canonicalSewing 2).val 2)=3:=rfl
  have u2:assign p 2=p.1:=rfl
  have v2:assign p (stressNetwork.loop 2)=p.2:=rfl
  have a3:stressNetwork.site 3=1:=rfl
  have b3:stressNetwork.site ((canonicalSewing 2).val 3)=2:=rfl
  have u3:assign p 3=p.2:=rfl
  have v3:assign p (stressNetwork.loop 3)=p.1:=rfl
  simp only [a0,b0,u0,v0,a1,b1,u1,v1,a2,b2,u2,v2,a3,b3,u3,v3]
  unfold boxEdges
  have o0:orderC 0=0:=rfl
  have o1:orderC 1=2:=rfl
  have o2:orderC 2=1:=rfl
  have o3:orderC 3=3:=rfl
  simp only [o0,o1,o2,o3]
  rw [kernel_reverse x y 0 3 p.2 p.1]
  rw [kernel_reverse x y 1 2 p.2 p.1]
  ac_rfl

theorem weight_exact (x:Fin N→ℝ) (y:Fin 4→Spinor):
    sewingWeight x y (canonicalSewing 2)=∑p:BoxColor N,boxEdges x y orderC p:=by
  rw [sewing_weight_valid_colors x y (canonicalSewing 2) colorEquiv]
  apply sum_congr rfl;intro p _;exact graph_exact x y p

end AdS4CFT3.M2AllRankProtectedStressEightSlot.Canonical2
