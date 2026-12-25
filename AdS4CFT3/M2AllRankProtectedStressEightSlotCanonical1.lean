import AdS4CFT3.M2AllRankProtectedStressEightSlotColorSum
/-! The actual color delta constraints for canonical stress shape 1.
Each connected component carries one ordered pair of matrix colors;
all eight index constraints and the literal leader product are kept. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot.Canonical1
open Finset M2AllRankOrdered M2FIRankTwo.Ordered
variable {N:ℕ}

def assign (p:BoxColor N):Coloring N 8:=![p.1,p.2,p.1,p.2,p.1,p.2,p.1,p.2]
def extract (u:Coloring N 8):BoxColor N:=(u 0,u 1)

lemma assign_valid (p:BoxColor N):validColors stressNetwork (canonicalSewing 1) (assign p):=by
  intro i;fin_cases i <;> constructor <;> rfl

lemma extract_inverse (u:Coloring N 8) (H:validColors stressNetwork (canonicalSewing 1) u):
    u=assign (extract u):=by
  have h2:u 2=u 6:=(H 2).1
  have h6:u 6=u 4:=(H 6).1
  have h4:u 4=u 0:=(H 4).1
  have h3:u 3=u 1:=(H 3).1
  have h5:u 5=u 7:=(H 5).1
  have h7:u 7=u 3:=(H 7).1
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact h2.trans (h6.trans (h4))
  · exact h3
  · exact h4
  · exact h5.trans (h7.trans (h3))
  · exact h6.trans (h4)
  · exact h7.trans (h3)

def colorEquiv : (BoxColor N)≃ValidColoring N (canonicalSewing 1) where
  toFun p:=⟨assign p,assign_valid p⟩
  invFun u:=extract u.val
  left_inv p:=by cases p; rfl
  right_inv u:=Subtype.ext (extract_inverse u.val u.property).symm

lemma canonical_leaders:leaders (canonicalSewing 1)=({0,1,2,5}:Finset (Fin 8)):=by
  ext i;fin_cases i <;> decide

theorem graph_exact (x:Fin N→ℝ) (y:Fin 4→Spinor) (p:BoxColor N):
    topologicalGraph x stressNetwork y (canonicalSewing 1) (assign p)=boxEdges x y orderB p:=by
  rw [topologicalGraph,canonical_leaders]
  rw [prod_insert (by decide : (0:Fin 8) ∉ ({1,2,5}:Finset (Fin 8)))]
  rw [prod_insert (by decide : (1:Fin 8) ∉ ({2,5}:Finset (Fin 8)))]
  rw [prod_insert (by decide : (2:Fin 8) ∉ ({5}:Finset (Fin 8)))]
  rw [prod_singleton]
  have a0:stressNetwork.site 0=0:=rfl
  have b0:stressNetwork.site ((canonicalSewing 1).val 0)=1:=rfl
  have u0:assign p 0=p.1:=rfl
  have v0:assign p (stressNetwork.loop 0)=p.2:=rfl
  have a1:stressNetwork.site 1=0:=rfl
  have b1:stressNetwork.site ((canonicalSewing 1).val 1)=2:=rfl
  have u1:assign p 1=p.2:=rfl
  have v1:assign p (stressNetwork.loop 1)=p.1:=rfl
  have a2:stressNetwork.site 2=1:=rfl
  have b2:stressNetwork.site ((canonicalSewing 1).val 2)=3:=rfl
  have u2:assign p 2=p.1:=rfl
  have v2:assign p (stressNetwork.loop 2)=p.2:=rfl
  have a5:stressNetwork.site 5=2:=rfl
  have b5:stressNetwork.site ((canonicalSewing 1).val 5)=3:=rfl
  have u5:assign p 5=p.2:=rfl
  have v5:assign p (stressNetwork.loop 5)=p.1:=rfl
  simp only [a0,b0,u0,v0,a1,b1,u1,v1,a2,b2,u2,v2,a5,b5,u5,v5]
  unfold boxEdges
  have o0:orderB 0=0:=rfl
  have o1:orderB 1=1:=rfl
  have o2:orderB 2=3:=rfl
  have o3:orderB 3=2:=rfl
  simp only [o0,o1,o2,o3]
  rw [kernel_reverse x y 0 2 p.2 p.1]
  rw [kernel_reverse x y 2 3 p.2 p.1]
  ac_rfl

theorem weight_exact (x:Fin N→ℝ) (y:Fin 4→Spinor):
    sewingWeight x y (canonicalSewing 1)=∑p:BoxColor N,boxEdges x y orderB p:=by
  rw [sewing_weight_valid_colors x y (canonicalSewing 1) colorEquiv]
  apply sum_congr rfl;intro p _;exact graph_exact x y p

end AdS4CFT3.M2AllRankProtectedStressEightSlot.Canonical1
