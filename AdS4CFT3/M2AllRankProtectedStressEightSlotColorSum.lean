import AdS4CFT3.M2AllRankProtectedStressEightSlotTransport
import AdS4CFT3.M2AllRankOrderedStressBox
/-! Restriction to the true Kronecker-color constraints of a canonical
sewing, before integration. A closed oriented edge has no dependence
on its arbitrarily selected smaller slot representative. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot
open Finset M2AllRankOrdered M2FIRankTwo.Ordered
variable {N:ℕ}

abbrev ValidColoring (N:ℕ) (m:Sewing 8):= {u:Coloring N 8//validColors stressNetwork m u}

theorem sewing_weight_valid_colors {P:Type*} [Fintype P] (x:Fin N→ℝ) (y:Fin 4→Spinor)
    (m:Sewing 8) (E:P≃ValidColoring N m):
    sewingWeight x y m=∑p:P,topologicalGraph x stressNetwork y m (E p).val:=by
  unfold sewingWeight
  rw [←Fintype.sum_subtype_add_sum_subtype (validColors stressNetwork m)]
  have A:(∑u:ValidColoring N m,if validColors stressNetwork m u.val then topologicalGraph x stressNetwork y m u.val else 0)=
      ∑u:ValidColoring N m,topologicalGraph x stressNetwork y m u.val:=by
    apply sum_congr rfl; intro u _; rw [if_pos u.property]
  have B:(∑u:{u:Coloring N 8//¬validColors stressNetwork m u},if validColors stressNetwork m u.val then
      topologicalGraph x stressNetwork y m u.val else 0)=0:=by
    apply sum_eq_zero; intro u _; rw [if_neg u.property]
  rw [A,B,add_zero,←Equiv.sum_comp E]

theorem kernel_reverse (x:Fin N→ℝ) (y:Fin 4→Spinor) (a b:Fin 4) (p q:Fin N):
    kernel x y a b p q=kernel x y b a q p:=by
  by_cases H:a<b
  · simp only [kernel,H,not_lt_of_ge H.le,if_true,if_false]
  · by_cases K:b<a <;> simp only [kernel,H,K,if_true,if_false]

def pairEdges (x:Fin N→ℝ) (y:Fin 4→Spinor) (a b:Fin 4) (p:BoxColor N):ℂ:=
  kernel x y a b p.1 p.2 * kernel x y b a p.1 p.2

theorem pair_edges_sum (x:Fin N→ℝ) (y:Fin 4→Spinor) (a b:Fin 4) (h:a<b):
    (∑p:BoxColor N,pairEdges x y a b p)=eps y a b^2*(quadraticWick x:ℂ)/2:=by
  have term (p:BoxColor N):pairEdges x y a b p=eps y a b^2/4*(sAt x p:ℂ):=by
    have B:(sAt x p:ℂ)=(forward x p.1 p.2:ℂ)*(forward x p.2 p.1:ℂ):=by
      exact_mod_cast (balanced_contact x p.1 p.2).symm
    rw [B]
    simp only [pairEdges,kernel,if_pos h,if_neg (not_lt_of_ge h.le),eps]
    ring
  simp_rw [term,←mul_sum,←Complex.ofReal_sum]
  have G:(∑p:BoxColor N,sAt x p)=2*quadraticWick x:=by rw [quadratic_integrand];unfold sAt;ring
  rw [G];push_cast;ring

theorem double_edges_sum (x:Fin N→ℝ) (y:Fin 4→Spinor) (a b c d:Fin 4)
    (h:a<b) (k:c<d):
    (∑p:BoxColor N×BoxColor N,pairEdges x y a b p.1*pairEdges x y c d p.2)=
      ((quadraticWick x:ℂ)^2*(eps y a b*eps y c d)^2)/4:=by
  rw [Fintype.sum_prod_type]
  simp_rw [←mul_sum,pair_edges_sum x y c d k]
  rw [←sum_mul,pair_edges_sum x y a b h]
  ring

end AdS4CFT3.M2AllRankProtectedStressEightSlot
