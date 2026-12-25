import AdS4CFT3.M2AllRankProtectedTriangleGraphReadout
import AdS4CFT3.M2ActualDegreeTwoLocalizedGapWeight
/-!
# The actual polarized quadratic two-point trace covariance

The exact four-slot physical two-cycle graph has two sewing leaders.
Changing its two spinors simply multiplies the original opposite-null
trace Gram by the square of the flavor bracket. The original measured
color sum is exactly quadraticWick, including all diagonal terms.
Polarization differences therefore define the mixed symmetrized
quadratic trace inside the same measured model.
-/
noncomputable section
open scoped Classical
open Finset AdS4CFT3.M2FIRankTwo.Ordered
open AdS4CFT3.M2AllRankTraceGram (nullTraceNetwork nullPolarizations actual_two_site_wick_sewn)
open AdS4CFT3.M2ActualDegreeTwoLocalizedGapWeight (twoCycle cycle_edge_weight gap)
namespace AdS4CFT3.M2AllRankOrdered
variable {N:ℕ}

lemma four_slot_leader_count (m:Sewing 4):(leaders m).card=2:=by
  have H: (∑i∈leaders m,(2:ℕ))=∑i:Fin 4,(1:ℕ):=by
    simpa using sum_unordered_edges m (fun _ : Fin 4=>(1:ℕ))
  norm_num [Finset.sum_const,nsmul_eq_mul] at H
  omega

lemma polarized_two_site_kernel (x:Fin N→ℝ) (y:Fin 2→Spinor)
    (s t:Fin 2) (a b:Fin N):
    kernel x y s t a b=flavor (y 0) (y 1)*kernel x nullPolarizations s t a b:=by
  fin_cases s <;> fin_cases t <;>
    norm_num [kernel,nullPolarizations,flavor] <;> ring

lemma actual_two_cycle_raw (x:Fin N→ℝ):
    fullOrdered x (nullTraceNetwork twoCycle twoCycle) nullPolarizations=(quadraticWick x:ℂ):=by
  rw [actual_two_site_wick_sewn,
    M2ActualDegreeTwoTraceSelfFeature.actual_two_slot_sewn_self,quadratic_integrand]
  simp_rw [cycle_edge_weight]
  have E:(∑u:M2AllRankTraceGram.Coloring N 2,(1-Real.tanh (gap x u)^2)/4)=
      ∑p:Fin N×Fin N,(M2FIRankTwo.sech (pairGap x p))^2/4:=by
    rw [←Equiv.sum_comp (finTwoArrowEquiv (Fin N))]
    apply sum_congr rfl
    intro u _
    change (1-Real.tanh (gap x u)^2)/4=(M2FIRankTwo.sech (gap x u))^2/4
    linarith [M2FIRankTwo.hyperbolic_unit (gap x u)]
  rw [E]
  apply congrArg Complex.ofReal
  rw [←Finset.sum_div]
  ring

theorem actual_polarized_quadratic_wick (x:Fin N→ℝ) (y:Fin 2→Spinor):
    fullOrdered x (nullTraceNetwork twoCycle twoCycle) y=
      flavor (y 0) (y 1)^2*(quadraticWick x:ℂ):=by
  have H(m:Sewing 4) (u:Coloring N 4):
      topologicalGraph x (nullTraceNetwork twoCycle twoCycle) y m u=
        flavor (y 0) (y 1)^2*topologicalGraph x (nullTraceNetwork twoCycle twoCycle)
          nullPolarizations m u:=by
    unfold topologicalGraph
    simp_rw [polarized_two_site_kernel x y]
    rw [prod_mul_distrib,prod_const,four_slot_leader_count]
  rw [←actual_two_cycle_raw]
  unfold fullOrdered
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  by_cases K:validColors (nullTraceNetwork twoCycle twoCycle) m u
  · simp [K,H]
  · simp [K]

def actualQuadraticPair (ζ:ℝ) (p q:Spinor) (φ:Fin 2→ℝ):ℂ:=
  normalized ζ (fun x:Fin N→ℝ=>fullCharged x φ
    (nullTraceNetwork twoCycle twoCycle) ![p,q])

theorem actual_polarized_quadratic_pair (ζ:ℝ) (p q:Spinor) (φ:Fin 2→ℝ):
    actualQuadraticPair (N:=N) ζ p q φ=
      flavor p q^2*normalized ζ (fun x:Fin N→ℝ=>(quadraticWick x:ℂ)):=by
  unfold actualQuadraticPair
  simp_rw [all_closed_transport_drops,actual_polarized_quadratic_wick]
  change normalized ζ (fun x:Fin N→ℝ=>flavor p q^2*(quadraticWick x:ℂ))=_
  exact factored_readout ζ _ _

def actualMixedQuadraticPair (ζ:ℝ) (p q r:Spinor) (φ:Fin 2→ℝ):ℂ:=
  (actualQuadraticPair (N:=N) ζ (p+q) r φ-
    actualQuadraticPair (N:=N) ζ p r φ-
    actualQuadraticPair (N:=N) ζ q r φ)/2

theorem actual_mixed_quadratic_pair (ζ:ℝ) (p q r:Spinor) (φ:Fin 2→ℝ):
    actualMixedQuadraticPair (N:=N) ζ p q r φ=
      flavor p r*flavor q r*normalized ζ (fun x:Fin N→ℝ=>(quadraticWick x:ℂ)):=by
  simp only [actualMixedQuadraticPair,actual_polarized_quadratic_pair]
  have E:flavor (p+q) r=flavor p r+flavor q r:=by
    unfold flavor
    change (p.1+q.1)*r.2-(p.2+q.2)*r.1=_
    ring
  rw [E]
  ring

end AdS4CFT3.M2AllRankOrdered
