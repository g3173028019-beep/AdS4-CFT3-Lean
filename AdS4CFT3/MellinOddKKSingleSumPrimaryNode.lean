import AdS4CFT3.MellinOddKKPrimaryColumnCollapse
import AdS4CFT3.MellinOddKKPrimaryFourLegFactor
import AdS4CFT3.MellinOddKKBoundedNodeBank
/-!
# Original leading Mack polynomial, all rational Newton samples, one sum

The proof first restores the missing formal b,c tails: each omitted
summand has a *zero* negative-integer rising factor, not a small
numerical remainder. It then identifies each actual angular summand
with the beta-functional expression proven previously. No high-spin
charge sample is rerun to obtain the reduction.
-/
namespace AdS4CFT3.MellinOddKKSingleSumPrimaryNode
open Finset
open MellinOddKKCompositionQuadrature (poch poch_neg_nat prune)
open MellinOddKKIntegerAngular (shell term core ladder ladder_cast isum_cast multinomial denom)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKPrimaryColumnCollapse (single choose4)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

theorem dead_leg {m j:ℕ} (h:m<j):ladder (-2*(m:ℤ)) j=0:=by
  have H:=ladder_cast (-2*(m:ℤ)) j
  push_cast at H
  rw [show -(2:ℚ)*m/2= -m by ring,poch_neg_nat h,mul_zero] at H
  exact_mod_cast H

theorem dead_source (V:ℤ) (J m a b c e:ℕ) (out:m<b ∨ m<c):
    term V J 0 m 0 a b c e=0:=by
  unfold term core
  dsimp only
  rcases out with b|c
  · rw [dead_leg b];ring
  · rw [dead_leg c];ring

theorem full (V:ℤ) (J m:ℕ):
    (shell V J 0 m 0:ℚ)=∑a∈range (J+1),∑b∈range (J-a+1),∑c∈range (J-a-b+1),
      (term V J 0 m 0 a b c (J-a-b-c):ℚ):=by
  unfold shell;simp only [Nat.mul_zero,Nat.sub_zero,isum_cast]
  apply sum_congr rfl;intro a ha
  have h (b:ℕ):∑c∈range (min m (J-a-b)+1),
      (term V J 0 m 0 a b c (J-a-b-c):ℚ)=
      ∑c∈range (J-a-b+1),(term V J 0 m 0 a b c (J-a-b-c):ℚ):=by
    apply (prune _ (Nat.min_le_right _ _) ?_).symm
    intro c hc hj
    rw [dead_source _ _ _ _ _ _ _ (Or.inr (by omega)),Int.cast_zero]
  simp_rw [h]
  apply (prune _ (Nat.min_le_right _ _) ?_).symm
  intro b hb hJ
  apply sum_eq_zero;intro c hc
  rw [dead_source _ _ _ _ _ _ _ (Or.inl (by omega)),Int.cast_zero]

theorem shell_ratio {V:ℤ} (hV:1<V) (J m:ℕ):
    (shell V J 0 m 0:ℚ)=(shell V J 0 0 0:ℚ)*
      single J ((V:ℚ)/2+m) (-(m:ℚ)):=by
  let u:=((V:ℚ)-1)/2
  have hv:1<(V:ℚ):=by exact_mod_cast hV
  have U:0<u+u:=by dsimp [u];linarith
  have H:0<((V:ℚ)/2+m)+ -(m:ℚ):=by linarith
  rw [full,←MellinOddKKPrimaryColumnCollapse.collapsed J U H]
  unfold MellinOddKKPrimaryColumnCollapse.original
  simp only [mul_sum]
  apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb;apply sum_congr rfl;intro c hc
  simp only [mem_range] at ha hb hc
  rw [MellinOddKKPrimaryFourLegFactor.actual hV J m a b c (J-a-b-c) (by omega)]
  unfold MellinOddKKPrimaryFourLegFactor.dirichlet choose4 multinomial u
  ring

theorem all_nodes {V:ℤ} (hV:1<V) (J m:ℕ):
    MellinOddKKIntegerReplay.node V J 0 m=
    MellinOddKKIntegerReplay.node V J 0 0*single J ((V:ℚ)/2+m) (-(m:ℚ)):=by
  unfold MellinOddKKIntegerReplay.node
  simp only [Nat.zero_min,Nat.zero_add,addTerms,zero_add]
  rw [shell_ratio hV J m];ring

def fast (V:ℤ) (J m:ℕ):ℚ:=
  let A:ℚ:=(V:ℚ)/2
  let base:=(-2:ℚ)^J*poch A J^2/poch ((V:ℚ)+J-1) J
  base*addTerms (fun j=>(J.choose j:ℚ)*(-1:ℚ)^j*
    B (A+m) (-(m:ℚ)) (J-j) 0*B (A+m) (-(m:ℚ)) 0 j) (J+1)

theorem exact {V:ℤ} (hV:1<V) (J m:ℕ):
    MellinOddKKIntegerReplay.node V J 0 m=fast V J m:=by
  rw [all_nodes hV J m,MellinOddKKPrimaryAngularNormalization.original hV J]
  unfold fast single
  dsimp only
  rw [MellinOddKKIntegerReplay.sum_range]

def block (p i J n:ℕ):ℚ:=
  MellinOddKKBoundedNodeBank.sampled p i J 0 n (fast ((p:ℤ)+4+2*i) J)

theorem original_block (p i J n:ℕ):
    MellinOddKKIntegerReplay.block p i J 0 n=block p i J n:=by
  apply MellinOddKKBoundedNodeBank.original n _ rfl
  intro m _
  exact exact (by omega) J m

#print axioms shell_ratio
#print axioms original_block
end
end AdS4CFT3.MellinOddKKSingleSumPrimaryNode
