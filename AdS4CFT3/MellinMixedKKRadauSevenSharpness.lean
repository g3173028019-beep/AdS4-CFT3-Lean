import AdS4CFT3.MellinMixedKKRadauSevenSupport
import AdS4CFT3.MellinMixedKKAtomicSaturation
/-!
# Sharpness of the unseen seventh optical moment on the physical support

Both rational endpoints of the seven-moment cone are attained by
ordinary probability measures. Exactness through order six forces
positive weights on the chosen four angular nodes. The next order is
then determined by the quartic annihilator, not by substituting the
known continuous optical value for the unknown moment.
-/
namespace AdS4CFT3.MellinMixedKKRadauSevenSharpness
open Finset Set MeasureTheory
open MellinMixedKKRadauSevenWeights (moment d)
open MellinMixedKKRadauSevenSupport (End Nodes quartic A B C D)
open MellinMixedKKAtomicSaturation (Rule)
noncomputable section
def value:End→ℝ | .lower=>408406/2760615 | .upper=>2858872/19324305

theorem recurrence {s:End} (r:Nodes s) (w:Fin 4→ℝ) (k:ℕ):
    429*moment r.v w (k+4)=A s*moment r.v w (k+3)-B s*moment r.v w (k+2)+
      C s*moment r.v w (k+1)-D s*moment r.v w k := by
  simp only [moment,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  have eq:=r.zero i
  unfold quartic at eq
  simp only [pow_add,pow_one]
  linear_combination w i*(r.v i)^k*eq

theorem propagated {s:End} (r:Nodes s) (w:Fin 4→ℝ) (h:∀k:Fin 4,moment r.v w k=d k) :
    (∀k,k≤6→moment r.v w k=d k) ∧ moment r.v w 7=value s := by
  have h0:=h 0;have h1:=h 1;have h2:=h 2;have h3:=h 3
  have E4:=recurrence r w 0;have E5:=recurrence r w 1
  have E6:=recurrence r w 2;have E7:=recurrence r w 3
  cases s <;> norm_num [d,A,B,C,D,value] at h0 h1 h2 h3 E4 E5 E6 E7 ⊢
  all_goals constructor
  all_goals first | (intro k h;interval_cases k <;> norm_num [d] <;> linarith only [h0,h1,h2,h3,E4,E5,E6]) |
    (linarith only [h0,h1,h2,h3,E4,E5,E6,E7])

structure Extremal (s:End) where
  rule:Rule 4
  seven:∀k,k≤6→moment rule.node rule.weight k=d k
  exact:moment rule.node rule.weight 7=value s
  angularZeros:∀i,quartic s (rule.node i)=0

theorem construct (s:End):Nonempty (Extremal s) := by
  obtain ⟨r⟩:=MellinMixedKKRadauSevenSupport.exists_nodes s
  obtain ⟨w,W⟩:=MellinMixedKKRadauSevenWeights.first_four r.injective
  obtain ⟨E,F⟩:=propagated r w W
  have pos:=MellinMixedKKRadauSevenWeights.weight_positive r.injective E
  have old(k:ℕ)(b:k≤5):d k=MellinMixedKKSixMomentHermite.moments k:= by interval_cases k <;> rfl
  let R:Rule 4:=⟨r.v,w,pos,r.angular,fun k hk=>(E k (by omega)).trans (old k hk)⟩
  exact ⟨⟨R,E,F,r.zero⟩⟩

theorem sharp (s:End) : ∃r:Rule 4, MellinMixedKKSevenMomentCone.seven r.node r.law ∧
    MellinMixedKKSevenMomentCone.next r.node r.law=value s := by
  obtain ⟨r⟩:=construct s
  refine ⟨r.rule,?_,?_⟩
  · intro i;rw [r.rule.integrate];exact (r.seven i (by omega)).trans (MellinMixedKKRadauSevenWeights.fits i)
  · unfold MellinMixedKKSevenMomentCone.next;rw [r.rule.integrate];exact r.exact
#print axioms sharp
end
end AdS4CFT3.MellinMixedKKRadauSevenSharpness
