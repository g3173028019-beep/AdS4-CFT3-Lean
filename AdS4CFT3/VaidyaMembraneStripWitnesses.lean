import AdS4CFT3.VaidyaMembraneStripQuench

/-!
# Simultaneous strip minimizers with controlled support

The empty preparation-plane and returning-tip candidates can be chosen
coherently for multiple endpoint pairs. In particular their support
fits inside the strip, and nested pairs centered at the same point
never cross while both pairs exist. Collapsed tips contribute no
spurious worldlines at earlier times: the displayed radius is only
an ordering device before a returning pair is born.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.VaidyaMembrane

inductive PairWitness (T R : ℝ)
  | initial (I : InitialPair T R)
  | returning (P : ReturningPair T R)

namespace PairWitness
variable {T R : ℝ}

def cost : PairWitness T R→ℝ
  | .initial I=>I.left.cost+I.right.cost
  | .returning P=>P.left.cost+P.right.cost
def start : PairWitness T R→ℝ
  | .initial _=>0
  | .returning P=>P.start
def left : PairWitness T R→ℝ→ℝ
  | .initial I=>I.left.position
  | .returning P=>P.left.position
def right : PairWitness T R→ℝ→ℝ
  | .initial I=>I.right.position
  | .returning P=>P.right.position

theorem cost_in_spectrum (W : PairWitness T R) : W.cost∈endpointSpectrum T R := by
  cases W with
  | initial I=>exact Or.inl ⟨I,rfl⟩
  | returning I=>exact Or.inr ⟨I,rfl⟩

theorem start_in_slab (H : 0≤T) (W : PairWitness T R) : W.start∈Icc (0:ℝ) T := by
  cases W with
  | initial I=>exact ⟨le_rfl,H⟩
  | returning I=>exact I.inSlab

end PairWitness

def late_fits {T R : ℝ} (H : 0≤T) (A : ¬T*entanglementSpeed≤R) : R≤T*horizonSpeed :=
  (le_of_not_ge A).trans (mul_le_mul_of_nonneg_left signal_speeds_separated.2.1.le H)

def winner {T R : ℝ} (H : 0≤T) (P : 0≤R) : PairWitness T R :=
  if h : T*entanglementSpeed≤R then .initial (verticalPair H P) else .returning (butterflyPair P (late_fits H h))

def supportRadius (T R t : ℝ) := if T*entanglementSpeed≤R then R else max 0 (R-horizonSpeed*(T-t))

theorem winner_cost {T R : ℝ} (H : 0≤T) (P : 0≤R) : (winner H P).cost=stripValue T R := by
  by_cases E : T*entanglementSpeed≤R
  · rw [winner,dif_pos E,stripValue,min_eq_left E]
    change (∫_ in 0..T,membraneTension 0)+(∫_ in 0..T,membraneTension 0)=2*(T*entanglementSpeed)
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,entanglementSpeed]; ring
  · simp only [winner,dif_neg E,PairWitness.cost,butterflyPair,Worldline.straight_cost,reflected_tension,horizon_tangency_value.2,coneStart,stripValue,min_eq_right (le_of_not_ge E)]
    change (∫_ in coneStart T R..T,membraneTension (-horizonSpeed))+(∫_ in coneStart T R..T,membraneTension horizonSpeed)=2*R
    simp only [intervalIntegral.integral_const,smul_eq_mul,reflected_tension,horizon_tangency_value.2,coneStart]
    field_simp [neutral_shock_speed.2.2.ne']; ring

theorem active_winner_positions {T R t : ℝ} (H : 0≤T) (P : 0≤R) (A : t∈Icc (winner H P).start T) :
    (winner H P).left t= -supportRadius T R t ∧ (winner H P).right t=supportRadius T R t := by
  by_cases E : T*entanglementSpeed≤R
  · simp [winner,E,PairWitness.left,PairWitness.right,verticalPair,Worldline.straight,supportRadius]
  · have h := neutral_shock_speed.2.2
    have s : T-R/horizonSpeed≤t := by simpa [winner,E,PairWitness.start,butterflyPair,coneStart] using A.1
    have ge : 0≤R-horizonSpeed*(T-t) := by
      have a := (le_div_iff₀ h).mp (show T-t≤R/horizonSpeed by linarith only [s]); linarith only [a]
    simp only [winner,dif_neg E,PairWitness.left,PairWitness.right,butterflyPair,Worldline.straight,supportRadius,if_neg E,max_eq_right ge,coneStart,zero_add]
    constructor <;> field_simp [h.ne'] <;> ring

theorem support_inside {T R t : ℝ} (P : 0≤R) (A : t≤T) : supportRadius T R t∈Icc (0:ℝ) R := by
  unfold supportRadius; split
  · exact ⟨P,le_rfl⟩
  · exact ⟨le_max_left _ _,max_le P (sub_le_self _ (mul_nonneg neutral_shock_speed.2.2.le (sub_nonneg.mpr A)))⟩

theorem nested_support {T r R t : ℝ} (P : 0≤r) (B : r≤R) (A : t≤T) :
    supportRadius T r t≤supportRadius T R t := by
  by_cases L : T*entanglementSpeed≤R
  · rw [show supportRadius T R t=R by simp [supportRadius,L]]; exact (support_inside P A).2.trans B
  · have s : ¬T*entanglementSpeed≤r := fun e=>L (e.trans B)
    simp only [supportRadius,if_neg s,if_neg L]
    exact max_le_max_left _ (sub_le_sub_right B _)

#print axioms active_winner_positions
#print axioms nested_support
end AdS4CFT3.VaidyaMembrane
