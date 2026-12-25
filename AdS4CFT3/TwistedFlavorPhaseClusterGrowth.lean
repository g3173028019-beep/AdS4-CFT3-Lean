import AdS4CFT3.TwistedFlavorQuantizedPhaseBalance
import AdS4CFT3.TwistedFlavorClusterFarField
/-!
# Forced enlargement of microscopic same-wall Bethe clusters

A genuine vacuum cannot contain an isolated pair whose radius is tiny
compared to the distances to other roots. More generally, while the
outer box is in the single-pole regime, increasing a nontrivial inner
box by a suitable O(N) factor increases its excess population by a
factor at least 4/3. Constants are uniform in the location of the box,
the chemical wall and rank.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Chamber Chamber.Homotopy Independent Baryonic

def wallBox {N : ℕ} (p : Region) (w : Point N) (side : Bool) (c R : ℝ) : Finset (Fin N) :=
  univ.filter (fun i=>|rpart w i-c|≤R ∧ pointDepth p side (apart w i)≤R)

theorem box_member {N : ℕ} {p : Region} {w : Point N} {side : Bool} {c R : ℝ} {i : Fin N} :
    i∈wallBox p w side c R ↔ |rpart w i-c|≤R ∧ pointDepth p side (apart w i)≤R := by
  simp [wallBox]

theorem box_mono {N : ℕ} (p : Region) (w : Point N) (s : Bool) (c : ℝ) {R U : ℝ} (le : R≤U) :
    wallBox p w s c R⊆wallBox p w s c U := fun _ h=>box_member.mpr
      ⟨(box_member.mp h).1.trans le,(box_member.mp h).2.trans le⟩

theorem interval_angle_cost {N : ℕ} {p : Region} {w : Point N} {t η : ℝ}
    (S : State p t η w) {c R : ℝ} {side : Bool} {i j : Fin N}
    (hi : i∈wallBox p w side c R) (hj : j∈wallBox p w side c R) :
    apart w i-apart w j≤R := by
  have di := (box_member.mp hi).2
  have dj := (box_member.mp hj).2
  have ai := Baryonic.angles S i
  have aj := Baryonic.angles S j
  cases side <;> simp [pointDepth] at di dj <;> linarith [ai.1,ai.2,aj.1,aj.2]

theorem distinct_extremes {N : ℕ} {s : Finset (Fin N)} (two : 2≤s.card) (ne : s.Nonempty) :
    s.min' ne≠s.max' ne := by
  intro e
  have small : s.card≤1 := card_le_one_iff.mpr (fun hi hj => by
    apply le_antisymm
    · exact (le_max' _ _ hi).trans (e ▸ min'_le _ _ hj)
    · exact (le_max' _ _ hj).trans (e ▸ min'_le _ _ hi))
  omega

theorem microscopic_box_budget {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (S : State p (levelTime k hk) η w)
    (side : Bool) (c : ℝ) {R U r₀ : ℝ} (rp : 0<R) (twice : 2*R≤U) (U1 : U≤1)
    (thin : R+U≤(upper p-lower p)/2) (tiny : R+U≤r₀)
    (cap : ∀ {q s : ℝ},Independent.allowed p q → |s|≤r₀ → |phK p s q|≤2*Real.pi/3)
    (two : 2≤(wallBox p w side c R).card) :
    2*Real.pi*((((wallBox p w side c R).card):ℝ)-1) ≤
      (k:ℝ)*R+2*(2*Real.pi/3)*((((wallBox p w side c U).card):ℝ)-1)+N*(farPrefactor p*R/U) := by
  let A := wallBox p w side c R
  let B := wallBox p w side c U
  have ne : A.Nonempty := card_pos.mp (by change 0<(wallBox p w side c R).card;omega)
  let i := A.min' ne
  let j := A.max' ne
  have hi : i∈A := min'_mem _ _
  have hj : j∈A := max'_mem _ _
  have ij : i≠j := distinct_extremes two ne
  have AB : A⊆B := box_mono p w side c (by linarith)
  have U0 : 0<U := by linarith
  have bound (a : Fin N) (aA : a∈A) (l : Fin N) (lB : l∈B) : |phaseRow p w a l|≤2*Real.pi/3 := by
    apply cap (halfOk S a l)
    have tri := abs_sub_le (rpart w a) c (rpart w l)
    rw [abs_sub_comm c (rpart w l)] at tri
    linarith only [tri,(box_member.mp aA).1,(box_member.mp lB).1,tiny]
  have far (l : Fin N) (out : l∉B) : |phaseRow p w i l-phaseRow p w j l|≤farPrefactor p*R/U := by
    have bad : U < |rpart w l-c| ∨ U < pointDepth p side (apart w l) :=
      (not_and_or.mp (fun pair=>out (box_member.mpr pair))).imp lt_of_not_ge lt_of_not_ge
    exact far_geometry_bound ha hb side rp.le U0 U1 twice thin (box_member.mp hj).1 (box_member.mp hi).1
      (box_member.mp hj).2 (box_member.mp hi).2 (Baryonic.angles S j) (Baryonic.angles S i)
      (Baryonic.angles S l) bad
  have fp : 0<farPrefactor p := by
    have g : 0<slabFactor p := lt_min (by norm_num) (floor_positive p ha hb)
    unfold farPrefactor
    exact mul_pos (mul_pos (by norm_num) (jointScoreConst_pos p)) (by positivity)
  have Z := full_phase_budget hk S ij B (AB hi) (AB hj) (div_pos (mul_pos fp rp) U0).le
    (fun l lb=>⟨bound i hi l lb,bound j hj l lb⟩) far
  have rank := mul_le_mul_of_nonneg_left (population_between_labels A ne) (by positivity : 0≤2*Real.pi)
  have angle := mul_le_mul_of_nonneg_left (interval_angle_cost S hi hj) (Nat.cast_nonneg k (α:=ℝ))
  change _≤(k:ℝ)*R+2*(2*Real.pi/3)*((B.card:ℝ)-1)+N*(farPrefactor p*R/U)
  exact rank.trans (Z.trans (by linarith only [angle]))

theorem budget_forces_growth {a b c e : ℝ} (pop : 1≤a) (small : c+e≤Real.pi/8)
    (budget : 2*Real.pi*a ≤ c+2*(2*Real.pi/3)*b+e) : (4/3:ℝ)*a≤b := by
  by_contra! bad
  have scale := mul_lt_mul_of_pos_left bad Real.pi_pos
  nlinarith only [budget,small,scale,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr pop),Real.pi_pos]

#print axioms microscopic_box_budget
#print axioms budget_forces_growth
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
