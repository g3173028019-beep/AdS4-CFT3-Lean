import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Four-oscillator spin representation of the eight real transverse
Clifford generators. Coordinates of spinors are indexed by occupied
fermion slots. The graded prefix sign is the ordinary exterior/Fock
sign. All Clifford relations are verified, not assigned as axioms. -/
noncomputable section
namespace AdS4CFT3.HopfClifford
abbrev Slot := Fin 4
abbrev State := Finset Slot
abbrev Spinor := State → ℂ
abbrev Axis := Slot × Bool
abbrev EndSpin := Spinor →ₗ[ℂ] Spinor

def toggle (j : Slot) (s : State) : State := if j∈s then s.erase j else insert j s

def prefixSign (j : Slot) (s : State) : ℤ := (-1)^((s.filter (·<j)).card)
def occupancy (j : Slot) (s : State) : ℤ := if j∈s then -1 else 1
def oscSign (a : Axis) (s : State) : ℤ :=
  (if a.2 then occupancy a.1 s else 1) * prefixSign a.1 s
def phase (a : Axis) : ℂ := if a.2 then Complex.I else 1

theorem toggle_comm : ∀ i j s, toggle i (toggle j s)=toggle j (toggle i s) := by decide
theorem toggle_involution : ∀ i s, toggle i (toggle i s)=s := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem signed_swap : ∀ (a b : Axis) (s : State), a≠b →
    oscSign a s * oscSign b (toggle a.1 s) = -(oscSign b s * oscSign a (toggle b.1 s)) := by decide

private theorem signed_square : ∀ (a : Axis) (s : State),
    oscSign a s * oscSign a (toggle a.1 s) = if a.2 then -1 else 1 := by decide

def gamma (a : Axis) : EndSpin where
  toFun v := fun s => phase a * (oscSign a s:ℂ) * v (toggle a.1 s)
  map_add' u v := by funext s;simp [mul_add]
  map_smul' z v := by funext s;simp [smul_eq_mul,mul_left_comm,mul_comm]

theorem gamma_product (a b : Axis) (v : Spinor) (s : State) :
    gamma a (gamma b v) s = phase a * phase b * ((oscSign a s * oscSign b (toggle a.1 s) : ℤ):ℂ) *
       v (toggle b.1 (toggle a.1 s)) := by simp [gamma];ring

theorem gamma_square (a : Axis) (v : Spinor) : gamma a (gamma a v)=v := by
  funext s;rw [gamma_product,signed_square,toggle_involution]
  cases a with | mk j bit =>
    cases bit <;> simp [phase,mul_assoc,←pow_two,Complex.I_sq]

theorem gamma_anticommute (a b : Axis) (h : a≠b) (v : Spinor) :
    gamma a (gamma b v) = -gamma b (gamma a v) := by
  funext s;rw [Pi.neg_apply,gamma_product,gamma_product,signed_swap a b s h,toggle_comm b.1 a.1]
  push_cast;ring

/-- Euclidean convention: all eight generators square to +1. -/
theorem clifford_relations (a b : Axis) :
    (gamma a).comp (gamma b) + (gamma b).comp (gamma a) =
      (if a=b then (2:ℂ) else 0) • (LinearMap.id : EndSpin) := by
  apply LinearMap.ext;intro v
  by_cases hh : a=b
  · subst b;simp [gamma_square,two_smul]
  · simp [hh,gamma_anticommute a b hh v]

/-- B_j=γ_y γ_x generates positive rotations of the xy-plane. -/
def bivector (j : Slot) : EndSpin := (gamma (j,true)).comp (gamma (j,false))

private theorem bivector_sign : ∀ j s, oscSign (j,true) s * oscSign (j,false) (toggle j s)=occupancy j s := by decide

theorem bivector_action (j : Slot) (v : Spinor) (s : State) :
    bivector j v s = Complex.I * (occupancy j s:ℂ) * v s := by
  change gamma (j,true) (gamma (j,false) v) s = _
  rw [gamma_product];simp [phase,bivector_sign,toggle_involution]

/-- A single half-angle rotor, with u=e^{iθ/2} and real cosine/sine
written algebraically to avoid a choice of argument. -/
def rotor (u : Circle) (j : Slot) : EndSpin :=
  (((u:ℂ)+(u:ℂ)⁻¹)/2) • LinearMap.id +
    (((u:ℂ)-(u:ℂ)⁻¹)/(2*Complex.I)) • bivector j

theorem rotor_action (u : Circle) (j : Slot) (v : Spinor) (s : State) :
    rotor u j v s = (u:ℂ)^(occupancy j s) * v s := by
  change (((u:ℂ)+(u:ℂ)⁻¹)/2)*v s + (((u:ℂ)-(u:ℂ)⁻¹)/(2*Complex.I))*(bivector j v s)=_
  rw [bivector_action];by_cases hj : j∈s <;> simp only [occupancy,hj,if_true,if_false,
    zpow_neg_one,zpow_one,Int.cast_neg,Int.cast_one]
  all_goals field_simp [Circle.coe_ne_zero u,Complex.I_ne_zero] <;> ring

def weight (s : State) : ℤ := 2-(s.card:ℤ)

private theorem weight_sum : ∀ s : State,
    ∑ j : Slot, occupancy j s=2*weight s := by decide

/-- The common four-plane Hopf phase acting on the complex spinor space. -/
def spinLift (g : Circle) : EndSpin where
  toFun v := fun s => (g:ℂ)^(weight s) * v s
  map_add' v w := by funext s;simp [mul_add]
  map_smul' z v := by funext s;simp [smul_eq_mul,mul_left_comm]

theorem spinLift_mul (g h : Circle) (v : Spinor) : spinLift (g*h) v = spinLift g (spinLift h v) := by
  funext s;simp [spinLift, mul_zpow,mul_assoc]

theorem spinLift_one (v : Spinor) : spinLift 1 v=v := by funext s;simp [spinLift]

/-- The claimed weights are derived by multiplying the four independent
Clifford rotors at half angle, not inserted as the representation input. -/
theorem four_rotors (u : Circle) (v : Spinor) :
    rotor u 0 (rotor u 1 (rotor u 2 (rotor u 3 v)))=spinLift (u^2) v := by
  funext s;simp only [rotor_action]
  change _=(((u:ℂ)^2)^(weight s))*v s
  have h : occupancy 0 s+occupancy 1 s+occupancy 2 s+occupancy 3 s=2*weight s := by
    simpa only [Fin.sum_univ_four] using weight_sum s
  change _=((u:ℂ)^(2:ℤ))^(weight s)*v s
  rw [←zpow_mul]
  rw [←h];simp only [zpow_add₀ (Circle.coe_ne_zero u),mul_assoc]

end AdS4CFT3.HopfClifford
#print axioms AdS4CFT3.HopfClifford.clifford_relations
#print axioms AdS4CFT3.HopfClifford.four_rotors
