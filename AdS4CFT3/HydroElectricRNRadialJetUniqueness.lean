import AdS4CFT3.HydroElectricRNRadialNewtonHierarchy

/-!
# Uniqueness of each finite horizon-regular RN radial current jet

Two polynomial trial quotients whose undivided EF defects vanish to
order N must agree modulo the same inverse-frequency power. The proof
never divides by the blackening function. This matters at the horizon
and permits certified explicit coefficient formulae to be read from
any independently constructed finite-order hierarchy.
-/
noncomputable section
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
open Polynomial Complex
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Radial.Hierarchy

def operator (F V G : B) := 2*G-F*(τ*G)^2+V-τ*(F*G).derivative

theorem derivative_inverse_power (n : ℕ) (p : B) : (τ^n*p).derivative=τ^n*p.derivative := by
  unfold τ; rw [←Polynomial.C_pow,derivative_C_mul]

/-- Inductively gaining a τ-adic power: the radial derivative of τⁿ
vanishes identically because τ is constant along the physical radius. -/
theorem residual_lifts_difference {F V G H : B} {n : ℕ}
    (prior : τ^n∣G-H) (res : τ^(n+1)∣operator F V G-operator F V H) : τ^(n+1)∣G-H := by
  obtain ⟨Z,z⟩:=prior; obtain ⟨D,d⟩:=res
  have Δ:(F*G).derivative-(F*H).derivative=τ^n*(F*Z).derivative := by
    rw [←map_sub,←mul_sub,z,show F*(τ^n*Z)=τ^n*(F*Z) by ring,derivative_inverse_power]
  have sq:(τ*G)^2-(τ*H)^2=τ^(n+1)*(τ*Z*(G+H)) := by
    rw [pow_succ τ n,show τ^n*τ*(τ*Z*(G+H))=τ^2*(τ^n*Z)*(G+H) by ring,←z]; ring
  let T:=D+F*τ*Z*(G+H)+(F*Z).derivative
  have e:2*(G-H)=τ^(n+1)*T := by
    unfold operator at d; unfold T; rw [pow_succ] at sq d ⊢
    linear_combination (norm:=ring) d+F*sq+τ*Δ
  refine ⟨h*T,?_⟩
  calc G-H=(2*h)*(G-H) := by rw [two_half,one_mul]
       _=h*(2*(G-H)) := by ring
       _=τ^(n+1)*(h*T) := by rw [e];ring

theorem jet_unique {F V G H : B} {N : ℕ} (defect : τ^N∣operator F V G-operator F V H) :
    τ^N∣G-H := by
  have range (n:ℕ) : n≤N → τ^n∣G-H := by
    induction n with
    | zero => intro _; simp
    | succ n ih => intro le; exact residual_lifts_difference (ih (Nat.le_of_succ_le le)) ((pow_dvd_pow τ le).trans defect)
  exact range N le_rfl

/-- Successive approximants differ only beyond the guaranteed order,
including at points where the radial potential has a zero. -/
theorem truncations_agree (F V : B) {n m : ℕ} (le : n≤m) :
    τ^n∣(pair F V m).1-(pair F V n).1 := by
  apply jet_unique (F:=F) (V:=V)
  have high:τ^m∣operator F V (pair F V m).1 := ⟨(pair F V m).2,exact_defect F V m⟩
  have low:τ^n∣operator F V (pair F V n).1 := ⟨(pair F V n).2,exact_defect F V n⟩
  exact dvd_sub ((pow_dvd_pow τ le).trans high) low

/-- Evaluating a difference that is divisible in the joint polynomial
ring gives a true bound uniformly on the closed finite inverse-frequency
disk and complete radial interval, not merely coefficient uniqueness. -/
theorem congruence_bound {G H : B} {n : ℕ} (d : τ^n∣G-H) :
    ∃C≥0,∀t:ℂ,‖t‖≤1 → ∀x∈Set.Icc (0:ℝ) 1,‖read G t x-read H t x‖≤C*‖t‖^n := by
  obtain ⟨Z,z⟩:=d
  let K:=Metric.closedBall (0:ℂ) 1 ×ˢ Set.Icc (0:ℝ) 1
  have kc:IsCompact K := (isCompact_closedBall ..).prod isCompact_Icc
  obtain ⟨A,en⟩:=kc.exists_bound_of_continuousOn (read_continuous Z).continuousOn
  refine ⟨max 0 A,le_max_left ..,?_⟩; intro t ht x hx
  have mem:(t,x)∈K := ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using ht,hx⟩
  have e:=congrArg (fun w:B=>read w t x) z
  have E:read G t x-read H t x=t^n*read Z t x := by simpa [read,slice,Radial.val,τ] using e
  rw [E,norm_mul (t^n) (read Z t x),norm_pow t n,mul_comm]; exact mul_le_mul_of_nonneg_right ((en _ mem).trans (le_max_right ..)) (pow_nonneg (norm_nonneg t) n)

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Radial.Hierarchy
