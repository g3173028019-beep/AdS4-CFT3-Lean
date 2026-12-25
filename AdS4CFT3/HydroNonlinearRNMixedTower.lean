import AdS4CFT3.HydroNonlinearRNForceChart
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# All static mixed energy/charge derivatives from the horizon equation

β enters the three-dimensional boundary Massieu density only as β⁻².
Consequently every energy insertion multiplies a charge correlator by
a rising factorial. We prove this for both orders of taking partial
derivatives of the explicit physical state function rather than
postulating commutativity or an operator identity.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 490000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN

def potential (β α : ℝ) := reducedMassieu α/β^2
def chargeJet (n : ℕ) := iteratedDeriv n reducedMassieu
def mixedCumulant (m n : ℕ) (β α : ℝ) := (-1:ℝ)^m*
  iteratedDeriv m (fun b=>iteratedDeriv n (potential b) α) β
def reverseCumulant (m n : ℕ) (β α : ℝ) := (-1:ℝ)^m*
  iteratedDeriv n (fun x=>iteratedDeriv m (fun b=>potential b x) β) α

/-- An uncharged scaling identity at nonzero β. The full cumulant
uses the conjugate energy source −β rather than β. -/
theorem homogeneous_derivative (m : ℕ) (A : ℝ) {β : ℝ} (bn : β≠0) :
    iteratedDeriv m (fun b:ℝ=>A/b^2) β=
      (-1:ℝ)^m*((m+1).factorial:ℝ)*A/β^(m+2) := by
  induction m generalizing β with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have eq : iteratedDeriv m (fun b:ℝ=>A/b^2)=ᶠ[𝓝 β]
        (fun b:ℝ=>(-1:ℝ)^m*((m+1).factorial:ℝ)*A/b^(m+2)) := by
      filter_upwards [eventually_ne_nhds bn] with b h using ih h
    rw [eq.deriv_eq]
    have d:=((hasDerivAt_const β ((-1:ℝ)^m*((m+1).factorial:ℝ)*A)).fun_div
      ((hasDerivAt_id' β).fun_pow (m+2)) (pow_ne_zero _ bn)).deriv
    rw [d,Nat.factorial_succ (m+1)]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,zero_mul,zero_sub,mul_one,
      Nat.cast_ofNat]
    rw [show m.succ+2=(m+2)+1 by omega,pow_succ β (m+2),pow_succ (-1:ℝ) m]
    have l:m+2-1=m+1 := by omega
    simp only [l]
    simp only [pow_succ β]
    field_simp [bn]; ring

theorem charge_insertions (n : ℕ) (β α : ℝ) :
    iteratedDeriv n (potential β) α=chargeJet n α/β^2 := by
  exact iteratedDeriv_div_const reducedMassieu (β^2)

theorem mixed_tower (m n : ℕ) {β : ℝ} (bp : 0<β) (α : ℝ) :
    mixedCumulant m n β α=((m+1).factorial:ℝ)*chargeJet n α/β^(m+2) := by
  unfold mixedCumulant; simp_rw [charge_insertions,homogeneous_derivative m _ bp.ne']
  have e:(-1:ℝ)^m*(-1)^m=1 := by rw [←mul_pow]; norm_num
  linear_combination (norm:=ring) (((m+1).factorial:ℝ)*chargeJet n α/β^(m+2))*e

theorem symmetric_insertions (m n : ℕ) {β : ℝ} (bp : 0<β) (α : ℝ) :
    reverseCumulant m n β α=mixedCumulant m n β α := by
  rw [mixed_tower m n bp]
  unfold reverseCumulant potential; simp_rw [homogeneous_derivative m _ bp.ne']
  rw [iteratedDeriv_div_const,iteratedDeriv_const_mul_field]
  change (-1:ℝ)^m*(((-1:ℝ)^m*((m+1).factorial:ℝ))*chargeJet n α/β^(m+2))=_
  have e:(-1:ℝ)^m*(-1)^m=1 := by rw [←mul_pow]; norm_num
  linear_combination (norm:=ring) (((m+1).factorial:ℝ)*chargeJet n α/β^(m+2))*e

/-- Repeated energy insertion is a temperature-scaled Ward identity
valid at all electric biases, not merely for the neutral ensemble. -/
theorem energy_ward (m n : ℕ) {β : ℝ} (bp : 0<β) (α : ℝ) :
    β*mixedCumulant (m+1) n β α=((m:ℝ)+2)*mixedCumulant m n β α := by
  rw [mixed_tower (m+1) n bp,mixed_tower m n bp,Nat.factorial_succ]
  rw [show m+1+2=(m+2)+1 by omega,pow_succ β (m+2)]
  push_cast
  field_simp [bp.ne']; ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
