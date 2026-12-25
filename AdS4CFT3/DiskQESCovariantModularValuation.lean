import AdS4CFT3.DiskQESCovariantConeModularEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Independent CFT₃ modular Hamiltonian valuation on a common cone

The state-dependent stress along each ray is allowed to be an arbitrary
continuous signed profile. Angular integration and the moving radial
endpoint are actual Bochner integrals. Min/max have only the original
continuous regularity, so no argument differentiates through a crossing.
The relative-entropy supermodularity statement uses vacuum Markov and
strong subadditivity as explicit information-theoretic inputs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeModular

def charge (T : ℝ×ℝ→ℝ) (b : ℝ→ℝ) := ∫φ in -π..π,rayCharge (fun r=>T (φ,r)) (b φ)
def sector (T : ℝ×ℝ→ℝ) (b : ℝ→ℝ) (φ : ℝ) := rayCharge (fun r=>T (φ,r)) (b φ)
def joinRim (b c : ℝ→ℝ) (φ : ℝ) := min (b φ) (c φ)
def meetRim (b c : ℝ→ℝ) (φ : ℝ) := max (b φ) (c φ)

theorem sector_cont {T : ℝ×ℝ→ℝ} (C : Continuous T) {b : ℝ→ℝ} (B : Continuous b)
    (P : ∀φ,0<b φ) : Continuous (sector T b) := by
  let h:=fun (φ r:ℝ)=>r^2*(1-b φ*r)*T (φ,r)
  have H : Continuous h.uncurry := by
    change Continuous (fun q:ℝ×ℝ=>q.2^2*(1-b q.1*q.2)*T q); fun_prop
  have J:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ:=volume) (a₀:=0) H (B.inv₀ (fun φ=>(P φ).ne'))
  exact J.const_mul (2*π)

theorem sector_valuation (T : ℝ×ℝ→ℝ) (b c : ℝ→ℝ) (φ : ℝ) :
    sector T (joinRim b c) φ+sector T (meetRim b c) φ=sector T b φ+sector T c φ := by
  unfold sector joinRim meetRim; rcases le_total (b φ) (c φ) with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,add_comm]

theorem charge_valuation {T : ℝ×ℝ→ℝ} (C : Continuous T) {b c : ℝ→ℝ} (B : Continuous b) (D : Continuous c)
    (P : ∀φ,0<b φ) (Q : ∀φ,0<c φ) :
    charge T (joinRim b c)+charge T (meetRim b c)=charge T b+charge T c := by
  have u:=sector_cont C (B.min D) (fun φ=>lt_min (P φ) (Q φ))
  have i:=sector_cont C (B.max D) (fun φ=>(P φ).trans_le (le_max_left _ _))
  change (∫φ in -π..π,sector T (joinRim b c) φ)+(∫φ in -π..π,sector T (meetRim b c) φ)=
    (∫φ in -π..π,sector T b φ)+(∫φ in -π..π,sector T c φ)
  rw [←intervalIntegral.integral_add (f:=sector T (joinRim b c)) (g:=sector T (meetRim b c)) (u.intervalIntegrable ..) (i.intervalIntegrable ..),
    ←intervalIntegral.integral_add ((sector_cont C B P).intervalIntegrable ..) ((sector_cont C D Q).intervalIntegrable ..)]
  exact intervalIntegral.integral_congr (fun φ _=>sector_valuation T b c φ)

def entropyGap (S : (ℝ→ℝ)→ℝ) (b c : ℝ→ℝ) :=
  S b+S c-S (joinRim b c)-S (meetRim b c)
def relative (T : ℝ×ℝ→ℝ) (S V : (ℝ→ℝ)→ℝ) (b : ℝ→ℝ) := charge T b-(S b-V b)

theorem relative_balance {T : ℝ×ℝ→ℝ} (C : Continuous T) {b c : ℝ→ℝ} (B : Continuous b) (D : Continuous c)
    (P : ∀φ,0<b φ) (Q : ∀φ,0<c φ) (S V : (ℝ→ℝ)→ℝ) :
    relative T S V (joinRim b c)+relative T S V (meetRim b c)-relative T S V b-relative T S V c=
      entropyGap S b c-entropyGap V b c := by
  unfold relative entropyGap; linear_combination charge_valuation C B D P Q

theorem relative_supermodular {T : ℝ×ℝ→ℝ} (C : Continuous T) {b c : ℝ→ℝ} (B : Continuous b) (D : Continuous c)
    (P : ∀φ,0<b φ) (Q : ∀φ,0<c φ) (S V : (ℝ→ℝ)→ℝ) (vacuumMarkov : entropyGap V b c=0)
    (stateSSA : 0≤entropyGap S b c) :
    relative T S V b+relative T S V c≤relative T S V (joinRim b c)+relative T S V (meetRim b c) := by
  have H:=relative_balance C B D P Q S V; rw [vacuumMarkov,sub_zero] at H; linarith only [H,stateSSA]

theorem homogeneous_shaped (ρ : ℝ) {b : ℝ→ℝ} (P : ∀φ,0<b φ) :
    charge (fun _=>3*ρ/2) b=(π*ρ/4)*(∫φ in -π..π,(b φ)⁻¹^3) := by
  unfold charge
  have E (φ:ℝ) : rayCharge (fun _=>3*ρ/2) (b φ)=(π*ρ/4)*((b φ)⁻¹)^3 := by rw [homogeneous_ray ρ (P φ)]; ring
  simp_rw [E]; rw [intervalIntegral.integral_const_mul]

#print axioms charge_valuation
#print axioms relative_balance
#print axioms relative_supermodular
end AdS4CFT3.DiskQES.ConeModular
