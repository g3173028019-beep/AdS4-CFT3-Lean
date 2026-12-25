import AdS4CFT3.MellinOddKKSixthPhysicalWindows
import AdS4CFT3.MellinOddKKConnectedRadialClosure
/-!
# Source-based connected radial responses in signed, charge-local units

The six finite logarithmic response coefficients need not be formed from
rational primary weights. Each actual Ward input can have its own real
Einstein normalization; ratios to the leading response at the same
spin remove it before the nonlinear moment-to-cumulant calculation.
Only the finite triangle through the requested q,J enters. No positive
measure, Gamma law, or independence of individual degenerate operators
is asserted.
-/
namespace AdS4CFT3.MellinOddKKSixthConnectedReadings
open Filter
open scoped Topology
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthTriangle (table)
open MellinOddKKSixthPhysicalWindows (Window weighted)
open MellinOddKKConnectedMomentCircuit (conn)
open MellinOddKKConnectedRadialClosure (physicalRaw actual)
open MellinOddKKConnectedChargeLimit (offset)
noncomputable section

def moment (Y:ℕ→ℕ→ℝ) (q l:ℕ):ℝ:=if q=0 then 1 else (q.factorial:ℝ)*Y q l/Y 0 l
def connected (Y:ℕ→ℕ→ℝ) (q l:ℕ):ℝ:=conn q (fun k=>moment Y k l)

theorem same_units {Y:ℕ→ℕ→ℝ} {p:ℚ} {A:ℝ} {q l:ℕ} (hp:1<p) (nz:A≠0)
    (d:q+l≤6) (W:Window (q+l) p A Y) {k:ℕ} (sub:k≤q):moment Y k l=physicalRaw p k l:=by
  unfold moment physicalRaw
  by_cases base:k=0
  · simp [base]
  · rw [if_neg base,if_neg base,weighted d hp W k l (by omega),weighted d hp W 0 l (by omega)]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    calc
      _=(((k.factorial:ℕ):ℝ)*(spectrum p k l:ℝ)*(spectrum p 0 l:ℝ)⁻¹)*(A*A⁻¹):=by ring
      _=_:=by rw [mul_inv_cancel₀ nz,mul_one]

theorem finite {Y:ℕ→ℕ→ℝ} {p:ℚ} {A:ℝ} {q l:ℕ} (hp:1<p) (nz:A≠0)
    (d:q+l≤6) (W:Window (q+l) p A Y):connected Y q l=actual p q l:=
  MellinOddKKConnectedHomogeneity.locality (by omega) (fun _ h=>same_units hp nz d W h)

def Measurements (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (q l:ℕ):Prop:=
  ∀b,Window (q+l) (oddCharge b) (A b) (Y b)
theorem compensated {q l:ℕ} (qp:0<q) (d:q+l≤6)
    (known:∀b k,k≤q→spectrum (oddCharge b) k l=table (oddCharge b) k l)
    (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (nz:∀b,A b≠0) (W:Measurements A Y q l):
    Tendsto (fun b:ℕ=>connected (Y b) q l-((q-1).factorial:ℝ)*(oddCharge b:ℝ)) atTop
      (𝓝 (offset q l:ℝ)):=by
  apply (MellinOddKKConnectedRadialClosure.physical_limit qp d known).congr'
  filter_upwards [] with b
  have hp:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  rw [finite hp (nz b) d (W b)]
#print axioms finite
#print axioms compensated
end
end AdS4CFT3.MellinOddKKSixthConnectedReadings
