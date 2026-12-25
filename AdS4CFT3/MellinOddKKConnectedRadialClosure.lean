import AdS4CFT3.MellinOddKKConnectedRadialOrder1
import AdS4CFT3.MellinOddKKConnectedRadialOrder2
import AdS4CFT3.MellinOddKKConnectedRadialOrder3
import AdS4CFT3.MellinOddKKConnectedRadialOrder4
import AdS4CFT3.MellinOddKKConnectedRadialOrder5
import AdS4CFT3.MellinOddKKConnectedRadialOrder6
import AdS4CFT3.MellinOddKKConnectedHomogeneity
import AdS4CFT3.MellinOddKKConnectedChargeLimit
/-!
# Decompactified connected growth on the physical external-charge tower

Every fixed q,J in a certified spectral triangle can be passed through
the exact finite logarithmic moment-to-cumulant circuit. The charge
operator is never treated as a probability variable. Matching through
q fixes the leading and subleading connected asymptotics through q,
but does not promote the finite set of weights to a distribution law.
-/
namespace AdS4CFT3.MellinOddKKConnectedRadialClosure
open Filter
open scoped Topology
open MellinOddKKConnectedMomentCircuit (conn flat)
open MellinOddKKConnectedChargeData (chart)
open MellinOddKKConnectedChargeLimit (offset)
open MellinOddKKConnectedRadialNormalization (Match raw)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeValuation (oddCharge)
noncomputable section
theorem chart_matches {q l:ℕ} (d:q+l≤6) : Match q l := by
  rcases q with _|_|_|_|_|_|_|q
  · exact MellinOddKKConnectedRadialNormalization.base _
  · exact MellinOddKKConnectedRadialOrder1.whole (by omega)
  · exact MellinOddKKConnectedRadialOrder2.whole (by omega)
  · exact MellinOddKKConnectedRadialOrder3.whole (by omega)
  · exact MellinOddKKConnectedRadialOrder4.whole (by omega)
  · exact MellinOddKKConnectedRadialOrder5.whole (by omega)
  · exact MellinOddKKConnectedRadialOrder6.whole (by omega)
  · omega
def tableConn (p:ℚ) (q l:ℕ) : ℝ := conn q (fun k=>(raw p k l:ℝ))
theorem compact_table {p:ℚ} (hp:1<p) {q l:ℕ} (d:q+l≤6) :
    flat q l (p:ℝ)⁻¹=((p:ℝ)⁻¹)^q*tableConn p q l := by
  unfold flat tableConn
  calc
    _=conn q (fun k=>((p:ℝ)⁻¹)^k*(raw p k l:ℝ)) :=
      MellinOddKKConnectedHomogeneity.locality (by omega) (fun k hk=>chart_matches (by omega : k+l≤6) p hp)
    _=_:=MellinOddKKConnectedHomogeneity.scaling (by omega) _ _
def physicalRaw (p:ℚ) (q l:ℕ) : ℝ :=
  if q=0 then 1 else (q.factorial:ℝ)*(spectrum p q l:ℝ)/(spectrum p 0 l:ℝ)
def actual (p:ℚ) (q l:ℕ) : ℝ := conn q (fun k=>physicalRaw p k l)
theorem observed {p:ℚ} {q l:ℕ} (d:q+l≤6)
    (known:∀k,k≤q→spectrum p k l=table p k l) :
    actual p q l=tableConn p q l := by
  unfold actual tableConn
  apply MellinOddKKConnectedHomogeneity.locality (by omega)
  intro k h;unfold physicalRaw raw
  split_ifs with x
  · norm_num
  · rw [known k h,known 0 (by omega)];push_cast <;> rfl
theorem tower : Tendsto (fun b:ℕ=>(oddCharge b:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun b:ℕ=>(b:ℝ)) _ tendsto_natCast_atTop_atTop
  intro b;unfold oddCharge;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) b]
theorem table_limit {q l:ℕ} (qp:0<q) (d:q+l≤6) :
    Tendsto (fun b:ℕ=>tableConn (oddCharge b) q l-((q-1).factorial:ℝ)*(oddCharge b:ℝ)) atTop
      (𝓝 (offset q l:ℝ)) := by
  have H:=(MellinOddKKConnectedChargeLimit.compensated qp d).comp tower
  apply H.congr'
  refine .of_forall (fun b=>?_)
  change (oddCharge b:ℝ)^q*flat q l (oddCharge b:ℝ)⁻¹-
    ((q-1).factorial:ℝ)*(oddCharge b:ℝ)=_
  have hp:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  have z:0<(oddCharge b:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  rw [compact_table hp d,←mul_assoc,←mul_pow,mul_inv_cancel₀ z.ne',one_pow,one_mul]
theorem physical_limit {q l:ℕ} (qp:0<q) (d:q+l≤6)
    (known:∀b k,k≤q→spectrum (oddCharge b) k l=table (oddCharge b) k l) :
    Tendsto (fun b:ℕ=>actual (oddCharge b) q l-((q-1).factorial:ℝ)*(oddCharge b:ℝ)) atTop
      (𝓝 (offset q l:ℝ)) := by
  apply (table_limit qp d).congr'
  exact .of_forall (fun b=>by dsimp only;rw [observed d (known b)])
#print axioms physical_limit
end
end AdS4CFT3.MellinOddKKConnectedRadialClosure
