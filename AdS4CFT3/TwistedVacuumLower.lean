import AdS4CFT3.TwistedVacuumChart
import AdS4CFT3.TwistedVacuumDual
/-! # Exact finite-rank dual estimate on the uniform saddle grid
The sample is the empirical measure of the genuine holonomies. All
tails and positive density defects are kept; the only errors are explicit
mesh width, microscopic kernel tail, and a rank-vanishing width correction. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
open AdS4CFT3.TwistedContinuumCertificate
def sampleTag {N M:ℕ}(hM:0<M)(w:Point N):Fin N→Option (Fin M):=fun i=>chartBin hM (radialX w i)
def sampledLoss {N M:ℕ}(hM:0<M)(w:Point N):ℝ:=∑k:Fin M,cellLoss (binBase k) (binWidth M) (binMass (sampleTag hM w) k)
def exteriorLoss {N:ℕ}(w:Point N):ℝ:=(∑i,penalty (radialX w i))/(N:ℝ)
def chartCost (M:ℕ):ℝ:=(∑k:Fin M,background (binBase k))+(∑k:Fin M,m (2*b (binBase k)))/binWidth M^2
theorem sampledLoss_nonneg {M N:ℕ}(hM:0<M)(w:Point N):0≤sampledLoss hM w:=sum_nonneg (fun _ _=>cell_loss_nonneg _ _ (width_pos hM).le)
theorem exteriorLoss_nonneg {N:ℕ}(w:Point N):0≤exteriorLoss w:=div_nonneg (sum_nonneg (fun _ _=>penalty_nonneg _)) (by positivity)
theorem cell_loss_shift (c:ℝ){δ t ν:ℝ}(dp:0<δ)(tp:0≤t)(v0:0≤ν)(v1:ν≤1):
    cellLoss c δ ν≤cellLoss c (δ+t) ν+(t/δ^2)*m (2*b c):=by
  let d:=δ+t;have dd:0<d:=by dsimp [d];linarith
  have ν2:ν^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr v1) (show 0≤1+ν by linarith)]
  have cmp:ν^2/δ-ν^2/d≤t/δ^2:=by
    rw [show ν^2/δ-ν^2/d=ν^2*t/(δ*d) by dsimp [d];field_simp [dp.ne',dd.ne'] <;>ring]
    apply (div_le_div_iff₀ (mul_pos dp dd) (sq_pos_of_pos dp)).mpr
    have lo:0≤d-ν^2*δ:=by dsimp [d];nlinarith [mul_le_mul_of_nonneg_right ν2 dp.le]
    nlinarith [mul_nonneg (mul_nonneg tp dp.le) lo]
  have eq:cellLoss c δ ν-cellLoss c d ν=m (2*b c)*(ν^2/δ-ν^2/d-t*rho0^2):=by
    unfold cellLoss;dsimp [d];field_simp [dp.ne',dd.ne'] <;>ring
  have h:=mul_le_mul_of_nonneg_left (show ν^2/δ-ν^2/d-t*rho0^2≤t/δ^2 by linarith [mul_nonneg tp (sq_nonneg rho0)]) (mass_nonneg c)
  change cellLoss c δ ν≤cellLoss c d ν+_;linarith
theorem sharp_finite_bins {N M:ℕ}(w:Point N)(hN:0<N)(hM:0<M){T:ℝ}(tp:0<T):
    optimalValue+sampledLoss hM w+exteriorLoss w≤binCS w (sampleTag hM w) binBase+binInteraction (sampleTag hM w) binBase (binWidth M) T+binWidth M*(Real.pi/4)+(T/Real.sqrt N)*chartCost M+(M:ℝ)*(tailErr T/(2*binWidth M)):=by
  let q:=sampleTag hM w;let x:=radialX w;let δ:=binWidth M;let t:=T/Real.sqrt N
  have dp:0<δ:=width_pos hM;have t0:0≤t:=by dsimp [t];positivity
  have cell(k:Fin M)(i:Fin N)(hi:i∈binFiber q (some k)):x i∈Set.Icc (binBase k) (binBase k+δ):=chart_inside hM ((mem_filter.mp hi).2)
  have outside(i:Fin N)(hi:i∈binFiber q none):m (2*b (x i))=0:=by
    obtain h|h:=chart_outside hM ((mem_filter.mp hi).2);exact mass_left h;exact mass_right h
  have P:(∑i∈binFiber q none,penalty (x i))=∑i,penalty (x i):=by
    have eq:=split_bins q (fun i=>penalty (x i))
    have inner(k:Fin M)(i:Fin N)(hi:i∈binFiber q (some k)):penalty (x i)=0:=by
      have c:chartBin hM (x i)=some k:=(mem_filter.mp hi).2
      unfold chartBin at c;split at c
      · rename_i hx;unfold penalty;rw [max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨hx.1,hx.2.le⟩)),mul_zero]
      · simp at c
    have off: (∑k:Fin M,∑i∈binFiber q (some k),penalty (x i))=0:=sum_eq_zero fun k _=>sum_eq_zero (fun i hi=>inner k i hi)
    rwa [off,add_zero] at eq
  let bg:=∑k:Fin M,background (binBase k)
  let am:=∑k:Fin M,m (2*b (binBase k))
  let shifted:=∑k:Fin M,cellLoss (binBase k) (δ+t) (binMass q k)
  have f:=finite_bin_dual hN q binBase dp tp cell outside
  change mu-δ*(Real.pi/4)-(δ+t)*bg-(M:ℝ)*(tailErr T/(2*δ))+shifted+(∑i∈binFiber q none,penalty (x i))/(N:ℝ)≤binCS w q binBase+binInteraction q binBase δ T at f
  rw [P] at f
  have loss:=sum_le_sum (s:=univ) (fun (k:Fin M) _=>cell_loss_shift (binBase k) dp t0 (bin_mass_unit hN q k).1 (bin_mass_unit hN q k).2)
  simp only [sum_add_distrib,←mul_sum] at loss
  change sampledLoss hM w≤shifted+t/δ^2*am at loss
  have bq:δ*bg≤mu-optimalValue:=background_quadrature hM
  change optimalValue+sampledLoss hM w+(∑i,penalty (x i))/(N:ℝ)≤binCS w q binBase+binInteraction q binBase δ T+δ*(Real.pi/4)+t*(bg+am/δ^2)+(M:ℝ)*(tailErr T/(2*δ))
  ring_nf at f bq loss ⊢;linarith
theorem sharp_finite_lower {N M:ℕ}{w:Point N}(S:State 1 w)(hN:0<N)(hM:0<M){T:ℝ}(tp:0<T):
    optimalValue+sampledLoss hM w+exteriorLoss w≤vacValue w+binWidth M*(Real.pi/4)+(T/Real.sqrt N)*chartCost M+(M:ℝ)*(tailErr T/(2*binWidth M)):=by
  let q:=sampleTag hM w
  have cell(k:Fin M)(i:Fin N)(hi:i∈binFiber q (some k)):radialX w i∈Set.Icc (binBase k) (binBase k+binWidth M):=chart_inside hM ((mem_filter.mp hi).2)
  have H:=normalized_cell_lower S hN q binBase (width_pos hM) tp cell
  change binCS w q binBase+binInteraction q binBase (binWidth M) T≤vacValue w at H
  have P:=sharp_finite_bins w hN hM tp
  change _≤binCS w q binBase+binInteraction q binBase (binWidth M) T+_+_+_ at P
  linarith
#print axioms sharp_finite_lower
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

