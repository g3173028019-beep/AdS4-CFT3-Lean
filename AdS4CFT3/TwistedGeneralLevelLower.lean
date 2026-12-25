import AdS4CFT3.TwistedGeneralLevelDual
/-! The genuine rescaled rank-N empirical distribution admits the same
dual cell certificate for every fixed positive integer Chern-Simons level. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Set Finset Real
open AdS4CFT3.TwistedContinuumCertificate
def levelSampleTag {N M:ℕ}(K:ℕ)(hM:0<M)(w:Point N):Fin N→Option (Fin M):=fun i=>chartBin hM (levelRadialX K w i)
def levelSampledLoss {N M:ℕ}(K:ℕ)(hM:0<M)(w:Point N):ℝ:=∑k:Fin M,cellLoss (binBase k) (binWidth M) (binMass (levelSampleTag K hM w) k)
def levelExteriorLoss {N:ℕ}(K:ℕ)(w:Point N):ℝ:=(∑i,penalty (levelRadialX K w i))/(N:ℝ)
def levelBinCS {N M:ℕ}(K:ℕ)(w:Point N)(q:Fin N→Option (Fin M))(c:Fin M→ℝ):ℝ:=(∑i,levelRadialX K w i*binAngle q c (levelRadialX K w) i)/(N:ℝ)
def levelBinInteraction {N M:ℕ}(K:ℕ)(q:Fin N→Option (Fin M))(c:Fin M→ℝ)(δ T:ℝ):ℝ:=∑k:Fin M,binMass q k^2/(δ+T/levelWidth K N)*(m (2*b (c k))-tailErr T/2)
theorem levelSampledLoss_nonneg {M N:ℕ}(K:ℕ)(hM:0<M)(w:Point N):0≤levelSampledLoss K hM w:=sum_nonneg (fun _ _=>cell_loss_nonneg _ _ (width_pos hM).le)
theorem levelExteriorLoss_nonneg {N:ℕ}(K:ℕ)(w:Point N):0≤levelExteriorLoss K w:=div_nonneg (sum_nonneg (fun _ _=>penalty_nonneg _)) (by positivity)
theorem level_finite_bins {N M K:ℕ}(w:Point N)(hN:0<N)(hM:0<M)(kp:0<K){T:ℝ}(tp:0<T):
    optimalValue+levelSampledLoss K hM w+levelExteriorLoss K w≤levelBinCS K w (levelSampleTag K hM w) binBase+levelBinInteraction K (levelSampleTag K hM w) binBase (binWidth M) T+binWidth M*(Real.pi/4)+(T/levelWidth K N)*chartCost M+(M:ℝ)*(tailErr T/(2*binWidth M)):=by
  let q:=levelSampleTag K hM w;let x:=levelRadialX K w;let δ:=binWidth M;let t:=T/levelWidth K N
  have kn:0<(K:ℝ):=by exact_mod_cast kp
  have dp:0<δ:=width_pos hM;have t0:0≤t:=by dsimp [t,levelWidth];positivity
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
  have f:=arbitrary_bin_dual x hN q binBase dp t0 tp cell outside
  change mu-δ*(Real.pi/4)-(δ+t)*bg-(M:ℝ)*(tailErr T/(2*δ))+shifted+(∑i∈binFiber q none,penalty (x i))/(N:ℝ)≤levelBinCS K w q binBase+levelBinInteraction K q binBase δ T at f
  rw [P] at f
  have loss:=sum_le_sum (s:=univ) (fun (k:Fin M) _=>cell_loss_shift (binBase k) dp t0 (bin_mass_unit hN q k).1 (bin_mass_unit hN q k).2)
  simp only [sum_add_distrib,←mul_sum] at loss
  change levelSampledLoss K hM w≤shifted+t/δ^2*am at loss
  have bq:δ*bg≤mu-optimalValue:=background_quadrature hM
  change optimalValue+levelSampledLoss K hM w+(∑i,penalty (x i))/(N:ℝ)≤levelBinCS K w q binBase+levelBinInteraction K q binBase δ T+δ*(Real.pi/4)+t*(bg+am/δ^2)+(M:ℝ)*(tailErr T/(2*δ))
  ring_nf at f bq loss ⊢;linarith
theorem level_sharp_finite_lower {N M K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(hN:0<N)(hM:0<M){T:ℝ}(tp:0<T):
    optimalValue+levelSampledLoss K hM w+levelExteriorLoss K w≤levelValue K w+binWidth M*(Real.pi/4)+(T/levelWidth K N)*chartCost M+(M:ℝ)*(tailErr T/(2*binWidth M)):=by
  let q:=levelSampleTag K hM w
  have cell(k:Fin M)(i:Fin N)(hi:i∈binFiber q (some k)):levelRadialX K w i∈Set.Icc (binBase k) (binBase k+binWidth M):=chart_inside hM ((mem_filter.mp hi).2)
  have H:=level_normalized_cell_lower kp S hN q binBase (width_pos hM) tp cell
  change levelBinCS K w q binBase+levelBinInteraction K q binBase (binWidth M) T≤levelValue K w at H
  have P:=level_finite_bins w hN hM kp tp
  change _≤levelBinCS K w q binBase+levelBinInteraction K q binBase (binWidth M) T+_+_+_ at P
  linarith

#print axioms level_sharp_finite_lower
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
