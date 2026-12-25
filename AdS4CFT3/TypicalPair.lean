import AdS4CFT3.TypicalGas

/-! # Concentration of the actual localized two-body kernel
Polynomial approximants transfer convergence on the same varying-rank filter;
no independent averaging of the two factors is assumed. -/
noncomputable section
namespace AdS4CFT3.MassGas.Spectral
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set Polynomial
open scoped Topology

def R (p:ℝ[X]) (k:ℕ) (x:Config) := ∑j∈Finset.range (p.natDegree+1),p.coeff j*scaledMode k j x.2
def scaledPair (k:ℕ) (x:Config) := Mirror.pairObs k x.2/Tilt.size x.1
lemma R_error {k:ℕ} (hk:0<k) (x:Config) {p:ℝ[X]} {ε:ℝ} (hb:∀u∈Icc (0:ℝ) 1,|pr p u-wgt u|≤ε) :
    |scaledPair k x-R p k x|≤ε*scaledMode k 0 x.2 := by
  have H:=div_le_div_of_nonneg_right (poly_error hk x.2 hb) (Tilt.size_nonneg x.1)
  rw [←abs_of_nonneg (Tilt.size_nonneg x.1),←abs_div] at H
  simpa only [abs_of_nonneg (Tilt.size_nonneg x.1),scaledPair,R,scaledMode,sub_div,Finset.sum_div,mul_div_assoc] using H
lemma R_limit {k:ℕ} (hk:0<k) (p:ℝ[X]) : Tendsto (R p k) (typical k hk) (𝓝 (v k 0*aSum p)) := by
  have H:=tendsto_finsetSum (Finset.range (p.natDegree+1)) (fun j _=>(typical_mode hk j).const_mul (p.coeff j))
  have hEq : (∑j∈Finset.range (p.natDegree+1),p.coeff j*v k j)=v k 0*aSum p := by
    unfold aSum;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;rw [v_ratio hk];ring
  rw [←hEq];exact H

theorem typical_pair {k:ℕ} (hk:0<k) : Tendsto (scaledPair k) (typical k hk) (𝓝 (2*v k 0)) := by
  apply Metric.tendsto_nhds.mpr;intro ε he
  let c:=v k 0;have hc:0<c:=v0_pos hk
  let δ:=ε/(4*(c+1));have hd:0<δ:=by unfold δ;positivity
  have hdv:δ*(c+1)=ε/4 := by unfold δ;field_simp
  obtain ⟨p,hp,ha⟩:=approximate hd
  have ha' : |c*aSum p-2*c|≤ε/4 := by
    rw [show c*aSum p-2*c=c*(aSum p-2) by ring,abs_mul,abs_of_nonneg hc.le,←hdv]
    nlinarith only [mul_le_mul_of_nonneg_left ha hc.le,hd.le]
  have h0 := (typical_mode hk 0).eventually (Iio_mem_nhds (show c<c+1 by linarith))
  have hP := Metric.tendsto_nhds.mp (R_limit hk p) (ε/4) (by positivity)
  filter_upwards [h0,hP] with x hn1 hn2
  change scaledMode k 0 x.2<c+1 at hn1
  rw [Real.dist_eq] at hn2 ⊢
  have hb := (R_error hk x hp).trans ((mul_le_mul_of_nonneg_left hn1.le hd.le).trans_eq hdv)
  have hx := abs_sub_le (scaledPair k x) (R p k x) (2*c)
  have hy := abs_sub_le (R p k x) (c*aSum p) (2*c)
  change |scaledPair k x-2*c|<ε
  linarith

lemma size_sq (n:ℕ) : Tilt.size n^2=(n:ℝ)^3 := by unfold Tilt.size;rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)];ring
lemma size_atTop : Tendsto Tilt.size atTop atTop := by
  apply tendsto_atTop_mono' _ (f₁:=fun n:ℕ=>(n:ℝ)) _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn;exact nat_le_size hn

end AdS4CFT3.MassGas.Spectral
