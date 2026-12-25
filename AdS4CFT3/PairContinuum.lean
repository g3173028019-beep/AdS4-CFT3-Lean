import AdS4CFT3.MirrorJet
import AdS4CFT3.TiltedResponse
import AdS4CFT3.ProfileApproximation

/-! # Continuum limit of the actual centered two-body observable
The polynomial approximation is multiplied by exp(−|u|/k) *before*
summing over the O(N²) unordered pairs. Its error is controlled by the
already-convergent first exponential-mode expectation, not by N². -/
noncomputable section
namespace AdS4CFT3.MassGas.Spectral
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set Polynomial
open scoped Topology

lemma poly_pairs {n k:ℕ} (hk:0<k) (x:Vec n) (p:ℝ[X]) :
    (∑j∈Finset.range (p.natDegree+1),p.coeff j*y k j x)=
      pairSum (fun i b=>z ((x i-x b)/k)*pr p (z ((x i-x b)/k))) := by
  simp_rw [mode_poly (by exact_mod_cast hk : 0<(k:ℝ)),y,pairSum,Finset.mul_sum]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]

lemma pair_abs {n:ℕ} (f g:Fin n→Fin n→ℝ) (hg:∀i j,|f i j|≤g i j) :
    |pairSum f|≤pairSum g := by
  unfold pairSum
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum;intro i _
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _=>hg i j)

lemma poly_error {k n:ℕ} (hk:0<k) (x:Vec n) {p:ℝ[X]} {ε:ℝ}
    (hb:∀u∈Icc (0:ℝ) 1,|pr p u-wgt u|≤ε) :
    |Mirror.pairObs k x-∑j∈Finset.range (p.natDegree+1),p.coeff j*y k j x|≤ε*y k 0 x := by
  have hk':0<(k:ℝ) := by exact_mod_cast hk
  rw [poly_pairs hk]
  let f (i b:Fin n) := Mirror.h ((x i-x b)/k)-z ((x i-x b)/k)*pr p (z ((x i-x b)/k))
  have hL : Mirror.pairObs k x - pairSum (fun i b=>z ((x i-x b)/k)*pr p (z ((x i-x b)/k)))=pairSum f := by
    simp only [Mirror.pairObs,Mirror.scaled,pairSum,f,Finset.sum_sub_distrib,sub_div]
  rw [hL]
  calc |pairSum f| ≤ pairSum (fun i b=>ε*profile k 0 (x i-x b)) := by
        apply pair_abs;intro i b;unfold f
        rw [pair_profile,←mul_sub,abs_mul,abs_of_nonneg (z_range _).1,abs_sub_comm,←z_mode hk']
        exact (mul_le_mul_of_nonneg_left (hb _ (z_range _)) (z_range _).1).trans_eq (mul_comm _ _)
       _ = _ := by simp only [y,pairSum,Finset.mul_sum]

lemma profile_integrable {k n:ℕ} (hk:0<k) (l:ℕ) : Integrable (@y n k l) (ensemble k n) := by
  have := probability hk n
  have h:=y_bounds (n:=n) (by exact_mod_cast hk : 0<(k:ℝ)) l
  exact (integrable_const (μ:=ensemble k n) ((n:ℝ)^2)).mono' (y_cont k n l).aestronglyMeasurable
    (.of_forall fun x=>by rw [Real.norm_of_nonneg (h x).1];exact (h x).2)

def P (p:ℝ[X]) (k n:ℕ) := ∑j∈Finset.range (p.natDegree+1),p.coeff j*(E k n j/Tilt.size n)
lemma P_error {k n:ℕ} (hk:0<k) {p:ℝ[X]} {ε:ℝ} (hb:∀u∈Icc (0:ℝ) 1,|pr p u-wgt u|≤ε) :
    |Mirror.pairMean k n/Tilt.size n-P p k n|≤ε*(E k n 0/Tilt.size n) := by
  have hJ (j:ℕ) : Integrable (fun x:Vec n=>p.coeff j*y k j x) (ensemble k n) := (profile_integrable hk j).const_mul _
  let G (x:Vec n) := Mirror.pairObs k x-∑j∈Finset.range (p.natDegree+1),p.coeff j*y k j x
  have hG:Integrable G (ensemble k n) := (Mirror.pair_int hk).sub (integrable_finsetSum _ fun j _=>hJ j)
  have hB : |∫x,G x ∂ensemble k n|≤ε*E k n 0 := by
    apply abs_integral_le_integral_abs.trans
    rw [E,←integral_const_mul]
    exact integral_mono hG.abs ((profile_integrable hk 0).const_mul ε) (fun x=>poly_error hk x hb)
  have hEq : Mirror.pairMean k n/Tilt.size n-P p k n=(∫x,G x ∂ensemble k n)/Tilt.size n := by
    unfold G;rw [integral_sub (Mirror.pair_int hk) (integrable_finsetSum _ fun j _=>hJ j),
      integral_finsetSum _ (fun j _=>hJ j)];simp only [integral_const_mul,sub_div,P,Finset.sum_div,mul_div_assoc,Mirror.pairMean,E]
  rw [hEq,abs_div,abs_of_nonneg (Tilt.size_nonneg n),←mul_div_assoc]
  exact div_le_div_of_nonneg_right hB (Tilt.size_nonneg n)

lemma v0_pos {k:ℕ} (hk:0<k) : 0<v k 0 := by unfold v D;have := rate_pos (by exact_mod_cast hk : 0<(k:ℝ)) 0;positivity
lemma v_ratio {k:ℕ} (hk:0<k) (j:ℕ) : v k j=v k 0/oddFreq j := by
  have h:=oddFreq_pos j;have hk':0<(k:ℝ):=by exact_mod_cast hk
  have hD:0<D k:=by unfold D;positivity
  simp only [v,modeRate,oddFreq,Nat.cast_zero,mul_zero,zero_add];unfold oddFreq at h
  field_simp
lemma P_limit {k:ℕ} (hk:0<k) (p:ℝ[X]) : Tendsto (P p k) atTop (𝓝 (v k 0*aSum p)) := by
  have H:=tendsto_finsetSum (Finset.range (p.natDegree+1)) (fun j _=>(profile_limit hk j).const_mul (p.coeff j))
  have hEq : (∑j∈Finset.range (p.natDegree+1),p.coeff j*v k j)=v k 0*aSum p := by
    unfold aSum;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;rw [v_ratio hk];ring
  rw [←hEq];exact H

theorem pair_limit {k:ℕ} (hk:0<k) :
    Tendsto (fun n=>Mirror.pairMean k n/Tilt.size n) atTop (𝓝 (2*v k 0)) := by
  apply Metric.tendsto_nhds.mpr;intro ε he
  let c:=v k 0;have hc:0<c:=v0_pos hk
  let δ:=ε/(4*(c+1));have hd:0<δ:=by unfold δ;positivity
  have hdv:δ*(c+1)=ε/4 := by unfold δ;field_simp
  obtain ⟨p,hp,ha⟩:=approximate hd
  have ha' : |c*aSum p-2*c|≤ε/4 := by
    rw [show c*aSum p-2*c=c*(aSum p-2) by ring,abs_mul,abs_of_nonneg hc.le,←hdv]
    nlinarith only [mul_le_mul_of_nonneg_left ha hc.le,hd.le]
  have h0 := (profile_limit hk 0).eventually (Iio_mem_nhds (show c<c+1 by linarith))
  have hP := Metric.tendsto_nhds.mp (P_limit hk p) (ε/4) (by positivity)
  filter_upwards [h0,hP] with n hn1 hn2
  change E k n 0/Tilt.size n<c+1 at hn1
  rw [Real.dist_eq] at hn2 ⊢
  have hb := (P_error (n:=n) hk hp).trans ((mul_le_mul_of_nonneg_left hn1.le hd.le).trans_eq hdv)
  have hx := abs_sub_le (Mirror.pairMean k n/Tilt.size n) (P p k n) (2*c)
  have hy := abs_sub_le (P p k n) (c*aSum p) (2*c)
  change |Mirror.pairMean k n/Tilt.size n-2*c|<ε
  linarith

end AdS4CFT3.MassGas.Spectral
