import AdS4CFT3.TwistedFlavorFourCurvature
/-! # Finite packing certificate for all four actual flavor kernels
A real configuration of arbitrary multiplicity needs no separation
assumption. The estimate remains valid for both saturated physical walls. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent
open scoped Topology
private theorem contV {p:Region}{q:ℝ}(h:allowed p q):Continuous (fun t=>V p t q):=
  continuous_iff_continuousAt.mpr (fun t=>(V_t h t).continuousAt)
private theorem ov_cont (s:ℝ){p:Region}{q:ℝ}(h:allowed p q):Continuous (fun t=>overlap t s*Vcurv p q t):=by
  apply Continuous.mul _ (curv_cont h);unfold overlap;fun_prop
theorem stencil {p:Region}{s T q:ℝ}(s0:0≤s)(T0:0≤T)(h:allowed p q):
    (∫t in (0:ℝ)..T,overlap t s*Vcurv p q t)≤V p s q:=by
  rcases le_or_gt s T with st|ts
  · have d(t:ℝ):HasDerivAt (fun t=>(t-s)*Vder p q t-V p t q) ((t-s)*Vcurv p q t) t:=by
      apply ((((hasDerivAt_id' t).sub_const s).mul (physical_hessian h t)).sub (V_t h t)).congr_deriv;unfold Vder;ring
    have c:Continuous (fun t:ℝ=>(t-s)*Vcurv p q t):=(continuous_id.sub continuous_const).mul (curv_cont h)
    have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=s) (b:=T) (fun t _=>d t) (c.intervalIntegrable _ _)
    have z:(∫t in (0:ℝ)..s,overlap t s*Vcurv p q t)=0:=by
      calc
        _=∫t in (0:ℝ)..s,(0:ℝ):=by apply intervalIntegral.integral_congr;intro t ht;rw [uIcc_of_le s0] at ht;dsimp only [overlap];rw [max_eq_right (sub_nonpos.mpr ht.2),zero_mul]
        _=0:=by simp
    have w:(∫t in s..T,overlap t s*Vcurv p q t)=∫t in s..T,(t-s)*Vcurv p q t:=by
      apply intervalIntegral.integral_congr;intro t ht;rw [uIcc_of_le st] at ht;dsimp only [overlap];rw [max_eq_left (sub_nonneg.mpr ht.1)]
    rw [←intervalIntegral.integral_add_adjacent_intervals ((ov_cont s h).intervalIntegrable 0 s) ((ov_cont s h).intervalIntegrable s T),z,zero_add,w,eq]
    nlinarith [(V_positive h T).le,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr st) (Vder_neg h T).le]
  · have z:(∫t in (0:ℝ)..T,overlap t s*Vcurv p q t)=∫t in (0:ℝ)..T,(0:ℝ):=by
      apply intervalIntegral.integral_congr;intro t ht;rw [uIcc_of_le T0] at ht;dsimp only [overlap];rw [max_eq_right (sub_nonpos.mpr (ht.2.trans ts.le)),zero_mul]
    rw [z,intervalIntegral.integral_zero];exact (V_positive h s).le
def massCut (p:Region)(q T:ℝ):ℝ:=∫t in (0:ℝ)..T,t^2*Vcurv p q t
theorem cut_mass {p:Region}{T q:ℝ}(ht:1≤T)(h:allowed p q):mass p q-err T≤massCut p q T:=by
  have T0:0≤T:=by linarith
  have der(t:ℝ):HasDerivAt (fun t=>t^2*Vder p q t-2*t*V p t q) (t^2*Vcurv p q t-2*V p t q) t:=by
    apply (((((hasDerivAt_id' t).pow 2)).mul (physical_hessian h t)).sub (((hasDerivAt_id' t).const_mul 2).mul (V_t h t))).congr_deriv;simp only [Pi.pow_apply];unfold Vder;ring
  have X:Continuous (fun t:ℝ=>t^2*Vcurv p q t):=(continuous_id.pow 2).mul (curv_cont h)
  have Y:Continuous (fun t:ℝ=>2*V p t q):=continuous_const.mul (contV h)
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T) (fun t _=>der t) ((X.sub Y).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (X.intervalIntegrable _ _) (Y.intervalIntegrable _ _),intervalIntegral.integral_const_mul] at I
  have V0:=V_integrable p q;have VT:IntegrableOn (fun t=>V p t q) (Ioi T):=V0.mono_set (Ioi_subset_Ioi T0)
  have E:=intervalIntegral.integral_Ioi_sub_Ioi' V0 VT
  have tail:(∫t in Ioi T,V p t q)≤Vbound*Real.exp (-T):=by
    have en:(∀ᵐ t:ℝ ∂volume.restrict (Ioi T),V p t q≤Vbound*Real.exp (-t)):=by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht;exact (le_abs_self _).trans (V_exp p q (T0.trans ht.le))
    have cmp:=integral_mono_ae VT ((integrableOn_exp_neg_Ioi T).const_mul Vbound) en
    simpa only [integral_const_mul,integral_exp_neg_Ioi] using cmp
  have M:=V_mass (p:=p) (q:=q) ⟨h.1.le,h.2.le⟩
  change (∫t in Ioi 0,V p t q)-(∫t in Ioi T,V p t q)=_ at E
  unfold err massCut;nlinarith [mul_le_mul_of_nonneg_left (derived_tail h ht) (sq_nonneg T),
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (V_exp p q T0)) T0]
theorem cell_open {p:Region}{ι:Type*}(J:Finset ι)(x:ι→ℝ){u W T a:ℝ}(w0:0≤W)(ht:1≤T)(ha:allowed p a)(cell:∀i∈J,x i∈Icc u (u+W)):
    (J.card:ℝ)^2/(W+T)*(mass p a-err T)≤∑i∈J,∑j∈J,V p |x i-x j| a:=by
  have t0:0<T:=by linarith
  let C:ℝ:=(J.card:ℝ)^2/(W+T)
  let O:=fun t i j=>overlap t |x i-x j|
  have pwt:0<W+T:=by linarith
  have cp:0≤C:=div_nonneg (sq_nonneg _) pwt.le
  have cv(i j):Continuous (fun t=>O t i j*Vcurv p a t):=by
    apply Continuous.mul _ (curv_cont ha);unfold O overlap;fun_prop
  have L:Continuous (fun t:ℝ=>C*(t^2*Vcurv p a t)):=continuous_const.mul ((continuous_id.pow 2).mul (curv_cont ha))
  have R:Continuous (fun t:ℝ=>∑i∈J,∑j∈J,O t i j*Vcurv p a t):=by fun_prop (disch:=exact cv _ _)
  have cmp(t:ℝ)(ht:t∈Ioo 0 T):C*(t^2*Vcurv p a t)≤∑i∈J,∑j∈J,O t i j*Vcurv p a t:=by
    have b:=window_cell_bound J x w0 ht.1 cell
    have nn:0≤∑i∈J,∑j∈J,O t i j:=sum_nonneg fun i _=>sum_nonneg fun j _=>le_max_right _ _
    have ub:(W+t)*(∑i∈J,∑j∈J,O t i j)≤(W+T)*(∑i∈J,∑j∈J,O t i j):=by gcongr;exact ht.2.le
    have p:C*t^2≤∑i∈J,∑j∈J,O t i j:=by
      unfold C;rw [div_mul_eq_mul_div,div_le_iff₀ pwt,mul_comm _ (W+T)]
      nlinarith [b.trans ub]
    simp only [←sum_mul];rw [←mul_assoc];exact mul_le_mul_of_nonneg_right p (curv_pos ha t).le
  have I:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) t0.le (L.intervalIntegrable 0 T) (R.intervalIntegrable 0 T) cmp
  have row(i):Continuous (fun t:ℝ=>∑j∈J,O t i j*Vcurv p a t):=continuous_finsetSum _ (fun j _=>cv i j)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun i _=>(row i).intervalIntegrable 0 T)] at I
  simp_rw [intervalIntegral.integral_finsetSum (fun j _=>(cv _ j).intervalIntegrable 0 T)] at I
  have P:=sum_le_sum (s:=J) (fun i _=>sum_le_sum (s:=J) (fun j _=>stencil (abs_nonneg (x i-x j)) t0.le ha))
  exact (mul_le_mul_of_nonneg_left (cut_mass ht ha) cp).trans (I.trans P)

theorem cell_lower {p:Region}{ι:Type*}(J:Finset ι)(x:ι→ℝ){u W T q:ℝ}(hw:0≤W)(hT:1≤T)(hq:q∈Icc (lower p) (upper p))(cell:∀i∈J,x i∈Icc u (u+W)):
    (J.card:ℝ)^2/(W+T)*(mass p q-err T)≤∑i∈J,∑j∈J,V p |x i-x j| q:=by
  apply closed_angle (A:={z|(J.card:ℝ)^2/(W+T)*(mass p z-err T)≤∑i∈J,∑j∈J,V p |x i-x j| z}) hq _ (fun z hz=>cell_open J x hw hT hz cell)
  apply isClosed_le
  · unfold mass;fun_prop
  · exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>V_angle_cont p (abs_nonneg _)))
#print axioms stencil
#print axioms cell_lower
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
