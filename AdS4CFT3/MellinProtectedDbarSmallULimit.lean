import AdS4CFT3.MellinProtectedDbarRealMellin
import AdS4CFT3.MellinProtectedCollinearDbar
/-!
# A genuine U→0⁺ limit of the full positive AdS contact function

The outer real Schwinger integral has an integrable mass equal to
₂F₁(1,1;2;1−V) for V>0. Dominated convergence can therefore
be performed *after* the entire radial integral, not just at a
point of the angular Barnes contour. A possible collision when
p=2 is taken in its natural exchanged pair of indices.
-/
namespace AdS4CFT3.MellinProtectedDbarSmallULimit
open Real MeasureTheory Set Filter
open scoped Topology
open MellinProtectedDbarRealMellin (κ diagram positive)
open MellinProtectedDbarPositiveRadial (original line leading)
open MellinContactPhysicalBetaProfile (h h_int)
open MellinProtectedCollinearDbar (euler collinear)
noncomputable section
def D (v t:ℝ):=v+(1-v)*sigmoid t

theorem endpoint (v t:ℝ):min v 1≤D v t:=by
  unfold D
  rcases le_total v 1 with H|H
  · rw [min_eq_left H];nlinarith [mul_nonneg (sub_nonneg.mpr H) (sigmoid_pos t).le]
  · rw [min_eq_right H];nlinarith [mul_nonneg (sub_nonneg.mpr H) (sub_pos.mpr (sigmoid_lt_one t)).le]

theorem ratio {v:ℝ} (hv:0<v) (t:ℝ):
    κ t (log v)=sigmoid t*(1-sigmoid t)/D v t:=by
  have e:exp (-(t-log v))=v*exp (-t):=by
    rw [show -(t-log v)=log v+(-t) by ring,exp_add,exp_log hv]
  have den:D v t=(1+v*exp (-t))/(1+exp (-t)):=by
    unfold D;rw [sigmoid_def];field_simp <;> ring
  rw [κ,sigmoid_neg t,den]
  simp only [sigmoid_def,e]
  field_simp <;> ring

theorem majorant {v:ℝ} (hv:0<v):Integrable (fun t=>κ t (log v)):=by
  have M:0<min v 1:=lt_min hv zero_lt_one
  apply ((h_int (by norm_num:0<(1:ℝ)) (by norm_num:0<(1:ℝ))).div_const (min v 1)).mono'
  · unfold κ;fun_prop
  · filter_upwards with t
    rw [Real.norm_of_nonneg (positive _ _).le,ratio hv]
    simp only [h,rpow_one]
    exact div_le_div_of_nonneg_left (mul_nonneg (sigmoid_pos _).le
      (sub_pos.mpr (sigmoid_lt_one _)).le) M (endpoint _ _)

theorem total {v:ℝ} (hv:0<v):(∫t,κ t (log v))=collinear v:=by
  let f (u:ℝ):=1/(v+(1-v)*u)
  have E:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=univ)
    MeasurableSet.univ (fun x _=>(hasDerivAt_sigmoid x).hasDerivWithinAt)
    (sigmoid_strictMono.monotone.monotoneOn univ) f
  rw [image_univ,range_sigmoid,setIntegral_univ,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le zero_le_one] at E
  rw [←MellinProtectedCollinearDbar.euler_value hv,euler,E]
  apply integral_congr_ae (.of_forall ?_);intro t
  rw [ratio hv,smul_eq_mul];unfold D f;ring

theorem line_meas (a:ℝ) (k:ℕ):Measurable (line a k):=by
  have H:Measurable (fun p:ℝ×ℝ=>MellinProtectedDbarPositiveRadial.profile a k p.1 p.2):=by
    unfold MellinProtectedDbarPositiveRadial.profile;fun_prop
  exact H.stronglyMeasurable.integral_prod_right' (ν:=volume) |>.measurable

theorem dct {a v:ℝ} (ha:1<a) (hv:0<v) (k:ℕ):
    Tendsto (fun U:ℝ=>∫t,κ t (log v)*line a k (U*κ t (log v)))
      (𝓝[>] 0) (𝓝 (collinear v*leading a k)):=by
  have C:Continuous (fun t=>κ t (log v)):=by unfold κ;fun_prop
  have L (t:ℝ):Tendsto (fun U:ℝ=>U*κ t (log v)) (𝓝[>] 0) (𝓝[>] 0):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_mul] using (tendsto_nhdsWithin_of_tendsto_nhds
         (f:=fun U:ℝ=>U*κ t (log v)) (s:=Ioi 0) (by fun_prop))
    · filter_upwards [self_mem_nhdsWithin] with U h;exact mul_pos h (positive _ _)
  rw [←total hv,←integral_mul_const]
  apply tendsto_integral_filter_of_dominated_convergence (fun t=>κ t (log v)*(Gamma (a-1)/Gamma a))
  · exact .of_forall fun U=>(C.measurable.mul ((line_meas a k).comp (measurable_const.mul C.measurable))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with U p
    filter_upwards with t
    have Q:=MellinProtectedDbarPositiveRadial.control ha k (mul_nonneg (le_of_lt p) (positive t (log v)).le)
    rw [Real.norm_of_nonneg (mul_nonneg (positive _ _).le Q.1)]
    exact mul_le_mul_of_nonneg_left Q.2 (positive _ _).le
  · exact (majorant hv).mul_const _
  · exact .of_forall fun t=>tendsto_const_nhds.mul ((MellinProtectedDbarPositiveRadial.small ha k).comp (L t))

theorem remove_scale {U:ℝ} (pU:0<U) (a:ℝ) (k:ℕ) (v:ℝ):
    diagram a (k+1) U v/U=Gamma a*Gamma (k+1)*(∫t,κ t (log v)*line a k (U*κ t (log v))):=by
  unfold diagram
  rw [←integral_div,←integral_const_mul]
  apply integral_congr_ae (.of_forall ?_);intro t
  have H:=MellinProtectedDbarPositiveRadial.from_original (mul_pos pU (positive t (log v))) a k
  field_simp [pU.ne',(positive t (log v)).ne'] at H ⊢
  linear_combination H

theorem actual_limit {a v:ℝ} (ha:1<a) (hv:0<v) (k:ℕ):
    Tendsto (fun U:ℝ=>diagram a (k+1) U v/U) (𝓝[>] 0)
      (𝓝 (if k=0 then Gamma (a-1)*collinear v else 0)):=by
  have E:Gamma a*Gamma ((k:ℝ)+1)*(collinear v*leading a k)=
      (if k=0 then Gamma (a-1)*collinear v else 0):=by
    by_cases z:k=0
    · subst k;have nz:Gamma a≠0:=(Gamma_pos_of_pos (by linarith)).ne'
      simp [leading];field_simp <;> ring
    · simp [leading,z]
  rw [←E]
  exact ((tendsto_const_nhds (x:=Gamma a*Gamma ((k:ℝ)+1))).mul (dct ha hv k)).congr'
    (self_mem_nhdsWithin.mono fun U h=>(remove_scale h a k v).symm)

theorem exchange (a b U v:ℝ):diagram a b U v=diagram b a U v:=by
  unfold diagram;apply integral_congr_ae (.of_forall fun t=>MellinProtectedDbarPositiveRadial.symmetry _ _ _)
#print axioms total
#print axioms actual_limit
end
end AdS4CFT3.MellinProtectedDbarSmallULimit
