import AdS4CFT3.StripRTIntegral
/-! # Sharp renormalized RT strip minimum
The class is two translation-invariant graph branches from the boundary
to a common turning depth Z, with integrable slopes and finite subtracted
area. No stationarity assumption on competing branches is made. The
global comparison varies Z itself. -/
noncomputable section
namespace AdS4CFT3.StripRT
open Real Set MeasureTheory Filter
open scoped Topology

def branchWidth (p:ℝ→ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,p t
def branchArea (p:ℝ→ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,counterDensity t (p t)
def stripWidth (Z:ℝ)(p q:ℝ→ℝ):ℝ:=Z*(branchWidth p+branchWidth q)
def stripArea (Z:ℝ)(p q:ℝ→ℝ):ℝ:=(branchArea p+branchArea q-2)/Z

def admissible (p:ℝ→ℝ):Prop:=IntegrableOn p (Ioo (0:ℝ) 1) ∧
  IntegrableOn (fun t=>counterDensity t (p t)) (Ioo (0:ℝ) 1)

theorem branch_bound {p:ℝ→ℝ}(hp:admissible p):
    1-2*widthConstant+branchWidth p≤branchArea p:=by
  have h:=integral_mono_ae (calibration_integrable.add hp.1) hp.2
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact calibration_renorm ht (p t))
  change (∫x in Ioo (0:ℝ) 1,calibrationDensity x+p x)≤_ at h
  rw [integral_add calibration_integrable hp.1,integral_calibration] at h
  exact h

theorem slope_admissible:admissible turnSlope:=by
  refine ⟨slope_integrable,?_⟩
  apply (calibration_integrable.add slope_integrable).congr_fun _ measurableSet_Ioo
  intro t ht;exact calibration_saturates ht

theorem exact_branch_area:branchArea turnSlope=1-widthConstant:=by
  have h:(∫t in Ioo (0:ℝ) 1,counterDensity t (turnSlope t))=
    ∫t in Ioo (0:ℝ) 1,calibrationDensity t+turnSlope t:=by
    apply setIntegral_congr_fun measurableSet_Ioo;intro t ht;exact (calibration_saturates ht).symm
  unfold branchArea;rw [h,integral_add calibration_integrable slope_integrable,integral_calibration]
  unfold widthConstant;ring

theorem depth_bound {Z:ℝ}(zp:0<Z){p q:ℝ→ℝ}(hp:admissible p)(hq:admissible q):
    stripWidth Z p q/Z^2-4*widthConstant/Z≤stripArea Z p q:=by
  have lp:=branch_bound hp;have lq:=branch_bound hq
  unfold stripWidth stripArea
  apply (mul_le_mul_iff_right₀ zp).mp
  field_simp [zp.ne'];linarith

theorem strip_global_min {Z ℓ:ℝ}(zp:0<Z)(lp:0<ℓ){p q:ℝ→ℝ}
    (hp:admissible p)(hq:admissible q)(w:stripWidth Z p q=ℓ):
    -4*widthConstant^2/ℓ≤stripArea Z p q:=by
  have b:=depth_bound zp hp hq
  rw [w] at b
  apply le_trans _ b
  have hs:0≤(ℓ-2*widthConstant*Z)^2:=sq_nonneg _
  apply (mul_le_mul_iff_right₀ (mul_pos lp (sq_pos_of_pos zp))).mp
  field_simp [lp.ne',zp.ne'];nlinarith

def optimalDepth (ℓ:ℝ):ℝ:=ℓ/(2*widthConstant)

theorem exact_strip_min {ℓ:ℝ}(lp:0<ℓ):
    0<optimalDepth ℓ ∧ stripWidth (optimalDepth ℓ) turnSlope turnSlope=ℓ ∧
    stripArea (optimalDepth ℓ) turnSlope turnSlope= -4*widthConstant^2/ℓ:=by
  have cp:=widthConstant_pos
  refine ⟨by unfold optimalDepth;positivity,?_,?_⟩
  · unfold optimalDepth stripWidth branchWidth
    change ℓ/(2*widthConstant)*(widthConstant+widthConstant)=ℓ
    field_simp [cp.ne'];ring
  · unfold optimalDepth stripArea
    rw [exact_branch_area];field_simp [cp.ne',lp.ne'];ring

def profile (t:ℝ):ℝ:=∫s in (0:ℝ)..t,turnSlope s

theorem profile_endpoints:profile 0=0 ∧ profile 1=widthConstant:=by
  constructor
  · simp [profile]
  · unfold profile widthConstant
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

theorem profile_derivative {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt profile (turnSlope t) t:=by
  have hcont:ContinuousAt turnSlope t:=by unfold turnSlope;fun_prop (disch:=exact (sqrt_pos.mpr (turnPositive ht)).ne')
  have H:IntervalIntegrable turnSlope volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 slope_integrable
  have hloc:IntervalIntegrable turnSlope volume 0 t:=H.mono_set (by rw [uIcc_of_le ht.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc le_rfl ht.2.le)
  apply intervalIntegral.integral_hasDerivAt_right hloc
  · apply MeasureTheory.StronglyMeasurable.stronglyMeasurableAtFilter;apply Measurable.stronglyMeasurable;unfold turnSlope;fun_prop
  · exact hcont

#print axioms strip_global_min
#print axioms exact_strip_min
#print axioms profile_derivative
end AdS4CFT3.StripRT
