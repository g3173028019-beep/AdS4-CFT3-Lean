import AdS4CFT3.HydroElectricRNShearUVDirichletBounds
/-!
# Removing the spurious origin singularity in the action defects

The RN blackening polynomial has a cubic deficit at z=0. Thus the
apparent z⁻² singularity in either quadratic gap is removable. The
renormalized comparison densities extend to the boundary and their
quadratic contributions have a uniform 324/k³ integral majorant.
-/
noncomputable section
set_option maxHeartbeats 320000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def regularFactor (a z:ℝ):ℝ:=z^4*(1+a-a*z)^2/Tensor.black a z

theorem factor_everywhere (a z:ℝ):
    (1-Tensor.black a z)^2/(Tensor.black a z*z^2)=regularFactor a z :=by
  by_cases zz:z=0
  · simp [zz,regularFactor]
  by_cases f:Tensor.black a z=0
  · simp [f,regularFactor]
  have id:1-Tensor.black a z=(1+a-a*z)*z^3:=by unfold Tensor.black;ring
  rw [id];unfold regularFactor;field_simp [zz,f] <;>ring

theorem extended_gap {a k:ℝ} (an:0≤a) (hot:a<3):
    ContinuousOn (upperGap a k) (Icc 0 b) ∧ ContinuousOn (lowerGap a k) (Icc 0 b):=by
  have f:ContinuousOn (Tensor.black a) (Icc 0 b):=(native_continuity a k).1.continuousOn
  have m:ContinuousOn (regularFactor a) (Icc 0 b):=by
    have num:Continuous (fun z:ℝ=>z^4*(1+a-a*z)^2):=by fun_prop
    apply num.continuousOn.div f
    intro x hx
    exact (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2)
      (half_outside an hot hx.1 (hx.2.trans (by norm_num [b]))).1).ne'
  have H:upperGap a k=fun z=>regularFactor a z*k^2*(vac k z)^2:=by
    funext z;simp only [upperGap,factor_everywhere]
  have L:lowerGap a k=fun z=>regularFactor a z*(vacD k z)^2:=by
    funext z;simp only [lowerGap,factor_everywhere]
  rw [H,L];exact ⟨(m.mul continuousOn_const).mul ((native_continuity a k).2.1.continuousOn.pow 2),
    m.mul ((native_continuity a k).2.2.continuousOn.pow 2)⟩

theorem extended_errors {a k:ℝ} (an:0≤a) (hot:a<3):
    ContinuousOn (primalError a k) (Icc 0 b) ∧ ContinuousOn (dualError a k) (Icc 0 b):=by
  have L:Continuous (linearTerm a k):=by unfold linearTerm;fun_prop
  obtain ⟨U,D⟩:=extended_gap (k:=k) an hot
  exact ⟨L.continuousOn.add U,L.continuousOn.sub D⟩

theorem integral_to_origin {G:ℝ→ℝ} (g:ContinuousOn G (Icc 0 b)):
    Tendsto (fun δ:ℝ=>∫x in δ..b,G x) (𝓝[>]0) (𝓝 (∫x in (0:ℝ)..b,G x)):=by
  have bp:0<b:=by norm_num [b]
  have gi:IntegrableOn G (uIcc 0 b):=by rw [uIcc_of_le bp.le];exact g.integrableOn_Icc
  have L:=intervalIntegral.continuousOn_primitive_interval_left gi
  rw [uIcc_of_le bp.le] at L
  have h:=L 0 ⟨le_refl 0,bp.le⟩
  apply h.mono_left
  apply nhdsWithin_le_iff.mpr
  filter_upwards [Ioo_mem_nhdsGT bp] with x hx using ⟨hx.1.le,hx.2.le⟩

theorem integrate_gaps {a k δ:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (dn:0≤δ) (db:δ≤b):
    (∫x in δ..b,lowerGap a k x)≤324/k^3 ∧ (∫x in δ..b,upperGap a k x)≤324/k^3:=by
  have m:=analytic_moments kp a;have bc:b≤1/2:=by norm_num [b]
  have cu:Continuous (control k):=by unfold control;fun_prop
  have ci:=cu.intervalIntegrable (μ:=volume) δ b
  have G:=extended_gap (k:=k) an hot
  have U:=(G.1.mono (Icc_subset_Icc_left dn)).intervalIntegrable_of_Icc (μ:=volume) db
  have L:=(G.2.mono (Icc_subset_Icc_left dn)).intervalIntegrable_of_Icc (μ:=volume) db
  have pair:(∫x in δ..b,lowerGap a k x)≤(∫x in δ..b,upperGap a k x):=by
    apply intervalIntegral.integral_mono_on_of_le_Ioo db L U
    intro x h;exact (quadratic_control an hot kp (dn.trans_lt h.1) (h.2.le.trans bc)).2.1
  have up:(∫x in δ..b,upperGap a k x)≤(∫x in δ..b,control k x):=by
    apply intervalIntegral.integral_mono_on_of_le_Ioo db U ci
    intro x h;exact (quadratic_control an hot kp (dn.trans_lt h.1) (h.2.le.trans bc)).2.2
  have inc:Ioc δ b⊆Ioi 0:=fun x h=>dn.trans_lt h.1
  have cp:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] control k:=by
    filter_upwards with x;unfold control;positivity
  have t:=setIntegral_mono_set m.2.2.1 cp inc.eventuallySubset
  rw [←intervalIntegral.integral_of_le db,m.2.2.2] at t
  exact ⟨pair.trans (up.trans t),up.trans t⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
