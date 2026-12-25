import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialMixed
import AdS4CFT3.HydroElectricRNFiniteKMetricReconstruction
/-!
# Actual physical three-source extremal transverse reconstruction

At nonzero real k and nonzero closed-causal s, both actual
strong regular axial masters yield the original symmetric
transverse pair. Its true Schwarzschild canonical momenta
and the actual metric radial quadrature solve every original
transverse Einstein, Maxwell, and constraint component and
all three arbitrarily prescribed UV laboratory source values.
No regularity of the singular Schwarzschild metric itself
at the future horizon is assumed.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

theorem ext_mixedSchwarz {K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (M:MixedEF 3 K m s Y DY A DA):
    MixedSch 3 K m s (fieldSch 3 s Y) (momSch 3 s Y DY) (fieldSch 3 s A) (momSch 3 s A DA):=by
  constructor
  · intro u U
    obtain ⟨_,_,dY,_,_,_,_,_⟩:=M.equation u U
    apply ((ext_phaseD ⟨U.1.le,U.2⟩ s).fun_mul dY).congr_deriv
    have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
    unfold momSch preMomentum;push_cast;field_simp [f0] <;>ring
  · intro u U
    obtain ⟨_,_,_,dA,_,_,_,_⟩:=M.equation u U
    apply ((ext_phaseD ⟨U.1.le,U.2⟩ s).fun_mul dA).congr_deriv
    have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
    unfold momSch preMomentum;push_cast;field_simp [f0] <;>ring
  · intro u U
    obtain ⟨q,r,dy,da,dP,dQ,e,j⟩:=M.equation u U
    have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
    have B:HasDerivAt (preMomentum 3 s Y DY)
      (s*DY u+(mixY 3 K u:ℂ)*Y u-(m*u:ℝ)*A u) u:=by
      apply (((fp_is_deriv 3 u).ofReal_comp.fun_mul dP).fun_sub (dy.const_mul s)).congr_deriv
      norm_num at e ⊢;linear_combination (norm:=ring) e
    apply ((ext_phaseD ⟨U.1.le,U.2⟩ s).fun_mul B).congr_deriv
    unfold preMomentum fieldSch;push_cast;field_simp [f0] <;> ring
  · intro u U
    obtain ⟨q,r,dy,da,dP,dQ,e,j⟩:=M.equation u U
    have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
    have B:HasDerivAt (preMomentum 3 s A DA)
      (s*DA u+(mixA 3 K u:ℂ)*A u-(m*u:ℝ)*Y u) u:=by
      apply (((fp_is_deriv 3 u).ofReal_comp.fun_mul dQ).fun_sub (da.const_mul s)).congr_deriv
      norm_num at j ⊢;linear_combination (norm:=ring) j
    apply ((ext_phaseD ⟨U.1.le,U.2⟩ s).fun_mul B).congr_deriv
    unfold preMomentum fieldSch;push_cast;field_simp [f0] <;> ring

theorem ext_invariant_deriv {k n u:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (S:MixedSch 3 (k^2) (k*n) s Y P A Q)
    (U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (Z 3 Y P) ((k:ℂ)*timeSlope k n Y A u+ω s*spaceSlope 3 s Y u) u:=by
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  apply (((fp_is_deriv 3 u).ofReal_comp.fun_mul (S.fieldY u U)).fun_sub
    ((hasDerivAt_id' u).ofReal_comp.fun_mul (S.momY u U))).congr_deriv
  unfold timeSlope spaceSlope mixY V fp c0
  push_cast;field_simp [f0]
  rw [omega_sq];ring

theorem ext_constraint_relation {k n u:ℝ} {s:ℂ} {Y A:ℝ→ℂ}
    (U:u∈Ioo (0:ℝ) 1):
    ω s*(timeSlope k n Y A u-(n*u^2:ℝ)*A u)+
    (k:ℂ)*(f 3 u:ℂ)*spaceSlope 3 s Y u=0:=by
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  unfold timeSlope spaceSlope;push_cast;field_simp [f0] <;>ring

theorem ext_metric_time_momentum {k n u:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (S:MixedSch 3 (k^2) (k*n) s Y P A Q)
    (U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun v=>timeSlope k n Y A v/((v:ℂ)^2)-(n:ℂ)*A v)
      ((k:ℂ)*Z 3 Y P u/((u:ℂ)^2*(f 3 u:ℂ))) u:=by
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have E: (fun v=>timeSlope k n Y A v/((v:ℂ)^2)-(n:ℂ)*A v)=ᶠ[𝓝 u] fun v=> -(k:ℂ)*Y v/(v:ℂ):=by
    filter_upwards [Ioi_mem_nhds U.1] with v V
    have v0:(v:ℂ)≠0:=ofReal_ne_zero.mpr V.ne'
    unfold timeSlope;push_cast;field_simp [v0]<;>ring
  apply ((((S.fieldY u U).const_mul (-(k:ℂ))).fun_div (hasDerivAt_id' u).ofReal_comp u0).congr_of_eventuallyEq E).congr_deriv
  unfold Z;field_simp [f0,u0] <;> simp only [Complex.ofReal_one,mul_one] <;>ring

theorem ext_metric_space_momentum {k n u:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (S:MixedSch 3 (k^2) (k*n) s Y P A Q)
    (U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun v=>(f 3 v:ℂ)*spaceSlope 3 s Y v/(v:ℂ)^2)
      (-ω s*Z 3 Y P u/((u:ℂ)^2*(f 3 u:ℂ))) u:=by
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have E:(fun v=>(f 3 v:ℂ)*spaceSlope 3 s Y v/(v:ℂ)^2)=ᶠ[𝓝 u] fun v=>ω s*Y v/(v:ℂ):=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    have v0:(v:ℂ)≠0:=ofReal_ne_zero.mpr V.1.ne'
    have fv:(f 3 v:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨V.1.le,V.2⟩).ne'
    unfold spaceSlope;field_simp [v0,fv] <;>ring
  apply ((((S.fieldY u U).const_mul (ω s)).fun_div (hasDerivAt_id' u).ofReal_comp u0).congr_of_eventuallyEq E).congr_deriv
  unfold Z;field_simp [f0,u0] <;> simp only [Complex.ofReal_one,mul_one] <;>ring

lemma ext_fieldSch_cont  {s:ℂ} {Y:ℝ→ℂ} 
    (C:ContinuousOn Y (Icc 0 1)):
    ContinuousOn (fieldSch 3 s Y) (Ico 0 1):=by
  have W:ContinuousOn (phase 3 s) (Ico 0 1):=fun u U=>(ext_phaseD U s).continuousAt.continuousWithinAt
  exact W.mul (C.mono Ico_subset_Icc_self)

lemma ext_spaceSlopeC  {s:ℂ} {Y:ℝ→ℂ} 
    (C:ContinuousOn Y (Ico 0 1)):
    ContinuousOn (spaceSlope 3 s Y) (Ico 0 1):=
  ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul C).div
    (Complex.continuous_ofReal.comp_continuousOn (fun u U=>(fp_is_deriv 3 u).continuousAt.continuousWithinAt))
    (fun u U=>ofReal_ne_zero.mpr (ext_f_pos U).ne')

lemma ext_spaceFieldD {u:ℝ} {s X0:ℂ} {Y:ℝ→ℂ}
    (C:ContinuousOn Y (Ico 0 1)) (U:u∈Ioo 0 1):
    HasDerivAt (spaceField 3 s X0 Y) (spaceSlope 3 s Y u) u:=by
  apply HasDerivAt.const_add
  have K:=ext_spaceSlopeC (s:=s) C
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le U.1.le]
    exact K.mono (fun v V=>⟨V.1,V.2.trans_lt U.2⟩)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (K.mono Ioo_subset_Ico_self) u U
  · exact K.continuousAt (mem_of_superset (Ioo_mem_nhds U.1 U.2) Ioo_subset_Ico_self)

theorem ext_timeFieldD {k n u:ℝ} {s X0:ℂ} {Y P A Q:ℝ→ℂ}
    (hk:k≠0) (S:MixedSch 3 (k^2) (k*n) s Y P A Q)
    (C:ContinuousOn Y (Ico 0 1)) (U:u∈Ioo 0 1):
    HasDerivAt (timeField 3 k s X0 Y P) (timeSlope k n Y A u) u:=by
  apply (((ext_invariant_deriv S U).fun_sub ((ext_spaceFieldD C U).const_mul (ω s))).div_const (k:ℂ)).congr_deriv
  field_simp [ofReal_ne_zero.mpr hk] <;>ring

theorem ext_reconstructed_axial {k n:ℝ} {s X0:ℂ} {Y P A Q:ℝ→ℂ}
    (hk:k≠0) (charge:n^2=4*3)
    (S:MixedSch 3 (k^2) (k*n) s Y P A Q) (C:ContinuousOn Y (Ico 0 1)):
    AxialMetric 3 k n s (timeField 3 k s X0 Y P) (spaceField 3 s X0 Y)
      A (timeSlope k n Y A) (spaceSlope 3 s Y) Q:=by
  constructor
  · intro u U;exact ext_timeFieldD hk S C U
  · intro u U;exact ext_spaceFieldD C U
  · exact S.fieldA
  · intro u U;exact ext_constraint_relation U
  · intro u U;exact maxwell_equation charge S U
  · intro u U;rw [metric_invariant hk u];exact ext_metric_time_momentum S U
  · intro u U;rw [metric_invariant hk u];exact ext_metric_space_momentum S U

theorem ext_actual_axial_sources {k n:ℝ} {s:ℂ}
    (hk:k≠0) (charge:n^2=4*3) (causal:0≤s.re) (s0:s≠0)
    (T0 X0 A0:ℂ):
    ∃Y DY E DE:ℝ→ℂ,MixedEF 3 (k^2) (k*n) s Y DY E DE ∧
      Y 0=(k:ℂ)*T0+ω s*X0 ∧ E 0=A0 ∧
      let YS:=fieldSch 3 s Y
      let ES:=fieldSch 3 s E
      let P:=momSch 3 s Y DY
      let Q:=momSch 3 s E DE
      AxialMetric 3 k n s (timeField 3 k s X0 YS P) (spaceField 3 s X0 YS)
        ES (timeSlope k n YS ES) (spaceSlope 3 s YS) Q ∧
      timeField 3 k s X0 YS P 0=T0 ∧ spaceField 3 s X0 YS 0=X0 ∧ ES 0=A0:=by
  have cm:(k*n)^2=4*3*k^2:=by rw [mul_pow,charge];ring
  obtain ⟨Y,DY,E,DE,M,hY,hA,_⟩:=extremal_complete_mixed_dirichlet (sq_pos_of_ne_zero hk) cm causal s0
    ((k:ℂ)*T0+ω s*X0) A0
  refine ⟨Y,DY,E,DE,M,hY,hA,?_,?_⟩
  · exact ext_reconstructed_axial hk charge (ext_mixedSchwarz M) (ext_fieldSch_cont M.fieldC)
  · exact boundary_metric_values hk hY hA

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
