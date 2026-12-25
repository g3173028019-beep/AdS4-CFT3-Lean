import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticMixed
/-!
# Actual physical static extremal transverse source profiles

At nonzero momentum and zero frequency, the static mixed
wave reconstructs every original axisymmetric Einstein,
Maxwell and constraint equation, with independent laboratory
metric Dirichlet values. The space shear h_xy is a constant
residual gauge source. The selected two actual throat powers
need not be ordinary C¹ at the extremal horizon.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

def staticAxialTime (k:ℝ) (Y P:ℝ→ℂ) (u:ℝ):ℂ:=Z 3 Y P u/(k:ℂ)
def staticAxialSpace (X0:ℂ) (_:ℝ):ℂ:=X0

theorem static_axial_original_equations {k n:ℝ} (hk:k≠0) (ch:n^2=12)
    {Y P A Q:ℝ→ℂ} (B:StaticMixedPair (k^2) (k*n) Y P A Q) (X0:ℂ):
    AxialMetric 3 k n 0 (staticAxialTime k Y P) (staticAxialSpace X0)
      A (timeSlope k n Y A) (spaceSlope 3 0 Y) Q:=by
  constructor
  · intro u U
    have D:=ext_invariant_deriv B.equation U
    apply (D.div_const (k:ℂ)).congr_deriv
    simp [ω,ofReal_ne_zero.mpr hk]
  · intro u U
    unfold staticAxialSpace spaceSlope ω
    simp only [mul_zero,zero_mul,zero_div]
    exact hasDerivAt_const u X0
  · exact B.equation.fieldA
  · intro u U;exact ext_constraint_relation U
  · intro u U;exact maxwell_equation (by norm_num [ch]) B.equation U
  · intro u U
    have eq:(k:ℂ)*staticAxialTime k Y P u+ω 0*staticAxialSpace X0 u=Z 3 Y P u:=by
      unfold staticAxialTime ω
      field_simp [ofReal_ne_zero.mpr hk] <;>ring
    rw [eq]
    exact ext_metric_time_momentum B.equation U
  · intro u U
    have eq:(k:ℂ)*staticAxialTime k Y P u+ω 0*staticAxialSpace X0 u=Z 3 Y P u:=by
      unfold staticAxialTime ω
      field_simp [ofReal_ne_zero.mpr hk] <;>ring
    rw [eq]
    exact ext_metric_space_momentum B.equation U

lemma static_axial_time_cont {k:ℝ} {Y P:ℝ→ℂ}
    (A:ContinuousOn Y (Ico 0 1)) (B:ContinuousOn P (Ico 0 1)):
    ContinuousOn (staticAxialTime k Y P) (Ico 0 1):=by
  have F:ContinuousOn (fun u:ℝ=>(f 3 u:ℂ)) (Ico 0 1):=
    fun u _=>(fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
  exact ((F.mul A).sub (Complex.continuous_ofReal.continuousOn.mul B)).div_const _

lemma static_axial_time_tip {k:ℝ} {Y P:ℝ→ℂ}
    (Y0:Tendsto Y (𝓝[<](1:ℝ)) (𝓝 0)) (P0:Tendsto P (𝓝[<](1:ℝ)) (𝓝 0)):
    Tendsto (staticAxialTime k Y P) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa [f] using (fp_is_deriv 3 1).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have U:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[<](1:ℝ)) (𝓝 1):=by
    have H:ContinuousAt (fun u:ℝ=>(u:ℂ)) 1:=Complex.continuous_ofReal.continuousAt
    simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  unfold staticAxialTime Z
  simpa only [zero_mul,mul_zero,sub_zero,zero_div] using
    ((F.mul Y0).sub (U.mul P0)).div_const (k:ℂ)

/-- Every static laboratory source has an actual exterior
profile, including the true metric and gauge radial fields
and their boundary values. No finite ordinary horizon
derivative of Y,A is imposed on this static family. -/
theorem actual_extremal_axial_static_sources {k n:ℝ} (hk:k≠0) (ch:n^2=12)
    (T0 X0 A0:ℂ):
    ∃Y P A Q:ℝ→ℂ,StaticMixedPair (k^2) (k*n) Y P A Q ∧
      Y 0=(k:ℂ)*T0∧A 0=A0∧
      AxialMetric 3 k n 0 (staticAxialTime k Y P) (staticAxialSpace X0)
        A (timeSlope k n Y A) (spaceSlope 3 0 Y) Q∧
      staticAxialTime k Y P 0=T0 ∧ staticAxialSpace X0 0=X0∧
      ContinuousOn (staticAxialTime k Y P) (Ico 0 1)∧
      Tendsto (staticAxialTime k Y P) (𝓝[<](1:ℝ)) (𝓝 0)∧
      (∀X E B J:ℝ→ℂ,StaticMixedPair (k^2) (k*n) X E B J→
        X 0=(k:ℂ)*T0→B 0=A0→EqOn X Y (Ico 0 1)∧EqOn B A (Ico 0 1)):=by
  have cm:(k*n)^2=4*3*k^2:=by rw [mul_pow,ch];ring
  obtain ⟨Y,P,A,Q,B,y0,a0,L⟩:=actual_static_mixed_pair (sq_pos_of_ne_zero hk) cm ((k:ℂ)*T0) A0
  refine ⟨Y,P,A,Q,B,y0,a0,static_axial_original_equations hk ch B X0,?_,rfl,
    static_axial_time_cont B.yC B.pC,static_axial_time_tip B.yIR B.pIR,L⟩
  unfold staticAxialTime Z
  rw [y0]
  norm_num [f]
  field_simp [ofReal_ne_zero.mpr hk]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
