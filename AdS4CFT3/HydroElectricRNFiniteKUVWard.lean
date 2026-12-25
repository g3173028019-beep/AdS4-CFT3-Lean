import AdS4CFT3.HydroElectricRNFiniteKMetricReconstruction
/-!
# The finite-k axial source/response Ward identity at the true AdS boundary

The coefficient of the Maxwell normalizable term is canonical s A DA.
The metric cubic coefficients are recovered from the limits of the
rescaled metric derivatives. The EF-to-Schwarzschild finite phase
shift is included in the measured slope. Thus the contact term due
to the background electric flux n is determined by the radial
constraint and not discarded as a supposed transverse Ward zero.
-/
noncomputable section
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

lemma true_boundary_derivative {Y D:ℝ→ℂ}
    (C:ContinuousOn Y (Icc 0 1)) (E:ContinuousOn D (Icc 0 1))
    (J:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u):
    HasDerivWithinAt Y (D 0) (Ici 0) 0:=by
  have der:Tendsto (deriv Y) (𝓝[>](0:ℝ)) (𝓝 (D 0)):=by
    apply (end_left E).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact (J u U).deriv.symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun u U=>(J u U).differentiableAt.differentiableWithinAt)
    ((C 0 (by norm_num)).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) der

theorem canonical_D_at_boundary {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3)
    (C:ContinuousOn Y (Icc 0 1)) (E:ContinuousOn D (Icc 0 1))
    (J:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u):
    HasDerivWithinAt (fieldSch a s Y) (canonical s Y D) (Ici 0) 0:=by
  have d:=true_boundary_derivative C E J
  have q:HasDerivWithinAt (phase a s) (-s) (Ici 0) 0:=by
    simpa [f,boundary_phase_value] using (phaseD ha hot (show (0:ℝ)∈Ico 0 1 by norm_num) s).hasDerivWithinAt
  apply (q.fun_mul d).congr_deriv
  rw [boundary_phase_value,one_mul]
  unfold canonical;ring

theorem canonical_secant {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3)
    (C:ContinuousOn Y (Icc 0 1)) (E:ContinuousOn D (Icc 0 1))
    (J:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u):
    Tendsto (fun u:ℝ=>(fieldSch a s Y u-Y 0)/(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (canonical s Y D)):=by
  have p:=canonical_D_at_boundary (s:=s) ha hot C E J
  have t: Tendsto (slope (fieldSch a s Y) 0) (𝓝[>](0:ℝ)) (𝓝 (canonical s Y D)):=
    (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi:(0:ℝ)∉Ioi 0)).mp (p.mono Ioi_subset_Ici_self)
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  simp [slope,Complex.real_smul,fieldSch,boundary_phase_value,div_eq_mul_inv,mul_comm]

lemma boundary_F {a:ℝ}:
    Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have f0:(f a 0:ℂ)=1:=by simp [f]
  simpa only [f0] using (fp_is_deriv a 0).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

lemma geometric_residual {a:ℝ} (ha:0≤a) (hot:a<3):
    Tendsto (fun u:ℝ=>(1-(f a u:ℂ))/((u:ℂ)*(f a u:ℂ))) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have t:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have q:Tendsto Complex.ofReal (𝓝[>](0:ℝ)) (𝓝 ((0:ℝ):ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Complex.ofReal_zero] using q
  have n:=((t.pow 2).const_mul ((1+a:ℝ):ℂ)).sub ((t.pow 3).const_mul (a:ℂ))
  have E:=n.div (boundary_F (a:=a)) (one_ne_zero: (1:ℂ)≠0)
  simp only [zero_pow (by norm_num:2≠0),zero_pow (by norm_num:3≠0),mul_zero,sub_zero,zero_div] at E
  apply E.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  change (((1+a:ℝ):ℂ)*(u:ℂ)^2-(a:ℂ)*(u:ℂ)^3)/(f a u:ℂ)=(1-(f a u:ℂ))/((u:ℂ)*(f a u:ℂ))
  field_simp [u0,f0]
  unfold f;push_cast;ring

def timeCubic (k n:ℝ) (s:ℂ) (Y DY A:ℝ→ℂ):ℂ:=
  (-(k:ℂ)*canonical s Y DY+(n:ℂ)*A 0)/3
def spaceCubic (s:ℂ) (Y DY:ℝ→ℂ):ℂ:=ω s*canonical s Y DY/3

theorem time_derivative_readout {a k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (M:MixedEF a (k^2) (k*n) s Y DY A DA):
    Tendsto (fun u:ℝ=>(timeSlope k n (fieldSch a s Y) (fieldSch a s A) u+
      (k*u:ℝ)*Y 0)/(u:ℂ)^2) (𝓝[>](0:ℝ)) (𝓝 (3*timeCubic k n s Y DY A)):=by
  have L:=canonical_secant (s:=s) ha hot M.fieldC M.shearC (fun u U=>(M.equation u U).choose_spec.choose_spec.1)
  have P:Tendsto (fieldSch a s A) (𝓝[>](0:ℝ)) (𝓝 (A 0)):=by
    change Tendsto (fun u=>phase a s u*A u) _ _
    simpa using (phase_boundary ha hot s).mul (end_left M.photonC)
  have E:3*timeCubic k n s Y DY A= -(k:ℂ)*canonical s Y DY+(n:ℂ)*A 0:=by unfold timeCubic;ring
  rw [E]
  apply ((L.const_mul (-(k:ℂ))).add (P.const_mul (n:ℂ))).congr'
  filter_upwards [self_mem_nhdsWithin] with u (U:0<u)
  have n0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.ne'
  unfold timeSlope;push_cast;field_simp [n0] <;>ring

theorem space_derivative_readout {a k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (M:MixedEF a (k^2) (k*n) s Y DY A DA):
    Tendsto (fun u:ℝ=>(spaceSlope a s (fieldSch a s Y) u-
      ω s*(u:ℂ)*Y 0)/(u:ℂ)^2) (𝓝[>](0:ℝ)) (𝓝 (3*spaceCubic s Y DY)):=by
  have L:=canonical_secant (s:=s) ha hot M.fieldC M.shearC (fun u U=>(M.equation u U).choose_spec.choose_spec.1)
  have F:=boundary_F (a:=a)
  have B:=geometric_residual ha hot
  have P:=((L.div F (one_ne_zero: (1:ℂ)≠0)).add (B.const_mul (Y 0))).const_mul (ω s)
  have E:3*spaceCubic s Y DY=ω s*canonical s Y DY:=by unfold spaceCubic;ring
  rw [E]
  simp only [div_one,mul_zero,add_zero] at P
  apply P.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  unfold spaceSlope;simp only [Pi.div_apply];field_simp [u0,f0] <;>ring

theorem axial_ward_readout (k n:ℝ) (s:ℂ) (Y DY A:ℝ→ℂ):
    ω s*timeCubic k n s Y DY A+(k:ℂ)*spaceCubic s Y DY=
      (n:ℂ)*ω s*A 0/3:=by
  unfold timeCubic spaceCubic;ring

end AdS4CFT3.Planar.Hydro.FiniteKStability
