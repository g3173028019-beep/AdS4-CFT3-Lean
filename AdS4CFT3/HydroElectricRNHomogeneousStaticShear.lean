import AdS4CFT3.HydroElectricRNHomogeneousStaticPolynomial
/-!
# Static homogeneous tensor Dirichlet response, hot and extremal

The genuine zero-frequency q=0 tensor equation says
(f/u² H')'=0 on the exterior. A regular EF radial slope at
the horizon forces the integration constant to vanish even
when the lapse has a double zero. The solution with fixed
UV source is exactly constant; it is not obtained by dividing
a nonzero-frequency Darboux relation by s→0.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousStatic

lemma lapse_deriv (a u:ℝ):HasDerivAt (lapse a) (lapseD a u) u:=by
  have X:=hasDerivAt_id' u
  apply ((((X.fun_pow 3).const_mul (1+a)).const_sub 1).fun_add
    ((X.fun_pow 4).const_mul a)).congr_deriv
  unfold lapseD
  ring

lemma lapse_factor (a u:ℝ):lapse a u=(1-u)*(1+u+u^2-a*u^3):=by
  unfold lapse;ring

lemma lapse_positive {a u:ℝ} (ha:0≤a) (ext:a≤3) (U:u∈Ioo 0 1):0<lapse a u:=by
  rw [lapse_factor]
  have e:1+u+u^2-a*u^3=(1-u)*(1+2*u+3*u^2)+(3-a)*u^3:=by ring
  rw [e]
  have h:0<1-u:=sub_pos.mpr U.2
  exact mul_pos h (add_pos_of_pos_of_nonneg (mul_pos h (by positivity [U.1])) (mul_nonneg (sub_nonneg.mpr ext) (pow_nonneg U.1.le _)))

def staticTensorMomentum (a:ℝ) (D:ℝ→ℂ) (u:ℝ):ℂ:=
  (lapse a u:ℂ)/(u:ℂ)^2*D u

lemma staticTensorMomentumD {a u:ℝ} {D Z:ℝ→ℂ} (u0:u≠0)
    (Q:HasDerivAt D (Z u) u)
    (E:(lapse a u:ℂ)*Z u+
      ((lapseD a u:ℂ)-2*(lapse a u:ℂ)/(u:ℂ))*D u=0):
    HasDerivAt (staticTensorMomentum a D) 0 u:=by
  have X:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have n:=ofReal_ne_zero.mpr u0
  apply ((((lapse_deriv a u).ofReal_comp).fun_div (X.fun_pow 2) (pow_ne_zero 2 n)).fun_mul Q).congr_deriv
  field_simp [n] at E ⊢
  linear_combination (norm:=ring) (u:ℂ)*E

lemma staticTensorMomentum_constant {a:ℝ} {D Z:ℝ→ℂ}
    (Q:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u)
    (E:∀u∈Ioo (0:ℝ) 1,(lapse a u:ℂ)*Z u+
      ((lapseD a u:ℂ)-2*(lapse a u:ℂ)/(u:ℂ))*D u=0):
    ∃C:ℂ,∀u∈Ioo (0:ℝ) 1,staticTensorMomentum a D u=C:=by
  let m:ℝ:=1/2
  have M:m∈Ioo (0:ℝ) 1:=by norm_num [m]
  have T:∀u∈Ioo (0:ℝ) 1,HasDerivAt (staticTensorMomentum a D) 0 u:=
    fun u U=>staticTensorMomentumD U.1.ne' (Q u U) (E u U)
  refine ⟨staticTensorMomentum a D m,?_⟩
  intro u U
  apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1)
    (convex_Ioo 0 1).isPreconnected _ _ U M
  · intro x X;exact (T x X).differentiableAt.differentiableWithinAt
  · intro x X;exact (T x X).deriv

/-- For both 0≤a<3 and exactly a=3, true regularity of the EF
radial tensor derivative rules out an independent static normal
mode at fixed Dirichlet source. -/
theorem actual_static_tensor_unique {a:ℝ} (ha:0≤a) (ext:a≤3)
    {H D Z:ℝ→ℂ} (HC:ContinuousOn H (Icc 0 1))
    (Dlim:∃L:ℂ,Tendsto D (𝓝[<](1:ℝ)) (𝓝 L))
    (P:∀u∈Ioo (0:ℝ) 1,HasDerivAt H (D u) u)
    (Q:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u)
    (E:∀u∈Ioo (0:ℝ) 1,(lapse a u:ℂ)*Z u+
      ((lapseD a u:ℂ)-2*(lapse a u:ℂ)/(u:ℂ))*D u=0):
    EqOn H (fun _=>H 0) (Icc 0 1):=by
  obtain ⟨C,R⟩:=staticTensorMomentum_constant Q E
  obtain ⟨L,Llim⟩:=Dlim
  have A:Tendsto (fun u=>(lapse a u:ℂ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    have T:ContinuousAt (fun u=>(lapse a u:ℂ)) 1:=(lapse_deriv a 1).ofReal_comp.continuousAt
    simpa [lapse] using T.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have B:Tendsto (fun u:ℝ=>(u:ℂ)^2) (𝓝[<](1:ℝ)) (𝓝 1):=by
    have D:ContinuousAt (fun u:ℝ=>(u:ℂ)^2) 1:= (Complex.continuous_ofReal.pow 2).continuousAt
    simpa only [Complex.ofReal_one,one_pow] using D.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have p:Tendsto (staticTensorMomentum a D) (𝓝[<](1:ℝ)) (𝓝 0):=by
    unfold staticTensorMomentum
    simpa only [Pi.div_apply,zero_div,zero_mul] using (A.div B one_ne_zero).mul Llim
  have c:Tendsto (staticTensorMomentum a D) (𝓝[<](1:ℝ)) (𝓝 C):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    exact (R u U).symm
  have z:C=0:=tendsto_nhds_unique c p
  have d:∀u∈Ioo (0:ℝ) 1,D u=0:=by
    intro u U
    have T:=R u U
    rw [z] at T
    unfold staticTensorMomentum at T
    exact (mul_eq_zero.mp T).resolve_left (div_ne_zero (ofReal_ne_zero.mpr (lapse_positive ha ext U).ne') (pow_ne_zero 2 (ofReal_ne_zero.mpr U.1.ne')))
  have F:∀u∈Ioo (0:ℝ) 1,H u=H (1/2):=by
    intro u U
    apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1)
      (convex_Ioo 0 1).isPreconnected _ _ U (by norm_num)
    · intro x X;exact (P x X).differentiableAt.differentiableWithinAt
    · intro x X;rw [(P x X).deriv,d x X,Pi.zero_apply]
  have left:Tendsto H (𝓝[>](0:ℝ)) (𝓝 (H 0)):=
    (HC 0 (by norm_num)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self)))
  have mid:Tendsto H (𝓝[>](0:ℝ)) (𝓝 (H (1/2))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact (F u U).symm
  have h0:H (1/2)=H 0:=tendsto_nhds_unique mid left
  intro u U
  rcases U.1.eq_or_lt with e|e
  · subst u;rfl
  rcases U.2.eq_or_lt with e1|e1
  · subst u
    have right:Tendsto H (𝓝[<](1:ℝ)) (𝓝 (H 1)):=
      (HC 1 (by norm_num)).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self)))
    have M:Tendsto H (𝓝[<](1:ℝ)) (𝓝 (H 0)):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with v V
      exact ((F v V).trans h0).symm
    exact tendsto_nhds_unique right M
  · exact (F u ⟨e,e1⟩).trans h0

theorem static_tensor_exists (a:ℝ) (R:ℂ):
    let H:ℝ→ℂ:=fun _=>R
    Continuous H ∧ (∀u,HasDerivAt H 0 u) ∧ H 0=R ∧
      (∀u:ℝ,(lapse a u:ℂ)*0+((lapseD a u:ℂ)-2*(lapse a u:ℂ)/(u:ℂ))*0=0):=by
  exact ⟨continuous_const,fun u=>hasDerivAt_const u R,rfl,fun _=>by simp⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousStatic
