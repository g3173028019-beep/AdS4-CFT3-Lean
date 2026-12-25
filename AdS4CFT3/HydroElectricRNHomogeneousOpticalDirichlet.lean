import AdS4CFT3.HydroElectricRNFiniteKGlobalEF
/-!
# Actual homogeneous RN optical Dirichlet problem

For the q=0 charged optical mode the physical scalar potential
is V(a,0,0,u)=4au². The earlier finite-k nonvanishing theorem
assumed K>0, but its exact deformed density is strictly positive
on the open exterior also at K=c=0: V_def=c₀(a)u. This yields
the true homogeneous causal solution and uniqueness without
taking a singular limit of the finite-momentum fields.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical

lemma deformed_positive {a u:ℝ} (ha:0≤a) (U:u∈Ioo 0 1):0<Vdef a 0 0 u:=by
  unfold Vdef c0
  simp only [sub_zero,zero_add]
  exact mul_pos (mul_pos (by norm_num) (by linarith)) U.1

lemma density_pos_zeroK {a u:ℝ} {s Y D:ℂ}
    (ha:0≤a) (hot:a<3) (U:u∈Ioo 0 1) (n:Y≠0):
    0<density a 0 0 u s Y D:=by
  have F:=exterior_positive ha hot ⟨U.1.le,U.2⟩
  have V:=deformed_positive ha U
  have N:0<normSq Y:=lt_of_le_of_ne (normSq_nonneg _) (fun h=>n (normSq_eq_zero.mp h.symm))
  unfold density
  exact add_pos_of_nonneg_of_pos (mul_nonneg F.le (normSq_nonneg _))
    (mul_pos (add_pos_of_pos_of_nonneg V (div_nonneg (normSq_nonneg _) F.le)) N)
lemma density_nn_zeroK {a u:ℝ} {s Y D:ℂ}
    (ha:0≤a) (hot:a<3) (U:u∈Ioo 0 1):
    0≤density a 0 0 u s Y D:=by
  have F:=exterior_positive ha hot ⟨U.1.le,U.2⟩
  have V:=deformed_positive ha U
  unfold density
  exact add_nonneg (mul_nonneg F.le (normSq_nonneg _))
    (mul_nonneg (add_nonneg V.le (div_nonneg (normSq_nonneg _) F.le)) (normSq_nonneg _))

lemma flux_monotone_zeroK {a:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:Wave a 0 0 s Y D P)
    (S:0≤s.re):MonotoneOn (flux a s Y P) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (actual_energyD ha hot A U).continuousAt.continuousWithinAt
  · intro u U;exact (actual_energyD ha hot A (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U
    rw [interior_Ioo] at U
    rw [(actual_energyD ha hot A U).deriv]
    exact mul_nonneg S (density_nn_zeroK ha hot U)

lemma static_monotone_zeroK {a:ℝ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:Wave a 0 0 0 Y D P):
    MonotoneOn (zeroFlux a Y P) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (static_energyD ha hot A U).continuousAt.continuousWithinAt
  · intro u U;exact (static_energyD ha hot A (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U
    rw [interior_Ioo] at U
    rw [(static_energyD ha hot A U).deriv]
    exact density_nn_zeroK ha hot U

theorem no_growing_zeroK {a:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:Wave a 0 0 s Y D P) (S:0<s.re)
    (UV:Tendsto (flux a s Y P) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (flux a s Y P) (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have F:=zero_from_endpoints (flux_monotone_zeroK ha hot A S.le) UV IR
  intro u U
  have z:HasDerivAt (flux a s Y P) 0 u:=by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    exact F v V
  by_contra e
  have pp:=mul_pos S (density_pos_zeroK (s:=s) (D:=D u) ha hot U e)
  exact pp.ne' ((actual_energyD ha hot A U).unique z)

theorem no_static_zeroK {a:ℝ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:Wave a 0 0 0 Y D P)
    (UV:Tendsto (zeroFlux a Y P) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (zeroFlux a Y P) (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have F:=zero_from_endpoints (static_monotone_zeroK ha hot A) UV IR
  intro u U
  have z:HasDerivAt (zeroFlux a Y P) 0 u:=by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    exact F v V
  by_contra e
  exact (density_pos_zeroK (s:=0) (D:=D u) ha hot U e).ne'
    ((static_energyD ha hot A U).unique z)

theorem no_homogeneous_mode {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (S:0≤s.re) (A:RegularEF a 0 0 s Y D) (src:Y 0=0):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have W:=physical_wave ha hot A
  have B:=boundary_fluxes ha hot A src
  rcases S.lt_or_eq with growing|axis
  · have q:=no_growing_zeroK ha hot W growing B.1 (growing_tip_flux ha hot growing A)
    intro u U
    have e:=q u U
    unfold fieldSch at e
    exact (mul_eq_zero.mp e).resolve_left (Complex.exp_ne_zero _)
  · by_cases Z:s=0
    · subst s
      have q:=no_static_zeroK ha hot W B.2.1 (static_tip_flux A)
      intro u U
      simpa [fieldSch,phase] using q u U
    · have tip:=real_axis_amplitude axis.symm Z W B.2.2 (oscillatory_tip_flux axis.symm A)
      exact fun u U=>regular_zero_tip ha hot S A tip u ⟨U.1.le,U.2.le⟩

theorem optical_source_ne {a:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (S:0≤s.re):
    incomingField (K:=0) (c:=0) ha hot S 1 0≠0:=by
  obtain ⟨P,H,_⟩:=incoming_spec (K:=0) (c:=0) ha hot S 1
  intro e
  have z:=no_homogeneous_mode ha hot S P e
  have T:Tendsto (incomingField (K:=0) (c:=0) ha hot S 1) (𝓝[<](1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
    exact (z x X).symm
  exact one_ne_zero (H.symm.trans (tendsto_nhds_unique (end_right P.fieldC) T))

/-- Arbitrary homogeneous electric Dirichlet source at every
closed-causal frequency, including the static point and a=0. -/
theorem actual_homogeneous_optical {a:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (S:0≤s.re) (R:ℂ):
    ∃Y D:ℝ→ℂ,RegularEF a 0 0 s Y D∧Y 0=R∧
      ∀X Q:ℝ→ℂ,RegularEF a 0 0 s X Q→X 0=R→EqOn X Y (Icc 0 1):=by
  obtain ⟨A,H,_⟩:=incoming_spec (K:=0) (c:=0) ha hot S 1
  have n:=optical_source_ne ha hot S
  let g:=R/(incomingField (K:=0) (c:=0) ha hot S 1 0)
  let Y:=fun u=>g*incomingField (K:=0) (c:=0) ha hot S 1 u
  let D:=fun u=>g*incomingSlope (K:=0) (c:=0) ha hot S 1 u
  have P:RegularEF a 0 0 s Y D:=A.scale g
  have e:Y 0=R:=by unfold Y g;field_simp [n]
  refine ⟨Y,D,P,e,?_⟩
  intro X Q B h
  have z:=no_homogeneous_mode ha hot S (B.sub P) (show X 0-Y 0=0 by rw [h,e,sub_self])
  intro u U
  rcases U.1.eq_or_lt with hu|hu
  · subst u
    apply tendsto_nhds_unique (end_left B.fieldC)
    apply (end_left P.fieldC).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with v V
    exact (sub_eq_zero.mp (z v V)).symm
  rcases U.2.eq_or_lt with hu1|hu1
  · subst u
    apply tendsto_nhds_unique (end_right B.fieldC)
    apply (end_right P.fieldC).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with v V
    exact (sub_eq_zero.mp (z v V)).symm
  · exact sub_eq_zero.mp (z u ⟨hu,hu1⟩)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
