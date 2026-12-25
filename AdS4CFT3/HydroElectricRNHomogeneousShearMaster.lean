import AdS4CFT3.HydroElectricRNFiniteKGlobalEF
/-!
# Homogeneous physical shear master at the exactly degenerate K=0 root

The homogeneous tensor Darboux master has K=0,c=c₀(a).
Its deformed potential vanishes rather than becoming negative.
For nonzero Laplace frequency the normSq(s)/f term still gives
strict interior coercivity; the oscillatory boundary uses the
actual Wronskian as usual. Therefore the genuinely regular
hot RN field with this degenerate momentum has an arbitrary
complex Dirichlet source and a unique physical radial response.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousShear

lemma density_shear_nn {a u:ℝ} {s Y D:ℂ}
    (ha:0≤a) (hot:a<3) (U:u∈Ioo 0 1):
    0≤density a 0 (c0 a) u s Y D:=by
  have F:=exterior_positive ha hot ⟨U.1.le,U.2⟩
  unfold density
  have E:Vdef a 0 (c0 a) u=0:=by simp [Vdef]
  rw [E,zero_add]
  exact add_nonneg (mul_nonneg F.le (normSq_nonneg _))
    (mul_nonneg (div_nonneg (normSq_nonneg _) F.le) (normSq_nonneg _))

lemma density_shear_pos {a u:ℝ} {s Y D:ℂ}
    (ha:0≤a) (hot:a<3) (U:u∈Ioo 0 1) (s0:s≠0) (Y0:Y≠0):
    0<density a 0 (c0 a) u s Y D:=by
  have F:=exterior_positive ha hot ⟨U.1.le,U.2⟩
  have S:0<normSq s:=lt_of_le_of_ne (normSq_nonneg _) (fun h=>s0 (normSq_eq_zero.mp h.symm))
  have N:0<normSq Y:=lt_of_le_of_ne (normSq_nonneg _) (fun h=>Y0 (normSq_eq_zero.mp h.symm))
  unfold density
  have E:Vdef a 0 (c0 a) u=0:=by simp [Vdef]
  rw [E,zero_add]
  exact add_pos_of_nonneg_of_pos (mul_nonneg F.le (normSq_nonneg _))
    (mul_pos (div_pos S F) N)

lemma shear_flux_monotone {a:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:Wave a 0 (c0 a) s Y D P) (S:0≤s.re):
    MonotoneOn (flux a s Y P) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (actual_energyD ha hot A U).continuousAt.continuousWithinAt
  · intro u U;exact (actual_energyD ha hot A (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U
    rw [interior_Ioo] at U
    rw [(actual_energyD ha hot A U).deriv]
    exact mul_nonneg S (density_shear_nn ha hot U)

theorem shear_no_growing {a:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:Wave a 0 (c0 a) s Y D P) (S:0<s.re)
    (UV:Tendsto (flux a s Y P) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (flux a s Y P) (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have F:=zero_from_endpoints (shear_flux_monotone ha hot A S.le) UV IR
  intro u U
  have z:HasDerivAt (flux a s Y P) 0 u:=by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V using F v V
  have s0:s≠0:=by intro h;rw [h,Complex.zero_re] at S;exact S.false
  by_contra e
  have pp:=mul_pos S (density_shear_pos (D:=D u) ha hot U s0 e)
  exact pp.ne' ((actual_energyD ha hot A U).unique z)

theorem shear_no_master {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (S:0≤s.re) (s0:s≠0)
    (A:RegularEF a 0 (c0 a) s Y D) (src:Y 0=0):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have W:=physical_wave ha hot A
  have B:=boundary_fluxes ha hot A src
  rcases S.lt_or_eq with growing|axis
  · have q:=shear_no_growing ha hot W growing B.1 (growing_tip_flux ha hot growing A)
    intro u U
    have e:=q u U
    unfold fieldSch at e
    exact (mul_eq_zero.mp e).resolve_left (Complex.exp_ne_zero _)
  · have tip:=real_axis_amplitude axis.symm s0 W B.2.2 (oscillatory_tip_flux axis.symm A)
    exact fun u U=>regular_zero_tip ha hot S A tip u ⟨U.1.le,U.2.le⟩

theorem shear_source_ne {a:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (S:0≤s.re) (s0:s≠0):
    incomingField (K:=0) (c:=c0 a) ha hot S 1 0≠0:=by
  obtain ⟨P,H,_⟩:=incoming_spec (K:=0) (c:=c0 a) ha hot S 1
  intro e
  have z:=shear_no_master ha hot S s0 P e
  have T:Tendsto (incomingField (K:=0) (c:=c0 a) ha hot S 1) (𝓝[<](1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
    exact (z x X).symm
  exact one_ne_zero (H.symm.trans (tendsto_nhds_unique (end_right P.fieldC) T))

theorem actual_homogeneous_shear_master {a:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3)
    (S:0≤s.re) (s0:s≠0) (R:ℂ):
    ∃Y D:ℝ→ℂ,RegularEF a 0 (c0 a) s Y D∧Y 0=R∧
      ∀X Q:ℝ→ℂ,RegularEF a 0 (c0 a) s X Q→X 0=R→EqOn X Y (Icc 0 1):=by
  obtain ⟨A,H,_⟩:=incoming_spec (K:=0) (c:=c0 a) ha hot S 1
  have n:=shear_source_ne ha hot S s0
  let g:=R/(incomingField (K:=0) (c:=c0 a) ha hot S 1 0)
  let Y:=fun u=>g*incomingField (K:=0) (c:=c0 a) ha hot S 1 u
  let D:=fun u=>g*incomingSlope (K:=0) (c:=c0 a) ha hot S 1 u
  have P:RegularEF a 0 (c0 a) s Y D:=A.scale g
  have e:Y 0=R:=by unfold Y g;field_simp [n]
  refine ⟨Y,D,P,e,?_⟩
  intro X Q B h
  have z:=shear_no_master ha hot S s0 (B.sub P) (show X 0-Y 0=0 by rw [h,e,sub_self])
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

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousShear
