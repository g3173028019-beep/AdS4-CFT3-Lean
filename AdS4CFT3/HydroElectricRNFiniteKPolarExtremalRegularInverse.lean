import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegularInverseCore
/-! Inverse single-integral bridge and arbitrary strong uniqueness. -/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

lemma regular_unweighted_identity {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:Polar.Regular 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    regularJ D x+2*s*(regularLight Y x-Y 1)=
      Jost.inner 0 1 (fun _=>1) (loadP 3 K c) (regularLight Y) x:=by
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  have C:=regularLight_cont A
  have H0:regularLight Y 0=Y 1:=by
    unfold regularLight
    rw [compactExtend_eq _ (by norm_num: (0:ℝ)∈Icc 0 1),sub_zero]
  have CT:Tendsto (regularLight Y) (𝓝[>](0:ℝ)) (𝓝 (Y 1)):=by
    rw [←H0]
    exact C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have FL:Tendsto (fun x=>regularJ D x+2*s*(regularLight Y x-Y 1)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [sub_self,mul_zero,add_zero] using (regularJ_tip A).add
      ((CT.sub_const (Y 1)).const_mul (2*s))
  have gLimit:Tendsto (Jost.inner 0 1 (fun _=>1) (loadP 3 K c) (regularLight Y))
      (𝓝[>](0:ℝ)) (𝓝 0):=by
    have T:=end_left ((onePatch P).inner_continuous C).continuousOn
    simpa [Jost.inner] using T
  have FD:∀y∈Ioo (0:ℝ) 1,HasDerivAt
      (fun x=>regularJ D x+2*s*(regularLight Y x-Y 1))
      (loadP 3 K c y*regularLight Y y) y:=by
    intro y U
    apply ((regularJ_D A U).fun_add (((regularLight_D A U).sub_const (Y 1)).const_mul (2*s))).congr_deriv
    ring
  have GD:∀y∈Ioo (0:ℝ) 1,HasDerivAt
      (Jost.inner 0 1 (fun _=>1) (loadP 3 K c) (regularLight Y))
      (loadP 3 K c y*regularLight Y y) y:=by
    intro y U
    simpa only [one_mul] using (onePatch P).inner_jet C U
  exact eq_from_left_derivative FD GD FL gLimit X

/-- Every actual strongly regular master satisfies the same
nonzero-frequency extremal integral equation after the harmless
continuous extension off the physical compact interval. -/
theorem arbitrary_regular_single {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:Polar.Regular 3 K c s Y D):
    SingleSolves s (w 3 s) (loadP 3 K c) (Y 1) (regularLight Y):=by
  have C:=regularLight_cont A
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  refine ⟨C,?_⟩
  have U:∀x∈Ioo (0:ℝ) 1,regularLight Y x=Y 1+singleAction s (w 3 s) (loadP 3 K c) (regularLight Y) x:=by
    intro x X
    have E:=regular_unweighted_identity K0 rt S A X
    rw [regularJ_eq_inner K0 rt S A X] at E
    unfold extLightMomentum at E
    unfold singleAction
    field_simp [s0]
    linear_combination (norm:=ring) E
  intro x X
  rcases X.1.eq_or_lt with e|e
  · subst x
    unfold regularLight
    rw [compactExtend_eq _ (show (0:ℝ)∈Icc 0 1 by norm_num),singleAction_zero]
    simp
  rcases X.2.eq_or_lt with e1|e1
  · subst x
    have L:=end_right C.continuousOn
    have R:=end_right ((single_continuous P s0 C).const_add (Y 1))
    apply tendsto_nhds_unique L
    apply R.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
    exact (U x X).symm
  · exact U x ⟨e,e1⟩

lemma regular_robin_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:Polar.Regular 3 K c s Y D):
    extRobin K c s (regularLight Y)=D 0+((c/K:ℝ)-s)*Y 0:=by
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  have C:=regularLight_cont A
  have J:ContinuousOn (regularJ D) (Icc 0 1):=
    ((Complex.continuous_ofReal.comp (show Continuous (p 3) by unfold p f;fun_prop)).continuousOn).mul
      ((A.slopeC.comp (continuous_const.sub continuous_id).continuousOn FiniteKStability.reverse_maps).neg)
  have I:ContinuousOn (extLightMomentum K c s (regularLight Y)) (Ioc 0 1):=
    (P.inner_continuous C).continuousOn.div P.phase P.nonzero
  have L:=end_right J
  have R:Tendsto (extLightMomentum K c s (regularLight Y)) (𝓝[<](1:ℝ))
      (𝓝 (extLightMomentum K c s (regularLight Y) 1)):=
    (I 1 (by norm_num)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Ioc_self)))
  have eq:regularJ D 1=extLightMomentum K c s (regularLight Y) 1:=by
    apply tendsto_nhds_unique L
    apply R.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
    exact (regularJ_eq_inner K0 rt S A X).symm
  unfold extRobin
  rw [←eq]
  unfold regularJ regularLightSlope regularLight
  rw [compactExtend_eq _ (show (1:ℝ)∈Icc 0 1 by norm_num)]
  simp [p,f]

/-- No new virtual endpoint family survives the physical extremal
Robin condition: all true strong Regular fields with equal
boundary source have equal genuine radial fields. -/
theorem arbitrary_extremal_regular_unique {K c:ℝ} {s:ℂ} {Y D Z Q:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:Polar.Regular 3 K c s Y D) (B:Polar.Regular 3 K c s Z Q)
    (R:D 0+((c/K:ℝ)-s)*Y 0=Q 0+((c/K:ℝ)-s)*Z 0):
    EqOn Y Z (Icc 0 1):=by
  let r:=D 0+((c/K:ℝ)-s)*Y 0
  obtain ⟨H,F,C,Fsrc,W,U⟩:=actual_extremal_robin K0 rt S s0 r
  have I:=arbitrary_regular_single K0 rt S s0 A
  have J:=arbitrary_regular_single K0 rt S s0 B
  have E:=U (Y 1) (regularLight Y) I (regular_robin_eq K0 rt S A)
  have F':=U (Z 1) (regularLight Z) J ((regular_robin_eq K0 rt S B).trans R.symm)
  intro u U
  have V:1-u∈Icc (0:ℝ) 1:=FiniteKStability.reverse_maps U
  have eq:regularLight Y (1-u)=regularLight Z (1-u):=(E V).trans (F' V).symm
  unfold regularLight at eq
  rw [compactExtend_eq _ V,compactExtend_eq _ V,show 1-(1-u)=u by ring] at eq
  exact eq

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
