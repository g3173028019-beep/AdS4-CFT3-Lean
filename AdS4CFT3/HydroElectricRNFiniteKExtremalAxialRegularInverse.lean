import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialRegular
/-!
# Arbitrary strong extremal axial master equals actual integral

The true strong RegularEF solution has finite ordinary
slope at the extremal horizon, so pY'→0. The same weighted
and unweighted exact primitive identities recover the full
single-Volterra equation for its harmless compact extension.
Thus the actual no-pole argument proves uniqueness among
all strong regular axial solutions, not only the initially
constructed integral subclass.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

lemma axial_regularLight_cont {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF 3 K c s Y D):
    Continuous (regularLight Y):=by
  apply compactExtend_cont
  exact A.fieldC.comp (continuous_const.sub continuous_id).continuousOn FiniteKStability.reverse_maps

lemma axial_regularLight_D {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (regularLight Y) (regularLightSlope D x) x:=by
  have U:=reverse_chart_open X
  obtain ⟨_,F,_,_⟩:=A.equation (1-x) U
  have r:HasDerivAt (fun x:ℝ=>1-x) (-1) x:=
    ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  apply ((F.scomp x r).congr_of_eventuallyEq ?_).congr_deriv
  · simp [regularLightSlope,Complex.real_smul]
  · filter_upwards [Ioo_mem_nhds X.1 X.2] with y V
    exact compactExtend_eq _ ⟨V.1.le,V.2.le⟩

lemma axial_regularJ_D {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (regularJ D) (load 3 K c x*regularLight Y x-2*s*regularLightSlope D x) x:=by
  have U:=reverse_chart_open X
  obtain ⟨Z,F,G,E⟩:=A.equation (1-x) U
  have r:HasDerivAt (fun x:ℝ=>1-x) (-1) x:=
    ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  apply (((pD 3 x).ofReal_comp).fun_mul ((G.scomp x r).neg)).congr_deriv
  unfold regularLightSlope regularLight
  rw [compactExtend_eq _ ⟨X.1.le,X.2.le⟩]
  simp only [Complex.real_smul,Function.comp_apply,Pi.neg_apply]
  unfold load p
  push_cast
  linear_combination (norm:=ring) E

lemma axial_regularJ_tip {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF 3 K c s Y D):
    Tendsto (regularJ D) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have C:ContinuousOn (regularLightSlope D) (Icc 0 1):=
    (A.slopeC.comp (continuous_const.sub continuous_id).continuousOn FiniteKStability.reverse_maps).neg
  have T:=end_left C
  have P:Tendsto (fun x=>(p 3 x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have B:ContinuousAt (fun x=>(p 3 x:ℂ)) 0:=(pD 3 0).ofReal_comp.continuousAt
    simpa [p,f] using B.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  unfold regularJ
  simpa only [zero_mul] using P.mul T

lemma axial_regularWeightedJ_D {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (fun x=>w 3 s x*regularJ D x)
      (w 3 s x*(load 3 K c x*regularLight Y x)) x:=by
  apply ((ext_weightD ⟨X.1,X.2.le⟩ s).fun_mul (axial_regularJ_D A X)).congr_deriv
  unfold regularJ
  push_cast
  field_simp [ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)] <;>ring

lemma axial_regularJ_eq_inner {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (S:0≤s.re)
    (A:RegularEF 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    regularJ D x=axialJ K c s (regularLight Y) x:=by
  obtain ⟨M,P⟩:=axial_ext_patch K c S
  have C:=axial_regularLight_cont A
  have FL:=ext_weight_mul_zero S (axial_regularJ_tip A)
  have gLimit:Tendsto (Jost.inner 0 1 (w 3 s) (load 3 K c) (regularLight Y))
      (𝓝[>](0:ℝ)) (𝓝 0):=by
    have T:=end_left (P.inner_continuous C).continuousOn
    simpa [Jost.inner] using T
  have E:=eq_from_left_derivative (fun y V=>axial_regularWeightedJ_D A V)
    (fun y V=>P.inner_jet C V) FL gLimit X
  unfold axialJ
  exact (eq_div_iff (w_nonzero 3 s x)).mpr (by simpa only [mul_comm] using E)


lemma axial_regular_unweighted_identity {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (S:0≤s.re)
    (A:RegularEF 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    regularJ D x+2*s*(regularLight Y x-Y 1)=
      Jost.inner 0 1 (fun _=>1) (load 3 K c) (regularLight Y) x:=by
  obtain ⟨M,P⟩:=axial_ext_patch K c S
  have C:=axial_regularLight_cont A
  have H0:regularLight Y 0=Y 1:=by
    unfold regularLight
    rw [compactExtend_eq _ (by norm_num: (0:ℝ)∈Icc 0 1),sub_zero]
  have CT:Tendsto (regularLight Y) (𝓝[>](0:ℝ)) (𝓝 (Y 1)):=by
    rw [←H0]
    exact C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have FL:Tendsto (fun x=>regularJ D x+2*s*(regularLight Y x-Y 1)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [sub_self,mul_zero,add_zero] using (axial_regularJ_tip A).add
      ((CT.sub_const (Y 1)).const_mul (2*s))
  have gLimit:Tendsto (Jost.inner 0 1 (fun _=>1) (load 3 K c) (regularLight Y))
      (𝓝[>](0:ℝ)) (𝓝 0):=by
    have T:=end_left ((onePatch P).inner_continuous C).continuousOn
    simpa [Jost.inner] using T
  have FD:∀y∈Ioo (0:ℝ) 1,HasDerivAt
      (fun x=>regularJ D x+2*s*(regularLight Y x-Y 1))
      (load 3 K c y*regularLight Y y) y:=by
    intro y U
    apply ((axial_regularJ_D A U).fun_add (((axial_regularLight_D A U).sub_const (Y 1)).const_mul (2*s))).congr_deriv
    ring
  have GD:∀y∈Ioo (0:ℝ) 1,HasDerivAt
      (Jost.inner 0 1 (fun _=>1) (load 3 K c) (regularLight Y))
      (load 3 K c y*regularLight Y y) y:=by
    intro y U
    simpa only [one_mul] using (onePatch P).inner_jet C U
  exact eq_from_left_derivative FD GD FL gLimit X

/-- Every actual strongly regular master satisfies the same
nonzero-frequency extremal integral equation after the harmless
continuous extension off the physical compact interval. -/
theorem axial_arbitrary_regular_single {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0)
    (A:RegularEF 3 K c s Y D):
    SingleSolves s (w 3 s) (load 3 K c) (Y 1) (regularLight Y):=by
  have C:=axial_regularLight_cont A
  obtain ⟨M,P⟩:=axial_ext_patch K c S
  refine ⟨C,?_⟩
  have U:∀x∈Ioo (0:ℝ) 1,regularLight Y x=Y 1+singleAction s (w 3 s) (load 3 K c) (regularLight Y) x:=by
    intro x X
    have E:=axial_regular_unweighted_identity S A X
    rw [axial_regularJ_eq_inner S A X] at E
    unfold axialJ at E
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


theorem axial_arbitrary_regular_unique {K c:ℝ} {s:ℂ} {Y D X Q:ℝ→ℂ}
    (K0:0≤K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:RegularEF 3 K c s Y D) (B:RegularEF 3 K c s X Q) (src:Y 0=X 0):
    EqOn Y X (Icc 0 1):=by
  obtain ⟨H,F,C,Fsrc,W,U⟩:=axial_extremal_dirichlet K0 rt S s0 (Y 0)
  have I:=axial_arbitrary_regular_single S s0 A
  have J:=axial_arbitrary_regular_single S s0 B
  have y:regularLight Y 1=Y 0:=by
    unfold regularLight;rw [compactExtend_eq _ (by norm_num: (1:ℝ)∈Icc 0 1),sub_self]
  have x:regularLight X 1=Y 0:=by
    unfold regularLight;rw [compactExtend_eq _ (by norm_num: (1:ℝ)∈Icc 0 1),sub_self,←src]
  have E:=U (Y 1) (regularLight Y) I y
  have N:=U (X 1) (regularLight X) J x
  intro u V
  have R:1-u∈Icc (0:ℝ) 1:=FiniteKStability.reverse_maps V
  have eq:regularLight Y (1-u)=regularLight X (1-u):=(E R).trans (N R).symm
  unfold regularLight at eq
  rw [compactExtend_eq _ R,compactExtend_eq _ R,show 1-(1-u)=u by ring] at eq
  exact eq

theorem axial_extremal_complete_dirichlet {K c:ℝ} {s:ℂ}
    (K0:0≤K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (R:ℂ):
    ∃Y D:ℝ→ℂ,RegularEF 3 K c s Y D∧Y 0=R∧
      ∀X Q:ℝ→ℂ,RegularEF 3 K c s X Q→X 0=R→EqOn X Y (Icc 0 1):=by
  obtain ⟨H,Y,D,A,src,_,_⟩:=axial_extremal_strong_dirichlet K0 rt S s0 R
  exact ⟨Y,D,A,src,fun X Q B x=>axial_arbitrary_regular_unique K0 rt S s0 B A (x.trans src.symm)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
