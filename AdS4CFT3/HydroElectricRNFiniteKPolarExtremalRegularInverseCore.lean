import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegular
/-!
# Inverse bridge from arbitrary strong extremal EF masters

A genuine Regular solution has bounded true radial slope at
the extremal horizon. Multiplying its light-coordinate equation
by the exact weight gives an actual numerator primitive with
zero left endpoint. Integrating the unweighted momentum equation
then recovers the single Volterra equation. This closes the
logical distinction between arbitrary Regular masters and the
original normalized integral class.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

lemma eq_from_left_derivative {F G D:ℝ→ℂ} {A:ℂ}
    (P:∀x∈Ioo (0:ℝ) 1,HasDerivAt F (D x) x)
    (Q:∀x∈Ioo (0:ℝ) 1,HasDerivAt G (D x) x)
    (FL:Tendsto F (𝓝[>](0:ℝ)) (𝓝 A))
    (gLimit:Tendsto G (𝓝[>](0:ℝ)) (𝓝 A)):
    EqOn F G (Ioo 0 1):=by
  let m:ℝ:=1/2
  have M:m∈Ioo (0:ℝ) 1:=by norm_num [m]
  let J:=fun x=>F x-G x
  have JD:∀x∈Ioo (0:ℝ) 1,HasDerivAt J 0 x:=fun x X=>
    ((P x X).fun_sub (Q x X)).congr_deriv (by ring)
  have E:∀x∈Ioo (0:ℝ) 1,J x=J m:=by
    intro x X
    apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1)
      (convex_Ioo 0 1).isPreconnected _ _ X M
    · intro x X;exact (JD x X).differentiableAt.differentiableWithinAt
    · intro x X;rw [(JD x X).deriv,Pi.zero_apply]
  have T:Tendsto J (𝓝[>](0:ℝ)) (𝓝 0):=by unfold J;simpa only [sub_self] using FL.sub gLimit
  have U:Tendsto J (𝓝[>](0:ℝ)) (𝓝 (J m)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    exact (E x X).symm
  have e:J m=0:=tendsto_nhds_unique U T
  intro x X
  exact sub_eq_zero.mp ((E x X).trans e)

def compactExtend (F:ℝ→ℂ) (x:ℝ):ℂ:=F (projIcc 0 1 zero_le_one x)
lemma compactExtend_eq (F:ℝ→ℂ) {x:ℝ} (X:x∈Icc (0:ℝ) 1):
    compactExtend F x=F x:=by unfold compactExtend;rw [projIcc_of_mem zero_le_one X]
lemma compactExtend_cont {F:ℝ→ℂ} (C:ContinuousOn F (Icc 0 1)):
    Continuous (compactExtend F):=by
  exact (continuousOn_iff_continuous_restrict.mp C).comp continuous_projIcc

def regularLight (Y:ℝ→ℂ):ℝ→ℂ:=compactExtend (fun x=>Y (1-x))
def regularLightSlope (D:ℝ→ℂ) (x:ℝ):ℂ:=-D (1-x)

lemma regularLight_cont {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (A:Polar.Regular 3 K c s Y D):
    Continuous (regularLight Y):=by
  apply compactExtend_cont
  exact A.fieldC.comp (continuous_const.sub continuous_id).continuousOn FiniteKStability.reverse_maps

lemma regularLight_D {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:Polar.Regular 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (regularLight Y) (regularLightSlope D x) x:=by
  have U:=reverse_chart_open X
  obtain ⟨_,F,_,_⟩:=A.equation (1-x) U
  have r:HasDerivAt (fun x:ℝ=>1-x) (-1) x:=
    ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  apply ((F.scomp x r).congr_of_eventuallyEq ?_).congr_deriv
  · simp [regularLightSlope,Complex.real_smul]
  · filter_upwards [Ioo_mem_nhds X.1 X.2] with y V
    exact compactExtend_eq _ ⟨V.1.le,V.2.le⟩

def regularJ (D:ℝ→ℂ) (x:ℝ):ℂ:=(p 3 x:ℂ)*regularLightSlope D x

lemma regularJ_D {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:Polar.Regular 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (regularJ D) (loadP 3 K c x*regularLight Y x-2*s*regularLightSlope D x) x:=by
  have U:=reverse_chart_open X
  obtain ⟨Z,F,G,E⟩:=A.equation (1-x) U
  have r:HasDerivAt (fun x:ℝ=>1-x) (-1) x:=
    ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  apply (((pD 3 x).ofReal_comp).fun_mul ((G.scomp x r).neg)).congr_deriv
  unfold regularLightSlope regularLight
  rw [compactExtend_eq _ ⟨X.1.le,X.2.le⟩]
  simp only [Complex.real_smul,Function.comp_apply,Pi.neg_apply]
  unfold loadP p
  push_cast
  linear_combination (norm:=ring) E

lemma regularJ_tip {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (A:Polar.Regular 3 K c s Y D):
    Tendsto (regularJ D) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have C:ContinuousOn (regularLightSlope D) (Icc 0 1):=
    (A.slopeC.comp (continuous_const.sub continuous_id).continuousOn FiniteKStability.reverse_maps).neg
  have T:=end_left C
  have P:Tendsto (fun x=>(p 3 x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have B:ContinuousAt (fun x=>(p 3 x:ℂ)) 0:=(pD 3 0).ofReal_comp.continuousAt
    simpa [p,f] using B.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  unfold regularJ
  simpa only [zero_mul] using P.mul T

lemma regularWeightedJ_D {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:Polar.Regular 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (fun x=>w 3 s x*regularJ D x)
      (w 3 s x*(loadP 3 K c x*regularLight Y x)) x:=by
  apply ((ext_weightD ⟨X.1,X.2.le⟩ s).fun_mul (regularJ_D A X)).congr_deriv
  unfold regularJ
  push_cast
  field_simp [ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)] <;>ring

lemma regularJ_eq_inner {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:Polar.Regular 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    regularJ D x=extLightMomentum K c s (regularLight Y) x:=by
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  have C:=regularLight_cont A
  have FL:=ext_weight_mul_zero S (regularJ_tip A)
  have gLimit:Tendsto (Jost.inner 0 1 (w 3 s) (loadP 3 K c) (regularLight Y))
      (𝓝[>](0:ℝ)) (𝓝 0):=by
    have T:=end_left (P.inner_continuous C).continuousOn
    simpa [Jost.inner] using T
  have E:=eq_from_left_derivative (fun y V=>regularWeightedJ_D A V)
    (fun y V=>P.inner_jet C V) FL gLimit X
  unfold extLightMomentum
  exact (eq_div_iff (w_nonzero 3 s x)).mpr (by simpa only [mul_comm] using E)


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
