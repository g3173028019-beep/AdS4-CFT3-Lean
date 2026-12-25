import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalPartnerSingleBridge
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialTipBounds
/-!
# True extremal partner slope at the nonzero-frequency horizon

Because the partner load vanishes linearly at the horizon,
its first optical momentum is already O(x²), and the first
weighted integration-by-parts residual is O(w x³). Division
by the true p~x² has a vanishing remainder even on the
oscillatory frequency axis. Thus the actual partner slope
tends to zero for every fixed nonzero causal frequency.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

def opticalPartnerLoadD (x:ℝ):ℂ:=8-12*(x:ℂ)
lemma optical_partner_load_deriv (x:ℝ):HasDerivAt opticalPartnerLoad (opticalPartnerLoadD x) x:=by
  have T:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
  apply ((T.const_mul 2).fun_mul ((T.const_mul 3).const_sub 4)).congr_deriv
  unfold opticalPartnerLoadD
  ring
lemma optical_partner_loadD_bound {x:ℝ} (X:x∈Icc 0 1):
    ‖opticalPartnerLoadD x‖≤20:=by
  unfold opticalPartnerLoadD
  apply (norm_sub_le _ _).trans
  rw [norm_mul,show ‖(8:ℂ)‖=8 by norm_num,show ‖(12:ℂ)‖=12 by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg X.1]
  linarith [X.2]

lemma threshold_momentum_continuous {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y):
    ContinuousOn (thresholdMomentum s Y) (Ioc 0 1):=by
  let P:=optical_partner_patch S
  exact (P.inner_continuous A.continuous).continuousOn.div P.phase P.nonzero

lemma threshold_momentum_small {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y):
    ∃B:ℝ,0≤B∧∀x∈Ioo (0:ℝ) 1,‖Y x‖≤B∧‖thresholdMomentum s Y x‖≤8*B*x^2:=by
  obtain ⟨B,B0,Bb⟩:=slab_bdd (R:=0) (b:=1) A.continuous.continuousOn
  let P:=optical_partner_patch S
  have T:Tendsto (inner 0 1 (w 3 s) opticalPartnerLoad Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have C:ContinuousAt (inner 0 1 (w 3 s) opticalPartnerLoad Y) (0:ℝ):=(P.inner_continuous A.continuous).continuousAt
    have V:inner 0 1 (w 3 s) opticalPartnerLoad Y 0=0:=by simp [Jost.inner]
    rw [←V]
    exact C.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨B,B0,fun x X=>⟨Bb x ⟨X.1,X.2.le⟩,?_⟩⟩
  have W:=weighted_primitive_bound (s:=w 3 s) (F:=inner 0 1 (w 3 s) opticalPartnerLoad Y)
    (G:=fun u=>opticalPartnerLoad u*Y u) (n:=1) X (by positivity:0≤8*B)
    ((ext_weight_order S).mono Ioo_subset_Ioc_self)
    (fun u U=>P.inner_jet A.continuous U)
    (fun u U=>by
      rw [norm_mul]
      exact (mul_le_mul (optical_partner_weight_bound ⟨U.1.le,U.2.le⟩) (Bb u ⟨U.1,U.2.le⟩)
        (norm_nonneg _) (by positivity [U.1])).trans_eq (by ring)) T
  unfold thresholdMomentum
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (w_nonzero 3 s x))).mpr
  exact W.trans_eq (by norm_num;ring)

lemma threshold_momentum_tip {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y):
    Tendsto (thresholdMomentum s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨B,B0,H⟩:=threshold_momentum_small S A
  apply squeeze_zero_norm' (a:=fun x=>8*B*x^2)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    exact (H x X).2
  · have E:Tendsto id (𝓝[>](0:ℝ)) (𝓝 (0:ℝ)):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (E.pow 2).const_mul (8*B)

def thresholdTipF (Y:ℝ→ℂ) (x:ℝ):ℂ:=opticalPartnerLoad x*Y x
def thresholdTipG (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extPD x*thresholdTipF Y x+extP x*opticalPartnerLoadD x*Y x+
    opticalPartnerLoad x*thresholdMomentum s Y x
def thresholdTipR (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  w 3 s x*(extP x*thresholdTipF Y x-2*s*thresholdMomentum s Y x)

lemma threshold_pQ (s:ℂ) (Y:ℝ→ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    extP x*thresholdSlope s Y x=thresholdMomentum s Y x:=by
  unfold extP thresholdSlope
  field_simp [ext_p_nonzero ⟨X.1,X.2.le⟩]

lemma threshold_tipR_deriv {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight) (s0:s≠0)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (thresholdTipR s Y) (w 3 s x*thresholdTipG s Y x) x:=by
  have p0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  have F:HasDerivAt (thresholdTipF Y) (opticalPartnerLoadD x*Y x+opticalPartnerLoad x*thresholdSlope s Y x) x:=
    (optical_partner_load_deriv x).fun_mul (threshold_field_deriv S s0 A X)
  apply ((ext_weightD ⟨X.1,X.2.le⟩ s).fun_mul (((extPD_actual x).fun_mul F).fun_sub ((threshold_momentum_deriv S A X).const_mul (2*s)))).congr_deriv
  unfold thresholdTipG thresholdTipF
  have Q:=threshold_pQ s Y X
  unfold extP at Q ⊢
  push_cast
  field_simp [p0]
  linear_combination (norm:=ring) (4*s^2*(w 3 s x)+(p 3 x:ℂ)*w 3 s x*opticalPartnerLoad x)*Q

lemma threshold_tipG_small {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y):
    ∃B:ℝ,0≤B∧∀x∈Ioo (0:ℝ) 1,‖thresholdTipG s Y x‖≤280*B*x^2:=by
  obtain ⟨B,B0,H⟩:=threshold_momentum_small S A
  refine ⟨B,B0,fun x X=>?_⟩
  have vx:=optical_partner_weight_bound ⟨X.1.le,X.2.le⟩
  have vd:=optical_partner_loadD_bound ⟨X.1.le,X.2.le⟩
  have px:=extP_norm_bounds X
  obtain ⟨Yb,Jb⟩:=H x X
  have F:‖thresholdTipF Y x‖≤8*x*B:=by
    unfold thresholdTipF
    rw [norm_mul]
    exact mul_le_mul vx Yb (norm_nonneg _) (by positivity [X.1])
  have A1:‖extPD x*thresholdTipF Y x‖≤96*B*x^2:=by
    rw [norm_mul]
    exact (mul_le_mul px.2.2 F (norm_nonneg _) (by positivity [X.1])).trans_eq (by ring)
  have A2:‖extP x*opticalPartnerLoadD x*Y x‖≤120*B*x^2:=by
    simp only [norm_mul]
    exact (mul_le_mul (mul_le_mul px.2.1 vd (norm_nonneg _) (by positivity)) Yb (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have A3:‖opticalPartnerLoad x*thresholdMomentum s Y x‖≤64*B*x^2:=by
    rw [norm_mul]
    have E:=mul_le_mul vx Jb (norm_nonneg _) (by positivity [X.1])
    exact E.trans (by
      have K:=mul_le_mul_of_nonneg_right X.2.le (show 0≤64*B*x^2 by positivity)
      nlinarith only [K])
  unfold thresholdTipG
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add A1 A2)) A3)).trans_eq (by ring)

lemma threshold_tipF_zero {s H:ℂ} {Y:ℝ→ℂ} (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y):
    Tendsto (thresholdTipF Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have C:Continuous (thresholdTipF Y):=optical_partner_continuous.mul A.continuous
  have V:thresholdTipF Y 0=0:=by simp [thresholdTipF,opticalPartnerLoad]
  rw [←V]
  exact C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

lemma threshold_tipR_zero {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y):
    Tendsto (thresholdTipR s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  apply ext_weight_mul_zero S
  simpa only [zero_mul,mul_zero,sub_zero] using
    (axial_P_tip.mul (threshold_tipF_zero A)).sub ((threshold_momentum_tip S A).const_mul (2*s))

theorem threshold_actual_horizon_slope_zero {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight) (s0:s≠0)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y):
    Tendsto (thresholdSlope s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨B,B0,H⟩:=threshold_tipG_small S A
  have R:Tendsto (fun x=>thresholdTipF Y x-2*s*thresholdSlope s Y x) (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply squeeze_zero_norm' (a:=fun x=>280*B*x)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
      have W:=weighted_primitive_bound (s:=w 3 s) (F:=thresholdTipR s Y)
        (G:=thresholdTipG s Y) (n:=2) X (by positivity:0≤280*B) ((ext_weight_order S).mono Ioo_subset_Ioc_self)
        (fun u U=>threshold_tipR_deriv S s0 A U) H (threshold_tipR_zero S A)
      have E:thresholdTipR s Y x=w 3 s x*extP x*(thresholdTipF Y x-2*s*thresholdSlope s Y x):=by
        unfold thresholdTipR
        linear_combination (norm:=ring) 2*s*w 3 s x*threshold_pQ s Y X
      rw [E,norm_mul,norm_mul] at W
      have w0:0<‖w 3 s x‖:=norm_pos_iff.mpr (w_nonzero 3 s x)
      have p0:0<‖extP x‖:=norm_pos_iff.mpr (ext_p_nonzero ⟨X.1,X.2.le⟩)
      apply le_of_mul_le_mul_left ?_ (mul_pos w0 p0)
      exact W.trans (calc _=‖w 3 s x‖*(280*B*x)*x^2:=by norm_num;ring
                          _≤‖w 3 s x‖*(280*B*x)*‖extP x‖:=
                            mul_le_mul_of_nonneg_left (extP_norm_bounds X).1 (by positivity [X.1])
                          _=_:=by ring)
    · have T:Tendsto id (𝓝[>](0:ℝ)) (𝓝 (0:ℝ)):=tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using T.const_mul (280*B)
  have E:=((threshold_tipF_zero A).sub R).div_const (2*s)
  simp only [sub_self,zero_div] at E
  exact E.congr' (Eventually.of_forall (fun x=>by field_simp [s0] <;>ring))

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
