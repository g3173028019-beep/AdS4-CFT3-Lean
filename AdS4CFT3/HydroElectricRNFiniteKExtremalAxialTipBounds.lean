import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialTip
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalHigherControl
/-! Actual weak-to-uniform control of the extremal axial slope. -/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open AdS4CFT3.Scalar.Thermal Jost
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

lemma axial_J_small {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖axialJ K c s Y x‖≤C*x:=by
  obtain ⟨M,P⟩:=axial_ext_patch K c S
  obtain ⟨B,B0,h⟩:=slab_bdd (R:=0) (b:=1) A.continuous.continuousOn
  exact ⟨M*B,mul_nonneg P.cap B0,fun x X=>inner_small P ⟨X.1,X.2.le⟩
    (fun y Y=>h y ⟨Y.1,Y.2.trans X.2.le⟩)⟩

lemma axial_coeff_bounds {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    ∃B:ℝ,0≤B∧∀x∈Ioo (0:ℝ) 1,‖Y x‖≤B∧‖load 3 K c x‖≤B∧‖axialVD c x‖≤B:=by
  obtain ⟨B,B0,Bb⟩:=slab_bdd (R:=0) (b:=1) A.continuous.continuousOn
  obtain ⟨C,C0,Cb⟩:=RadialBound.cont (F:=load 3 K c)
    (fun x _=>(axial_VD K c x).continuousAt.continuousWithinAt)
  obtain ⟨D,D0,Db⟩:=RadialBound.cont (F:=axialVD c)
    (fun x _=>(axial_VDD c x).continuousAt.continuousWithinAt)
  exact ⟨B+C+D,by positivity,fun x X=>⟨(Bb x ⟨X.1,X.2.le⟩).trans (by linarith),
    (Cb x X).trans (by linarith),(Db x X).trans (by linarith)⟩⟩

lemma axial_G_small {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖axialG K c s Y x‖≤C*x:=by
  obtain ⟨B,B0,Bb⟩:=axial_coeff_bounds A
  obtain ⟨C,C0,Cb⟩:=axial_J_small S A
  refine ⟨18*B^2+B*C,by positivity,?_⟩
  intro x X
  have hx:0≤x:=X.1.le
  obtain ⟨Yb,Vb,VDb⟩:=Bb x X
  have F:‖axialF K c Y x‖≤B^2:=by unfold axialF;rw [norm_mul,pow_two];exact mul_le_mul Vb Yb (norm_nonneg _) B0
  have b₁:‖extPD x*axialF K c Y x‖≤12*B^2*x:=by
    rw [norm_mul]
    exact (mul_le_mul (extP_norm_bounds X).2.2 F (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have b₂:‖extP x*axialVD c x*Y x‖≤6*B^2*x:=by
    simp only [norm_mul]
    have p:‖extP x‖≤6*x:= (extP_norm_bounds X).2.1.trans (by nlinarith [mul_nonneg X.1.le (sub_nonneg.mpr X.2.le)])
    exact (mul_le_mul (mul_le_mul p VDb (norm_nonneg _) (by positivity)) Yb (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have b₃:‖load 3 K c x*axialJ K c s Y x‖≤B*C*x:=by
    rw [norm_mul]
    exact (mul_le_mul Vb (Cb x X) (norm_nonneg _) B0).trans_eq (by ring)
  unfold axialG
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b₁ b₂)) b₃)).trans_eq (by ring)

lemma axial_F_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (axialF K c Y) (𝓝[>](0:ℝ)) (𝓝 (load 3 K c 0*H)):=by
  have Y0:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 H):=by
    rw [←A.horizon];exact A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ((axial_VD K c 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).mul Y0

lemma axial_G_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (axialG K c s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨C,C0,Cb⟩:=axial_G_small S A
  apply squeeze_zero_norm' (a:=fun x=>C*x)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X using Cb x X
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using t.const_mul C

lemma axial_P_tip:Tendsto extP (𝓝[>](0:ℝ)) (𝓝 0):=by
  simpa [extP,p,f] using (extPD_actual 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))

lemma axial_R1_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (axialR1 K c s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  apply ext_weight_mul_zero S
  simpa only [zero_mul,mul_zero,sub_zero] using
    (axial_P_tip.mul (axial_F_tip A)).sub ((axial_J_tip S A).const_mul (2*s))

theorem axial_Q_bounded {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    RadialBound (axialQ K c s Y):=by
  obtain ⟨C,C0,Cb⟩:=axial_G_small S A
  obtain ⟨B,B0,Bb⟩:=axial_coeff_bounds A
  have sn:0<‖s‖:=norm_pos_iff.mpr s0
  refine ⟨(B^2+C)/(2*‖s‖),by positivity,?_⟩
  intro x X
  have W:=weighted_primitive_bound (s:=w 3 s) (F:=axialR1 K c s Y)
    (G:=axialG K c s Y) (n:=1) X C0 ((ext_weight_order S).mono Ioo_subset_Ioc_self)
    (fun y U=>axial_R1D S s0 A U) (fun y U=>by simpa using Cb y U) (axial_R1_tip S A)
  have e:axialR1 K c s Y x=w 3 s x*extP x*(axialF K c Y x-2*s*axialQ K c s Y x):=by
    unfold axialR1;linear_combination (norm:=ring) 2*s*w 3 s x*axial_pQ K c s Y X
  rw [e,norm_mul,norm_mul] at W
  have wn:0<‖w 3 s x‖:=norm_pos_iff.mpr (w_nonzero 3 s x)
  have pn:0<‖extP x‖:=norm_pos_iff.mpr (ext_p_nonzero ⟨X.1,X.2.le⟩)
  have d:‖axialF K c Y x-2*s*axialQ K c s Y x‖≤C:=by
    apply le_of_mul_le_mul_left ?_ (mul_pos wn pn)
    exact W.trans (calc _=‖w 3 s x‖*C*x^2:=by ring
                        _≤‖w 3 s x‖*C*‖extP x‖:=
                          mul_le_mul_of_nonneg_left (extP_norm_bounds X).1 (mul_nonneg wn.le C0)
                        _=_:=by ring)
  obtain ⟨Yb,Vb,_⟩:=Bb x X
  have F:‖axialF K c Y x‖≤B^2:=by unfold axialF;rw [norm_mul,pow_two];exact mul_le_mul Vb Yb (norm_nonneg _) B0
  have e₂:=norm_sub_le (axialF K c Y x) (axialF K c Y x-2*s*axialQ K c s Y x)
  rw [show axialF K c Y x-(axialF K c Y x-2*s*axialQ K c s Y x)=2*s*axialQ K c s Y x by ring,
    norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at e₂
  apply (le_div_iff₀ (mul_pos (by norm_num) sn)).mpr
  exact (by linarith [add_le_add F d]:‖axialQ K c s Y x‖*(2*‖s‖)≤B^2+C)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
