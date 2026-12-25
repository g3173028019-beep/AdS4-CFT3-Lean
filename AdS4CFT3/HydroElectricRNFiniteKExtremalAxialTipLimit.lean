import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialTipBounds
/-!
# Actual extremal axial horizon slope and regular closed profile

The second weighted remainder is O(w x³). Division by the
actual double-zero p gives a vanishing remainder without
assuming a phase limit even on the imaginary frequency axis.
The physical compact slope has the exact horizon value V_h H/(2s).
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

lemma axial_GD_bounded {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    RadialBound (axialGD K c s Y):=by
  obtain ⟨B,B0,Bb⟩:=axial_coeff_bounds A
  obtain ⟨C,C0,Cb⟩:=axial_J_small S A
  have y:RadialBound Y:=⟨B,B0,fun x X=>(Bb x X).1⟩
  have v:RadialBound (load 3 K c):=⟨B,B0,fun x X=>(Bb x X).2.1⟩
  have v1:RadialBound (axialVD c):=⟨B,B0,fun x X=>(Bb x X).2.2⟩
  have q:=axial_Q_bounded S s0 A
  have j:RadialBound (axialJ K c s Y):=⟨C,C0,fun x X=>(Cb x X).trans (by
    simpa using mul_le_mul_of_nonneg_left X.2.le C0)⟩
  have p:RadialBound extP:=⟨6,by norm_num,fun x X=>(extP_norm_bounds X).2.1.trans
    (by nlinarith [mul_nonneg X.1.le (sub_nonneg.mpr X.2.le)])⟩
  have pd:RadialBound extPD:=⟨12,by norm_num,fun x X=>(extP_norm_bounds X).2.2.trans (by linarith [X.2.le])⟩
  have pdd:RadialBound extPDD:=⟨60,by norm_num,fun _ X=>ext_PDD_bound X⟩
  have f:RadialBound (axialF K c Y):=v.mul y
  exact (((((pdd.mul f).add (((pd.scale 2).mul v1).mul y)).add ((pd.mul v).mul q)).add
    ((p.scale 24).mul y)).add ((v1.scale 2).mul j)).add (v.mul (f.sub (q.scale (2*s))))

lemma axial_G2_small {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖axialG2 K c s Y x‖≤C*x^2:=by
  obtain ⟨B,B0,Bb⟩:=axial_G_small S A
  obtain ⟨D,D0,Db⟩:=axial_GD_bounded S s0 A
  refine ⟨12*B+6*D,by positivity,?_⟩
  intro x X
  unfold axialG2
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add
    (mul_le_mul (extP_norm_bounds X).2.2 (Bb x X) (norm_nonneg _) (mul_nonneg (by norm_num) X.1.le))
    (mul_le_mul (extP_norm_bounds X).2.1 (Db x X) (norm_nonneg _) (by positivity))).trans_eq (by ring)

lemma axial_R2_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (axialR2 K c s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have T:Tendsto (fun x=>extP x*axialG K c s Y x) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [mul_zero] using axial_P_tip.mul (axial_G_tip S A)
  unfold axialR2
  simpa only [mul_zero,sub_zero] using (ext_weight_mul_zero S T).sub ((axial_R1_tip S A).const_mul (2*s))

theorem axial_horizon_slope_limit {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (axialQ K c s Y) (𝓝[>](0:ℝ)) (𝓝 (load 3 K c 0*H/(2*s))):=by
  obtain ⟨C,C0,Cb⟩:=axial_G2_small S s0 A
  have R:Tendsto (fun x=>axialG K c s Y x-2*s*(axialF K c Y x-2*s*axialQ K c s Y x))
      (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply squeeze_zero_norm' (a:=fun x=>C*x)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
      have W:=weighted_primitive_bound (s:=w 3 s) (F:=axialR2 K c s Y)
        (G:=axialG2 K c s Y) (n:=2) X C0 ((ext_weight_order S).mono Ioo_subset_Ioc_self)
        (fun y U=>axial_R2D S s0 A U) Cb (axial_R2_tip S A)
      have e:axialR2 K c s Y x=w 3 s x*extP x*
        (axialG K c s Y x-2*s*(axialF K c Y x-2*s*axialQ K c s Y x)):=by
        unfold axialR2 axialR1
        linear_combination (norm:=ring) -4*s^2*w 3 s x*axial_pQ K c s Y X
      rw [e,norm_mul,norm_mul] at W
      have w0:0<‖w 3 s x‖:=norm_pos_iff.mpr (w_nonzero 3 s x)
      have p0:0<‖extP x‖:=norm_pos_iff.mpr (ext_p_nonzero ⟨X.1,X.2.le⟩)
      apply le_of_mul_le_mul_left ?_ (mul_pos w0 p0)
      exact W.trans (calc _=‖w 3 s x‖*(C*x)*x^2:=by ring
                          _≤‖w 3 s x‖*(C*x)*‖extP x‖:=
                            mul_le_mul_of_nonneg_left (extP_norm_bounds X).1 (mul_nonneg w0.le (mul_nonneg C0 X.1.le))
                          _=_:=by ring)
    · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using t.const_mul C
  have F:=axial_F_tip A
  have G:=axial_G_tip S A
  have Z:Tendsto (fun x=>axialF K c Y x-2*s*axialQ K c s Y x) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [sub_self,zero_div] using ((G.sub R).div_const (2*s)).congr'
      (Eventually.of_forall (fun x=>by field_simp [s0] <;>ring))
  simpa only [sub_zero] using ((F.sub Z).div_const (2*s)).congr'
    (Eventually.of_forall (fun x=>by field_simp [s0] <;>ring))

theorem axial_actual_horizon_derivative {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    HasDerivWithinAt Y (load 3 K c 0*H/(2*s)) (Ici 0) 0:=by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioo (0:ℝ) 1)
    (fun x X=>(axial_YD S s0 A X).differentiableAt.differentiableWithinAt)
    A.continuous.continuousAt.continuousWithinAt (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))
  apply (axial_horizon_slope_limit S s0 A).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  exact (axial_YD S s0 A X).deriv.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
