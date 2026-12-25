import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalTipLimitCore
/-! Second residual derivative forcing bound. -/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma ext_PDD_bound {x:ℝ} (X:x∈Ioo (0:ℝ) 1):‖extPDD x‖≤60:=by
  have A:‖1-(x:ℂ)‖≤1:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr X.2.le)]
    linarith [X.1]
  unfold extPDD
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_pow,show ‖(-24:ℂ)‖=24 by norm_num,
    show ‖(36:ℂ)‖=36 by norm_num]
  nlinarith [norm_nonneg (1-(x:ℂ)),mul_nonneg (norm_nonneg (1-(x:ℂ))) (sub_nonneg.mpr A)]

lemma ext_GD_bounded {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖extGD K c s Y x‖≤C:=by
  obtain ⟨B,B0,Bd⟩:=ext_source_bounds K0 rt A
  obtain ⟨Q,Q0,Qd⟩:=ext_slope_bounded K0 rt S s0 A
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  refine ⟨(90+2*M)*B^2+12*B*Q+B*(B^2+2*‖s‖*Q),by positivity [P.cap],?_⟩
  intro x X
  obtain ⟨yb,vb,vdb,vddb⟩:=Bd x ⟨X.1.le,X.2.le⟩
  have qb:=Qd x X
  have jb:‖extLightMomentum K c s Y x‖≤M*B:=
    (inner_small P ⟨X.1,X.2.le⟩ (fun y Z=>(Bd y ⟨Z.1.le,Z.2.trans X.2.le⟩).1)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left X.2.le (mul_nonneg P.cap B0))
  have fb:‖extF K c Y x‖≤B^2:=by
    unfold extF;rw [norm_mul,pow_two];exact mul_le_mul vb yb (norm_nonneg _) B0
  have pb:‖(p 3 x:ℂ)‖≤6:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<p 3 x from ext_f_pos (reverse_chart ⟨X.1,X.2.le⟩))]
    exact (ext_p_upper X).trans (by nlinarith [mul_nonneg X.1.le (sub_nonneg.mpr X.2.le)])
  have pdb:‖extPD x‖≤12:=by
    unfold extPD
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact (ext_p_slope_bound X).trans (by linarith [X.2.le])
  have g1:‖extPDD x*extF K c Y x‖≤60*B^2:=by
    rw [norm_mul]
    exact mul_le_mul (ext_PDD_bound X) fb (norm_nonneg _) (by norm_num)
  have g2:‖2*extPD x*extVD K c x*Y x‖≤24*B^2:=by
    simp only [norm_mul,show ‖(2:ℂ)‖=2 by norm_num,pow_two]
    have d:=mul_le_mul_of_nonneg_left pdb (by norm_num:0≤(2:ℝ))
    exact (mul_le_mul (mul_le_mul d vdb (norm_nonneg _) (by norm_num)) yb (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have g3:‖extPD x*loadP 3 K c x*extLightSlope K c s Y x‖≤12*B*Q:=by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul pdb vb (norm_nonneg _) (by norm_num)) qb (norm_nonneg _) (by positivity)
  have g4:‖(p 3 x:ℂ)*extVDD K c x*Y x‖≤6*B^2:=by
    simp only [norm_mul,pow_two]
    exact (mul_le_mul (mul_le_mul pb vddb (norm_nonneg _) (by norm_num)) yb (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have g5:‖2*extVD K c x*extLightMomentum K c s Y x‖≤2*M*B^2:=by
    simp only [norm_mul,show ‖(2:ℂ)‖=2 by norm_num,pow_two]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left vdb (by norm_num)) jb (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have g6:‖loadP 3 K c x*(extF K c Y x-2*s*extLightSlope K c s Y x)‖≤B*(B^2+2*‖s‖*Q):=by
    rw [norm_mul]
    apply mul_le_mul vb _ (norm_nonneg _) B0
    apply (norm_sub_le _ _).trans
    simp only [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
    exact add_le_add fb (mul_le_mul_of_nonneg_left qb (by positivity))
  unfold extGD
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add g1 g2)) g3)) g4)) g5)) g6)).trans_eq (by ring)

lemma ext_second_source_small {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖extSecondSource K c s Y x‖≤C*x^2:=by
  obtain ⟨B,B0,e⟩:=ext_G_bound K0 rt S A
  obtain ⟨C,C0,d⟩:=ext_GD_bounded K0 rt S s0 A
  refine ⟨12*B+6*C,by positivity,?_⟩
  intro x X
  have P:‖(p 3 x:ℂ)‖≤6*x^2:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<p 3 x from ext_f_pos (reverse_chart ⟨X.1,X.2.le⟩))]
    exact ext_p_upper X
  have PD:‖extPD x‖≤12*x:=by
    unfold extPD;rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact ext_p_slope_bound X
  unfold extSecondSource
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul PD (e x X) (norm_nonneg _) (mul_nonneg (by norm_num:0≤(12:ℝ)) X.1.le))
    (mul_le_mul P (d x X) (norm_nonneg _) (by positivity))).trans_eq (by ring)


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
