import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSecondPrimitive
/-!
# Weighted weak-to-strong estimates for the second extremal derivative

The elementary algebraic equation first controls x²|Z|. The
first integrated-by-parts residual improves that to x|Z| and
then to uniform boundedness. These estimates retain the true
double zero p~x², and never assume attenuation of the real-axis
oscillatory phase.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma extP_norm_bounds {x:ℝ} (X:x∈Ioo (0:ℝ) 1):
    x^2≤‖extP x‖ ∧ ‖extP x‖≤6*x^2 ∧ ‖extPD x‖≤12*x:=by
  have pp:0<p 3 x:=ext_f_pos (reverse_chart ⟨X.1,X.2.le⟩)
  unfold extP extPD
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pp,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  exact ⟨ext_p_lower X,ext_p_upper X,ext_p_slope_bound X⟩

lemma ext_pDDD_bound {x:ℝ} (X:x∈Ioo (0:ℝ) 1):‖extPDDD x‖≤96:=by
  have b:‖1-(x:ℂ)‖≤1:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr X.2.le)]
    linarith [X.1]
  unfold extPDDD
  apply (norm_sub_le _ _).trans
  rw [norm_mul,show ‖(24:ℂ)‖=24 by norm_num,show ‖(72:ℂ)‖=72 by norm_num]
  linarith

lemma ext_Z_coeff_bounds {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃B:ℝ,1≤B∧∀x∈Ioo (0:ℝ) 1,
      ‖Y x‖≤B∧‖extLightSlope K c s Y x‖≤B∧
      ‖loadP 3 K c x‖≤B∧‖extVD K c x‖≤B∧‖extVDD K c x‖≤B∧
      ‖extVDDD K c x‖≤B∧‖extPD x‖≤B∧‖extPDD x‖≤B∧‖extPDDD x‖≤B∧‖extPDDDD x‖≤B∧‖s‖≤B:=by
  obtain ⟨C,C0,Cb⟩:=ext_source_bounds K0 rt A
  obtain ⟨D,D0,Db⟩:=ext_slope_bounded K0 rt S s0 A
  have V3:ContinuousOn (extVDDD K c) (Icc 0 1):=by
    intro x X
    exact (((((ext_load_smooth K0 rt X).derivWithin (m:=2) (by norm_num)).derivWithin
      (m:=1) (by norm_num)).derivWithin (m:=0) (by norm_num))).continuousAt.continuousWithinAt
  obtain ⟨M,Mb⟩:=isCompact_Icc.bddAbove_image V3.norm
  have M0:0≤max M 0:=le_max_right _ _
  let B:=C+D+max M 0+100+‖s‖
  have b:1≤B:=by dsimp [B];linarith [norm_nonneg s]
  refine ⟨B,b,?_⟩
  intro x X
  obtain ⟨Yb,Vb,V1,V2⟩:=Cb x ⟨X.1.le,X.2.le⟩
  have c:C≤B:=by dsimp [B];linarith [norm_nonneg s]
  have d:D≤B:=by dsimp [B];linarith [norm_nonneg s]
  have m:M≤B:=by dsimp [B];linarith [le_max_left M 0,norm_nonneg s]
  have p:= (extP_norm_bounds X).2.2
  have p1:‖extPD x‖≤12:=p.trans (by linarith [X.2.le])
  have B100:100≤B:=by dsimp [B];linarith [norm_nonneg s]
  exact ⟨Yb.trans c,(Db x X).trans d,Vb.trans c,V1.trans c,V2.trans c,
    (Mb ⟨x,⟨X.1.le,X.2.le⟩,rfl⟩).trans m,p1.trans (by linarith),
    (ext_PDD_bound X).trans (by linarith),(ext_pDDD_bound X).trans (by linarith),
    (show ‖extPDDDD x‖≤72 by norm_num [extPDDDD]).trans (by linarith),
    by dsimp [B];linarith⟩

lemma ext_ZF_norm {K c:ℝ} {s:ℂ} {Y:ℝ→ℂ} {x B:ℝ}
    (B0:0≤B) (Yb:‖Y x‖≤B) (Qb:‖extLightSlope K c s Y x‖≤B)
    (Vb:‖loadP 3 K c x‖≤B) (V1:‖extVD K c x‖≤B) (P2:‖extPDD x‖≤B):
    ‖extZF K c s Y x‖≤3*B^2:=by
  have A:‖extVD K c x*Y x‖≤B*B:=by rw [norm_mul];exact mul_le_mul V1 Yb (norm_nonneg _) B0
  have C:‖loadP 3 K c x-extPDD x‖≤2*B:=(norm_sub_le _ _).trans (by linarith)
  have D:‖(loadP 3 K c x-extPDD x)*extLightSlope K c s Y x‖≤2*B*B:=by
    rw [norm_mul];exact mul_le_mul C Qb (norm_nonneg _) (by positivity)
  unfold extZF
  exact ((norm_add_le _ _).trans (add_le_add A D)).trans_eq (by ring)

lemma ext_Z_weak2 {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,x^2*‖extZ K c s Y x‖≤C:=by
  obtain ⟨B,B1,Bd⟩:=ext_Z_coeff_bounds K0 rt S s0 A
  have B0:0≤B:=by linarith
  refine ⟨4*B^2,by positivity,?_⟩
  intro x X
  obtain ⟨Yb,Qb,Vb,V1,V2,V3,P1,P2,P3,P4,Sb⟩:=Bd x X
  have F:‖extF K c Y x‖≤B^2:=by
    unfold extF;rw [norm_mul,pow_two];exact mul_le_mul Vb Yb (norm_nonneg _) B0
  have PD:‖extPD x+2*s‖≤3*B:=by
    apply (norm_add_le _ _).trans
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
    linarith
  have W:‖(extPD x+2*s)*extLightSlope K c s Y x‖≤3*B^2:=by
    rw [norm_mul,pow_two]
    exact (mul_le_mul PD Qb (norm_nonneg _) (mul_nonneg (by norm_num:0≤(3:ℝ)) B0)).trans_eq (by ring)
  have E:extP x*extZ K c s Y x=extF K c Y x-(extPD x+2*s)*extLightSlope K c s Y x:=by
    linear_combination ext_Z_equation K c s Y X
  calc
    _≤‖extP x‖*‖extZ K c s Y x‖:=mul_le_mul_of_nonneg_right (extP_norm_bounds X).1 (norm_nonneg _)
    _=‖extF K c Y x-(extPD x+2*s)*extLightSlope K c s Y x‖:=by rw [←norm_mul,E]
    _≤_ := (norm_sub_le _ _).trans (by linarith)

lemma ext_ZFD_scaled {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} {n:ℕ} {M:ℝ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    (M0:0≤M) (Zb:∀x∈Ioo (0:ℝ) 1,x^n*‖extZ K c s Y x‖≤M):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,x^n*‖extZFD K c s Y x‖≤C:=by
  obtain ⟨B,B1,Bd⟩:=ext_Z_coeff_bounds K0 rt S s0 A
  have B0:0≤B:=by linarith
  refine ⟨4*B^2+2*B*M,by positivity,?_⟩
  intro x X
  obtain ⟨Yb,Qb,Vb,V1,V2,V3,P1,P2,P3,P4,Sb⟩:=Bd x X
  have h:x^n≤1:=pow_le_one₀ X.1.le X.2.le
  have h0:0≤x^n:=pow_nonneg X.1.le n
  have A:‖extVDD K c x*Y x‖≤B^2:=by rw [norm_mul,pow_two];exact mul_le_mul V2 Yb (norm_nonneg _) B0
  have b:‖2*extVD K c x-extPDDD x‖≤3*B:=by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
    linarith
  have C:‖(2*extVD K c x-extPDDD x)*extLightSlope K c s Y x‖≤3*B^2:=by
    rw [norm_mul,pow_two];exact (mul_le_mul b Qb (norm_nonneg _) (mul_nonneg (by norm_num:0≤(3:ℝ)) B0)).trans_eq (by ring)
  have v:‖loadP 3 K c x-extPDD x‖≤2*B:=(norm_sub_le _ _).trans (by linarith)
  have D:x^n*‖(loadP 3 K c x-extPDD x)*extZ K c s Y x‖≤2*B*M:=by
    rw [norm_mul,show x^n*(‖loadP 3 K c x-extPDD x‖*‖extZ K c s Y x‖)=
      ‖loadP 3 K c x-extPDD x‖*(x^n*‖extZ K c s Y x‖) by ring]
    exact mul_le_mul v (Zb x X) (by positivity) (by positivity)
  unfold extZFD
  calc
    _≤x^n*(‖extVDD K c x*Y x‖+‖(2*extVD K c x-extPDDD x)*extLightSlope K c s Y x‖+
      ‖(loadP 3 K c x-extPDD x)*extZ K c s Y x‖):=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) h0
    _=x^n*‖extVDD K c x*Y x‖+x^n*‖(2*extVD K c x-extPDDD x)*extLightSlope K c s Y x‖+
      x^n*‖(loadP 3 K c x-extPDD x)*extZ K c s Y x‖:=by ring
    _≤B^2+3*B^2+2*B*M:=add_le_add (add_le_add (by simpa only [one_mul] using mul_le_mul h A (norm_nonneg _) zero_le_one)
      (by simpa only [one_mul] using mul_le_mul h C (norm_nonneg _) zero_le_one)) D
    _=_:=by ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
