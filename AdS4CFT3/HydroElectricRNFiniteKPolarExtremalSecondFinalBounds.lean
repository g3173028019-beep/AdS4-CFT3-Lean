import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSecondForcingHigherBounds
/-! Sharp second residual forcing bounds. -/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
/-- Uniform exact estimate for L=(p²G)' after boundedness of Z. -/
lemma ext_ZSource_strong {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖extZSource K c s Y x‖≤C*x^3:=by
  obtain ⟨B,B1,Bd⟩:=ext_Z_coeff_bounds K0 rt S s0 A
  obtain ⟨C,C0,Cb⟩:=ext_ZFD_bounded K0 rt S s0 A
  have B0:0≤B:=by linarith
  refine ⟨432*B^2+36*C,by positivity,?_⟩
  intro x X
  obtain ⟨Yb,Qb,Vb,V1,V2,V3,P1,P2,P3,P4,Sb⟩:=Bd x X
  obtain ⟨pL,pU,pD⟩:=extP_norm_bounds X
  have F:=ext_ZF_norm B0 Yb Qb Vb V1 P2
  have b₁:‖2*extP x*extPD x*extZF K c s Y x‖≤432*B^2*x^3:=by
    simp only [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
    have h:=mul_le_mul_of_nonneg_left pU (by norm_num:0≤(2:ℝ))
    have k:=mul_le_mul h pD (norm_nonneg _) (by positivity)
    exact (mul_le_mul k F (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) (mul_nonneg (by norm_num:0≤(6:ℝ)) (sq_nonneg x))) (mul_nonneg (by norm_num:0≤(12:ℝ)) X.1.le))).trans_eq (by ring)
  have b₂:‖(extP x)^2*extZFD K c s Y x‖≤36*C*x^4:=by
    rw [norm_mul,norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) pU 2) (Cb x X) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have x4:x^4≤x^3:=by
    calc x^4=x^3*x:=by ring
         _≤x^3*1:=mul_le_mul_of_nonneg_left X.2.le (pow_nonneg X.1.le _)
         _=_:=mul_one _
  unfold extZSource
  exact ((norm_add_le _ _).trans (add_le_add b₁
    (b₂.trans (mul_le_mul_of_nonneg_left x4 (by positivity))))).trans_eq (by ring)

lemma ext_ZSourceD_strong {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖extZSourceD K c s Y x‖≤C*x^2:=by
  obtain ⟨B,B1,Bd⟩:=ext_Z_coeff_bounds K0 rt S s0 A
  obtain ⟨C,C0,Cb⟩:=ext_ZFD_bounded K0 rt S s0 A
  obtain ⟨T,T0,Tb⟩:=ext_ZFDD_weak2 K0 rt S s0 A
  have B0:0≤B:=by linarith
  refine ⟨(288+12*B)*3*B^2+288*C+36*T,by positivity,?_⟩
  intro x X
  obtain ⟨Yb,Qb,Vb,V1,V2,V3,P1,P2,P3,P4,Sb⟩:=Bd x X
  obtain ⟨pL,pU,pD⟩:=extP_norm_bounds X
  have F:=ext_ZF_norm B0 Yb Qb Vb V1 P2
  have p:‖2*(extPD x)^2+2*extP x*extPDD x‖≤(288+12*B)*x^2:=by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
    have h₁:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) pD 2) (by norm_num:0≤(2:ℝ))
    have h₂:=mul_le_mul (mul_le_mul_of_nonneg_left pU (by norm_num:0≤(2:ℝ))) P2 (norm_nonneg _) (by positivity)
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have e₁:‖(2*(extPD x)^2+2*extP x*extPDD x)*extZF K c s Y x‖≤(288+12*B)*3*B^2*x^2:=by
    rw [norm_mul];exact (mul_le_mul p F (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have e₂:‖4*extP x*extPD x*extZFD K c s Y x‖≤288*C*x^2:=by
    simp only [norm_mul,show ‖(4:ℂ)‖=4 by norm_num]
    have pp:=pD.trans (by linarith [X.2.le]:12*x≤12)
    have h:=mul_le_mul (mul_le_mul_of_nonneg_left pU (by norm_num:0≤(4:ℝ))) pp (norm_nonneg _) (by positivity)
    exact (mul_le_mul h (Cb x X) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have e₃:‖(extP x)^2*extZFDD K c s Y x‖≤36*T*x^2:=by
    rw [norm_mul,norm_pow]
    have h:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) pU 2) (norm_nonneg (extZFDD K c s Y x))
    calc
      _≤(6*x^2)^2*‖extZFDD K c s Y x‖:=h
      _=36*x^2*(x^2*‖extZFDD K c s Y x‖):=by ring
      _≤36*x^2*T:=mul_le_mul_of_nonneg_left (Tb x X) (by positivity)
      _=_:=by ring
  unfold extZSourceD
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e₁ e₂)) e₃)).trans_eq (by ring)

lemma ext_ZSource2_strong {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖extZSource2 K c s Y x‖≤C*x^4:=by
  obtain ⟨B,B0,Bb⟩:=ext_ZSource_strong K0 rt S s0 A
  obtain ⟨D,D0,Db⟩:=ext_ZSourceD_strong K0 rt S s0 A
  refine ⟨12*B+6*D,by positivity,?_⟩
  intro x X
  obtain ⟨pL,pU,pD⟩:=extP_norm_bounds X
  unfold extZSource2
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul pD (Bb x X) (norm_nonneg _) (mul_nonneg (by norm_num) X.1.le))
    (mul_le_mul pU (Db x X) (norm_nonneg _) (by positivity))).trans_eq (by ring)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
