import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSecondRefine
/-!
# Sharper second residual estimate after true Y'' boundedness

Bounded Z allows the next forcing derivative to be bounded,
and the derivative Z' has the weak x^-2 bound from the actual
differentiated ODE. Hence the second primitive forcing is
O(x^4), exactly the extra power needed to recover the finite
ordinary horizon value of Z.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma ext_ZD_weak2 {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,x^2*‖extZD K c s Y x‖≤C:=by
  obtain ⟨B,B1,Bd⟩:=ext_Z_coeff_bounds K0 rt S s0 A
  obtain ⟨Z,Z0,Zb⟩:=ext_Z_bounded K0 rt S s0 A
  have B0:0≤B:=by linarith
  refine ⟨3*B^2+4*B*Z,by positivity,?_⟩
  intro x X
  obtain ⟨Yb,Qb,Vb,V1,V2,V3,P1,P2,P3,P4,Sb⟩:=Bd x X
  have F:=ext_ZF_norm B0 Yb Qb Vb V1 P2
  have p:‖2*extPD x+2*s‖≤4*B:=by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
    linarith
  have e:extP x*extZD K c s Y x=extZF K c s Y x-(2*extPD x+2*s)*extZ K c s Y x:=by
    linear_combination ext_ZD_equation K c s Y X
  calc
    _≤‖extP x‖*‖extZD K c s Y x‖:=mul_le_mul_of_nonneg_right (extP_norm_bounds X).1 (norm_nonneg _)
    _=‖extZF K c s Y x-(2*extPD x+2*s)*extZ K c s Y x‖:=by rw [←norm_mul,e]
    _≤_:=by
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add F (mul_le_mul p (Zb x X) (norm_nonneg _) (by positivity))

lemma ext_ZFD_bounded {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖extZFD K c s Y x‖≤C:=by
  obtain ⟨M,M0,Mb⟩:=ext_Z_bounded K0 rt S s0 A
  exact ext_ZFD_scaled K0 rt S s0 A (n:=0) M0 (by simpa using Mb) |> fun ⟨C,C0,Cb⟩=>⟨C,C0,by simpa using Cb⟩

lemma ext_ZFDD_weak2 {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,x^2*‖extZFDD K c s Y x‖≤C:=by
  obtain ⟨B,B1,Bd⟩:=ext_Z_coeff_bounds K0 rt S s0 A
  obtain ⟨Z,Z0,Zb⟩:=ext_Z_bounded K0 rt S s0 A
  obtain ⟨T,T0,Tb⟩:=ext_ZD_weak2 K0 rt S s0 A
  have B0:0≤B:=by linarith
  refine ⟨5*B^2+5*B*Z+2*B*T,by positivity,?_⟩
  intro x X
  obtain ⟨Yb,Qb,Vb,V1,V2,V3,P1,P2,P3,P4,Sb⟩:=Bd x X
  have x0:0≤x^2:=sq_nonneg x
  have x1:x^2≤1:=pow_le_one₀ X.1.le X.2.le
  have a:‖extVDDD K c x*Y x‖≤B^2:=by rw [norm_mul,pow_two];exact mul_le_mul V3 Yb (norm_nonneg _) B0
  have b:‖3*extVDD K c x-extPDDDD x‖≤4*B:=by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,show ‖(3:ℂ)‖=3 by norm_num]
    linarith
  have cB:‖3*extVD K c x-2*extPDDD x‖≤5*B:=by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,show ‖(3:ℂ)‖=3 by norm_num,show ‖(2:ℂ)‖=2 by norm_num]
    linarith
  have d:‖loadP 3 K c x-extPDD x‖≤2*B:=(norm_sub_le _ _).trans (by linarith)
  have b':‖(3*extVDD K c x-extPDDDD x)*extLightSlope K c s Y x‖≤4*B^2:=by
    rw [norm_mul,pow_two]
    exact (mul_le_mul b Qb (norm_nonneg _) (mul_nonneg (by norm_num:0≤(4:ℝ)) B0)).trans_eq (by ring)
  have c':‖(3*extVD K c x-2*extPDDD x)*extZ K c s Y x‖≤5*B*Z:=by
    rw [norm_mul]
    exact mul_le_mul cB (Zb x X) (norm_nonneg _) (by positivity)
  have dd:x^2*‖(loadP 3 K c x-extPDD x)*extZD K c s Y x‖≤2*B*T:=by
    rw [norm_mul,show x^2*(‖loadP 3 K c x-extPDD x‖*‖extZD K c s Y x‖)=
      ‖loadP 3 K c x-extPDD x‖*(x^2*‖extZD K c s Y x‖) by ring]
    exact mul_le_mul d (Tb x X) (by positivity) (by positivity)
  unfold extZFDD
  calc
    _≤x^2*(‖extVDDD K c x*Y x‖+‖(3*extVDD K c x-extPDDDD x)*extLightSlope K c s Y x‖+
      ‖(3*extVD K c x-2*extPDDD x)*extZ K c s Y x‖+‖(loadP 3 K c x-extPDD x)*extZD K c s Y x‖):=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) x0
    _=x^2*‖extVDDD K c x*Y x‖+x^2*‖(3*extVDD K c x-extPDDDD x)*extLightSlope K c s Y x‖+
      x^2*‖(3*extVD K c x-2*extPDDD x)*extZ K c s Y x‖+
      x^2*‖(loadP 3 K c x-extPDD x)*extZD K c s Y x‖:=by ring
    _≤B^2+4*B^2+5*B*Z+2*B*T:=add_le_add (add_le_add (add_le_add
      (by simpa only [one_mul] using mul_le_mul x1 a (norm_nonneg _) zero_le_one)
      (by simpa only [one_mul] using mul_le_mul x1 b' (norm_nonneg _) zero_le_one))
      (by simpa only [one_mul] using mul_le_mul x1 c' (norm_nonneg _) zero_le_one)) dd
    _=_:=by ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
