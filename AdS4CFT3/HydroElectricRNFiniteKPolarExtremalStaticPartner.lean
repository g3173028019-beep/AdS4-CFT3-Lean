import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRobinEnergy
/-!
# Actual static partner map on the extremal exterior

At s=0 the algebraically-special shift b=K²/(2c) is nonzero
for both physical roots at a=3,K>0. The first-order map from
an actual axial static wave to its true polar companion is
  Yp=(b+S)Y-P,
  Pp=(b+S)P-[(b+S)²-b²]Y.
Both ordinary derivative relations and the inverse identity
(b+S)Yp+Pp=b²Y are proved directly, so the transformed wave
cannot disappear.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def staticW (K c u:ℝ):ℂ:=(b K c+S 3 K c u:ℝ)
def partnerY (K c:ℝ) (Y P:ℝ→ℂ) (u:ℝ):ℂ:=staticW K c u*Y u-P u
def partnerD (K c:ℝ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  staticW K c u*D u+((Sp 3 K c u:ℂ)-(V 3 K c u:ℂ))*Y u
def partnerP (K c:ℝ) (Y P:ℝ→ℂ) (u:ℝ):ℂ:=
  staticW K c u*P u-((staticW K c u)^2-(b K c:ℂ)^2)*Y u

lemma extremal_root_nonzero {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):c≠0:=by
  intro e
  subst c
  unfold rootEq at rt
  norm_num at rt
  linarith
lemma static_b_nonzero {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):(b K c:ℂ)≠0:=by
  apply ofReal_ne_zero.mpr
  unfold b
  exact div_ne_zero (pow_ne_zero 2 K0.ne') (mul_ne_zero (by norm_num) (extremal_root_nonzero K0 rt))

lemma staticWD {K c u:ℝ} (D:denom K c u≠0):
    HasDerivAt (staticW K c) (Sp 3 K c u:ℂ) u:=by
  exact ((SD (a:=3) D).const_add (b K c)).ofReal_comp

lemma partner_complex_factorization {K c u:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    (U:u∈Icc 0 1):
    (f 3 u:ℂ)*(V 3 K c u:ℂ)=(staticW K c u)^2-(b K c:ℂ)^2+(f 3 u:ℂ)*(Sp 3 K c u:ℂ)∧
    (f 3 u:ℂ)*(potential 3 K c u:ℂ)=(staticW K c u)^2-(b K c:ℂ)^2-(f 3 u:ℂ)*(Sp 3 K c u:ℂ):=by
  have D:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt U
  have C:=partner_factorization rt (extremal_root_nonzero K0 rt) (D.1.trans_le D.2).ne'
  constructor
  · unfold staticW;exact_mod_cast C.1
  · unfold staticW;exact_mod_cast C.2

/-- Actual first-order static partner intertwining for every
strong axial wave, including at the extremal parameter. -/
theorem extremal_static_partner {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {Y D P:ℝ→ℂ} (A:FiniteKStability.Wave 3 K c 0 Y D P):
    Polar.Wave 3 K c 0 (partnerY K c Y P) (partnerD K c Y D) (partnerP K c Y P):=by
  constructor
  · intro u U
    have den:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩
    have W:=staticWD (den.1.trans_le den.2).ne'
    have yd:=A.field u U
    have P:=A.equation u U
    apply ((W.fun_mul yd).fun_sub P).congr_deriv
    unfold partnerD
    simp <;>ring
  · intro u U
    have ⟨L,_⟩:=partner_complex_factorization K0 rt ⟨U.1.le,U.2.le⟩
    unfold partnerP partnerD
    rw [A.momentum u U]
    linear_combination (norm:=ring) Y u*L
  · intro u U
    have den:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩
    have W:=staticWD (den.1.trans_le den.2).ne'
    have F:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
    have ⟨L,R⟩:=partner_complex_factorization K0 rt ⟨U.1.le,U.2.le⟩
    have yd:=A.field u U
    have Q:=A.equation u U
    apply ((W.fun_mul Q).fun_sub (((W.fun_pow 2).sub_const ((b K c:ℂ)^2)).fun_mul yd)).congr_deriv
    simp only [zero_pow (by decide:2≠0),zero_mul,zero_add,zero_div]
    unfold partnerY
    rw [A.momentum u U]
    have diff:(V 3 K c u:ℂ)-2*(Sp 3 K c u:ℂ)-(potential 3 K c u:ℂ)=0:=by
      apply (mul_eq_zero.mp (show (f 3 u:ℂ)*((V 3 K c u:ℂ)-2*(Sp 3 K c u:ℂ)-(potential 3 K c u:ℂ))=0 by
        linear_combination (norm:=ring) L-R)).resolve_left F
    linear_combination (norm:=ring) staticW K c u*Y u*diff+D u*R

lemma static_partner_inverse (K c:ℝ) (Y P:ℝ→ℂ) (u:ℝ):
    staticW K c u*partnerY K c Y P u+partnerP K c Y P u=(b K c:ℂ)^2*Y u:=by
  unfold partnerY partnerP;ring

lemma static_partner_robin (K c:ℝ) (K0:K≠0) (Y P:ℝ→ℂ):
    partnerP K c Y P 0+((c/K:ℝ):ℂ)*partnerY K c Y P 0=
      (b K c:ℂ)*(P 0-((c/K:ℝ):ℂ)*Y 0):=by
  unfold partnerP partnerY staticW
  rw [uv_shift 3 K c K0]
  push_cast
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
