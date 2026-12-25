import AdS4CFT3.ThermalConformalMatch

/-! The genuine zonal mode on H² and its Abel (horocycle) representation.
This will relate the standard conformal-branch cone derivative to the
independent alternate-branch transform without assuming a Legendre formula. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane
noncomputable section

def polarDen (t θ:ℝ):ℝ:=Real.cosh t-Real.sinh t*Real.cos θ
def polarDenT (t θ:ℝ):ℝ:=Real.sinh t-Real.cosh t*Real.cos θ
def polarLog (t θ:ℝ):ℝ:= -Real.log (polarDen t θ)
def polarWave (xi t θ:ℝ):ℂ:=posPower (-(horoExp xi)) (polarDen t θ)
def sphericalMode (xi t:ℝ):ℂ:=(Real.pi:ℂ)⁻¹*∫θ in Ioo (0:ℝ) Real.pi,polarWave xi t θ
lemma polarDen_lower {t:ℝ}(ht:0≤t)(θ:ℝ):Real.exp (-t)≤polarDen t θ:=by
  rw[←Real.cosh_sub_sinh];unfold polarDen;linarith [mul_le_of_le_one_right (Real.sinh_nonneg_iff.mpr ht) (Real.cos_le_one θ)]
lemma polarDen_pos (t θ:ℝ):0<polarDen t θ:=by
  by_cases H:0≤t
  · exact (Real.exp_pos _).trans_le (polarDen_lower H θ)
  · have N:=Real.sinh_nonpos_iff.mpr (le_of_not_ge H);have A:=mul_le_mul_of_nonpos_left (Real.neg_one_le_cos θ) N
    have E:=Real.cosh_add_sinh t;unfold polarDen;linarith [Real.exp_pos t]
lemma polarDen_range {t θ:ℝ}(ht:0<t)(hθ:θ∈Ioo 0 Real.pi):
    Real.exp (-t)<polarDen t θ ∧ polarDen t θ<Real.exp t:=by
  have S:=Real.sinh_pos_iff.mpr ht
  have A:Real.cos θ<1:=by simpa only[Real.cos_zero] using Real.strictAntiOn_cos (show 0∈Icc (0:ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩) (show θ∈Icc (0:ℝ) Real.pi from ⟨hθ.1.le,hθ.2.le⟩) hθ.1
  have B:-1<Real.cos θ:=by simpa only[Real.cos_pi] using Real.strictAntiOn_cos (show θ∈Icc (0:ℝ) Real.pi from ⟨hθ.1.le,hθ.2.le⟩) (show Real.pi∈Icc (0:ℝ) Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) hθ.2
  rw[←Real.cosh_sub_sinh,←Real.cosh_add_sinh];unfold polarDen;constructor <;> nlinarith [mul_pos S (sub_pos.mpr A),mul_pos S (sub_pos.mpr B)]

lemma polarLog_inj {t:ℝ}(ht:0<t):InjOn (polarLog t) (Ioo 0 Real.pi):=by
  intro a ha b hb E;unfold polarLog at E
  have G:=Real.log_injOn_pos (polarDen_pos t a) (polarDen_pos t b) (neg_inj.mp E)
  apply Real.strictAntiOn_cos.injOn (show a∈Icc (0:ℝ) Real.pi from ⟨ha.1.le,ha.2.le⟩) (show b∈Icc (0:ℝ) Real.pi from ⟨hb.1.le,hb.2.le⟩)
  unfold polarDen at G;exact mul_left_cancel₀ (Real.sinh_pos_iff.mpr ht).ne' (sub_right_inj.mp G)
lemma polarLog_image {t:ℝ}(ht:0<t):polarLog t '' Ioo 0 Real.pi=Ioo (-t) t:=by
  ext v;constructor
  · rintro ⟨θ,hθ,rfl⟩;obtain ⟨A,B⟩:=polarDen_range ht hθ
    have L:=Real.log_lt_log (Real.exp_pos _) A;have U:=Real.log_lt_log (polarDen_pos _ _) B;rw[Real.log_exp] at L U
    unfold polarLog;constructor <;> linarith
  · intro hv;let c:=(Real.cosh t-Real.exp (-v))/Real.sinh t;have S:=Real.sinh_pos_iff.mpr ht
    have A:Real.exp (-t)<Real.exp (-v):=Real.exp_lt_exp.mpr (by linarith [hv.2])
    have B:Real.exp (-v)<Real.exp t:=Real.exp_lt_exp.mpr (by linarith [hv.1])
    rw[←Real.cosh_sub_sinh] at A;rw[←Real.cosh_add_sinh t] at B
    have L:-1<c:=by unfold c;apply (lt_div_iff₀ S).mpr;linarith
    have U:c<1:=by unfold c;apply (div_lt_iff₀ S).mpr;linarith
    refine ⟨Real.arccos c,⟨Real.arccos_pos.mpr U,Real.arccos_lt_pi.mpr L⟩,?_⟩
    have E:polarDen t (Real.arccos c)=Real.exp (-v):=by rw[polarDen,Real.cos_arccos L.le U.le];unfold c;field_simp <;> ring
    rw[polarLog,E,Real.log_exp,neg_neg]
lemma polarLog_deriv (t θ:ℝ):HasDerivAt (polarLog t) (-(Real.sinh t*Real.sin θ)/polarDen t θ) θ:=by
  have N:HasDerivAt (polarDen t) (Real.sinh t*Real.sin θ) θ:=by
    apply ((hasDerivAt_const θ (Real.cosh t)).sub ((Real.hasDerivAt_cos θ).const_mul (Real.sinh t))).congr_deriv;ring
  exact (N.log (polarDen_pos t θ).ne').neg.congr_deriv (by ring)
lemma polar_mass (t θ:ℝ):
    2*(Real.cosh t-Real.cosh (polarLog t θ))=(Real.sinh t*Real.sin θ)^2/polarDen t θ:=by
  have D:=(polarDen_pos t θ).ne';rw[Real.cosh_eq (polarLog t θ),polarLog,neg_neg,Real.exp_neg,Real.exp_log (polarDen_pos t θ)]
  field_simp[D];unfold polarDen;rw[show Real.sin θ^2=1-Real.cos θ^2 by linarith [Real.sin_sq_add_cos_sq θ]]
  linear_combination Real.cosh_sq_sub_sinh_sq t

def abelWave (xi t v:ℝ):ℂ:=oscillate xi v*Complex.ofReal ((2*(Real.cosh t-Real.cosh v))^(-(1/2):ℝ))
lemma polar_jac {t θ:ℝ}(ht:0<t)(hθ:θ∈Ioo 0 Real.pi)(xi:ℝ):
    |-(Real.sinh t*Real.sin θ)/polarDen t θ| • abelWave xi t (polarLog t θ)=polarWave xi t θ:=by
  let D:=polarDen t θ;let s:=Real.sinh t*Real.sin θ;have P:0<D:=polarDen_pos _ _;have S:0<s:=mul_pos (Real.sinh_pos_iff.mpr ht) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have H:(s/D)*((s^2/D)^(-(1/2):ℝ))=D^(-(1/2):ℝ):=by
    rw[Real.rpow_neg (div_nonneg (sq_nonneg _) P.le),←Real.sqrt_eq_rpow,Real.sqrt_div (sq_nonneg s),Real.sqrt_sq S.le,Real.rpow_neg P.le,←Real.sqrt_eq_rpow]
    field_simp [S.ne',P.ne',(Real.sqrt_pos.mpr P).ne'];nlinarith[Real.sq_sqrt P.le]
  have Y:polarWave xi t θ=oscillate xi (polarLog t θ)*Complex.ofReal (D^(-(1/2):ℝ)):=by
    rw[←posPower_real _ P];unfold polarWave oscillate polarLog horoExp posPower D;rw[←Complex.exp_add];congr 1;push_cast;ring
  rw[Y,abelWave,polar_mass,Complex.real_smul]
  change Complex.ofReal (|-s/D|)*(oscillate xi (polarLog t θ)*Complex.ofReal ((s^2/D)^(-(1/2):ℝ)))=_
  rw[abs_div,abs_neg,abs_of_pos S,abs_of_pos P,←H,Complex.ofReal_mul];ring

theorem abel_spherical {t:ℝ}(ht:0<t)(xi:ℝ):
    (∫v in Ioo (-t) t,abelWave xi t v)=(Real.pi:ℂ)*sphericalMode xi t:=by
  have J:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun θ _=>(polarLog_deriv t θ).hasDerivWithinAt) (polarLog_inj ht) (abelWave xi t)
  rw[polarLog_image ht,setIntegral_congr_fun measurableSet_Ioo (fun θ hθ=>polar_jac ht hθ xi)] at J
  rw[J,sphericalMode,←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),one_mul]

#print axioms abel_spherical
end
end AdS4CFT3.Scalar.Thermal
