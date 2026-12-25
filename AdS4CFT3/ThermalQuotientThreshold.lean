import AdS4CFT3.ThermalQuotientScalar
import AdS4CFT3.ThermalBFPoles

/-! The angularly homogeneous compact-quotient BF response is not the
bottom of the continuous H² spectrum. Digamma duplication gives a
frequency dilation and a fixed log 2 shift; the invariant critical scale
is 1/8 instead of 1/4. No first-principles spectrum of a compact lattice
or nonlinear completion is assumed in this statement. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

def homogeneousScheme (μ:ℝ)(w:ℂ):ℂ:=quotientScheme (1/2) w μ
def homogeneousMixed (κ μ:ℝ)(w:ℂ):ℂ:=((κ:ℂ)-homogeneousScheme μ w)⁻¹
lemma homogeneous_angular_zero:quotientEigen (1/2)=0:=by norm_num [quotientEigen]
lemma homogeneous_halfstep (w:ℂ):quotientB (1/2) w=quotientA (1/2) w+1/2:=by unfold quotientA quotientB;push_cast;ring
lemma homogeneous_doubleA (w:ℂ):aMode 0 0 (2*w)=2*quotientA (1/2) w:=by unfold aMode gaussA quotientA horizonExp betaMinus;push_cast;ring
lemma homogeneous_doubleB (w:ℂ):bMode 0 0 (2*w)=2*quotientA (1/2) w:=by unfold bMode gaussB quotientA horizonExp betaMinus;push_cast;ring
theorem homogeneous_dilation_off {w:ℂ}(H:∀n:ℕ,2*quotientA (1/2) w≠ -(n:ℂ))(μ:ℝ):
    homogeneousScheme μ w=bfScheme 0 (2*w) μ+(Real.log 2:ℂ):=by
  have L:Complex.log 2=(Real.log 2:ℂ):=by rw[←Complex.ofReal_ofNat (n:=2),Complex.ofReal_log (by norm_num:(0:ℝ)≤2)]
  have D:=Complex.digamma_two_mul H
  rw[←homogeneous_halfstep,L] at D
  unfold homogeneousScheme quotientScheme bfScheme bfResponse bfDatum
  rw[homogeneous_doubleA,homogeneous_doubleB,D];ring
lemma homogeneous_dilation {w:ℂ}(W:0≤w.im)(μ:ℝ):homogeneousScheme μ w=bfScheme 0 (2*w) μ+(Real.log 2:ℂ):=by
  apply homogeneous_dilation_off _ μ;intro n N
  have A:0<(quotientA (1/2) w).re:=(quotient_positive (by constructor <;> norm_num) W).1
  have Q:=congrArg Complex.re N;simp [Complex.mul_re] at Q;linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma homogeneous_static (μ:ℝ):homogeneousScheme μ 0=((3*Real.log 2+Real.log μ:ℝ):ℂ):=by
  rw[homogeneous_dilation (by norm_num),mul_zero,bf_static_origin];push_cast;ring
lemma homogeneous_threshold {μ κ:ℝ}(M:0<μ):
    κ<3*Real.log 2+Real.log μ ↔ (1/8:ℝ)<bfScale μ κ:=by
  have E:3*Real.log 2=Real.log 8:=by rw[show (8:ℝ)=2^3 by norm_num,Real.log_pow];ring
  rw[E,←Real.log_mul (by norm_num) M.ne',←Real.exp_lt_exp,Real.exp_log (by positivity),bfScale,Real.exp_neg]
  have Q:=Real.exp_pos κ;rw[←div_eq_mul_inv,lt_div_iff₀ Q];constructor <;> intro h <;> linarith
lemma homogeneous_mode_root {w:ℂ}(W:0≤w.im)(μ κ:ℝ):
    homogeneousScheme μ w=(κ:ℂ) ↔ bfScheme 0 (2*w) μ=((κ-Real.log 2:ℝ):ℂ):=by rw[homogeneous_dilation W,Complex.ofReal_sub];constructor <;> intro h <;> linear_combination h
lemma homogeneous_double_im (w:ℂ):(2*w).im=2*w.im:=by simp [Complex.mul_im]
lemma homogeneous_half_im (w:ℂ):(w/2).im=w.im/2:=by simp
lemma homogeneous_axis {μ κ:ℝ}{w:ℂ}(W:0<w.im)(H:homogeneousScheme μ w=(κ:ℂ)):w.re=0:=by
  have F:=bf_real_root_axis (k:=0) (μ:=μ) (κ:=κ-Real.log 2) (show 0<(2*w).im by rw[homogeneous_double_im];linarith) ((homogeneous_mode_root W.le μ κ).mp H)
  have Q:=congrArg Complex.re F;simp [imaginaryMode,Complex.mul_re] at Q;linarith
theorem homogeneous_instability {μ κ:ℝ}(M:0<μ):
    (∃!w:ℂ,0<w.im ∧ homogeneousScheme μ w=(κ:ℂ)) ↔ (1/8:ℝ)<bfScale μ κ:=by
  have D:((∃!z:ℂ,0<z.im ∧ bfScheme 0 z μ=((κ-Real.log 2:ℝ):ℂ))) ↔ (1/8:ℝ)<bfScale μ κ:=by
    rw[bf_UHP_mode M,bfEuclid_origin,←homogeneous_threshold M];constructor <;> intro Q <;> linarith
  rw[←D];constructor
  · rintro ⟨w,⟨W,F⟩,U⟩;refine ⟨2*w,⟨by rw[homogeneous_double_im];linarith,(homogeneous_mode_root W.le μ κ).mp F⟩,?_⟩
    rintro z ⟨Z,P⟩;have V:0<(z/2).im:=by rw[homogeneous_half_im];linarith
    have X:=U (z/2) ⟨V,(homogeneous_mode_root V.le μ κ).mpr (by convert P using 2 <;> ring)⟩
    linear_combination 2*X
  · rintro ⟨z,⟨Z,F⟩,U⟩;have V:0<(z/2).im:=by rw[homogeneous_half_im];linarith
    refine ⟨z/2,⟨V,(homogeneous_mode_root V.le μ κ).mpr (by convert F using 2 <;> ring)⟩,?_⟩
    rintro w ⟨W,F⟩;have P:=U (2*w) ⟨by rw[homogeneous_double_im];linarith,(homogeneous_mode_root W.le μ κ).mp F⟩;linear_combination P/2
theorem homogeneous_pole {μ κ:ℝ}{w:ℂ}(W:0<w.im)(H:homogeneousScheme μ w=(κ:ℂ)):
    meromorphicOrderAt (homogeneousMixed κ μ) w= -1:=by
  let d:=fun z:ℂ=>2*z
  have E:homogeneousMixed κ μ=ᶠ[𝓝 w] bfMixed 0 (κ-Real.log 2) μ ∘ d:=by
    filter_upwards[Complex.continuous_im.continuousAt.tendsto.eventually_const_lt W] with z Q
    unfold homogeneousMixed bfMixed d;rw[Function.comp_apply,homogeneous_dilation Q.le,Complex.ofReal_sub];congr 1;ring
  have A:AnalyticAt ℂ d w:=analyticAt_const.mul analyticAt_id
  have B:deriv d w≠0:=by unfold d;rw[deriv_const_mul_field];simp
  rw[meromorphicOrderAt_congr (E.filter_mono nhdsWithin_le_nhds),meromorphicOrderAt_comp_of_deriv_ne_zero A B]
  apply bf_pole_order (k:=0) (μ:=μ) (κ:=κ-Real.log 2) (by change 0<(2*w).im;rw[homogeneous_double_im];linarith) ((homogeneous_mode_root W.le μ κ).mp H)
/-- Raw existence criterion as well as unique simple pole; the negation of
an ExistsUnique alone would not exclude several unstable poles. -/
theorem homogeneous_sharp {μ κ:ℝ}(M:0<μ):
    (∃w:ℂ,0<w.im ∧ homogeneousScheme μ w=(κ:ℂ)) ↔ (1/8:ℝ)<bfScale μ κ:=by
  rw[←homogeneous_instability M];constructor
  · rintro ⟨w,W,H⟩;refine ⟨w,⟨W,H⟩,?_⟩;rintro v ⟨V,J⟩
    have E:=bf_univalent 0 μ (show 0<(2*v).im by rw[homogeneous_double_im];linarith) (show 0<(2*w).im by rw[homogeneous_double_im];linarith) (((homogeneous_mode_root V.le μ κ).mp J).trans ((homogeneous_mode_root W.le μ κ).mp H).symm)
    linear_combination E/2
  · exact ExistsUnique.exists
#print axioms homogeneous_sharp
#print axioms homogeneous_pole
end
end AdS4CFT3.Scalar.Thermal
