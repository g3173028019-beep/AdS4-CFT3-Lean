import AdS4CFT3.TwistedABJMActualSplitDiagonalHandleWall
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-!
# Smooth exact selector of the actual diagonal wall residue

A simple wall has multiplicity one in the residual double
Jacobian/chiral logarithm, a collapsed doublet has multiplicity
zero. Let U=sin(a)-sin(v), L=sin(b)+sin(v), Q=U+L. Then
χ=(m_b U-m_a L)/Q. Exactly,

 log doubleResidue + χ R =
 log(16 Q²)+log F(v) -(m_a+m_b)/Q (U log U+L log L),

where F is respectively cos² v, 1+sin v, 1-sin v, or 1.
The right hand side extends continuously to the actual two
walls (x log x=0 at zero). Thus the full original diagonal wall
contribution can be replaced by one signed *actual* real force
row, with only O(N) error, even at collapsed complementary pairs.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set

def actualSplitSimpleWall(a:ℝ):ℝ:=if a=Real.pi/2 then 0 else 1

def actualSplitHandleSelector(a b v:ℝ):ℝ:=
  (actualSplitSimpleWall b*(Real.sin a-Real.sin v)-
    actualSplitSimpleWall a*(Real.sin b+Real.sin v))/(Real.sin a+Real.sin b)

def actualSplitWallCosFactor(a b v:ℝ):ℝ:=
  if a=Real.pi/2 then
    if b=Real.pi/2 then 1 else 1+Real.sin v
  else
    if b=Real.pi/2 then 1-Real.sin v else Real.cos v^2

def actualSplitWallEntropyResidual(a b v:ℝ):ℝ:=
  let U:=Real.sin a-Real.sin v
  let L:=Real.sin b+Real.sin v
  let Q:=Real.sin a+Real.sin b
  Real.log (16*Q^2)+Real.log (actualSplitWallCosFactor a b v)-
    (actualSplitSimpleWall a+actualSplitSimpleWall b)/Q*
      (U*Real.log U+L*Real.log L)

theorem actual_split_wall_cos_factor_pos(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (v:ℝ)(V:v∈Icc (-b) a):0<actualSplitWallCosFactor a b v:=by
  unfold actualSplitWallCosFactor
  by_cases A:a=Real.pi/2 <;> by_cases B:b=Real.pi/2
  · simp [A,B]
  · simp only [A,if_true,B,if_false]
    have LT:-(Real.pi/2)< -b:=by linarith [lt_of_le_of_ne P.2.2.2 B]
    have LV:-(Real.pi/2)<v:=LT.trans_le V.1
    have UV:v≤Real.pi/2:=V.2.trans P.2.1
    have Z:=Real.sin_lt_sin_of_lt_of_le_pi_div_two (x:= -(Real.pi/2)) (y:=v) le_rfl UV LV
    rw [Real.sin_neg,Real.sin_pi_div_two] at Z
    linarith
  · simp only [A,if_false,B,if_true]
    have LV:-(Real.pi/2)≤v:=by linarith [V.1,P.2.2.2]
    have UV:v<Real.pi/2:=V.2.trans_lt (lt_of_le_of_ne P.2.1 A)
    have Z:=Real.sin_lt_sin_of_lt_of_le_pi_div_two (x:=v) (y:=Real.pi/2) LV le_rfl UV
    rw [Real.sin_pi_div_two] at Z
    linarith
  · simp only [A,B,if_false]
    have LV:-(Real.pi/2)<v:=by linarith [V.1,lt_of_le_of_ne P.2.2.2 B]
    have UV:v<Real.pi/2:=V.2.trans_lt (lt_of_le_of_ne P.2.1 A)
    exact pow_pos (Real.cos_pos_of_mem_Ioo ⟨LV,UV⟩) _

theorem actual_split_wall_cos_factor_continuous(a b:ℝ):
    Continuous (actualSplitWallCosFactor a b):=by
  change Continuous (fun v:ℝ=>actualSplitWallCosFactor a b v)
  by_cases A:a=Real.pi/2 <;>by_cases B:b=Real.pi/2
  all_goals simp only [actualSplitWallCosFactor,A,B,if_true,if_false] <;>fun_prop

theorem actual_split_wall_entropy_residual_continuous(a b:ℝ)
    (P:actualSplitNaturalParameters a b):
    ContinuousOn (actualSplitWallEntropyResidual a b) (Icc (-b) a):=by
  have U:Continuous (fun v:ℝ=>Real.sin a-Real.sin v):=continuous_const.sub Real.continuous_sin
  have L:Continuous (fun v:ℝ=>Real.sin b+Real.sin v):=continuous_const.add Real.continuous_sin
  have H:ContinuousOn (fun v:ℝ=>Real.log (actualSplitWallCosFactor a b v)) (Icc (-b) a):=
    (actual_split_wall_cos_factor_continuous a b).continuousOn.log
      (fun v V=>(actual_split_wall_cos_factor_pos a b P v V).ne')
  unfold actualSplitWallEntropyResidual
  exact (continuousOn_const.add H).sub (continuousOn_const.mul
    ((Real.continuous_mul_log.comp U).continuousOn.add (Real.continuous_mul_log.comp L).continuousOn))

theorem actual_split_wall_log_selector_exact(a b v:ℝ)(P:actualSplitNaturalParameters a b)
    (V:v∈actualSplitAllowedAngles a b):
    Real.log (actualSplitDoubleWallResidue a b v)+
      actualSplitHandleSelector a b v*actualSplitRealMatter a b 0 v=
      actualSplitWallEntropyResidual a b v:=by
  let U:=Real.sin a-Real.sin v
  let L:=Real.sin b+Real.sin v
  let Q:=Real.sin a+Real.sin b
  let m:=actualSplitSimpleWall a
  let n:=actualSplitSimpleWall b
  let F:=actualSplitWallCosFactor a b v
  have H:=actual_split_natural_trig a b P (actualFixedAngleLogPoint v 0)
    ((actual_split_allowed_angle_strip a b 0 v).mpr V)
  have SI:(actualFixedAngleLogPoint v 0).im=v:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [SI] at H
  have U0:0<U:=by dsimp [U];linarith [H.2.2]
  have L0:0<L:=by dsimp [L];linarith [H.2.1]
  have F0:0<F:=actual_split_wall_cos_factor_pos a b P v ⟨V.1.le,V.2.le⟩
  have EQ:U+L=Q:=by dsimp [U,L,Q];ring
  have Q0:0<Q:=EQ ▸ add_pos U0 L0
  have R:actualSplitRealMatter a b 0 v=Real.log L-Real.log U:=by
    rw [actual_split_natural_self_real_formula a b P v V]
    exact Real.log_div L0.ne' U0.ne'
  have D:Real.log (actualSplitDoubleWallResidue a b v)=
      Real.log (16*Q^2)+Real.log F-m*Real.log U-n*Real.log L:=by
    unfold actualSplitDoubleWallResidue
    rw [actual_split_diagonal_double_residue a b v P V]
    change Real.log (16*Q^2*Real.cos v^2/(U*L))=_
    have Z0:0<16*Q^2:=mul_pos (by norm_num) (pow_pos Q0 _)
    by_cases A:a=Real.pi/2 <;>by_cases B:b=Real.pi/2
    · have U1:U=1-Real.sin v:=by simp [U,A]
      have L1:L=1+Real.sin v:=by simp [L,B]
      have C:Real.cos v^2=U*L:=by rw [U1,L1];nlinarith [Real.sin_sq_add_cos_sq v]
      rw [C,show 16*Q^2*(U*L)/(U*L)=16*Q^2 by field_simp [U0.ne',L0.ne']]
      simp [F,m,n,actualSplitWallCosFactor,actualSplitSimpleWall,A,B]
    · have U1:U=1-Real.sin v:=by simp [U,A]
      have F1:F=1+Real.sin v:=by simp [F,actualSplitWallCosFactor,A,B]
      have C:Real.cos v^2=U*F:=by rw [U1,F1];nlinarith [Real.sin_sq_add_cos_sq v]
      rw [C,show 16*Q^2*(U*F)/(U*L)=16*Q^2*F/L by field_simp [U0.ne',L0.ne'],
        Real.log_div (mul_pos Z0 F0).ne' L0.ne',Real.log_mul Z0.ne' F0.ne']
      simp [m,n,actualSplitSimpleWall,A,B]
    · have L1:L=1+Real.sin v:=by simp [L,B]
      have F1:F=1-Real.sin v:=by simp [F,actualSplitWallCosFactor,A,B]
      have C:Real.cos v^2=L*F:=by rw [L1,F1];nlinarith [Real.sin_sq_add_cos_sq v]
      rw [C,show 16*Q^2*(L*F)/(U*L)=16*Q^2*F/U by field_simp [U0.ne',L0.ne'],
        Real.log_div (mul_pos Z0 F0).ne' U0.ne',Real.log_mul Z0.ne' F0.ne']
      simp [m,n,actualSplitSimpleWall,A,B]
    · have F1:F=Real.cos v^2:=by simp [F,actualSplitWallCosFactor,A,B]
      rw [←F1,Real.log_div (mul_pos Z0 F0).ne' (mul_pos U0 L0).ne',
        Real.log_mul Z0.ne' F0.ne',Real.log_mul U0.ne' L0.ne']
      simp [m,n,actualSplitSimpleWall,A,B]
      ring
  rw [D,R]
  change Real.log (16*Q^2)+Real.log F-m*Real.log U-n*Real.log L+
    ((n*U-m*L)/Q)*(Real.log L-Real.log U)=
      Real.log (16*Q^2)+Real.log F-(m+n)/Q*(U*Real.log U+L*Real.log L)
  rw [←EQ]
  field_simp [(add_pos U0 L0).ne'] <;> ring

theorem actual_split_wall_log_selector_bounded(a b:ℝ)(P:actualSplitNaturalParameters a b):
    ∃C:ℝ,0≤C∧∀v∈actualSplitAllowedAngles a b,
      |Real.log (actualSplitDoubleWallResidue a b v)+
        actualSplitHandleSelector a b v*actualSplitRealMatter a b 0 v|≤C:=by
  have H:ContinuousOn (fun v=>|actualSplitWallEntropyResidual a b v|) (Icc (-b) a):=
    (actual_split_wall_entropy_residual_continuous a b P).abs
  obtain ⟨u,U,UM⟩:=isCompact_Icc.exists_isMaxOn
    (show (Icc (-b) a).Nonempty from ⟨0,by simp [P.1.le,P.2.2.1.le]⟩) H
  refine ⟨_,abs_nonneg (actualSplitWallEntropyResidual a b u),?_⟩
  intro v V
  rw [actual_split_wall_log_selector_exact a b v P V]
  exact UM ⟨V.1.le,V.2.le⟩

#print axioms actual_split_wall_log_selector_exact
#print axioms actual_split_wall_log_selector_bounded
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
