import AdS4CFT3.EinsteinCornerSharpBridge
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The sharp AdS₄ corner measures the very same width integral as the strip

This is a true change of variables on the open interval; neither end
is treated as a fake smooth turning point. The resulting integral of
t²/√(1−t⁴) is the strip widthConstant in the archived calibration/
Gamma dictionary. There is no normalization borrowed from numerics.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

def stripChart (t : ℝ) := sqrt (1-t^2)/t
def stripJac (t : ℝ) := -1/(t^2*sqrt (1-t^2))

theorem strip_gap {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : 0<1-t^2 := by
  nlinarith only [mul_pos (sub_pos.mpr T.2) (show 0<1+t by linarith only [T.1])]

theorem chart_side {t : ℝ} (T : t∈Ioo (0:ℝ) 1) :
    0<stripChart t ∧ side (stripChart t)*t^2=1 := by
  have g:=strip_gap T; have s:=sqrt_pos.mpr g
  refine ⟨div_pos s T.1,?_⟩
  unfold side stripChart; rw [div_pow,sq_sqrt g.le]; field_simp [T.1.ne'] <;> ring

theorem chart_jet {t : ℝ} (T : t∈Ioo (0:ℝ) 1) :
    HasDerivAt stripChart (stripJac t) t := by
  have g:=strip_gap T
  have A:=(((hasDerivAt_id' t).fun_pow 2).const_sub 1).sqrt g.ne'
  apply (A.fun_div (hasDerivAt_id' t) T.1.ne').congr_deriv
  unfold stripJac; field_simp [T.1.ne',(sqrt_pos.mpr g).ne']
  norm_num1
  nlinarith only [sq_sqrt g.le]

theorem chart_bijective : InjOn stripChart (Ioo (0:ℝ) 1) ∧
    stripChart '' Ioo (0:ℝ) 1=Ioi (0:ℝ) := by
  constructor
  · intro t T u U E
    have h:=(chart_side T).2; rw [E,←(chart_side U).2] at h
    exact (sq_eq_sq₀ T.1.le U.1.le).mp (mul_left_cancel₀ (side_pos _).ne' h)
  · ext x; constructor
    · rintro ⟨t,T,rfl⟩; exact (chart_side T).1
    · intro X; have xp : 0<x:=X
      let t:=1/sqrt (side x)
      have a:=side_pos x; have p : 0<t := one_div_pos.mpr (sqrt_pos.mpr a)
      have lt : t<1 := by
        apply (div_lt_one (sqrt_pos.mpr a)).mpr; apply (lt_sqrt zero_le_one).mpr
        unfold side; nlinarith only [sq_pos_of_pos xp]
      have T : t∈Ioo (0:ℝ) 1 := ⟨p,lt⟩
      have d : side x*t^2=1 := by unfold t; rw [div_pow,sq_sqrt a.le]; field_simp [a.ne']
      refine ⟨t,T,(sq_eq_sq₀ (chart_side T).1.le xp.le).mp ?_⟩
      have E : side (stripChart t)=side x := mul_right_cancel₀ (pow_ne_zero 2 p.ne') ((chart_side T).2.trans d.symm)
      unfold side at E; linarith only [E]

theorem strip_pullback {t : ℝ} (T : t∈Ioo (0:ℝ) 1) :
    |stripJac t| * sharpAngle 0 (stripChart t)=t^2/sqrt (1-t^4) := by
  let x:=stripChart t
  have a:=side_pos x; have g:=strip_gap T; have m:=sqrt_pos.mpr g
  have c : 0<1+t^2 := by positivity
  have W : 1/side x=t^2 := (div_eq_iff a.ne').mpr (by linarith only [(chart_side T).2])
  have E : boost x=sqrt (1+t^2) := by unfold boost; rw [W]
  have F : sqrt (1-t^4)=sqrt (1-t^2)*sqrt (1+t^2) := by
    rw [←sqrt_mul g.le,show (1-t^2)*(1+t^2)=1-t^4 by ring]
  rw [(zero_kernels _).2]; change |stripJac t| * (1/(side x^2*boost x))=_
  rw [E,F]; unfold stripJac; rw [abs_div,abs_neg,abs_one,abs_of_pos (mul_pos (sq_pos_of_pos T.1) m)]
  have V : side x*t^2=1 := (chart_side T).2
  have V2 := congrArg (fun z:ℝ=>z^2) V
  change (side x*t^2)^2=1^2 at V2
  field_simp [T.1.ne',m.ne',(sqrt_pos.mpr c).ne',a.ne']
  nlinarith only [V2]

theorem actual_strip_integral : widthMass=∫t in Ioo (0:ℝ) 1,t^2/sqrt (1-t^4) := by
  obtain ⟨inj,rng⟩:=chart_bijective
  have E:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun t T=>(chart_jet T).hasDerivWithinAt)
    inj (sharpAngle 0)
  rw [rng] at E
  unfold widthMass; refine E.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioo; intro t T
  exact strip_pullback T

theorem strip_normalized_sharp_corner (L G : ℝ) :
    Tendsto (fun h=>opening h⁻¹*coefficient L G h) (𝓝[>] (0:ℝ))
      (𝓝 (L^2/G*(∫t in Ioo (0:ℝ) 1,t^2/sqrt (1-t^4))^2)) := by
  simpa only [actual_strip_integral] using sharp_corner L G

#print axioms actual_strip_integral
#print axioms strip_normalized_sharp_corner
end AdS4CFT3.EinsteinCorner
