import AdS4CFT3.HydroElectricRNFiniteKGlobalEF
import AdS4CFT3.HydroElectricRNFiniteKAdSTwoThroat
/-!
# The actual hot RN incoming field on scaled finite throat slabs

With x=ε R the actual globally selected RN horizon-normalized
solution is pulled back, with its actual slope multiplied by −ε.
The regular EF equation has lapse R Gε(R), not the singular
Schwarzschild coefficient 1/F. The exact scaled lapse and horizon
amplitude hold for both master roots and every causal frequency.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch

def scaledG (ε κ R:ℝ):ℝ:=
  κ+(6-3*ε*κ)*R+ε*(-8+3*ε*κ)*R^2+ε^2*(3-ε*κ)*R^3
def scaledGp (ε κ R:ℝ):ℝ:=
  (6-3*ε*κ)+2*ε*(-8+3*ε*κ)*R+3*ε^2*(3-ε*κ)*R^2

lemma scaled_factor (ε κ R:ℝ):
    throatMetric ε κ R=R*scaledG ε κ R ∧
      throatPrime ε κ R=scaledG ε κ R+R*scaledGp ε κ R:=by
  unfold throatMetric throatPrime scaledG scaledGp;constructor <;>ring

lemma scaled_positive {ε κ R:ℝ} (E:0<ε) (K:0<κ) (A:ε*κ≤3)
    (H:0≤R) (H1:ε*R≤1):
    κ/3≤scaledG ε κ R:=by
  have U:nearRadius ε R∈Icc 0 1:=by unfold nearRadius;constructor <;>nlinarith
  have a0:0≤nearCharge ε κ:=by unfold nearCharge;linarith
  have a3:nearCharge ε κ<3:=by unfold nearCharge;linarith [mul_pos E K]
  have gg:= (g_lower a0 a3 U).2
  have e:g (nearCharge ε κ) (nearRadius ε R)=ε*scaledG ε κ R:=by
    unfold g nearCharge nearRadius scaledG;ring
  unfold gmin at gg
  rw [e] at gg
  unfold nearCharge at gg
  apply (le_of_mul_le_mul_left _ E)
  nlinarith only [gg]

lemma a_nonneg {ε κ:ℝ} (A:ε*κ≤3):0≤nearCharge ε κ:=by unfold nearCharge;linarith
lemma a_hot {ε κ:ℝ} (E:0<ε) (K:0<κ):nearCharge ε κ<3:=by
  unfold nearCharge;linarith [mul_pos E K]
lemma s_causal {ε:ℝ} (E:0<ε) {s:ℂ} (S:0≤s.re):0≤((ε:ℂ)*s).re:=by
  simp [Complex.mul_re];positivity

def scaledY (ε κ K c:ℝ) (s:ℂ) (E:0<ε) (H:0<κ) (A:ε*κ≤3) (S:0≤s.re) (R:ℝ):ℂ:=
  incomingField (K:=K) (c:=c) (a_nonneg A) (a_hot E H) (s_causal E S) 1 (nearRadius ε R)
def scaledD (ε κ K c:ℝ) (s:ℂ) (E:0<ε) (H:0<κ) (A:ε*κ≤3) (S:0≤s.re) (R:ℝ):ℂ:=
  -(ε:ℂ)*incomingSlope (K:=K) (c:=c) (a_nonneg A) (a_hot E H) (s_causal E S) 1 (nearRadius ε R)

lemma scaled_tip {ε κ K c:ℝ} {s:ℂ} (E:0<ε) (H:0<κ) (A:ε*κ≤3) (S:0≤s.re):
    scaledY ε κ K c s E H A S 0=1:=by
  unfold scaledY nearRadius
  simp only [mul_zero,sub_zero]
  exact (incoming_spec (a_nonneg A) (a_hot E H) (s_causal E S) 1).2.1

lemma scaled_continuous {ε κ K c T:ℝ} {s:ℂ} (E:0<ε) (H:0<κ)
    (A:ε*κ≤3) (S:0≤s.re) (B:ε*T≤1):
    ContinuousOn (scaledY ε κ K c s E H A S) (Icc 0 T) ∧
    ContinuousOn (scaledD ε κ K c s E H A S) (Icc 0 T):=by
  have P:= (incoming_spec (K:=K) (c:=c) (a_nonneg A) (a_hot E H) (s_causal E S) 1).1
  have C:Continuous (nearRadius ε):=by unfold nearRadius;fun_prop
  have M:MapsTo (nearRadius ε) (Icc 0 T) (Icc 0 1):=by
    intro r R
    have hh:=mul_le_mul_of_nonneg_left R.2 E.le
    unfold nearRadius;constructor <;>nlinarith [mul_nonneg E.le R.1]
  exact ⟨P.fieldC.comp C.continuousOn M,continuousOn_const.mul (P.slopeC.comp C.continuousOn M)⟩

theorem scaled_actual_ODE {ε κ K c T R:ℝ} {s:ℂ} (E:0<ε) (H:0<κ)
    (A:ε*κ≤3) (S:0≤s.re) (B:ε*T≤1) (X:R∈Ioo 0 T):
    let Y:=scaledY ε κ K c s E H A S
    let D:=scaledD ε κ K c s E H A S
    HasDerivAt Y (D R) R ∧
      HasDerivAt D
        (((V (nearCharge ε κ) K c (nearRadius ε R):ℂ)*Y R-
          ((scaledG ε κ R+R*scaledGp ε κ R:ℝ)+2*s)*D R)/(R*scaledG ε κ R:ℝ)) R:=by
  dsimp only
  have p:= (incoming_spec (K:=K) (c:=c) (a_nonneg A) (a_hot E H) (s_causal E S) 1).1
  have U:nearRadius ε R∈Ioo 0 1:=by
    unfold nearRadius
    have lt:=mul_lt_mul_of_pos_left X.2 E
    constructor <;>nlinarith [mul_pos E X.1]
  obtain ⟨Z,fy,fd,eq⟩:=p.equation _ U
  have C:HasDerivAt (nearRadius ε) (-ε) R:=by
    unfold nearRadius
    exact ((hasDerivAt_const R (1:ℝ)).fun_sub ((hasDerivAt_id' R).const_mul ε)).congr_deriv (by ring)
  have f:=exact_scaled_lapse ε κ R
  have g:=scaled_factor ε κ R
  have ez:(ε:ℂ)≠0:=ofReal_ne_zero.mpr E.ne'
  have Rz:(R:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
  have gz:(scaledG ε κ R:ℂ)≠0:=ofReal_ne_zero.mpr ((div_pos H (by norm_num:0<(3:ℝ))).trans_le
    (scaled_positive E H A X.1.le (B.trans' (mul_le_mul_of_nonneg_left X.2.le E.le)))).ne'
  constructor
  · apply (fy.scomp R C).congr_deriv
    unfold scaledD;rw [Complex.real_smul];push_cast;ring
  · apply ((fd.scomp R C).const_mul (-(ε:ℂ))).congr_deriv
    unfold scaledD scaledY
    simp only [Complex.real_smul]
    rw [f.1, g.1] at eq
    have fpEq:fp (nearCharge ε κ) (nearRadius ε R)= -ε*(scaledG ε κ R+R*scaledGp ε κ R):=by
      linarith only [f.2,congrArg (fun z:ℝ=>ε*z) g.2]
    rw [fpEq] at eq
    push_cast at eq ⊢
    field_simp [ez,Rz,gz]
    linear_combination (norm:=ring) eq

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
