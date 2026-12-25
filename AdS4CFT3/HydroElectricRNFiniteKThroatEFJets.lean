import AdS4CFT3.HydroElectricRNFiniteKThroatHypergeomWave
/-!
# Smooth EF amplitude of the actual hypergeometric throat solution

The optical factor is removed before comparing RN and AdS₂. Its
EF amplitude and first two radial derivatives are genuine continuous
functions on every finite closed horizon slab, including R=0.
The Gauss equation becomes the exact regular EF throat equation.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
open ThroatHypergeom

def pref (d x:ℝ):ℂ:=Complex.exp ((d:ℂ)*(Real.log (1-x):ℂ))
def logD (d x:ℝ):ℂ:=-(d:ℂ)/(1-(x:ℂ))
def logDD (d x:ℝ):ℂ:=-(d:ℂ)/(1-(x:ℂ))^2
def localEF (d:ℝ) (μ:ℂ) (x:ℝ):ℂ:=pref d x*series d μ 0 x
def localEFp (d:ℝ) (μ:ℂ) (x:ℝ):ℂ:=
  pref d x*(series d μ 1 x+logD d x*series d μ 0 x)
def localEFpp (d:ℝ) (μ:ℂ) (x:ℝ):ℂ:=
  pref d x*(series d μ 2 x+2*logD d x*series d μ 1 x+
    (logD d x^2+logDD d x)*series d μ 0 x)

lemma prefD (d:ℝ) {x:ℝ} (X:|x|<1):
    HasDerivAt (pref d) (pref d x*logD d x) x:=by
  have h:1-x≠0:=sub_ne_zero.mpr (abs_lt.mp X).2.ne'
  apply (((((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).log h).ofReal_comp.const_mul (d:ℂ)).cexp).congr_deriv
  unfold pref logD
  push_cast
  ring

lemma log_derivative (d:ℝ) {x:ℝ} (X:|x|<1):
    HasDerivAt (logD d) (logDD d x) x:=by
  have h:1-(x:ℂ)≠0:=by rw [←ofReal_one,←ofReal_sub];exact ofReal_ne_zero.mpr (sub_ne_zero.mpr (abs_lt.mp X).2.ne')
  apply ((hasDerivAt_const x (-(d:ℂ))).fun_div ((hasDerivAt_const x (1:ℂ)).fun_sub
    Complex.ofRealCLM.hasDerivAt) h).congr_deriv
  unfold logDD
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one]
  field_simp [h] <;>ring

lemma local_regular_jet (d:ℝ) {μ:ℂ} (M:0≤μ.re) {x:ℝ} (X:|x|<1):
    HasDerivAt (localEF d μ) (localEFp d μ x) x ∧
    HasDerivAt (localEFp d μ) (localEFpp d μ x) x:=by
  constructor
  · apply ((prefD d X).fun_mul (actual_series_derivative d M 0 X)).congr_deriv
    unfold localEFp;ring
  · apply ((prefD d X).fun_mul ((actual_series_derivative d M 1 X).fun_add
      ((log_derivative d X).fun_mul (actual_series_derivative d M 0 X)))).congr_deriv
    unfold localEFpp
    ring

lemma local_EF_equation (d:ℝ) {μ:ℂ} (M:0≤μ.re) {x:ℝ} (X:|x|<1):
    (1-(x:ℂ))^2*((x:ℂ)*localEFpp d μ x+(1+μ)*localEFp d μ x)-
      (localMass d:ℂ)*localEF d μ x=0:=by
  have h:1-(x:ℂ)≠0:=by rw [←ofReal_one,←ofReal_sub];exact ofReal_ne_zero.mpr (sub_ne_zero.mpr (abs_lt.mp X).2.ne')
  have Gauss:=actual_gauss_equation d M X
  unfold localEFpp localEFp localEF logD logDD localMass
  push_cast
  field_simp [h]
  linear_combination (norm:=ring) pref d x*(1-(x:ℂ))*Gauss

def coordP (κ R:ℝ):ℝ:=6*κ/(κ+6*R)^2
def coordPP (κ R:ℝ):ℝ:= -72*κ/(κ+6*R)^3
def refY (κ d:ℝ) (s:ℂ) (R:ℝ):ℂ:=localEF d (μT κ s) (tipCoord κ R)
def refD (κ d:ℝ) (s:ℂ) (R:ℝ):ℂ:= (coordP κ R:ℂ)*localEFp d (μT κ s) (tipCoord κ R)
def refDD (κ d:ℝ) (s:ℂ) (R:ℝ):ℂ:=
  (coordPP κ R:ℂ)*localEFp d (μT κ s) (tipCoord κ R)+
    (coordP κ R:ℂ)^2*localEFpp d (μT κ s) (tipCoord κ R)

lemma coord_nonneg_abs {κ R:ℝ} (K:0<κ) (H:0≤R):|tipCoord κ R|<1:=by
  have p:0≤tipCoord κ R:=by unfold tipCoord;positivity
  rw [abs_of_nonneg p]
  unfold tipCoord
  exact (div_lt_one (by positivity)).mpr (by linarith)

lemma coord_derivatives {κ R:ℝ} (K:0<κ) (H:0≤R):
    HasDerivAt (tipCoord κ) (coordP κ R) R ∧
      HasDerivAt (coordP κ) (coordPP κ R) R:=by
  have z:κ+6*R≠0:=by positivity
  have D:=((hasDerivAt_id' R).const_mul 6).const_add κ
  constructor
  · apply (((hasDerivAt_id' R).const_mul 6).fun_div D z).congr_deriv
    unfold coordP
    field_simp [z] <;>ring
  · apply ((hasDerivAt_const R (6*κ)).fun_div (D.fun_pow 2) (pow_ne_zero 2 z)).congr_deriv
    unfold coordPP
    field_simp [z] <;>ring

lemma ref_jets {κ R:ℝ} (K:0<κ) (H:0≤R) (d:ℝ) {s:ℂ} (S:0≤s.re):
    HasDerivAt (refY κ d s) (refD κ d s R) R ∧
    HasDerivAt (refD κ d s) (refDD κ d s R) R:=by
  have j:=local_regular_jet d (μT_causal K S) (coord_nonneg_abs K H)
  have D:=coord_derivatives K H
  constructor
  · apply (j.1.scomp R D.1).congr_deriv
    unfold refD;rw [Complex.real_smul]
  · apply (D.2.ofReal_comp.fun_mul (j.2.scomp R D.1)).congr_deriv
    unfold refDD;rw [Complex.real_smul];simp only [Function.comp_apply];ring

lemma ref_tip (κ d:ℝ) (s:ℂ):refY κ d s 0=1:=by
  simp [refY,tipCoord,localEF,pref,hypergeom_tip]

lemma ref_smooth {κ:ℝ} (K:0<κ) (d:ℝ) {s:ℂ} (S:0≤s.re) (T:ℝ):
    ContinuousOn (refY κ d s) (Icc 0 T) ∧
    ContinuousOn (refD κ d s) (Icc 0 T) ∧ ContinuousOn (refDD κ d s) (Icc 0 T):=by
  refine ⟨fun r R=>(ref_jets K R.1 d S).1.continuousAt.continuousWithinAt,
    fun r R=>(ref_jets K R.1 d S).2.continuousAt.continuousWithinAt,?_⟩
  intro r R
  have C:ContinuousAt (tipCoord κ) r:=(coord_derivatives K R.1).1.continuousAt
  have P:ContinuousAt (coordPP κ) r:=by
    have z:κ+6*r≠0:=by positivity [R.1]
    have zz:=pow_ne_zero 3 z
    unfold coordPP;fun_prop
  have Q:ContinuousAt (coordP κ) r:=(coord_derivatives K R.1).2.continuousAt
  have X:=coord_nonneg_abs K R.1
  have m:=μT_causal K S
  have A:ContinuousAt (localEFp d (μT κ s)) (tipCoord κ r):=(local_regular_jet d m X).2.continuousAt
  have B:ContinuousAt (localEFpp d (μT κ s)) (tipCoord κ r):=by
    have P:ContinuousAt (pref d) (tipCoord κ r):=(prefD d X).continuousAt
    have L:ContinuousAt (logD d) (tipCoord κ r):=(log_derivative d X).continuousAt
    have J:ContinuousAt (logDD d) (tipCoord κ r):=by
      unfold logDD
      have z:1-(tipCoord κ r:ℂ)≠0:=by rw [←ofReal_one,←ofReal_sub];exact ofReal_ne_zero.mpr (sub_ne_zero.mpr (abs_lt.mp X).2.ne')
      fun_prop (disch:=positivity)
    unfold localEFpp
    exact P.mul (((actual_series_derivative d m 2 X).continuousAt.add
      ((L.const_mul 2).mul (actual_series_derivative d m 1 X).continuousAt)).add
      ((L.pow 2 |>.add J).mul (actual_series_derivative d m 0 X).continuousAt))
  exact ((P.ofReal.mul (A.comp C)).add ((Q.ofReal.pow 2).mul (B.comp C))).continuousWithinAt

theorem exact_reference_EF {κ R:ℝ} (K:0<κ) (H:0≤R) (d:ℝ) {s:ℂ} (S:0≤s.re):
    (F2 κ R:ℂ)*refDD κ d s R+((F2p κ R:ℂ)+2*s)*refD κ d s R-
      6*(localMass d:ℂ)*refY κ d s R=0:=by
  have G:=local_EF_equation d (μT_causal K S) (coord_nonneg_abs K H)
  have z:(κ:ℂ)+6*(R:ℂ)≠0:=by rw [←ofReal_ofNat,←ofReal_mul,←ofReal_add];exact ofReal_ne_zero.mpr (by positivity:κ+6*R≠0)
  have k:(κ:ℂ)≠0:=ofReal_ne_zero.mpr K.ne'
  unfold refD refY refDD F2 F2p coordP coordPP
  generalize h:tipCoord κ R=x at *
  have e:(x:ℂ)=6*(R:ℂ)/((κ:ℂ)+6*(R:ℂ)):=by rw [←h,tipCoord];push_cast;ring
  unfold μT at G ⊢
  -- Preserve the actual hypergeometric jets; only their arguments are rewritten.
  generalize l:localEF d (2*s/(κ:ℂ)) x=y at *
  generalize m:localEFp d (2*s/(κ:ℂ)) x=v at *
  generalize n:localEFpp d (2*s/(κ:ℂ)) x=w at *
  rw [e] at G
  push_cast
  field_simp [z,k] at G ⊢
  apply (mul_left_cancel₀ k)
  linear_combination (norm:=ring) 6*G

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
