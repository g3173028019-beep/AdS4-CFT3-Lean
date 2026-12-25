import AdS4CFT3.ThermalHairSchwarzBFPositive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The extremal compact hyperbolic throat: a physical negative-action criterion

The positive-energy exterior criterion is sufficient, not necessary.
Here is the complementary mechanism in the light-harmonic sector.
For the actual vacuum metric at 3R²=1 the double-zero identity gives
f=(r−R)²(r+2R)/r and the zero-frequency BF quadratic form is
∫[(f/r)|u'|²+effective/r³ |u|²]dr.  On a logarithmic shell use
u=x^(-1/2)g(log(x/δ)/L), x=r−R. Shrinking the shell to the throat
gives a constant form; its exact Hardy shift is +1/4, leaving λ−1/2.
The trial is C¹ under zero extension since g and g' vanish at both ends.
This variational negative-direction theorem is not on its own a proof
of existence or completeness of quasinormal eigenfunctions.
Cf. Dias–Monteiro–Reall–Santos, arXiv:1007.3745, §3.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Throat
open Set Filter Real MeasureTheory
open scoped Topology Interval

def g (s : ℝ):=s^2*(1-s)^2
def gp (s : ℝ):=2*s*(1-s)*(1-2*s)
def massPrimitive (s : ℝ):=s^5/5-2*s^6/3+6*s^7/7-s^8/2+s^9/9
def gradPrimitive (s : ℝ):=4*s^3/3-6*s^4+52*s^5/5-8*s^6+16*s^7/7

theorem trial_jet (s : ℝ) : HasDerivAt g (gp s) s :=by
  unfold g;convert ((hasDerivAt_id' s).fun_pow 2).fun_mul
    (((hasDerivAt_const s (1:ℝ)).fun_sub (hasDerivAt_id' s)).fun_pow 2) using 1
  dsimp [gp];ring

theorem trial_ends : g 0=0 ∧ gp 0=0 ∧ g 1=0 ∧ gp 1=0 :=by norm_num [g,gp]

theorem mass_jet (s : ℝ) : HasDerivAt massPrimitive ((g s)^2) s :=by
  have h:=hasDerivAt_id' s;apply ((((((h.fun_pow 5).div_const 5).fun_sub (((h.fun_pow 6).const_mul 2).div_const 3)).fun_add
    (((h.fun_pow 7).const_mul 6).div_const 7)).fun_sub ((h.fun_pow 8).div_const 2)).fun_add ((h.fun_pow 9).div_const 9)).congr_deriv
  dsimp [g];ring

theorem grad_jet (s : ℝ) : HasDerivAt gradPrimitive ((gp s)^2) s :=by
  have h:=hasDerivAt_id' s;apply (((((((h.fun_pow 3).const_mul 4).div_const 3).fun_sub ((h.fun_pow 4).const_mul 6)).fun_add
    (((h.fun_pow 5).const_mul 52).div_const 5)).fun_sub ((h.fun_pow 6).const_mul 8)).fun_add (((h.fun_pow 7).const_mul 16).div_const 7)).congr_deriv
  dsimp [gp];ring

def flat (K B L s : ℝ):=L*(K*(gp s/L-g s/2)^2+B*(g s)^2)
def flatPrimitive (K B L s : ℝ):=K/L*gradPrimitive s-K*(g s)^2/2+L*(K/4+B)*massPrimitive s

theorem flat_jet {L : ℝ} (ln : L≠0) (K B s : ℝ) : HasDerivAt (flatPrimitive K B L) (flat K B L s) s :=by
  apply ((((grad_jet s).const_mul (K/L)).fun_sub (((trial_jet s).fun_pow 2).const_mul K |>.div_const 2)).fun_add
    ((mass_jet s).const_mul (L*(K/4+B)))).congr_deriv
  dsimp [flat];field_simp [ln] <;> ring

theorem exact_trial_action {L : ℝ} (ln : L≠0) (K B : ℝ) :
    (∫s in (0:ℝ)..1,flat K B L s)=K/L*(2/105)+L*(K/4+B)/630 :=by
  have c:Continuous (flat K B L):=by unfold flat g gp;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>flat_jet ln K B s) (c.intervalIntegrable 0 1)]
  norm_num [flatPrimitive,massPrimitive,gradPrimitive,g];ring

theorem extremal_speed {R r : ℝ} (crit : 3*R^2=1) (rn : r≠0) :
    f R r=(r-R)^2*(r+2*R)/r :=by
  rw [factor rn R];apply congrArg (fun t : ℝ=>t/r)
  linear_combination (norm:=ring) (r-R)*crit

theorem extremal_horizon_potential {R : ℝ} (rp : 0<R) (crit : 3*R^2=1) (lam : ℝ) :
    effective R lam R=lam-3/4 ∧ (R+2*R)/R^2=1/R^3 :=by
  constructor
  · dsimp [effective,mass];field_simp [rp.ne'];linear_combination (norm:=ring) 3*crit
  · field_simp [rp.ne'];linear_combination (norm:=ring) crit

theorem subBF_test {R lam : ℝ} (rp : 0<R) (soft : lam<1/2) :
    ∃L : ℝ,0<L ∧ (∫s in (0:ℝ)..1,flat (1/R^3) ((lam-3/4)/R^3) L s)<0 :=by
  let gap:=1/2-lam
  have e:0<gap:=sub_pos.mpr soft
  let m:=sqrt (12/gap);let L:=m+1
  have mm:0≤m:=sqrt_nonneg _
  have ms:m^2=12/gap:=Real.sq_sqrt (div_nonneg (by norm_num) e.le)
  have ml:0<L:=by dsimp [L];linarith
  have L2:m^2<L^2:=by dsimp [L];nlinarith
  have Z:12<gap*L^2:=by
    have h:=mul_lt_mul_of_pos_left L2 e;rw [ms] at h
    rwa [show gap*(12/gap)=12 by field_simp [e.ne'] ] at h
  refine ⟨L,ml,?_⟩
  rw [exact_trial_action ml.ne']
  have k:1/R^3/L*(2/105)+L*(1/R^3/4+(lam-3/4)/R^3)/630=(12-gap*L^2)/(630*R^3*L):=by
    dsimp [gap];field_simp [rp.ne',ml.ne'] <;> ring
  rw [k];exact div_neg_of_neg_of_pos (sub_neg.mpr Z) (by positivity)

#print axioms exact_trial_action
#print axioms subBF_test
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Throat
