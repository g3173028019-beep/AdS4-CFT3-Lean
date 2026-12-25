import AdS4CFT3.ThermalHairSchwarzBFThroatWindow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The negative shell form is the original radial BF quadratic energy

Express the logarithmic bump as an ordinary function of the physical
areal radius. Its derivative and both endpoint derivatives are proved
directly, including the r-dependent Hardy weight. Substitution gives
equality between its canonical radial quadratic energy and the shell
integral, with the physical Jacobian Lx. The displayed trial can be
joined to zero on either side with matching zero first jets.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Throat
open Set Filter Real MeasureTheory
open scoped Topology Interval

def logTime (e q L r : ℝ):=(Real.log (r-e)-Real.log (q^2))/L
def bump (e q L r : ℝ):=g (logTime e q L r)/Real.sqrt (r-e)
def bumpSlope (e q L r : ℝ):=(gp (logTime e q L r)/L-g (logTime e q L r)/2)/((r-e)*Real.sqrt (r-e))
def canonical (R lam r Y DY : ℝ):=f R r/r*DY^2+shellPotential R lam r*Y^2
def energyIntegrand (R lam e q L r : ℝ):=canonical R lam r (bump e q L r) (bumpSlope e q L r)
def energy (R lam e q L : ℝ):=∫r in radialPoint e q L 0..radialPoint e q L 1,energyIntegrand R lam e q L r

theorem coordinate_inverse {q L : ℝ} (qn : q≠0) (ln : L≠0) (e s : ℝ) :
    logTime e q L (radialPoint e q L s)=s :=by
  dsimp [logTime,radialPoint,scale]
  rw [add_sub_cancel_left,Real.log_mul (pow_ne_zero 2 qn) (Real.exp_pos _).ne',Real.log_exp]
  field_simp [ln] <;> ring

theorem radial_jet (e q L s : ℝ) : HasDerivAt (radialPoint e q L) (L*scale q L s) s :=by
  have j:=((hasDerivAt_id' s).const_mul L).exp
  apply ((j.const_mul (q^2)).const_add e).congr_deriv
  dsimp [scale];ring

theorem bump_jet {e r : ℝ} (er : e<r) (q L : ℝ) :
    HasDerivAt (bump e q L) (bumpSlope e q L r) r :=by
  let x:=r-e;have xp:0<x:=sub_pos.mpr er;have sqp:0<sqrt x:=Real.sqrt_pos.mpr xp
  let t:=logTime e q L r
  have d:HasDerivAt (fun v : ℝ=>v-e) 1 r:=(hasDerivAt_id' r).sub_const e
  have h:HasDerivAt (logTime e q L) ((1/x)/L) r:=by
    apply ((((Real.hasDerivAt_log xp.ne').comp r d).sub_const (Real.log (q^2))).div_const L).congr_deriv
    ring
  have k:HasDerivAt (fun v : ℝ=>sqrt (v-e)) (1/(2*sqrt x)) r:=by
    apply ((Real.hasDerivAt_sqrt xp.ne').comp r d).congr_deriv;ring
  apply (((trial_jet t).comp r h).fun_div k sqp.ne').congr_deriv
  change (gp t*((1/x)/L)*sqrt x-g t*(1/(2*sqrt x)))/(sqrt x)^2=(gp t/L-g t/2)/(x*sqrt x)
  rw [Real.sq_sqrt xp.le];field_simp [xp.ne',sqp.ne'] <;> rw [Real.sq_sqrt xp.le] <;> ring

theorem profile_endpoints {q L : ℝ} (qn : q≠0) (ln : L≠0) (e : ℝ) :
    bump e q L (radialPoint e q L 0)=0 ∧ bumpSlope e q L (radialPoint e q L 0)=0 ∧
    bump e q L (radialPoint e q L 1)=0 ∧ bumpSlope e q L (radialPoint e q L 1)=0 :=by
  simp [bump,bumpSlope,coordinate_inverse qn ln,g,gp]

theorem pullback_density {e q L : ℝ} (ep : 0<e) (qn : q≠0) (ln : L≠0) (R lam s : ℝ) :
    energyIntegrand R lam e q L (radialPoint e q L s)*(L*scale q L s)=actionCut R e lam q L s :=by
  let r:=radialPoint e q L s;let x:=scale q L s
  have rp:0<r:=radial_pos ep _ _ _;have xp:0<x:=scale_pos qn _ _
  have sqp:0<sqrt x:=Real.sqrt_pos.mpr xp
  have hx:r-e=x:=by dsimp [r,x,radialPoint];ring
  dsimp only [energyIntegrand,canonical,bump,bumpSlope,actionCut,flat]
  rw [coordinate_inverse qn ln]
  change (f R r/r*((gp s/L-g s/2)/((r-e)*sqrt (r-e)))^2+shellPotential R lam r*(g s/sqrt (r-e))^2)*(L*x)=_
  rw [hx]
  change _=L*(f R r/(r*x^2)*(gp s/L-g s/2)^2+shellPotential R lam r*(g s)^2)
  simp only [div_pow,mul_pow,Real.sq_sqrt xp.le]
  field_simp [rp.ne',xp.ne',ln] <;> ring

theorem true_radial_action {e q L : ℝ} (ep : 0<e) (qn : q≠0) (ln : L≠0) (R lam : ℝ) :
    energy R lam e q L=action R e lam q L :=by
  have d (s : ℝ) (_ : s∈uIcc (0:ℝ) 1) :=radial_jet e q L s
  have c:Continuous (fun s=>L*scale q L s):=by unfold scale;fun_prop
  have g:ContinuousOn (energyIntegrand R lam e q L) ((radialPoint e q L) '' (uIcc 0 1)):=by
    rintro r ⟨s,hs,rfl⟩
    have rp:=radial_pos ep q L s
    have ex:0<radialPoint e q L s-e:=by simpa [radialPoint] using scale_pos qn L s
    have n:=Real.sqrt_pos.mpr ex
    apply ContinuousAt.continuousWithinAt
    let r:=radialPoint e q L s
    have id:ContinuousAt (id:ℝ→ℝ) r:=continuousAt_id
    have x:ContinuousAt (fun v : ℝ=>v-e) r:=id.sub continuousAt_const
    have y:ContinuousAt (fun v : ℝ=>sqrt (v-e)) r:=x.sqrt
    have t:ContinuousAt (logTime e q L) r:=((x.log ex.ne').sub continuousAt_const).div_const L
    have U:ContinuousAt (fun v : ℝ=>Throat.g (logTime e q L v)) r:=(trial_jet _).continuousAt.comp t
    have Q:Continuous gp:=by unfold gp;fun_prop
    have V:ContinuousAt (fun v : ℝ=>gp (logTime e q L v)) r:=Q.continuousAt.comp t
    have F:ContinuousAt (f R) r:=((id.pow 2).sub continuousAt_const).sub (continuousAt_const.div id rp.ne')
    have S:ContinuousAt (shellPotential R lam) r:=
      (((continuousAt_const.add continuousAt_const).add
        (continuousAt_const.div (continuousAt_const.mul id) (mul_ne_zero (by norm_num : (4:ℝ)≠0) rp.ne')))).div (id.pow 3) (pow_ne_zero 3 rp.ne')
    exact ((F.div id rp.ne').mul ((((V.div_const L).sub (U.div_const 2)).div (x.mul y) (mul_ne_zero ex.ne' n.ne')).pow 2)).add
      (S.mul ((U.div y n.ne').pow 2))
  have j:=intervalIntegral.integral_comp_mul_deriv' d c.continuousOn g
  unfold energy action;rw [←j]
  exact intervalIntegral.integral_congr (fun s _=>pullback_density ep qn ln R lam s)

theorem negative_canonical_near_extremal {e lam : ℝ} (ep : 0<e) (crit : 3*e^2=1) (soft : lam<1/2) :
    ∃q L : ℝ,0<q ∧ 0<L ∧ energy e lam e q L<0 ∧ ∀ᶠ R in 𝓝[>]e,
      1<3*R^2 ∧ energy R lam e q L<0 ∧ ∀s∈Icc (0:ℝ) 1,R<radialPoint e q L s :=by
  obtain ⟨L,q,lp,qp,J,H⟩:=negative_exterior_window ep crit soft
  refine ⟨q,L,qp,lp,(true_radial_action ep qp.ne' lp.ne' e lam).trans_lt J,?_⟩
  filter_upwards [H] with R h
  exact ⟨h.1,(true_radial_action ep qp.ne' lp.ne' R lam).trans_lt h.2.1,h.2.2⟩

#print axioms true_radial_action
#print axioms negative_canonical_near_extremal
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Throat
