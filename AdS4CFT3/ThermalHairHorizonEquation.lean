import AdS4CFT3.ThermalHairTwoEnds
import AdS4CFT3.ThermalQuotientEinstein
import Mathlib.Analysis.Calculus.LHopital

/-!
# Horizon slope from the actual exterior Einstein–KG equations

The limits are all from r>R. We do not ask that any of the fields be
defined at r=R by a smooth extension. The mass constraint fixes F′ at
the horizon, and the divergence-form KG equation fixes F′ φ′=V′. The
second product identity is also valid at a degenerate horizon; no
division by the surface gravity is performed.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qBFHorizonMass (R : ℝ) : ℝ := (R^3-R)/2

def qBFHorizonGradient (γ R vh : ℝ) : ℝ := (3-2*γ*vh)*R-1/R

/-- If g and g′ have (respectively zero and finite) right limits,
read the first normal coefficient g/(r−R) without ever evaluating g(R). -/
lemma qBF_horizon_normal_slope {R c : ℝ} {g h : ℝ → ℝ}
    (K : ∀ r, R<r → HasDerivAt g (h r) r)
    (G : Tendsto g (𝓝[>]R) (𝓝 0)) (H : Tendsto h (𝓝[>]R) (𝓝 c)) :
    Tendsto (fun r => g r/(r-R)) (𝓝[>]R) (𝓝 c) := by
  have I : Tendsto id (𝓝[>]R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_right_on_Ioo (a:=R) (b:=R+1) (f':=h)
    (g':=fun _ => (1:ℝ)) (by linarith) (fun r p => K r p.1)
    (fun r _ => (hasDerivAt_id' r).sub_const R) (fun _ _ => one_ne_zero) G
  · simpa only [id_eq,sub_self] using I.sub_const R
  · simpa only [div_one] using H

/-- Only physical one-sided inputs at the regular horizon. The blackening
factor is fixed by the same qBlack used in the four-dimensional Einstein
tensor, not an unconstrained asymptotic symbol. vp and pot denote the
values of V′ and V along the bulk field. -/
structure QBFHorizonExterior (R γ d p vh vpH : ℝ) (D M φ pot vp : ℝ → ℝ) : Prop where
  radius : 0<R
  lapseNonzero : d≠0
  lapse : Tendsto D (𝓝[>]R) (𝓝 d)
  mass : Tendsto M (𝓝[>]R) (𝓝 (qBFHorizonMass R))
  scalarSlope : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p)
  potential : Tendsto pot (𝓝[>]R) (𝓝 vh)
  force : Tendsto vp (𝓝[>]R) (𝓝 vpH)
  energy : ∀ r, R<r → HasDerivAt M (γ*r^2*(qBlack r (M r)*(deriv φ r)^2/2+pot r)) r
  kg : ∀ r, R<r → HasDerivAt (qBFRadialMomentum D (fun x => qBlack x (M x)) φ)
    (D r*r^2*vp r) r

variable {R γ d p vh vpH : ℝ} {D M φ pot vp : ℝ → ℝ}

lemma QBFHorizonExterior.black_zero (A : QBFHorizonExterior R γ d p vh vpH D M φ pot vp) :
    Tendsto (fun x => qBlack x (M x)) (𝓝[>]R) (𝓝 0) := by
  have I : Tendsto id (𝓝[>]R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  have H := ((I.pow 2).sub_const 1).sub ((A.mass.const_mul 2).div I A.radius.ne')
  have E : R^2-1-2*qBFHorizonMass R/R=0 := by
    unfold qBFHorizonMass; field_simp [A.radius.ne']; ring
  rw [E] at H
  simpa only [qBlack,id_eq,Pi.div_def] using H

lemma QBFHorizonExterior.mass_density (A : QBFHorizonExterior R γ d p vh vpH D M φ pot vp) :
    Tendsto (fun r => γ*r^2*(qBlack r (M r)*(deriv φ r)^2/2+pot r)) (𝓝[>]R)
      (𝓝 (γ*R^2*vh)) := by
  have I : Tendsto id (𝓝[>]R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [id_eq,zero_mul,zero_div,zero_add] using ((I.pow 2).const_mul γ).mul
    (((A.black_zero.mul (A.scalarSlope.pow 2)).div_const 2).add A.potential)

lemma QBFHorizonExterior.black_slope (A : QBFHorizonExterior R γ d p vh vpH D M φ pot vp) :
    Tendsto (fun r => qBlack r (M r)/(r-R)) (𝓝[>]R) (𝓝 (qBFHorizonGradient γ R vh)) := by
  have I : Tendsto id (𝓝[>]R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  have K := ((I.const_mul 2).sub ((A.mass_density.const_mul 2).div I A.radius.ne')).add
    ((A.mass.const_mul 2).div (I.pow 2) (pow_ne_zero 2 A.radius.ne'))
  have E : 2*R-2*(γ*R^2*vh)/R+2*qBFHorizonMass R/R^2=qBFHorizonGradient γ R vh := by
    unfold qBFHorizonMass qBFHorizonGradient
    field_simp [A.radius.ne']; ring
  rw [E] at K
  apply qBF_horizon_normal_slope (fun r P => qBlack_jet (A.radius.trans P).ne' (A.energy r P)) A.black_zero
  simpa only [qBlackD,Pi.div_def,id_eq] using K

/-- Regularity forces the scalar slope, including the extremal implication
F′=0 ⇒ V′=0. This is obtained by comparing two right limits of the
*same metric scalar momentum*. -/
theorem QBFHorizonExterior.force_balance (A : QBFHorizonExterior R γ d p vh vpH D M φ pot vp) :
    qBFHorizonGradient γ R vh*p=vpH := by
  let F := fun r => qBlack r (M r)
  let P := qBFRadialMomentum D F φ
  have I : Tendsto id (𝓝[>]R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  have P0 : Tendsto P (𝓝[>]R) (𝓝 0) := by
    change Tendsto (fun r => D r*r^2*F r*deriv φ r) _ _
    simpa only [id_eq,mul_zero,zero_mul] using ((A.lapse.mul (I.pow 2)).mul A.black_zero).mul A.scalarSlope
  have H1 : Tendsto (fun r => P r/(r-R)) (𝓝[>]R) (𝓝 (d*R^2*vpH)) := by
    apply qBF_horizon_normal_slope A.kg P0
    simpa only [id_eq] using (A.lapse.mul (I.pow 2)).mul A.force
  have H2 : Tendsto (fun r => P r/(r-R)) (𝓝[>]R) (𝓝 (d*R^2*(qBFHorizonGradient γ R vh)*p)) := by
    have K := ((A.lapse.mul (I.pow 2)).mul A.black_slope).mul A.scalarSlope
    apply K.congr'
    filter_upwards [self_mem_nhdsWithin] with r Hr
    change D r*r^2*(F r/(r-R))*deriv φ r=(D r*r^2*F r*deriv φ r)/(r-R)
    ring
  have J := tendsto_nhds_unique H2 H1
  have S := mul_ne_zero A.lapseNonzero (pow_ne_zero 2 A.radius.ne')
  apply (mul_right_inj' S).mp
  linear_combination J

/-- Horizon value of the conserved charge for *any* perturbation whose
fixed-coordinate mass and scalar variations have finite right limits.
Even the varied scalar need not vanish at the horizon. -/
lemma QBFHorizonExterior.current_read
    (A : QBFHorizonExterior R γ d p vh vpH D M φ pot vp) {mH wH J : ℝ} {m w : ℝ → ℝ}
    (DM : Tendsto m (𝓝[>]R) (𝓝 mH)) (W : Tendsto w (𝓝[>]R) (𝓝 wH))
    (H : ∀ r, R<r → qBFJacobiCurrent γ D (fun x => qBlack x (M x)) φ m w r=J) :
    J=d*mH := by
  have I : Tendsto id (𝓝[>]R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  have F := (((A.lapse.mul (I.pow 2)).mul A.black_zero).mul A.scalarSlope)
  have C := (A.lapse.mul DM).sub ((F.const_mul γ).mul W)
  have U : Tendsto (qBFJacobiCurrent γ D (fun x => qBlack x (M x)) φ m w) (𝓝[>]R) (𝓝 (d*mH)) := by
    change Tendsto (fun r => D r*m r-γ*(D r*r^2*qBlack r (M r)*deriv φ r)*w r) _ _
    simpa only [mul_zero,zero_mul,sub_zero,id_eq] using C
  apply tendsto_nhds_unique (f:=qBFJacobiCurrent γ D (fun x => qBlack x (M x)) φ m w) _ U
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r Hr using (H r Hr).symm

#print axioms QBFHorizonExterior.black_slope
#print axioms QBFHorizonExterior.force_balance
#print axioms QBFHorizonExterior.current_read
end
end AdS4CFT3.Scalar.Thermal
