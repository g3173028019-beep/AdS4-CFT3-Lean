import AdS4CFT3.BulkDiskModularTomography
import AdS4CFT3.BulkDiskLeadingRelativeEntropy

/-!
# Disk Gauss law from the linearized AdS₄ Hamiltonian constraint

For an arbitrary homogeneous normalizable spatial FG perturbation
F(z)=z³ h(z), the true spatial curvature depends on the derivative
of P=F'/z². A Wronskian on every hemisphere supplies the matter
modular integral, renormalized RT area variation and CFT boundary
energy with their physical coefficients. UV-finite unbounded
energy densities are allowed: only the geometric current, not its
derivative, must extend continuously to the boundary.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular

def normalCurrent (h : ℝ→ℝ) (z : ℝ) := 3*h z+z*deriv h z
def fgMatter (L G : ℝ) (h : ℝ→ℝ) (z : ℝ) := -1/(8*π*G*L^2)*deriv (normalCurrent h) z
def ballWeight (R z : ℝ) := (R^2-z^2)^2
def areaWeight (R z : ℝ) := z*(R^2+z^2)
def boundaryFlux (R : ℝ) (h : ℝ→ℝ) (z : ℝ) :=
  ballWeight R z*normalCurrent h z+4*z^2*(R^2-z^2)*h z

structure NormalizableFG (h : ℝ→ℝ) : Prop where
  metric_cont : Continuous h
  differentiable : ∀z>0,DifferentiableAt ℝ h z
  current_cont : ContinuousOn (normalCurrent h) (Ici 0)
  current_deriv : ∀z>0,DifferentiableAt ℝ (normalCurrent h) z
  source : RadialDensity (deriv (normalCurrent h))

theorem physical_normal_current {h : ℝ→ℝ} (H : NormalizableFG h) {z : ℝ} (Z : 0<z) :
    HasDerivAt (fun x:ℝ=>x^3*h x) (z^2*normalCurrent h z) z := by
  apply (((hasDerivAt_id' z).fun_pow 3).fun_mul (H.differentiable z Z).hasDerivAt).congr_deriv
  unfold normalCurrent; ring

theorem geometric_source {h : ℝ→ℝ} {z L G : ℝ} (Z : 0<z) (lp : 0<L) (gp : 0<G)
    {F₁ F₂ : ℝ} (X : HasDerivAt (fun x=>x^3*h x) F₁ z)
    (Y : HasDerivAt (deriv (fun x=>x^3*h x)) F₂ z) (H : NormalizableFG h) :
    -2/L^2*(z^2*F₂-2*z*F₁)=16*π*G*z^4*fgMatter L G h z := by
  have P : normalCurrent h =ᶠ[𝓝 z] (fun x=>deriv (fun t=>t^3*h t) x/x^2) := by
    filter_upwards [Ioi_mem_nhds Z] with x xp; change 0<x at xp
    rw [(physical_normal_current H xp).deriv]; field_simp [xp.ne']
  have C := Y.fun_div ((hasDerivAt_id' z).fun_pow 2) (pow_ne_zero _ Z.ne')
  have B:=P.deriv_eq; rw [C.deriv,X.deriv] at B
  unfold fgMatter; rw [B]; field_simp [lp.ne',gp.ne',Z.ne',pi_ne_zero] <;> ring

theorem flux_d {h : ℝ→ℝ} (H : NormalizableFG h) (R : ℝ) {z : ℝ} (Z : 0<z) :
    HasDerivAt (boundaryFlux R h)
      (ballWeight R z*deriv (normalCurrent h) z-4*areaWeight R z*h z) z := by
  have D:=hasDerivAt_id' z
  have K:=(D.fun_pow 2).const_sub (R^2)
  apply (((K.fun_pow 2).fun_mul (H.current_deriv z Z).hasDerivAt).fun_add
    ((((D.fun_pow 2).const_mul 4).fun_mul K).fun_mul (H.differentiable z Z).hasDerivAt)).congr_deriv
  unfold normalCurrent ballWeight areaWeight; ring

theorem gauss_identity {h : ℝ→ℝ} (H : NormalizableFG h) {R : ℝ} (rp : 0<R) :
    ballTransform (deriv (normalCurrent h)) R =
      -3*R^4*h 0+4*(∫z in (0:ℝ)..R,areaWeight R z*h z) := by
  let w:=ballWeight R
  let p:=normalCurrent h
  have W : Continuous w := by unfold w ballWeight; fun_prop
  have K : Continuous (areaWeight R) := by unfold areaWeight; fun_prop
  have WI : IntervalIntegrable (fun z=>w z*deriv p z) volume 0 R := (H.source.finite R rp).continuousOn_mul W.continuousOn
  have AI : IntervalIntegrable (fun z=>areaWeight R z*h z) volume 0 R := (K.mul H.metric_cont).intervalIntegrable _ _
  have A4 : IntervalIntegrable (fun z=>4*areaWeight R z*h z) volume 0 R :=
    (((continuous_const.mul K).mul H.metric_cont).intervalIntegrable _ _)
  have B : ContinuousOn (boundaryFlux R h) (Icc (0:ℝ) R) := by
    have P : ContinuousOn p (Icc (0:ℝ) R) := H.current_cont.mono (fun x X=>X.1)
    have U : Continuous (fun z:ℝ=>4*z^2*(R^2-z^2)*h z) := by have HC:=H.metric_cont; fun_prop
    exact (W.continuousOn.mul P).add U.continuousOn
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le rp.le B
    (fun z Z=>flux_d H R Z.1) (WI.sub A4)
  have val0 : boundaryFlux R h 0=3*R^4*h 0 := by unfold boundaryFlux ballWeight normalCurrent; ring
  have valR : boundaryFlux R h R=0 := by simp [boundaryFlux,ballWeight]
  rw [val0,valR,intervalIntegral.integral_sub WI A4] at F
  have scale : (∫z in (0:ℝ)..R,4*areaWeight R z*h z)=4*(∫z in (0:ℝ)..R,areaWeight R z*h z) := by
    rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro z _; dsimp; ring
  rw [scale] at F
  change (∫z in (0:ℝ)..R,w z*deriv p z)=_
  linarith only [F]

theorem matter_regular {h : ℝ→ℝ} (H : NormalizableFG h) (L G : ℝ) : RadialDensity (fgMatter L G h) :=
  ⟨continuousOn_const.mul H.source.positive_cont,fun R rp=>(H.source.finite R rp).const_mul _⟩

def energyPref (L R : ℝ) := π^2*L^4/(2*R)
def modularFromSource (L R : ℝ) (c : ℝ→ℝ) := energyPref L R*ballTransform c R
def metricMoment (L G R : ℝ) (h : ℝ→ℝ) := π*L^2/(4*G*R)*(∫z in (0:ℝ)..R,areaWeight R z*h z)

theorem bulk_flux_formula {h : ℝ→ℝ} (H : NormalizableFG h) {L G R : ℝ} (lp : 0<L) (gp : 0<G) (rp : 0<R) :
    modularFromSource L R (fgMatter L G h)=boundaryModular R (CFTDensity L G (h 0))-metricMoment L G R h := by
  have E : ballTransform (fgMatter L G h) R= -1/(8*π*G*L^2)*ballTransform (deriv (normalCurrent h)) R := by
    unfold ballTransform; rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
    intro z _; dsimp [fgMatter]; ring
  unfold modularFromSource metricMoment energyPref CFTDensity
  rw [E,gauss_identity H rp,boundary_value rp]
  field_simp [rp.ne',gp.ne',lp.ne',pi_ne_zero] <;> ring

#print axioms geometric_source
#print axioms bulk_flux_formula
end AdS4CFT3.BulkDiskModular
