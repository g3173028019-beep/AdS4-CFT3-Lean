import AdS4CFT3.ThermalHairHomogeneousActualStaticReconstruction
import AdS4CFT3.ThermalHairHomogeneousStaticMetricCountertermRate

/-!
# Actual finite-cutoff static energy variation and conserved-charge identity

For the hyperbolic AdS4 areal blackening F=r²−1−2m/r,
its static perturbation f gives δm=−r f/2. The standard BF
quadratic local counterterm at fixed radius is
(3/4−1/[2 log(r/μ)])(r^(3/2)φ)². We differentiate this
literal finite-cutoff expression before any renormalized
limit. The actual conserved J then rewrites the cutoff
tangent as a horizon-charge term, a vanishing geometric
curvature-rate term, and the finite BF response pairing.
No variation-limit interchange or fictitious finite energy
is imposed as an assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def actualArealMassAt (r:ℝ) (F:ℂ):ℂ:=
  (r:ℂ)*((r:ℂ)^2-1-F)/2

def actualStaticMassVariation (f:ℝ→ℂ) (r:ℝ):ℂ:= -(r:ℂ)*f r/2

def staticBFScaledScalar (v:ℝ→ℂ) (r:ℝ):ℂ:=dynBFWeight r*v r

def actualStaticCutoffEnergy (μ γ r:ℝ) (F φ:ℂ):ℂ:=
  actualArealMassAt r F/(γ:ℂ)+(3/4-1/(2*dynBFLog μ r))*(dynBFWeight r*φ)^2

def actualStaticCutoffEnergyVariation (P:PhysicalWeylProblem) (φ f v:ℝ→ℂ) (r:ℝ):ℂ:=
  actualStaticMassVariation f r/(P.g:ℂ)+(3/2-1/dynBFLog P.mu r)*
    staticBFScaledScalar φ r*staticBFScaledScalar v r

theorem actual_static_cutoff_energy_tangent (μ γ r:ℝ)
    {F φ:ℝ→ℂ} {t:ℝ} {f v:ℂ}
    (H:HasDerivAt F f t) (Q:HasDerivAt φ v t):
    HasDerivAt (fun s=>actualStaticCutoffEnergy μ γ r (F s) (φ s))
      (-(r:ℂ)*f/2/(γ:ℂ)+(3/2-1/dynBFLog μ r)*(dynBFWeight r*φ t)*(dynBFWeight r*v)) t:=by
  have M:=(((H.const_sub ((r:ℂ)^2-1)).const_mul (r:ℂ)).div_const (2:ℂ)).div_const (γ:ℂ)
  have V:=(((Q.const_mul (dynBFWeight r)).pow 2).const_mul (3/4-1/(2*dynBFLog μ r)))
  apply (M.fun_add V).congr_deriv
  by_cases L:dynBFLog μ r=0
  · rw [L];norm_num;ring
  · field_simp [L] <;> ring

theorem actual_static_charge_mass_variation {P:PhysicalWeylProblem} (B:WeylBackground P)
    {J:ℂ} {f v:ℝ→ℂ} {r:ℝ} (hr:P.R<r)
    (H:staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p) f v r=J):
    actualStaticMassVariation f r/(P.g:ℂ)=
      J/((P.g:ℂ)*realLift P.d r)+(r:ℂ)^2*black (realLift P.d) (realLift P.s) r*realLift P.p r*v r:=by
  have dn:realLift P.d r≠0:=Complex.ofReal_ne_zero.mpr (B.lapse r hr)
  have gn:(P.g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr B.gpos.ne'
  unfold actualStaticMassVariation staticArealCharge backgroundMomentum black at *
  field_simp [dn,gn] at *
  linear_combination H

theorem actual_static_BF_mass_scalar_pair {P:PhysicalWeylProblem} (B:WeylBackground P)
    {φ v:ℝ→ℂ} {r:ℝ} (hr:P.R<r):
    let X:=staticBFScaledScalar φ r
    let Y:=staticBFScaledScalar v r
    let N:=homogeneousBFNormal P.s (masterField φ) (masterOpticalNormal (realLift P.s) φ (realLift P.p)) r
    (r:ℂ)^2*black (realLift P.d) (realLift P.s) r*realLift P.p r*v r=
      (scaledActualBlackening P r:ℂ)*Y*(N-(3/2:ℂ)*X):=by
  have rp:=B.exterior.radius.trans hr
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have sn:P.s r≠0:=Complex.ofReal_ne_zero.mp (B.geom.nonzeroSpeed r hr)
  have dn:realLift P.d r≠0:=Complex.ofReal_ne_zero.mpr (B.lapse r hr)
  have sq:(Real.sqrt r:ℂ)^2=(r:ℂ):=by exact_mod_cast Real.sq_sqrt rp.le
  dsimp only
  rw [(actual_homogeneous_BF_readout rp sn φ (realLift P.p)).2]
  unfold staticBFScaledScalar scaledActualBlackening dynBFWeight black realLift
  push_cast
  field_simp [rn,dn]
  rw [sq]
  ring

theorem actual_static_cutoff_energy_charge_decomposition {P:PhysicalWeylProblem}
    (B:WeylBackground P) {J:ℂ} {φ f v:ℝ→ℂ} {r:ℝ} (hr:P.R<r)
    (H:staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p) f v r=J):
    let X:=staticBFScaledScalar φ r
    let Y:=staticBFScaledScalar v r
    let N:=homogeneousBFNormal P.s (masterField φ) (masterOpticalNormal (realLift P.s) φ (realLift P.p)) r
    actualStaticCutoffEnergyVariation P φ f v r=
      J/((P.g:ℂ)*realLift P.d r)+
      ((scaledActualBlackening P r:ℂ)-1)*Y*(N-(3/2:ℂ)*X)+Y*(N-X/dynBFLog P.mu r):=by
  dsimp only
  unfold actualStaticCutoffEnergyVariation
  rw [actual_static_charge_mass_variation B hr H,actual_static_BF_mass_scalar_pair B (φ:=φ) (v:=v) hr]
  ring

#print axioms actual_static_cutoff_energy_tangent
#print axioms actual_static_cutoff_energy_charge_decomposition
end AdS4CFT3.Scalar.Thermal.Homogeneous
