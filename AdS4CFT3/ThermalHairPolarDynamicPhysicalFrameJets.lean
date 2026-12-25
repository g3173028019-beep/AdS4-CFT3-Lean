import AdS4CFT3.ThermalHairPolarDynamicExplicitScalarPotential
import AdS4CFT3.ThermalHairPolarDynamicReducedPhysicalFlow
import AdS4CFT3.ThermalHairPolarDynamicUVFrame

/-!
# Physical frame derivative of the remaining lower-right potential

The explicit scalar potential requires Kform′ and Dform′.
Their denominator T and numerator follow the original Einstein–KG
background jets (including b′=M p). This module fixes the coefficient
jet convention used by the scalar potential without a frequency
or spectral sign assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def totalJet (r d s Z p b γ lam:ℂ):ℂ:=
  ellJet r d s Z p γ lam+
    2*γ*(2*r*p^2*s+r^2*(2*p*scalarGradientJet r d s Z p b γ*s+p^2*speedJet r s Z p γ))

def formKJet (r d s Z p b γ lam:ℂ):ℂ:=
  2*γ*(ellJet r d s Z p γ lam*total r d s Z p γ lam-
    ell r d s Z lam*totalJet r d s Z p b γ lam)/(total r d s Z p γ lam)^2

variable {R:ℝ} {d s Z p b M:ℝ→ℂ} {γ lam:ℂ}

theorem physical_ell_jet (B:ConstraintGeometry R d s Z p b M γ) {r:ℝ} (hr:R<r):
    HasDerivAt (fun t:ℝ=>ell t (d t) (s t) (Z t) lam)
      (ellJet r (d r) (s r) (Z r) (p r) γ lam) r:=by
  have j:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have A:=(((j.fun_mul (B.redshift r hr)).fun_sub ((B.speed r hr).const_mul 2)).fun_add
    ((B.lapse r hr).const_mul lam))
  unfold ell
  apply A.congr_deriv
  dsimp [ellJet];ring

theorem physical_total_jet (B:ConstraintGeometry R d s Z p b M γ) {r:ℝ} (hr:R<r):
    HasDerivAt (fun t:ℝ=>total t (d t) (s t) (Z t) (p t) γ lam)
      (totalJet r (d r) (s r) (Z r) (p r) (b r) γ lam) r:=by
  have j:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have E:=physical_ell_jet (lam:=lam) B hr
  have H:=((j.fun_pow 2).fun_mul ((B.gradient r hr).fun_pow 2)).fun_mul (B.speed r hr)
  have J:=E.fun_add (H.const_mul (2*γ))
  convert J using 1
  · funext t;dsimp [total];ring
  · dsimp [totalJet];ring

theorem physical_Kform_jet (B:ConstraintGeometry R d s Z p b M γ) {r:ℝ} (hr:R<r)
    (tn:total r (d r) (s r) (Z r) (p r) γ lam≠0):
    HasDerivAt (coeffK d s Z p γ lam)
      (formKJet r (d r) (s r) (Z r) (p r) (b r) γ lam) r:=by
  have H:=((physical_ell_jet (lam:=lam) B hr).const_mul (2*γ)).fun_div
    (physical_total_jet (lam:=lam) B hr) tn
  unfold coeffK formK
  apply H.congr_deriv
  dsimp [formKJet];ring

theorem physical_Kform_deriv (B:ConstraintGeometry R d s Z p b M γ) {r:ℝ} (hr:R<r)
    (tn:total r (d r) (s r) (Z r) (p r) γ lam≠0):
    deriv (coeffK d s Z p γ lam) r=formKJet r (d r) (s r) (Z r) (p r) (b r) γ lam:=
  (physical_Kform_jet B hr tn).deriv

#print axioms physical_total_jet
#print axioms physical_Kform_deriv
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
