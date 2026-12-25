import AdS4CFT3.ThermalHairPolarDynamicPhysicalFrameJets

/-! # Exact physical Dform derivative of the scalar potential column
Use the compact rearrangement of Dform with L, s and the actual
background force b; b′=M p is retained. This closes the second
Darboux-frame derivative in V₀22 without adding a new dynamical
assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def mixingLoad (r d s Z p b lam:ℂ):ℂ:=
  p*ell r d s Z lam*(r*Z+2*s)-d*(lam+2)*p*s-b*d*r*ell r d s Z lam

def mixingLoadJet (r d s Z p b M γ lam:ℂ):ℂ:=
  let L:=ell r d s Z lam
  let e:=ellJet r d s Z p γ lam
  let B:=r*Z+2*s
  let j:=Z+r*redshiftJet r d s p γ+2*speedJet r s Z p γ
  let q:=scalarGradientJet r d s Z p b γ
  let a:=lapseJet r d p γ
  let v:=speedJet r s Z p γ
  q*L*B+p*e*B+p*L*j-(lam+2)*(a*p*s+d*q*s+d*p*v)-
    (M*p*d*r*L+b*a*r*L+b*d*L+b*d*r*e)

def formDJet (r d s Z p b M γ lam:ℂ):ℂ:=
  -2*γ*((2*r*mixingLoad r d s Z p b lam+r^2*mixingLoadJet r d s Z p b M γ lam)*
      total r d s Z p γ lam-r^2*mixingLoad r d s Z p b lam*totalJet r d s Z p b γ lam)/
    (total r d s Z p γ lam)^2

variable {R:ℝ} {d s Z p b M:ℝ→ℂ} {γ lam:ℂ}

theorem physical_mixing_load_jet (G:ConstraintGeometry R d s Z p b M γ) {r:ℝ} (hr:R<r):
    HasDerivAt (fun t:ℝ=>mixingLoad t (d t) (s t) (Z t) (p t) (b t) lam)
      (mixingLoadJet r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam) r:=by
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have L:=physical_ell_jet (lam:=lam) G hr
  have J:=(I.fun_mul (G.redshift r hr)).fun_add ((G.speed r hr).const_mul 2)
  have A:=((G.gradient r hr).fun_mul L).fun_mul J
  have B:=(((G.lapse r hr).fun_mul (G.gradient r hr)).fun_mul (G.speed r hr)).const_mul (lam+2)
  have C:=(((G.force r hr).fun_mul (G.lapse r hr)).fun_mul I).fun_mul L
  convert ((A.fun_sub B).fun_sub C) using 1
  · funext t;dsimp [mixingLoad];ring
  · dsimp [mixingLoadJet];ring

theorem physical_Dform_jet (G:ConstraintGeometry R d s Z p b M γ) {r:ℝ} (hr:R<r)
    (tn:total r (d r) (s r) (Z r) (p r) γ lam≠0):
    HasDerivAt (coeffD d s Z p b γ lam)
      (formDJet r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam) r:=by
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have H:=(((I.fun_pow 2).fun_mul (physical_mixing_load_jet (lam:=lam) G hr)).const_mul (-2*γ)).fun_div
    (physical_total_jet (lam:=lam) G hr) tn
  convert H using 1
  · funext t;unfold coeffD;rw [formD_reorganized];dsimp [mixingLoad];ring
  · dsimp [formDJet];ring

theorem physical_Dform_deriv (G:ConstraintGeometry R d s Z p b M γ) {r:ℝ} (hr:R<r)
    (tn:total r (d r) (s r) (Z r) (p r) γ lam≠0):
    deriv (coeffD d s Z p b γ lam) r=formDJet r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam:=
  (physical_Dform_jet G hr tn).deriv

#print axioms physical_Dform_deriv
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
