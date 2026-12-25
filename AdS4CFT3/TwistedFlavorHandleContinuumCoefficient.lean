import AdS4CFT3.TwistedFlavorHandleContinuumCells
/-!
# Exact all-level comparison of the original handle's candidate coefficient

Compute the actual physical-coordinate integral of the tangent radial
disk mass plus the absolute wall force. The result matches the
unrefined genus-three continuum index evaluation with all four
potentials retained. The equality here is entirely between two
*continuum* calculations. It does not posit a microscopic sampling theorem.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set MeasureTheory FlavorCertificate Independent
open AdS4CFT3.Twisted
private abbrev fl := FlavorCertificate.flow

theorem handle_density_moments {D:Charges} (H:D.positive) (ord:D.ordered) {μ:ℝ} (hm:0<μ) :
    (∫t:ℝ,rho D μ t*rho D μ t)=rr D μ ∧
    (∫t:ℝ,rho D μ t*fl D μ t)=rwMom D μ ∧
    (∫t:ℝ,fl D μ t*fl D μ t)=ww D μ := by
  refine ⟨?_,?_,?_⟩
  · exact evalSite_integral (F:=fun _ r _=>r*r) H ord hm (by simp) (by unfold continuousTest;fun_prop)
  · exact evalSite_integral (F:=fun _ r w=>r*w) H ord hm (by simp) (by unfold continuousTest;fun_prop)
  · exact evalSite_integral (F:=fun _ _ w=>w*w) H ord hm (by simp) (by unfold continuousTest;fun_prop)

theorem bulk_measure_integrable {D:Charges} (H:D.positive) (ord:D.ordered) {μ:ℝ} (hm:0<μ) :
    Integrable (evalSite D μ (handleBulkTest D)) := by
  apply evalSite_integrable H ord hm (by simp [handleBulkTest])
  unfold continuousTest handleBulkTest;fun_prop

theorem bulk_measure_integral {D:Charges} (H:D.positive) (ord:D.ordered) {μ:ℝ} (hm:0<μ) :
    (∫t:ℝ,evalSite D μ (handleBulkTest D) t)= -ww D μ+lin D handleFlux*rwMom D μ+con D handleFlux*rr D μ := by
  let r:=rho D μ;let w:=fl D μ;let l:=lin D handleFlux;let c:=con D handleFlux
  have A:Integrable (fun t=>w t*w t):=evalSite_integrable (F:=fun _ _ w=>w*w) H ord hm
    (by simp) (by unfold continuousTest;fun_prop)
  have B:Integrable (fun t=>r t*w t):=evalSite_integrable (F:=fun _ r w=>r*w) H ord hm
    (by simp) (by unfold continuousTest;fun_prop)
  have C:Integrable (fun t=>r t*r t):=evalSite_integrable (F:=fun _ r _=>r*r) H ord hm
    (by simp) (by unfold continuousTest;fun_prop)
  have E(t:ℝ):evalSite D μ (handleBulkTest D) t=
      -(w t*w t)+l*(r t*w t)+c*(r t*r t):=by dsimp [evalSite,handleBulkTest,r,w,l,c,fl];ring
  obtain ⟨rr',rw',ww'⟩:=handle_density_moments H ord hm
  change (∫t:ℝ,r t*r t)=rr D μ at rr';change (∫t:ℝ,r t*w t)=rwMom D μ at rw'
  change (∫t:ℝ,w t*w t)=ww D μ at ww'
  simp only [E]
  rw [integral_add (f:=fun t=> -(w t*w t)+l*(r t*w t)) (g:=fun t=>c*(r t*r t))
    (A.neg.add (B.const_mul l)) (C.const_mul c),
    integral_add (f:=fun t=> -(w t*w t)) (g:=fun t=>l*(r t*w t)) A.neg (B.const_mul l),
    integral_neg,integral_const_mul,integral_const_mul,ww',rw',rr']

/-- A continuum density read directly off the two finite-state observables:
two sides of the original short disk cloud and one absolute remaining
self-wall force. In particular it is not defined as an on-shell index. -/
def localHandleDensity (p:Region) (η k t r v:ℝ) : ℝ :=
  let D:=sortedD p η
  2*r^2*handleMass p (η-v) 0 + r*|k*t+(D.e-D.sum*v)*r|

theorem local_profile_polynomial {p:Region} {η μ:ℝ} (h:allowed p η) (hm:0<μ) (t:ℝ) :
    let D:=sortedD p η
    localHandleDensity p η 1 t (rho D μ t) (phase D μ t)=
    2*evalSite D μ (handleBulkTest D) t+evalSite D μ (handleTailTest D) t := by
  let D:=sortedD p η;let r:=rho D μ t;let w:=fl D μ t;let v:=phase D μ t
  have E:=handle_bulk_profile h hm t
  have W:r*v=w:=rho_phase (sorted_pos h) hm t
  have T:1*t+(D.e-D.sum*v)*r=AdS4CFT3.Twisted.residual D t r w:=by
    rw [←W];unfold AdS4CFT3.Twisted.residual;ring
  change 2*r^2*handleMass p (η-v) 0+r*|1*t+(D.e-D.sum*v)*r|=_
  rw [mul_assoc,T,show r^2*handleMass p (η-v) 0=evalSite D μ (handleBulkTest D) t from E]
  rfl

theorem local_unit_level_integral {p:Region} {η μ:ℝ} (h:allowed p η) (hm:0<μ) :
    let D:=sortedD p η
    (∫t:ℝ,localHandleDensity p η 1 t (rho D μ t) (phase D μ t))=
      -2*onShell D handleFlux μ := by
  let D:=sortedD p η
  have H:D.positive:=sorted_pos h;have ord:D.ordered:=sorted_order p η
  dsimp only
  simp only [local_profile_polynomial h hm]
  rw [integral_add (f:=fun t=>2*evalSite D μ (handleBulkTest D) t)
      (g:=evalSite D μ (handleTailTest D)) ((bulk_measure_integrable H ord hm).const_mul 2)
      (tail_measure_integrable H ord hm),
      integral_const_mul,bulk_measure_integral H ord hm,tail_measure_integral H ord hm]
  unfold onShell;change _= -2*(-(-ww D μ+lin D handleFlux*rwMom D μ+con D handleFlux*rr D μ+
      (1/2)*rtMom D μ+(1/2)*ltMom D μ));ring

def inverseChargeSum (D:Charges) : ℝ := 1/D.a+1/D.b+1/D.c+1/D.d
def predictedHandleCoefficient (D:Charges) (k:ℝ) : ℝ := Real.sqrt k*price D/3*inverseChargeSum D

theorem unit_handle_coefficient {p:Region} {η:ℝ} (h:allowed p η) :
    let D:=sortedD p η
    (∫t:ℝ,localHandleDensity p η 1 t (rho D (price D) t) (phase D (price D) t))=
       price D/3*inverseChargeSum D := by
  let D:=sortedD p η
  have H:D.positive:=sorted_pos h
  have hp:0<D.prod:=by obtain ⟨a,b,c,d⟩:=H;unfold Charges.prod;positivity
  have sq:(price D)^3=(2*D.prod)*price D:=by
    unfold price;rw [pow_succ,Real.sq_sqrt (by positivity)]
  have I:=index_before_normalization H (sorted_sum p η) handle_flux_sum (price D)
  dsimp only
  rw [local_unit_level_integral h (price_pos H),I,sq]
  change -2*(-(2*D.prod*price D/(6*D.prod))*((1/2)/D.a+(1/2)/D.b+(1/2)/D.c+(1/2)/D.d))=price D/3*inverseChargeSum D
  unfold inverseChargeSum
  field_simp [hp.ne',H.1.ne',H.2.1.ne',H.2.2.1.ne',H.2.2.2.ne'] <;> ring

theorem local_level_rescaling (p:Region) (η d t r v:ℝ) (hd:0≤d) :
    localHandleDensity p η (d^2) t (d*r) v=d^2*localHandleDensity p η 1 (d*t) r v := by
  let D:=sortedD p η
  have e:d^2*t+(D.e-D.sum*v)*(d*r)=d*(1*(d*t)+(D.e-D.sum*v)*r):=by ring
  unfold localHandleDensity;dsimp only;rw [e,abs_mul,abs_of_nonneg hd];ring

/-- Universal normalization at fixed positive level. This proof uses
the explicit saddle, not a replacement of a microscopic double sum. -/
theorem exact_continuum_handle_coefficient {p:Region} {η k:ℝ} (h:allowed p η) (hk:0<k) :
    let D:=sortedD p η
    (∫t:ℝ,localHandleDensity p η k t (rhoLevel D k t) (phaseLevel D k t))=
       predictedHandleCoefficient D k := by
  let D:=sortedD p η;let μ:=price D;let d:=Real.sqrt k
  have hd:0<d:=Real.sqrt_pos.mpr hk
  have ds:d^2=k:=Real.sq_sqrt hk.le
  let F:=fun t=>localHandleDensity p η 1 t (rho D μ t) (phase D μ t)
  have sc(t:ℝ):localHandleDensity p η k t (rhoLevel D k t) (phaseLevel D k t)=d^2*F (d*t):=by
    change localHandleDensity p η k t (d*rho D μ (d*t)) (phase D μ (d*t))=_
    conv_lhs => arg 3; rw [←ds]
    exact local_level_rescaling p η d t _ _ hd.le
  have I:(∫t:ℝ,F t)=μ/3*inverseChargeSum D:=unit_handle_coefficient h
  change (∫t:ℝ,localHandleDensity p η k t (rhoLevel D k t) (phaseLevel D k t))=predictedHandleCoefficient D k
  simp only [sc];rw [integral_const_mul,integral_scale hd,I]
  change d^2*(d⁻¹*(μ/3*inverseChargeSum D))=d*μ/3*inverseChargeSum D
  field_simp [hd.ne'] <;> ring

theorem predicted_coefficient_positive {D:Charges} (H:D.positive) {k:ℝ} (hk:0<k) :
    0<predictedHandleCoefficient D k := by
  have m:=price_pos H;obtain ⟨a,b,c,d⟩:=H
  unfold predictedHandleCoefficient inverseChargeSum;positivity

#print axioms exact_continuum_handle_coefficient
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
