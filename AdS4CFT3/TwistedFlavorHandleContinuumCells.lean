import AdS4CFT3.TwistedFlavorShortHandleMass
import AdS4CFT3.TwistedFlavorContinuumLevel
import AdS4CFT3.TwistedIndex
/-!
# The continuum coefficient inferred from a genus-three handle

The *independently integrated* physical vector and four chiral disks give
precisely the half-flux bulk kernel; the absolute diagonal radial force
is supported on the two actual saturated tails.  These are identities
of honest integrals of the unique continuum saddle, not a claim that a
weak limit transports a logarithmically unbounded microscopic observable.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set MeasureTheory FlavorCertificate Independent
open AdS4CFT3.Twisted
def handleFlux : Charges := ⟨1/2,1/2,1/2,1/2⟩
theorem handle_flux_sum : handleFlux.sum=2 := by norm_num [handleFlux,Charges.sum]

/-- Independent four-disk mass, in the physical relative voltage. -/
theorem handle_mass_bulk (p:Region) (η v:ℝ) :
    handleMass p (η-v) 0=bulkKernel (sortedD p η) handleFlux v := by
  simp [handleMass,bulkKernel,handleFlux,sortedD,AdS4CFT3.Twisted.gp];ring

/-- This is the entire microscopic kernel integrated over a *radial
half-line*.  The factor two in the density functional is from the two
sides of each color. -/
theorem radial_mass_at_voltage {p:Region} {η v:ℝ} (hv:volt (sortedD p η) v) :
    (∫s:ℝ in Ioi 0,pairDiskKernel p (η-v) 0 s)=bulkKernel (sortedD p η) handleFlux v := by
  rw [physical_kernel_mass ((sorted_volt p η v).mp hv) (by simp;positivity),handle_mass_bulk]

/-- Use r,w rather than the projective coordinate w/r at empty sites. -/
def handleBulkTest (D:Charges) : Test :=
  fun _ r w=> -w^2+lin D handleFlux*r*w+con D handleFlux*r^2

theorem handle_bulk_profile {p:Region} {η μ:ℝ} (h:allowed p η) (hm:0<μ) (t:ℝ) :
    let D:=sortedD p η
    (rho D μ t)^2*handleMass p (η-phase D μ t) 0=evalSite D μ (handleBulkTest D) t := by
  let D:=sortedD p η
  let r:=rho D μ t;let w:=FlavorCertificate.flow D μ t;let v:=phase D μ t
  have rv:r*v=w := rho_phase (sorted_pos h) hm t
  change r^2*handleMass p (η-v) 0= -w^2+lin D handleFlux*r*w+con D handleFlux*r^2
  rw [handle_mass_bulk]
  by_cases zr:r=0
  · have zw:w=0:= by rw [←rv,zr,zero_mul]
    simp [zr,zw]
  · have vr:w/r=v:=by rw [←rv];field_simp [zr]
    exact (congrArg (fun z:ℝ=>r^2*bulkKernel D handleFlux z) vr.symm).trans
      (kernel_density_polynomial D handleFlux handle_flux_sum r w zr)

/-- The residual's absolute value is needed: the two walls have opposite
signs.  Using the signed residual would subtract one physical tail. -/
def handleTailTest (D:Charges) : Test := fun t r w=>r*|AdS4CFT3.Twisted.residual D t r w|

theorem tail_left_cell {D:Charges} (H:D.positive) {μ u:ℝ} (hm:0<μ) (hu:u∈Icc 0 1) :
    ltest D μ (handleTailTest D) u=mix 0 (L D μ) u*mix (μ/D.c) 0 u := by
  let C:=leftCell D μ u
  have Y:-C.2.2.2=AdS4CFT3.Twisted.residual D C.1 C.2.1 C.2.2.1:=(left_bae_data H μ u).2.2
  have pos:0≤C.2.2.2:=by
    change 0≤(1-u)*(μ/D.c)+u*0
    rw [mul_zero,add_zero];exact mul_nonneg (sub_nonneg.mpr hu.2) (div_nonneg hm.le H.2.2.1.le)
  change C.2.1*|AdS4CFT3.Twisted.residual D C.1 C.2.1 C.2.2.1|=_
  rw [←Y,abs_neg,abs_of_nonneg pos];rfl

theorem tail_mid_cell {D:Charges} (H:D.positive) (μ u:ℝ) :
    mtest D μ (handleTailTest D) u=0 := by
  let C:=midCell D μ u
  have z:C.1=D.sum*C.2.2-D.e*C.2.1:=(mid_bae_data H μ u).1
  have e:AdS4CFT3.Twisted.residual D C.1 C.2.1 C.2.2=0:=by
    unfold AdS4CFT3.Twisted.residual;linarith
  change C.2.1*|AdS4CFT3.Twisted.residual D C.1 C.2.1 C.2.2|=0
  rw [e,abs_zero,mul_zero]

theorem tail_right_cell {D:Charges} (H:D.positive) {μ u:ℝ} (hm:0<μ) (hu:u∈Icc 0 1) :
    rtest D μ (handleTailTest D) u=mix (R D μ) 0 u*mix 0 (μ/D.a) u := by
  let C:=rightCell D μ u
  have Y:C.2.2.2=AdS4CFT3.Twisted.residual D C.1 C.2.1 C.2.2.1:=(right_bae_data H μ u).2.2
  have pos:0≤C.2.2.2:=by
    change 0≤(1-u)*0+u*(μ/D.a)
    rw [mul_zero,zero_add];exact mul_nonneg hu.1 (div_nonneg hm.le H.1.le)
  change C.2.1*|AdS4CFT3.Twisted.residual D C.1 C.2.1 C.2.2.1|=_
  rw [←Y,abs_of_nonneg pos];rfl

theorem left_residue_integral {D:Charges} (H:D.positive) {μ:ℝ} (hm:0<μ) :
    (∫u in (0:ℝ)..1,ltest D μ (handleTailTest D) u)=seg 0 (L D μ) (μ/D.c) 0 := by
  unfold seg;apply intervalIntegral.integral_congr;intro u hu
  exact tail_left_cell H hm ((Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)) ▸ hu)
theorem right_residue_integral {D:Charges} (H:D.positive) {μ:ℝ} (hm:0<μ) :
    (∫u in (0:ℝ)..1,rtest D μ (handleTailTest D) u)=seg (R D μ) 0 0 (μ/D.a) := by
  unfold seg;apply intervalIntegral.integral_congr;intro u hu
  exact tail_right_cell H hm ((Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)) ▸ hu)

/-- Exact continuum residue integrated in physical coordinates, allowing
one or both wall intervals to collapse. -/
theorem tail_measure_integral {D:Charges} (H:D.positive) (ord:D.ordered) {μ:ℝ} (hm:0<μ) :
    (∫t:ℝ,evalSite D μ (handleTailTest D) t)=ltMom D μ+rtMom D μ := by
  have c:continuousTest (handleTailTest D):=by unfold continuousTest handleTailTest AdS4CFT3.Twisted.residual;fun_prop
  rw [evalSite_integral H ord hm (F:=handleTailTest D) (by simp [handleTailTest]) c,
    left_residue_integral H hm,right_residue_integral H hm]
  simp only [tail_mid_cell H,intervalIntegral.integral_zero,mul_zero,add_zero]
  simp only [ltMom,rtMom,moment,rNodes,yL,yR,seg_exact];ring

theorem tail_measure_integrable {D:Charges} (H:D.positive) (ord:D.ordered) {μ:ℝ} (hm:0<μ) :
    Integrable (evalSite D μ (handleTailTest D)) := by
  apply evalSite_integrable H ord hm (by simp [handleTailTest])
  unfold continuousTest handleTailTest AdS4CFT3.Twisted.residual;fun_prop

#print axioms radial_mass_at_voltage
#print axioms tail_measure_integral
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
