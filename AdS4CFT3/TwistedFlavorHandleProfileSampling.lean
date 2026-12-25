import AdS4CFT3.TwistedFlavorHandleContinuumCoefficient
import AdS4CFT3.TwistedFlavorPositiveHandleRate
/-!
# No macroscopic sampling assumption for the genus-three comparator

For strict physical doublets P is strictly positive on the whole arc.
The KKT vacuum relation then expresses the density globally as the
positive part of the continuous price divided by 2P. This produces
a bounded continuous extension of the candidate pressure per color;
the established true radial empirical law samples it without any
microscopic log-gas or angular-spacing assumption.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set MeasureTheory Finset Filter FlavorCertificate Independent Baryonic Chamber Chamber.Homotopy
open AdS4CFT3.Twisted
open scoped Topology

theorem strict_bulk_coercivity {D:Charges} (H:D.positive) (ab:D.a<D.b) (cd:D.c<D.d)
    {v:ℝ} (hv:volt D v) : 0<P D v := by
  have e:=leftP D;have f:=rightP D
  have u:=mul_pos (mul_pos (add_pos H.1 H.2.2.1) (add_pos H.2.1 H.2.2.1)) (sub_pos.mpr cd)
  have z:=mul_pos (mul_pos (add_pos H.1 H.2.2.1) (add_pos H.1 H.2.2.2)) (sub_pos.mpr ab)
  exact lt_of_lt_of_le (lt_min (by linarith only [e,u]) (by linarith only [f,z])) (P_floor H ⟨ab.le,cd.le⟩ hv)

theorem strict_density_formula {D:Charges} (H:D.positive) (ab:D.a<D.b) (cd:D.c<D.d)
    {k:ℝ} (hk:0<k) (t:ℝ) :
    let v:=phaseLevel D k t
    rhoLevel D k t=max 0 ((Real.sqrt k*price D-k*t*v)/(2*P D v)) := by
  let v:=phaseLevel D k t;let r:=rhoLevel D k t;let μ:=Real.sqrt k*price D
  have K:=level_point H hk t
  have den:0<2*P D v:=mul_pos (by norm_num) (strict_bulk_coercivity H ab cd K.angle)
  have a:μ≤k*t*v+2*P D v*r:=K.price
  have b:r*(k*t*v+2*P D v*r-μ)=0:=K.vacuum
  change r=max 0 ((μ-k*t*v)/(2*P D v))
  by_cases e:r=0
  · rw [e,mul_zero,add_zero] at a
    rw [e,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) den.le)]
  · have eq:μ-k*t*v=r*(2*P D v):=by linarith only [(mul_eq_zero.mp b).resolve_left e, mul_comm (2*P D v) r]
    rw [(div_eq_iff den.ne').mpr eq,max_eq_right K.density]

theorem strict_density_cont {D:Charges} (H:D.positive) (ab:D.a<D.b) (cd:D.c<D.d)
    {k:ℝ} (hk:0<k) : Continuous (rhoLevel D k) := by
  let v:=phaseLevel D k
  have cv:Continuous v:=voltage_cont H ⟨ab.le,cd.le⟩
  have cP:Continuous (fun t=>P D (v t)):=by unfold P;fun_prop
  have dn (t:ℝ):2*P D (v t)≠0:=(mul_pos (by norm_num : (0:ℝ)<2) (strict_bulk_coercivity H ab cd (level_point H hk t).angle)).ne'
  have eq:rhoLevel D k=fun t=>max 0 ((Real.sqrt k*price D-k*t*v t)/(2*P D (v t))):=
    funext (strict_density_formula H ab cd hk)
  rw [eq];exact continuous_const.max ((continuous_const.sub ((continuous_const.mul continuous_id).mul cv)).div
    (continuous_const.mul cP) dn)

/-- Extend both one-site tangent observables outside the support by
clamping only their spatial argument. The extension affects no limiting
integral and prevents incorrectly using weak convergence on |t|. -/
def chartClamp (R t:ℝ) : ℝ := max (-R) (min R t)
theorem chart_clamp_mem {R:ℝ} (rp:0≤R) (t:ℝ) : chartClamp R t∈Icc (-R) R :=
  ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
theorem chart_clamp_id {R t:ℝ} (ht:t∈Icc (-R) R) : chartClamp R t=t := by
  unfold chartClamp;rw [min_eq_right ht.2,max_eq_right ht.1]
theorem chart_clamp_cont (R:ℝ) : Continuous (chartClamp R) := by unfold chartClamp;fun_prop

def profilePressure (p:Region) (η k t:ℝ) : ℝ :=
  let D:=sortedD p η;let r:=rhoLevel D k t;let v:=phaseLevel D k t
  2*r*handleMass p (η-v) 0+|k*t+(D.e-D.sum*v)*r|
def profileSampler (p:Region) (η k t:ℝ) : ℝ :=
  profilePressure p η k (chartClamp (chartRadius (sortedD p η) k) t)

theorem sampler_supported_identity {p:Region} {η k:ℝ} (h:Independent.allowed p η) (hk:0<k) (t:ℝ) :
    let D:=sortedD p η
    profileSampler p η k t*rhoLevel D k t=
      localHandleDensity p η k t (rhoLevel D k t) (phaseLevel D k t) := by
  let D:=sortedD p η;let R:=chartRadius D k
  have H:D.positive:=sorted_pos h
  by_cases ht:t∈Icc (-R) R
  · change profilePressure p η k (chartClamp R t)*_=_
    rw [chart_clamp_id ht];unfold profilePressure localHandleDensity;dsimp only;ring
  · have outside:t<start D k ∨ stop D k≤t:=by
      by_contra! no;apply ht
      have a:=neg_le_abs (start D k);have b:=le_abs_self (stop D k)
      have c:=le_max_left |start D k| |stop D k|;have d:=le_max_right |start D k| |stop D k|
      change -chartRadius D k≤t ∧ t≤chartRadius D k
      unfold chartRadius;exact ⟨by linarith [no.1],by linarith [no.2]⟩
    have z:=outside_zero H (sorted_order p η) hk outside
    change profileSampler p η k t*rhoLevel D k t=localHandleDensity p η k t (rhoLevel D k t) (phaseLevel D k t)
    rw [z];simp [localHandleDensity]

theorem strict_sorted_doublets {p:Region} (η:ℝ) (ha:0<p.α) (hb:0<p.β) :
    let D:=sortedD p η;D.a<D.b ∧ D.c<D.d := by
  simp only [sortedD];constructor <;>linarith

theorem profile_sampler_regular {p:Region} {η k:ℝ} (h:Independent.allowed p η) (hk:0<k)
    (ha:0<p.α) (hb:0<p.β) : Continuous (profileSampler p η k) ∧ ∃B:ℝ,∀t,|profileSampler p η k t|≤B := by
  let D:=sortedD p η;let R:=chartRadius D k
  obtain ⟨ab,cd⟩:=strict_sorted_doublets η ha hb
  have H:D.positive:=sorted_pos h
  have cr:Continuous (rhoLevel D k):=strict_density_cont H ab cd hk
  have cv:Continuous (phaseLevel D k):=voltage_cont H (sorted_order p η)
  have cg:Continuous (profilePressure p η k):=by
    change Continuous (fun t=>2*rhoLevel D k t*handleMass p (η-phaseLevel D k t) 0+
      |k*t+(D.e-D.sum*phaseLevel D k t)*rhoLevel D k t|)
    unfold handleMass;fun_prop
  refine ⟨cg.comp (chart_clamp_cont R),?_⟩
  obtain ⟨B,e⟩:BddAbove ((fun t=>|profilePressure p η k t|) '' Icc (-R) R):=
    isCompact_Icc.bddAbove_image cg.abs.continuousOn
  exact ⟨B,fun t=>e (mem_image_of_mem _ (chart_clamp_mem (chart_pos D k).le t))⟩

/-- On the actual positions of the selected finite vacuum, a
one-color computation converges to the independently calculated value.
The unresolved difference is thus genuinely microscopic. -/
theorem genuine_profile_sampler {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η)
    (w:∀n,Point n) (S:∀n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>(∑i,profileSampler p η k (position (w n) i))/(n:ℝ)) atTop
      (𝓝 (predictedHandleCoefficient (sortedD p η) k)) := by
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  obtain ⟨reg,B,cap⟩:=profile_sampler_regular h kp ha hb
  have L:=genuine_radial_law hk h w S reg cap
  have I:(∫t:ℝ,profileSampler p η k t*rhoLevel (sortedD p η) k t)=predictedHandleCoefficient (sortedD p η) k:=by
    simp only [sampler_supported_identity h kp];exact exact_continuum_handle_coefficient h kp
  change Tendsto _ atTop (𝓝 (∫t:ℝ,profileSampler p η k t*rhoLevel (sortedD p η) k t)) at L
  rwa [I] at L

#print axioms genuine_profile_sampler
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
