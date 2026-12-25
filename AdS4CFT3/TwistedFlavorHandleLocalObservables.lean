import AdS4CFT3.TwistedFlavorHandleDiskForceMass
import AdS4CFT3.TwistedFlavorRadialTransportLaw
/-!
# From the true diagonal pole to an observable of off-diagonal color pairs

The radial Bethe equation replaces each *unknown* singular diagonal term
exactly by the original signed four-channel off-diagonal logs and the CS
term. The continuum comparator can also be sampled on the *unclipped*
finite positions, at the true coefficient, thanks to radial transport.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter MeasureTheory FlavorCertificate Independent Baryonic Chamber Chamber.Homotopy
open AdS4CFT3.Twisted
open scoped Topology

def diskForceRow {n:ℕ} (p:Region) (w:Point n) (i:Fin n) : ℝ :=
  ∑j∈univ.erase i,signedDisk p (apart w i+apart w j) |rpart w i-rpart w j|
def diskPressureRow {n:ℕ} (p:Region) (w:Point n) (i:Fin n) : ℝ :=
  ∑j∈univ.erase i,genuineDiskPair p w i j
def tangentForce (D:Charges) (k t:ℝ) : ℝ :=
  rhoLevel D k t*(D.e-D.sum*phaseLevel D k t)
def tangentPressure (p:Region) (η k t:ℝ) : ℝ :=
  let D:=sortedD p η
  2*rhoLevel D k t*handleMass p (η-phaseLevel D k t) 0

theorem original_self_row {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) (i:Fin n) :
    diagForce p (2*apart w i)=(k:ℝ)*rpart w i-diskForceRow p w i := by
  let g:=fun j=>radK p (rpart w i-rpart w j) (apart w i+apart w j)
  have rr:=Baryonic.radialEq S i
  change rpart w i=(k:ℝ)⁻¹*∑j,g j at rr
  have np:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  field_simp at rr
  have eq:g i=diagForce p (2*apart w i):=by simp [g,diagForce,two_mul]
  have sum':(∑j∈univ.erase i,g j)=diskForceRow p w i:=by
    apply sum_congr rfl;intro j _;exact original_off_force_disk hk S i j
  have z:=sum_erase_add univ g (mem_univ i);rw [sum',eq] at z
  linarith only [z,rr]

theorem original_absolute_row {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) (i:Fin n) :
    |diagForce p (2*apart w i)|/Real.sqrt n=
      |(k:ℝ)*position w i+diskForceRow p w i/Real.sqrt n| := by
  calc
    _=|diagForce p (2*apart w i)/Real.sqrt n|:=by rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    _=|-(k*position w i+diskForceRow p w i/Real.sqrt n)|:=by rw [original_self_row hk S i];congr 1;unfold position;ring
    _=_:=abs_neg _

theorem pressure_from_tangent_rows (p:Region) (η k t:ℝ) :
    profilePressure p η k t=tangentPressure p η k t+|k*t+tangentForce (sortedD p η) k t| := by
  unfold profilePressure tangentPressure tangentForce;dsimp only;rw [mul_comm (rhoLevel _ _ _)]

theorem unclamp_profile_cost {p:Region} {η k:ℝ} (h:Independent.allowed p η) (hk:0<k) (t:ℝ) :
    let R:=chartRadius (sortedD p η) k
    |profilePressure p η k t-profileSampler p η k t|≤k*|t-chartClamp R t| := by
  let D:=sortedD p η;let R:=chartRadius D k;let u:=chartClamp R t
  change |profilePressure p η k t-profilePressure p η k u|≤k*|t-u|
  by_cases ht:t∈Icc (-R) R
  · have eq:u=t:=chart_clamp_id ht
    rw [eq,sub_self,sub_self,abs_zero,mul_zero]
  · have out:t<start D k ∨ stop D k≤t:=by
      by_contra! no;obtain ⟨a,b⟩:=clipping_extremes D k;exact ht ⟨a.le.trans no.1,no.2.le.trans b.le⟩
    have z:rhoLevel D k t=0:=outside_zero (sorted_pos h) (sorted_order p η) hk out
    have y:rhoLevel D k u=0:=clip_outside_support (sorted_pos h) (sorted_order p η) hk out
    change |(2*rhoLevel D k t*_+|k*t+_*rhoLevel D k t|)-
      (2*rhoLevel D k u*_+|k*u+_*rhoLevel D k u|)|≤_
    rw [z,y];simp only [mul_zero,zero_mul,zero_add,add_zero]
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    rw [←mul_sub,abs_mul,abs_of_pos hk]

theorem genuine_unclipped_handle_sampler {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (w:∀n,Point n)
    (S:∀n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>empirical (position (w n)) (profilePressure p η k)) atTop
      (𝓝 (predictedHandleCoefficient (sortedD p η) k)) := by
  let D:=sortedD p η;let R:=chartRadius D k
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  obtain ⟨ab,cd⟩:=strict_sorted_doublets η ha hb
  have cr:Continuous (rhoLevel D k):=strict_density_cont (sorted_pos h) ab cd kp
  have cv:Continuous (phaseLevel D k):=voltage_cont (sorted_pos h) (sorted_order p η)
  have cf:Continuous (profilePressure p η k):=by
    change Continuous (fun t=>2*rhoLevel D k t*handleMass p (η-phaseLevel D k t) 0+
      |(k:ℝ)*t+(D.e-D.sum*phaseLevel D k t)*rhoLevel D k t|)
    unfold handleMass;fun_prop
  obtain ⟨_,B,bd⟩:=profile_sampler_regular h kp ha hb
  have growth(t:ℝ):|profilePressure p η k t|≤(B+k*R)+k*|t|:=by
    let f:=profilePressure p η k t;let g:=profileSampler p η k t
    have zz:|f|≤|f-g|+|g|:=by simpa using abs_sub_le f g 0
    have est:=unclamp_profile_cost h kp t
    have tri:=abs_sub t (chartClamp R t)
    have ub:=abs_le.mpr (chart_clamp_mem (chart_pos D k).le t)
    change |f|≤_;change |f-g|≤(k:ℝ)*|t-chartClamp R t| at est
    linarith only [zz,est,bd t,mul_le_mul_of_nonneg_left tri kp.le,mul_le_mul_of_nonneg_left ub kp.le]
  have L:=genuine_radial_linear_growth hk h w S cf kp.le growth
  have eq:FlavorCertificate.average D k (profilePressure p η k)=predictedHandleCoefficient D k:=by
    change (∫t:ℝ,profilePressure p η k t*rhoLevel D k t)=_
    have z(t:ℝ):profilePressure p η k t*rhoLevel D k t=
        localHandleDensity p η k t (rhoLevel D k t) (phaseLevel D k t):=by
      dsimp [profilePressure,localHandleDensity,D];ring
    simp only [z];exact exact_continuum_handle_coefficient h kp
  change Tendsto _ atTop (𝓝 (FlavorCertificate.average D k (profilePressure p η k))) at L
  rwa [eq] at L

#print axioms genuine_unclipped_handle_sampler
#print axioms original_absolute_row
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
