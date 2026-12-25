import AdS4CFT3.ThermalHairPolarSpectralMetricTerminals
import AdS4CFT3.ThermalHairPolarSpectralMomentumLaw

/-!
# Holomorphic conserved longitudinal response on the common spectral disk

The finite directional momentum (DS J−2zrDm) is not assumed to converge.
Its exact first-order Einstein identity, uniform short-wave remainder and
background lapse equation give a common integrable O(r^{-7/4}) derivative.
The terminal value and all first frequency derivatives are recovered
from the finite-radius analytic responses on compact subdisks.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real MeasureTheory UniformBoundary
open scoped Topology

variable {Ω : Set ℂ} {a c M L g γ lam : ℝ} {D S Z φ p : ℝ→ℝ} {y : ℂ→ℝ→Cell}

structure ArealDensity (a γ : ℝ) (D S Z p : ℝ→ℝ) : Prop where
  lapse : ∀r,a<r → 0<D r
  speed : ∀r,a<r → 0<S r
  lapseJet : ∀r,a<r → DifferentiableAt ℝ D r
  speedJet : ∀r,a<r → DifferentiableAt ℝ S r
  redshift : ∀r,a<r → Z r=deriv S r+S r*(deriv D r/D r)
  einstein : ∀r,a<r → deriv D r=γ*r*(p r)^2*D r

theorem ArealDensity.enthalpy (A : ArealDensity a γ D S Z p) {r : ℝ} (h : a<r) :
    HasDerivAt (fun t=>D t*S t) (D r*Z r) r:=by
  apply ((A.lapseJet _ h).hasDerivAt.fun_mul (A.speedJet _ h).hasDerivAt).congr_deriv
  rw [A.redshift _ h];field_simp [(A.lapse _ h).ne'] <;> ring

def momentumVelocity (D : ℝ→ℝ) (q : ℝ→Geo) (γ lam : ℂ) (y : ℂ→ℝ→Cell) (r : ℝ) (z : ℂ) :=
  -2*z*((r:ℂ)*((deriv D r:ℝ):ℂ)*y z r 2+(D r:ℂ)*cutRemainder q γ lam y r z 2)

theorem true_momentum_normal (A : ArealDensity a γ D S Z p) (F : GeometricRates D S Z φ p)
    (W : WindowFlow Ω c M L (actualGeo D S Z φ p g) γ lam y) (T : ℝ) (domain : ∀z∈Ω,‖z‖≤T)
    {d B : ℝ} (cD : c≤d) (N : MetricWindow Ω d B (actualGeo D S Z φ p g) γ lam y) :
    ∃b K : ℝ,d≤b ∧ 0≤K ∧ CommonNormal Ω b (momentumCut D S y) (momentumVelocity D (actualGeo D S Z φ p g) γ lam y)
      (fun r=>K*r^(-(7/4):ℝ)) := by
  obtain ⟨P,pp,ep⟩:=F.lapse_envelope γ ((eventually_gt_atTop a).mono (fun r e=>A.einstein r e))
  obtain ⟨t,tl⟩:=eventually_atTop.mp ep
  let b:=max d (max t (a+1));have db:d≤b:=le_max_left ..
  have tb:t≤b:=(le_max_left ..).trans (le_max_right ..)
  have ab:a<b:=(lt_add_one _).trans_le ((le_max_right ..).trans (le_max_right ..))
  have bp:=zero_lt_one.trans (N.cutoff.trans_le db)
  let K:=2*|T| * (P*(2*|L|)+P*B)
  have bn:=N.nonneg;have kn:0≤K:=by dsimp [K];positivity
  refine ⟨b,K,db,kn,⟨?_,?_,(integrableOn_Ioi_rpow_of_lt (by norm_num : (-(7/4):ℝ)< -1) bp).const_mul _⟩⟩
  · intro z hz r h
    exact W.momentum_cut_jet hz (cD.trans (db.trans h)) (A.speed _ (ab.trans_le h)) rfl rfl rfl
      (A.lapseJet _ (ab.trans_le h)).hasDerivAt (A.enthalpy (ab.trans_le h))
  · intro z hz r h
    let e:=cutRemainder (actualGeo D S Z φ p g) γ lam y r z
    have rp:=bp.trans_le h;have r1:=N.cutoff.le.trans (db.trans h)
    obtain ⟨dp,dq⟩:=tl r (tb.trans h)
    have yl:‖y z r 2‖≤2*|L|:=(norm_le_pi_norm _ _).trans (((W.uniform_decay hz (cD.trans (db.trans h))).1).trans
      (mul_le_mul_of_nonneg_left (le_abs_self L) (by norm_num)))
    have zt:‖z‖≤|T|:=(domain z hz).trans (le_abs_self T)
    have dr:‖(r:ℂ)*((deriv D r:ℝ):ℂ)‖≤P/r^(7/4:ℝ):=by
      rw [←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
      apply dq.trans;apply div_le_div_of_nonneg_left pp (Real.rpow_pos_of_pos rp _)
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le r1 (by norm_num : (7/4:ℝ)≤2)
    have area:‖e 2‖≤B/r^(7/4:ℝ):=(N.force z hz r (db.trans h)).2
    have dd:‖(D r:ℂ)‖≤P:=by simpa only [Complex.norm_real,Real.norm_eq_abs] using dp
    change ‖(-2:ℂ)*z*((r:ℂ)*((deriv D r:ℝ):ℂ)*y z r 2+(D r:ℂ)*e 2)‖≤_
    rw [norm_mul,norm_mul];norm_num
    have xy:=mul_le_mul dr yl (norm_nonneg _) (div_nonneg pp (Real.rpow_pos_of_pos rp _).le)
    have ab':=mul_le_mul dd area (norm_nonneg _) pp
    have plus:‖(r:ℂ)*((deriv D r:ℝ):ℂ)*y z r 2+(D r:ℂ)*e 2‖≤(P/r^(7/4:ℝ))*(2*|L|)+P*(B/r^(7/4:ℝ)):=by
      apply (norm_add_le ..).trans;simpa only [norm_mul] using add_le_add xy ab'
    apply (mul_le_mul (mul_le_mul_of_nonneg_left zt (by norm_num : (0:ℝ)≤2)) plus (norm_nonneg _) (by positivity)).trans_eq
    dsimp [K];rw [Real.rpow_neg rp.le];ring

theorem momentum_holomorphic {b K : ℝ} {q : ℝ→Geo} {γ lam : ℂ}
    (J : CommonNormal Ω b (momentumCut D S y) (momentumVelocity D q γ lam y) (fun r=>K*r^(-(7/4):ℝ)))
    (o : IsOpen Ω) (finite : ∀ᶠ r in atTop,DifferentiableOn ℂ (fun z=>y z r) Ω) {z₀ : ℂ} (h : z₀∈Ω) :
    AnalyticAt ℂ (terminal (momentumCut D S y)) z₀ ∧
    TendstoLocallyUniformlyOn (fun r=>deriv (momentumCut D S y r)) (deriv (terminal (momentumCut D S y))) atTop Ω := by
  have v:∀ᶠ r in atTop,DifferentiableOn ℂ (momentumCut D S y r) Ω:=by
    filter_upwards [finite] with r e
    have X (i : Fin 5):DifferentiableOn ℂ (fun z=>y z r i) Ω:=fun z p=>(differentiableWithinAt_pi.mp (e z p)) i
    unfold momentumCut;fun_prop
  obtain ⟨p,t⟩:=J.spectral_limit o v
  exact ⟨p.analyticAt (o.mem_nhds h),t⟩

#print axioms true_momentum_normal
#print axioms momentum_holomorphic
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
