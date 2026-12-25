import AdS4CFT3.TwistedFlavorProfileIntegral
/-! # Unconditional whole-line continuum minimax, all physical flavors
The candidate is a normalized nonnegative measure, not just a solution of
interior Euler equations. Density competitors range over the full real
line; voltage competitors can reach either physical wall on a set of
positive mass. The quantitative inequalities retain the actual gaps. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Charges Set MeasureTheory Filter
def price (D:Charges):ℝ:=Real.sqrt (2*D.prod)
theorem price_pos {D:Charges}(H:D.positive):0<price D:=by
  rcases H with ⟨a,b,c,d⟩;unfold price Charges.prod;positivity
theorem normalized {D:Charges}(H:D.positive)(ho:D.ordered):(∫t:ℝ,rho D (price D) t)=1:=by
  rw [rho_mass H ho (price_pos H)];exact (chemical_potential H (price_pos H).le).2 rfl
def value (D:Charges)(r v:ℝ→ℝ):ℝ:=∫t:ℝ,loss D t (r t) (v t)
theorem virial_site {D:Charges}(H:D.positive){μ:ℝ}(hμ:0<μ)(t:ℝ):
    loss D t (rho D μ t) (phase D μ t)=(t*flow D μ t+μ*rho D μ t)/2:=by
  have E:=(site_kkt H hμ t).vacuum;rw [←rho_phase H hμ t];unfold slope at E;unfold loss;linear_combination E/2
theorem saddle_integrable {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(hμ:0<μ):Integrable (fun t=>loss D t (rho D μ t) (phase D μ t)):=by
  simp only [virial_site H hμ]
  exact ((tflow_integrable H ho hμ).add ((rho_integrable H ho hμ).const_mul μ)).div_const 2
theorem saddle_value {D:Charges}(H:D.positive)(ho:D.ordered):
    value D (rho D (price D)) (phase D (price D))=2*price D/3:=by
  let μ:=price D
  have hμ:0<μ:=price_pos H
  have hR:=rho_integrable H ho hμ
  change (∫t:ℝ,loss D t (rho D μ t) (phase D μ t))=2*μ/3
  simp only [virial_site H hμ]
  rw [integral_div,integral_add (f:=fun t=>t*flow D μ t) (g:=fun t=>μ*rho D μ t) (tflow_integrable H ho hμ) (hR.const_mul μ),integral_const_mul,tflow_virial H ho hμ,show (∫t:ℝ,rho D μ t)=1 from normalized H ho];ring
theorem density_min_gap {D:Charges}(H:D.positive)(ho:D.ordered){r:ℝ→ℝ}
    (R:Integrable r)(N:(∫t:ℝ,r t)=1)(P0:0≤ᵐ[volume] r)
    (I:Integrable (fun t=>loss D t (r t) (phase D (price D) t)))
    (G:Integrable (fun t=>P D (phase D (price D) t)*(r t-rho D (price D) t)^2)):
    2*price D/3+(∫t:ℝ,P D (phase D (price D) t)*(r t-rho D (price D) t)^2)≤value D r (phase D (price D)):=by
  let μ:=price D;let s:=rho D μ;let v:=phase D μ
  have hμ:0<μ:=price_pos H;have S:=rho_integrable H ho hμ
  have A:Integrable (fun t=>loss D t (s t) (v t)):=saddle_integrable H ho hμ
  have B:Integrable (fun t=>μ*(r t-s t)):=(R.sub S).const_mul μ
  have E:(∫t:ℝ,loss D t (s t) (v t)+μ*(r t-s t)+P D (v t)*(r t-s t)^2)≤value D r v:=
    integral_mono_ae ((A.add B).add G) I (P0.mono (fun t hp=>density_floor (site_kkt H hμ t) hp))
  rw [integral_add (f:=fun t=>loss D t (s t) (v t)+μ*(r t-s t)) (g:=fun t=>P D (v t)*(r t-s t)^2) (A.add B) G,
    integral_add (f:=fun t=>loss D t (s t) (v t)) (g:=fun t=>μ*(r t-s t)) A B,integral_const_mul,integral_sub R S,N,show (∫t:ℝ,s t)=1 from normalized H ho,
    show (∫t:ℝ,loss D t (s t) (v t))=2*μ/3 from saddle_value H ho] at E
  simpa only [sub_self,mul_zero,add_zero] using E
theorem density_min {D:Charges}(H:D.positive)(ho:D.ordered){r:ℝ→ℝ}
    (R:Integrable r)(N:(∫t:ℝ,r t)=1)(P0:0≤ᵐ[volume] r)(I:Integrable (fun t=>loss D t (r t) (phase D (price D) t))):
    2*price D/3≤value D r (phase D (price D)):=by
  let μ:=price D;let s:=rho D μ;let v:=phase D μ;have hμ:0<μ:=price_pos H
  have S:=rho_integrable H ho hμ;have A:Integrable (fun t=>loss D t (s t) (v t)):=saddle_integrable H ho hμ
  have B:Integrable (fun t=>μ*(r t-s t)):=(R.sub S).const_mul μ
  have E:(∫t:ℝ,loss D t (s t) (v t)+μ*(r t-s t))≤value D r v:=by
    apply integral_mono_ae (A.add B) I;filter_upwards [P0] with t ht
    have K:=site_kkt H hμ t
    exact (le_add_of_nonneg_right (mul_nonneg (P_nonneg H ho K.angle) (sq_nonneg ((r t)-(s t))))).trans (density_floor K ht)
  rw [integral_add (f:=fun t=>loss D t (s t) (v t)) (g:=fun t=>μ*(r t-s t)) A B,integral_const_mul,integral_sub R S,N,show (∫t:ℝ,s t)=1 from normalized H ho,
    show (∫t:ℝ,loss D t (s t) (v t))=2*μ/3 from saddle_value H ho] at E
  simpa only [sub_self,mul_zero,add_zero] using E
theorem angular_max_gap {D:Charges}(H:D.positive)(ho:D.ordered){b:ℝ→ℝ}
    (hb:∀ᵐ t:ℝ,volt D (b t))(I:Integrable (fun t=>loss D t (rho D (price D) t) (b t)))
    (G:Integrable (fun t=>D.sum/2*(rho D (price D) t)^2*(b t-phase D (price D) t)^2)):
    value D (rho D (price D)) b+(∫t:ℝ,D.sum/2*(rho D (price D) t)^2*(b t-phase D (price D) t)^2)≤2*price D/3:=by
  let μ:=price D;let s:=rho D μ;let v:=phase D μ;have hμ:0<μ:=price_pos H
  have A:Integrable (fun t=>loss D t (s t) (v t)):=saddle_integrable H ho hμ
  have E:(∫t:ℝ,loss D t (s t) (b t)+D.sum/2*(s t)^2*(b t-v t)^2)≤∫t:ℝ,loss D t (s t) (v t):=by
    apply integral_mono_ae (I.add G) A;filter_upwards [hb] with t ht
    exact (le_sub_iff_add_le'.mp (voltage_gap (site_kkt H hμ t) ht))
  rw [integral_add (f:=fun t=>loss D t (s t) (b t)) (g:=fun t=>D.sum/2*(s t)^2*(b t-v t)^2) I G] at E
  exact E.trans_eq (saddle_value H ho)
#print axioms saddle_value
#print axioms density_min_gap
#print axioms angular_max_gap
end AdS4CFT3.Twisted.FlavorCertificate
