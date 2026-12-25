import AdS4CFT3.TwistedFlavorContinuum
import AdS4CFT3.TwistedFlavorPairMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! # Four-channel continuum Bethe minimax at every positive level
The coefficient in the continuum functional is the actual radial integral
of the original four dilogarithms, not a polynomial inserted by hand. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Charges MeasureTheory Set Filter
open AlgebraicBethe.Flavor AlgebraicBethe.Flavor.Independent
def sortedD (p:Region)(η:ℝ):Charges:=⟨Real.pi/2+η-p.α,Real.pi/2+η+p.α,Real.pi/2-η-p.β,Real.pi/2-η+p.β⟩
theorem sorted_pos {p:Region}{η:ℝ}(h:allowed p η):(sortedD p η).positive:=by
  obtain ⟨l,r⟩:=h;unfold lower at l;unfold upper at r
  unfold sortedD positive;dsimp;exact ⟨by linarith,by linarith [p.α0],by linarith,by linarith [p.β0]⟩
theorem sorted_order (p:Region)(η:ℝ):(sortedD p η).ordered:=by
  unfold sortedD ordered;dsimp;constructor <;>linarith [p.α0,p.β0]
theorem sorted_sum (p:Region)(η:ℝ):(sortedD p η).sum=2*Real.pi:=by unfold sortedD Charges.sum;dsimp;ring
theorem sorted_volt (p:Region)(η v:ℝ):volt (sortedD p η) v↔η-v∈Icc (lower p) (upper p):=by
  unfold volt sortedD lower upper;simp only [mem_Icc];constructor <;>rintro ⟨l,r⟩ <;>constructor <;>linarith
theorem mass_physical (p:Region)(η v:ℝ):FourPotential.mass p (η-v)=P (sortedD p η) v:=by
  unfold FourPotential.mass P sortedD Charges.sum e T;dsimp;ring
theorem kernel_coefficient {p:Region}{η v:ℝ}(hv:volt (sortedD p η) v):
    2*(∫s:ℝ in Ioi 0,FourPotential.V p s (η-v))=P (sortedD p η) v:=(FourPotential.V_mass ((sorted_volt p η v).1 hv)).trans (mass_physical p η v)
def rhoLevel (D:Charges)(k t:ℝ):ℝ:=Real.sqrt k*rho D (price D) (Real.sqrt k*t)
def phaseLevel (D:Charges)(k t:ℝ):ℝ:=phase D (price D) (Real.sqrt k*t)
def levelValue (D:Charges)(k:ℝ)(r v:ℝ→ℝ):ℝ:=∫t:ℝ,loss D (k*t) (r t) (v t)
theorem scaleLoss (D:Charges)(d t r v:ℝ):loss D (d^2*t) (d*r) v=d^2*loss D (d*t) r v:=by unfold loss;ring
theorem integral_scale {d:ℝ}(hd:0<d)(f:ℝ→ℝ):(∫t:ℝ,f (d*t))=d⁻¹*(∫t:ℝ,f t):=by
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hd),smul_eq_mul]
theorem level_normalized {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k):(∫t:ℝ,rhoLevel D k t)=1:=by
  let d:=Real.sqrt k;have hd:0<d:=Real.sqrt_pos.mpr hk
  change (∫t:ℝ,d*rho D (price D) (d*t))=1
  rw [integral_const_mul,integral_scale hd,normalized H ho,mul_one,mul_inv_cancel₀ hd.ne']
theorem level_rho_int {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k):Integrable (rhoLevel D k):=
  ((rho_integrable H ho (price_pos H)).comp_mul_left' (Real.sqrt_pos.mpr hk).ne').const_mul _
theorem level_point {D:Charges}(H:D.positive){k:ℝ}(hk:0<k)(t:ℝ):
    KKT D (Real.sqrt k*price D) (k*t) (rhoLevel D k t) (phaseLevel D k t):=by
  let d:=Real.sqrt k;let r:=rho D (price D) (d*t);let v:=phase D (price D) (d*t)
  have hd:0<d:=Real.sqrt_pos.mpr hk;have sq:d^2=k:=Real.sq_sqrt hk.le
  have K:KKT D (price D) (d*t) r v:=site_kkt H (price_pos H) _
  have S:slope D (k*t) (d*r) v=d*slope D (d*t) r v:=by rw [←sq];unfold slope;ring
  have F:J D (k*t) (d*r) v=d*J D (d*t) r v:=by rw [←sq];unfold J;ring
  change KKT D (d*price D) (k*t) (d*r) v;refine ⟨mul_nonneg hd.le K.density,K.angle,S ▸ mul_le_mul_of_nonneg_left K.price hd.le,?_,?_⟩
  · rw [S];linear_combination d^2*K.vacuum
  · intro b hb;rw [F];convert mul_nonneg (sq_nonneg d) (K.contact b hb) using 1 <;>ring
theorem level_saddle_int {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k):
    Integrable (fun t=>loss D (k*t) (rhoLevel D k t) (phaseLevel D k t)):=by
  let d:=Real.sqrt k;have hd:0<d:=Real.sqrt_pos.mpr hk;have sq:d^2=k:=Real.sq_sqrt hk.le
  change Integrable (fun t=>loss D (k*t) (d*rho D (price D) (d*t)) (phase D (price D) (d*t)))
  simp only [←sq,scaleLoss]
  exact ((saddle_integrable H ho (price_pos H)).comp_mul_left' hd.ne').const_mul _
theorem level_saddle_value {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k):
    levelValue D k (rhoLevel D k) (phaseLevel D k)=Real.sqrt k*(2*price D/3):=by
  let d:=Real.sqrt k;have hd:0<d:=Real.sqrt_pos.mpr hk;have sq:d^2=k:=Real.sq_sqrt hk.le
  change (∫t:ℝ,loss D (k*t) (d*rho D (price D) (d*t)) (phase D (price D) (d*t)))=_
  have E(t:ℝ):loss D (k*t) (d*rho D (price D) (d*t)) (phase D (price D) (d*t))=d^2*(fun x=>loss D x (rho D (price D) x) (phase D (price D) x)) (d*t):=by rw [←sq,scaleLoss]
  simp only [E];rw [integral_const_mul,integral_scale hd (fun x=>loss D x (rho D (price D) x) (phase D (price D) x)),show (∫x:ℝ,loss D x (rho D (price D) x) (phase D (price D) x))=2*price D/3 from saddle_value H ho]
  change d^2*(d⁻¹*(2*price D/3))=d*(2*price D/3);field_simp
theorem level_minimax {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k)(r b:ℝ→ℝ)
    (R:Integrable r)(N:(∫t:ℝ,r t)=1)(P0:0≤ᵐ[volume] r)(B:∀ᵐ t:ℝ,volt D (b t))
    (I:Integrable (fun t=>loss D (k*t) (r t) (phaseLevel D k t)))
    (U:Integrable (fun t=>loss D (k*t) (rhoLevel D k t) (b t))):
    levelValue D k (rhoLevel D k) b≤Real.sqrt k*(2*price D/3) ∧
    Real.sqrt k*(2*price D/3)≤levelValue D k r (phaseLevel D k):=by
  let μ:=Real.sqrt k*price D;let s:=rhoLevel D k;let v:=phaseLevel D k
  have A:Integrable (fun t=>loss D (k*t) (s t) (v t)):=level_saddle_int H ho hk
  have S:Integrable s:=level_rho_int H ho hk
  have sn:0≤D.sum:=by rcases H with ⟨a,b,c,d⟩;unfold Charges.sum;positivity
  rw [←level_saddle_value H ho hk]
  constructor
  · apply integral_mono_ae U A;filter_upwards [B] with t ht
    have p:=voltage_gap (level_point H hk t) ht
    have e:=mul_nonneg (mul_nonneg (div_nonneg sn (by norm_num:0≤(2:ℝ))) (sq_nonneg (s t))) (sq_nonneg (b t-v t))
    exact sub_nonneg.mp (e.trans p)
  · have L:Integrable (fun t=>μ*(r t-s t)):=(R.sub S).const_mul μ
    have E:(∫t:ℝ,loss D (k*t) (s t) (v t)+μ*(r t-s t))≤levelValue D k r v:=by
      apply integral_mono_ae (A.add L) I;filter_upwards [P0] with t ht
      have K:=level_point H hk t
      exact (le_add_of_nonneg_right (mul_nonneg (P_nonneg H ho K.angle) (sq_nonneg (r t-s t)))).trans (density_floor K ht)
    rw [integral_add (f:=fun t=>loss D (k*t) (s t) (v t)) (g:=fun t=>μ*(r t-s t)) A L,integral_const_mul,integral_sub R S,N,show (∫t:ℝ,s t)=1 from level_normalized H ho hk,sub_self,mul_zero,add_zero] at E
    exact E
#print axioms kernel_coefficient
#print axioms level_saddle_value
#print axioms level_minimax
end AdS4CFT3.Twisted.FlavorCertificate
