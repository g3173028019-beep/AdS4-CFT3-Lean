import AdS4CFT3.TwistedVacuumLimsup
import AdS4CFT3.TwistedContinuumCertificate
/-! # Concrete bins for the continuum dual certificate
Left endpoints give a one-sided, not merely asymptotic, quadrature for
the concave quadratic background. The edge error therefore never weakens
the required finite lower bound. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Set Real
open AdS4CFT3.TwistedContinuumCertificate
def binWidth (M:ℕ):ℝ:=2*AdS4CFT3.TwistedContinuumCertificate.L/(M:ℝ)
def binBase {M:ℕ}(k:Fin M):ℝ:= -AdS4CFT3.TwistedContinuumCertificate.L+binWidth M*(k:ℝ)
theorem width_pos {M:ℕ}(hM:0<M):0<binWidth M:=by unfold binWidth;positivity [L_pos]
theorem base_inside {M:ℕ}(k:Fin M):binBase k∈Set.Icc (-AdS4CFT3.TwistedContinuumCertificate.L) AdS4CFT3.TwistedContinuumCertificate.L:=by
  have mp:0<(M:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  have kp:(k:ℝ)<M:=by exact_mod_cast k.isLt
  have k0:0≤(k:ℝ):=by positivity
  unfold binBase binWidth;constructor
  · linarith [mul_nonneg (show 0≤2*AdS4CFT3.TwistedContinuumCertificate.L/(M:ℝ) by positivity [L_pos]) k0]
  · have eq:2*AdS4CFT3.TwistedContinuumCertificate.L/(M:ℝ)*(M:ℝ)=2*AdS4CFT3.TwistedContinuumCertificate.L:=div_mul_cancel₀ _ mp.ne'
    linarith [mul_le_mul_of_nonneg_left kp.le (show 0≤2*AdS4CFT3.TwistedContinuumCertificate.L/(M:ℝ) by positivity [L_pos])]
private theorem quant_in {x:ℝ}(inr:x∈Set.Ico (-AdS4CFT3.TwistedContinuumCertificate.L) AdS4CFT3.TwistedContinuumCertificate.L):(x+AdS4CFT3.TwistedContinuumCertificate.L)/(2*AdS4CFT3.TwistedContinuumCertificate.L)∈Set.Ico 0 1:=by
  constructor
  · exact div_nonneg (by linarith [inr.1]) (by positivity [L_pos])
  · apply (div_lt_iff₀ (by positivity [L_pos])).2;linarith [inr.2]
def chartBin {M:ℕ}(hM:0<M)(x:ℝ):Option (Fin M):=
  if h:x∈Set.Ico (-AdS4CFT3.TwistedContinuumCertificate.L) AdS4CFT3.TwistedContinuumCertificate.L then some ⟨bin M ((x+AdS4CFT3.TwistedContinuumCertificate.L)/(2*AdS4CFT3.TwistedContinuumCertificate.L)),(bin_bounds hM (quant_in h)).1⟩ else none
theorem chart_outside {M:ℕ}(hM:0<M){x:ℝ}(h:chartBin hM x=none):x≤-AdS4CFT3.TwistedContinuumCertificate.L ∨ AdS4CFT3.TwistedContinuumCertificate.L≤x:=by
  unfold chartBin at h;split at h
  · simp at h
  · rename_i hx;by_cases a:x≤-AdS4CFT3.TwistedContinuumCertificate.L;exact Or.inl a;exact Or.inr (le_of_not_gt fun z=>hx ⟨le_of_not_ge a,z⟩)
theorem chart_inside {M:ℕ}(hM:0<M){x:ℝ}{k:Fin M}(h:chartBin hM x=some k):x∈Set.Icc (binBase k) (binBase k+binWidth M):=by
  unfold chartBin at h;split at h
  · rename_i hx;cases h
    obtain ⟨_,lo,hi⟩:=bin_bounds hM (quant_in hx)
    let j:=bin M ((x+AdS4CFT3.TwistedContinuumCertificate.L)/(2*AdS4CFT3.TwistedContinuumCertificate.L))
    change (j:ℝ)/(M:ℝ)≤(x+AdS4CFT3.TwistedContinuumCertificate.L)/(2*AdS4CFT3.TwistedContinuumCertificate.L) at lo
    change (x+AdS4CFT3.TwistedContinuumCertificate.L)/(2*AdS4CFT3.TwistedContinuumCertificate.L)<(j:ℝ)/(M:ℝ)+1/(M:ℝ) at hi
    change -AdS4CFT3.TwistedContinuumCertificate.L+2*AdS4CFT3.TwistedContinuumCertificate.L/(M:ℝ)*(j:ℝ)≤x ∧ x≤-AdS4CFT3.TwistedContinuumCertificate.L+2*AdS4CFT3.TwistedContinuumCertificate.L/(M:ℝ)*(j:ℝ)+2*AdS4CFT3.TwistedContinuumCertificate.L/(M:ℝ)
    have p:0<2*AdS4CFT3.TwistedContinuumCertificate.L:=by positivity [L_pos]
    have lo':=(le_div_iff₀ p).1 lo;have hi':=(div_lt_iff₀ p).1 hi;constructor <;> ring_nf at lo' hi' ⊢ <;>linarith
  · simp at h
theorem base_sq {M:ℕ}(hM:0<M):(∑k:Fin M,binBase k^2)=binWidth M^2*(M:ℝ)*((M:ℝ)^2+2)/12:=by
  have mp:0<(M:ℝ):=by exact_mod_cast hM
  have e(k:Fin M):binBase k^2=binWidth M^2*(centered M k^2+centered M k+1/4):=by
    have base:binBase k= -binWidth M*(centered M k+1/2):=by unfold binBase binWidth centered;field_simp [mp.ne'] <;>ring
    rw [base];ring
  simp_rw [e,←mul_sum,sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i=>centered M i^2) M,Fin.sum_univ_eq_sum_range (centered M) M,(centered_moments M).1,(centered_moments M).2]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_zero];ring
theorem background_quadrature {M:ℕ}(hM:0<M):
    binWidth M*(∑k:Fin M,background (binBase k))≤mu-optimalValue:=by
  have mp:0<(M:ℝ):=by exact_mod_cast hM
  have wp:=width_pos hM
  have eq(k:Fin M):background (binBase k)=rho0^2*(Real.pi/2)*(Real.pi/2)^2-(rho0^2*(Real.pi/4))*binBase k^2:=by
    unfold background;rw [mass_inside (base_inside k).1 (base_inside k).2];ring
  simp_rw [eq,sum_sub_distrib,←mul_sum,base_sq hM];simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have e:2*AdS4CFT3.TwistedContinuumCertificate.L*rho0^2*(Real.pi/2)*((Real.pi/2)^2-AdS4CFT3.TwistedContinuumCertificate.L^2/6)=mu-optimalValue:=by
    unfold AdS4CFT3.TwistedContinuumCertificate.L mu rho0 optimalValue
    field_simp [Real.pi_ne_zero,show Real.sqrt 2≠0 by positivity]
    rw [show (Real.sqrt 2)^4=((Real.sqrt 2)^2)^2 by ring,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    <;>ring
  rw [←e]
  have rem:0≤rho0^2*Real.pi*AdS4CFT3.TwistedContinuumCertificate.L^3/(3*(M:ℝ)^2):=by positivity [L_pos,Real.pi_pos]
  unfold binWidth
  calc
    _=2*AdS4CFT3.TwistedContinuumCertificate.L*rho0^2*(Real.pi/2)*((Real.pi/2)^2-AdS4CFT3.TwistedContinuumCertificate.L^2/6)-rho0^2*Real.pi*AdS4CFT3.TwistedContinuumCertificate.L^3/(3*(M:ℝ)^2):=by field_simp [mp.ne'] <;>ring
    _≤_:=by linarith
#print axioms background_quadrature
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

