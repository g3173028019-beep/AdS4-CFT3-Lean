import AdS4CFT3.TwistedFlavorVoltagePushforward
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! # Explicit continuous density of the angular Cartan observable
The ordinary central chamber pushes forward by a fractional linear map.
Its Jacobian gives an inverse cube, while the two endpoint atoms are not
included in this absolutely continuous term. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Set MeasureTheory
def mdet (a c l r:ℝ):ℝ:=l*r*(a+c)
def mden (a c l r v:ℝ):ℝ:=r*(a-v)+l*(v+c)
def middleKernel (a c l r v:ℝ):ℝ:=(mdet a c l r)^2/(mden a c l r v)^3
theorem mix_positive {l r u:ℝ}(lp:0<l)(rp:0<r)(hu:u∈Icc (0:ℝ) 1):0<mix l r u:=by
  rcases hu.1.eq_or_lt with z|p
  · rw [←z];simpa [mix] using lp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) lp.le) (mul_pos p rp)
theorem mix_hasDeriv (l r u:ℝ):HasDerivAt (mix l r) (r-l) u:=by
  have h:=(((hasDerivAt_id' u).const_sub 1).mul_const l).add ((hasDerivAt_id' u).mul_const r)
  apply h.congr_deriv;ring
theorem mob_hasDeriv {a c l r u:ℝ}(nz:mix l r u≠0):HasDerivAt (mob a c l r) (mdet a c l r/(mix l r u)^2) u:=by
  apply ((mix_hasDeriv (-c*l) (a*r) u).div (mix_hasDeriv l r u) nz).congr_deriv
  unfold mdet mix;ring
theorem den_on_mob {a c l r u:ℝ}(nz:mix l r u≠0):mden a c l r (mob a c l r u)=mdet a c l r/mix l r u:=by
  unfold mden mob;field_simp [nz];unfold mix mdet;ring
theorem mob_integral {a c l r:ℝ}(ac:0<a+c)(lp:0<l)(rp:0<r){f:ℝ→ℝ}(hf:Continuous f):
    (∫u in (0:ℝ)..1,f (mob a c l r u)*mix l r u)=∫v in (-c)..a,f v*middleKernel a c l r v:=by
  let m:=mix l r;let v:=mob a c l r;let K:=mdet a c l r;let D:=mden a c l r
  let g:=fun t=>f t*middleKernel a c l r t;let v':=fun u=>K/(m u)^2
  have kp:0<K:=mul_pos (mul_pos lp rp) ac
  have pos(t:ℝ)(h:t∈uIcc (0:ℝ) 1):0<m t:=mix_positive lp rp (by simpa only [uIcc_of_le zero_le_one] using h)
  have vv(t:ℝ)(h:t∈uIcc (0:ℝ) 1):HasDerivAt v (v' t) t:=mob_hasDeriv (pos t h).ne'
  have C:Continuous m:=by unfold m mix;fun_prop
  have cp:ContinuousOn v' (uIcc (0:ℝ) 1):=continuousOn_const.div (C.pow 2).continuousOn (fun t h=>show (m t)^2≠0 from pow_ne_zero 2 (pos t h).ne')
  have Dc:Continuous D:=by unfold D mden;fun_prop
  have gn(t:ℝ)(h:t∈v '' (uIcc (0:ℝ) 1)):D t≠0:=by
    obtain ⟨u,hu,rfl⟩:=h;change mden a c l r (mob a c l r u)≠0
    rw [den_on_mob (pos u hu).ne'];exact div_ne_zero kp.ne' (pos u hu).ne'
  have gc:ContinuousOn g (v '' (uIcc (0:ℝ) 1)):=hf.continuousOn.mul (continuousOn_const.div (Dc.pow 3).continuousOn (fun t h=>show (D t)^3≠0 from pow_ne_zero 3 (gn t h)))
  have M:=intervalIntegral.integral_comp_mul_deriv' vv cp gc
  have both:v 0= -c ∧ v 1=a:=by dsimp [v,mob,mix];constructor <;>field_simp [lp.ne',rp.ne'] <;>ring
  rw [both.1,both.2] at M
  apply Eq.trans _ M;apply intervalIntegral.integral_congr;intro u hu
  have z:mix l r u≠0:=(pos u hu).ne'
  change f (mob a c l r u)*mix l r u=(f (mob a c l r u)*((mdet a c l r)^2/(mden a c l r (mob a c l r u))^3))*(mdet a c l r/(mix l r u)^2)
  rw [den_on_mob z];field_simp [kp.ne',z,K]
def middleDensity (D:Charges)(v:ℝ):ℝ:=let μ:=price D
  (tC D μ-tB D μ)*middleKernel D.a D.c (L D μ) (R D μ) v
theorem voltage_distribution {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k){f:ℝ→ℝ}(hf:Continuous f):
    (∫t,f (phaseLevel D k t)*rhoLevel D k t)=leftAtom D*f (-D.c)+rightAtom D*f D.a+(∫v in (-D.c)..D.a,f v*middleDensity D v):=by
  let μ:=price D;have p:0<μ:=price_pos H
  have l:0<L D μ:=by rcases H with ⟨a,b,c,d⟩;unfold L;positivity
  have r:0<R D μ:=by rcases H with ⟨a,b,c,d⟩;unfold R;positivity
  rw [voltage_three_pieces H ho hk hf,mob_integral (add_pos H.1 H.2.2.1) l r hf,←intervalIntegral.integral_const_mul]
  congr 1;apply intervalIntegral.integral_congr;intro v _;unfold middleDensity;ring
#print axioms voltage_distribution
end AdS4CFT3.Twisted.FlavorCertificate
