import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! Complex limit arithmetic of the exact RN Darboux product at the sound corner, with all denominators and root factors explicit. -/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux

theorem sound_plus_limit_arithmetic {ι:Type*} {l:Filter ι} {k p s G P:ι→ℂ}
    {p0 z:ℂ} (p0ne:p0≠0) (z0:z+1/2≠0)
    (KN:∀ᶠ i in l,k i≠0) (PN:∀ᶠ i in l,p i≠0)
    (KL:Tendsto k l (𝓝 0)) (rp:Tendsto p l (𝓝 p0))
    (SG:Tendsto (fun i=>k i*G i) l (𝓝 0))
    (SL:Tendsto (fun i=>s i^2/k i) l (𝓝 z))
    (E:∀ᶠ i in l,((k i^2/(2*p i))*G i-k i/2-s i^2)*P i=
      -(k i^2/(2*p i)+p i/k i-G i)):
    Tendsto (fun i=>k i^2*P i) l (𝓝 (p0/(z+1/2))):=by
  have rp2:Tendsto (fun i=>2*p i) l (𝓝 (2*p0)):=rp.const_mul (2:ℂ)
  have nz2:(2:ℂ)*p0≠0:=mul_ne_zero (by norm_num) p0ne
  have rb:Tendsto (fun i=>1/(2*p i)) l (𝓝 (1/(2*p0))):=
    (tendsto_const_nhds (x:=(1:ℂ))).div rp2 nz2
  let den:=fun i=>(k i*G i)/(2*p i)-1/2-s i^2/k i
  let num:=fun i=>k i^3/(2*p i)+p i-k i*G i
  have D1:Tendsto (fun i=>(k i*G i)/(2*p i)) l (𝓝 (0*(1/(2*p0)))):=by
    simpa only [mul_one_div] using SG.mul rb
  have D2:Tendsto den l (𝓝 (0*(1/(2*p0))-1/2-z)):=(D1.sub_const _).sub SL
  have H:0*(1/(2*p0))-1/2-z= -(z+1/2):=by ring
  rw [H] at D2
  have N1:Tendsto (fun i=>k i^3/(2*p i)) l (𝓝 (0^3*(1/(2*p0)))):=by
    simpa only [mul_one_div] using (KL.pow 3).mul rb
  have N2:Tendsto num l (𝓝 (0^3*(1/(2*p0))+p0-0)):=(N1.add rp).sub SG
  have H':0^3*(1/(2*p0))+p0-0=p0:=by ring
  rw [H'] at N2
  have T:=N2.neg.div D2 (neg_ne_zero.mpr z0)
  simp only [neg_div_neg_eq] at T
  apply T.congr'
  have nz:∀ᶠ i in l,den i≠0:=D2.eventually_ne (neg_ne_zero.mpr z0)
  filter_upwards [KN,PN,E,nz] with i k0 p0' Ei Di
  change -num i/den i=k i^2*P i
  apply (div_eq_iff Di).mpr
  have A:k i*den i=(k i^2/(2*p i))*G i-k i/2-s i^2:=by
    unfold den
    field_simp [p0',k0] <;>ring
  have B:k i*(k i^2/(2*p i)+p i/k i-G i)=num i:=by
    unfold num
    field_simp [p0',k0] <;>ring
  calc
    -num i=k i*(-(k i^2/(2*p i)+p i/k i-G i)):=by rw [←B,mul_neg]
    _=k i*(((k i^2/(2*p i))*G i-k i/2-s i^2)*P i):=by rw [Ei]
    _=k i^2*P i*den i:=by rw [←A];ring

theorem sound_minus_limit_arithmetic {ι:Type*} {l:Filter ι} {k p s G P:ι→ℂ}
    {a p0 z:ℂ} (a0:a≠0) (p0ne:p0≠0) (z0:z≠0)
    (KN:∀ᶠ i in l,k i≠0) (PN:∀ᶠ i in l,p i≠0)
    (KL:Tendsto k l (𝓝 0)) (rp:Tendsto p l (𝓝 p0))
    (Gn:Tendsto G l (𝓝 (-(4*a/p0))))
    (SL:Tendsto (fun i=>s i^2/k i) l (𝓝 z))
    (E:∀ᶠ i in l,((k i*(-p i/(8*a)))*G i-k i/2-s i^2)*P i=
      -(k i*(-p i/(8*a))+(-4*a/p i)-G i)):
    Tendsto (fun i=>k i*P i) l (𝓝 0):=by
  have rB:Tendsto (fun i=> -p i/(8*a)) l (𝓝 (-p0/(8*a))):=rp.neg.div_const _
  have rM:Tendsto (fun i=> -4*a/p i) l (𝓝 (-4*a/p0)):=tendsto_const_nhds.div rp p0ne
  let den:=fun i=>(-p i/(8*a))*G i-1/2-s i^2/k i
  let num:=fun i=>k i*(-p i/(8*a))+(-4*a/p i)-G i
  have D:Tendsto den l (𝓝 ((-p0/(8*a))*(-(4*a/p0))-1/2-z)):=
    ((rB.mul Gn).sub_const _).sub SL
  have DH:(-p0/(8*a))*(-(4*a/p0))-1/2-z= -z:=by field_simp [a0,p0ne] <;>ring
  rw [DH] at D
  have N:Tendsto num l (𝓝 (0*(-p0/(8*a))+(-4*a/p0)-(-(4*a/p0)))):=
    ((KL.mul rB).add rM).sub Gn
  have NH:0*(-p0/(8*a))+(-4*a/p0)-(-(4*a/p0))=0:=by ring
  rw [NH] at N
  have T:=N.neg.div D (neg_ne_zero.mpr z0)
  simp only [neg_zero,zero_div] at T
  apply T.congr'
  have nz:∀ᶠ i in l,den i≠0:=D.eventually_ne (neg_ne_zero.mpr z0)
  filter_upwards [KN,E,nz] with i k0 Ei Di
  change -num i/den i=k i*P i
  apply (div_eq_iff Di).mpr
  have A:k i*den i=(k i*(-p i/(8*a)))*G i-k i/2-s i^2:=by
    unfold den
    field_simp [k0,a0] <;>ring
  change _= -num i at Ei
  rw [←A] at Ei
  linear_combination (norm:=ring) -Ei

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux
