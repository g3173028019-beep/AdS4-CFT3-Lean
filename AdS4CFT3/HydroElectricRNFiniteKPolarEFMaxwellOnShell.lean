import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellDensity
/-!
# Maxwell displacement reduces directly to the electric invariant

The two EF invariant equations imply an especially simple
gauge-independent density. In the actual regular EF gauge,
δ(√(-g)F^{vu})=-V and the other independent components are
-k V'/K and k s V/K. The first identity is an exact off-shell
linear combination of both coupled invariant equations; the
other two use no invariant equation. Thus no third derivative,
singular coordinate transformation, or covariance premise is
needed to verify the Maxwell conservation law.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def efPResidual (b:Background) (k:ℂ) (j:EFInvariantJet):ℂ:=
  b.f*j.φdd+(b.fp-2*efFrequency b k)*j.φd-
    (b.α+b.Hd*b.β)*j.φ-4*b.β*j.v

def efVResidual (b:Background) (k:ℂ) (j:EFInvariantJet) (vdd:ℂ):ℂ:=
  b.f*vdd+(b.fp-2*efFrequency b k)*j.vd-b.α*j.v-
    b.a*(b.H*b.β+b.fp-2*efFrequency b k)*j.φ-2*b.a*b.f*j.φd

def efGaugeAux (b:Background) (j:EFInvariantJet):ℂ:=
  b.x*(b.Hd/b.H*j.φ+j.φd)+4*b.x*j.v/b.H-j.vd/b.a

def efGaugeAuxD (b:Background) (j:EFInvariantJet) (vdd:ℂ):ℂ:=
  b.Hd/b.H*j.φ+j.φd+
  b.x*((b.Hdd*b.H-b.Hd^2)/b.H^2*j.φ+b.Hd/b.H*j.φd+j.φdd)+
  4*(j.v+b.x*j.vd)/b.H-4*b.x*j.v*b.Hd/b.H^2-vdd/b.a

def efGaugeVD (b:Background) (k:ℂ) (j:EFInvariantJet) (vdd:ℂ):ℂ:=
  b.fp/b.q^2*efGaugeAux b j+b.f/b.q^2*efGaugeAuxD b j vdd-
  efFrequency b k/b.q^2*(j.φ+b.x*j.φd-j.vd/b.a)-
  b.a*b.x*j.φ-b.a*b.x^2/2*j.φd

theorem density_vu_offshell (b:Background) (k:ℂ) (j:EFInvariantJet) (vdd:ℂ)
    (a0:b.a≠0) (q0:b.q≠0) (x0:b.x≠0) (H0:b.H≠0):
    let e:=efReadout b k j
    b.K*(efGaugeVD b k j vdd-efFrequency b k*e.gaugeU-b.a*e.vu+b.a*b.f*e.uu/2+j.v)=
      b.a*b.x*efPResidual b k j-efVResidual b k j vdd:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases j with ⟨P,Pd,Pdd,V,Vd⟩
  dsimp [efReadout,efGaugeVD,efGaugeAux,efGaugeAuxD,efGaugeU,efVU,efUU,efVVPart,
    efPResidual,efVResidual,Background.K,Background.fp,Background.Hd,Background.Hdd,
    Background.α,Background.β,radialFactor,efFrequency] at *
  field_simp [a0,q0,x0,H0]
  ring

theorem density_vu_onshell (b:Background) (k:ℂ) (j:EFInvariantJet) (vdd:ℂ)
    (a0:b.a≠0) (q0:b.q≠0) (x0:b.x≠0) (H0:b.H≠0)
    (P:efPResidual b k j=0) (V:efVResidual b k j vdd=0):
    let e:=efReadout b k j
    efGaugeVD b k j vdd-efFrequency b k*e.gaugeU-b.a*e.vu+b.a*b.f*e.uu/2= -j.v:=by
  dsimp only
  have H:=density_vu_offshell b k j vdd a0 q0 x0 H0
  dsimp only at H
  rw [P,V,mul_zero,sub_zero] at H
  have K:b.K≠0:=mul_ne_zero a0 (pow_ne_zero 2 q0)
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp H).resolve_left K)

lemma density_vz_invariant (b:Background) (k:ℂ) (j:EFInvariantJet):
    efDensVZ k (efReadout b k j)= -k/b.K*j.vd:=by
  unfold efDensVZ efReadout efGaugeU
  ring

lemma density_uz_invariant (b:Background) (k:ℂ) (j:EFInvariantJet)
    (a0:b.a≠0) (q0:b.q≠0) (H0:b.H≠0) (K:k^2= -b.K):
    efDensUZ b.a b.f k (efReadout b k j)=k*efFrequency b k/b.K*j.v:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases j with ⟨P,Pd,Pdd,V,Vd⟩
  dsimp [efDensUZ,efReadout,efVZ,efGaugeV,efGaugeU,Background.K,efFrequency] at *
  field_simp [a0,q0,H0]
  ring_nf
  rw [K]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
