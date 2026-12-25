import AdS4CFT3.HydroElectricRNFiniteKPolarEFGaugeCore
/-!
# Finite invariant-jet formulas for the actual EF component gauge

The algebraic gauge elimination expresses every transformed original
component in EF invariant values and actual first/second derivatives.
This module isolates the regular formula: in contrast to the original
Schwarzschild coordinate fields there is no division by f. It can
therefore be evaluated at the future horizon, with a smooth positive
invariant denominator H. The common inverse optical phase enters
linearly, as required for a mode on the true EF coordinate chart.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure EFInvariantJet where
  φ : ℂ
  φd : ℂ
  φdd : ℂ
  v : ℂ
  vd : ℂ

structure EFComponents where
  vv : ℂ
  vu : ℂ
  uu : ℂ
  vz : ℂ
  gaugeV : ℂ
  gaugeU : ℂ

def efVVPart (b:Background) (k:ℂ) (j:EFInvariantJet):ℂ:=
  let r:=radialFactor b
  let s:=efFrequency b k
  (2*s*b.x/b.K-2*b.f*r/b.H)*j.φd+
    (2*s/b.K+b.x*(1+(b.K+4*b.a*b.x^2)/b.H)-2*b.f*r*b.Hd/b.H^2)*j.φ+
    (-4*b.x^2/b.H-8*b.f*r/b.H^2)*j.v+8*b.f*b.x/(b.H*b.K)*j.vd

def efVV (b:Background) (k:ℂ) (j:EFInvariantJet):ℂ:=
  -b.x^2*(b.fp/2+efFrequency b k)*j.φ+b.f*efVVPart b k j
def efUU (b:Background) (j:EFInvariantJet):ℂ:=
  2*b.x/b.K*j.φdd+(4/b.K-4*radialFactor b/b.H)*j.φd-
    16*b.x/(b.H*b.q^2)*j.φ+16*b.x/(b.H*b.K)*j.vd
def efVU (b:Background) (k:ℂ) (j:EFInvariantJet):ℂ:=
  efVVPart b k j/2+b.f*efUU b j/2-
    b.x^2/2*(b.Hd/b.H*j.φ+4*j.v/b.H+j.φd)
def efVZ (b:Background) (k:ℂ) (j:EFInvariantJet):ℂ:=
  b.f*k*b.x/b.K*(j.φd+b.Hd/b.H*j.φ+4*j.v/b.H)-
    (b.w*b.x/b.q+k*b.x^2/2)*j.φ
def efGaugeV (b:Background) (k:ℂ) (j:EFInvariantJet):ℂ:=
  b.f/b.q^2*(b.x*(b.Hd/b.H*j.φ+j.φd)+4*b.x*j.v/b.H-j.vd/b.a)-
    efFrequency b k/b.q^2*(b.x*j.φ-j.v/b.a)-b.a*b.x^2/2*j.φ
def efGaugeU (b:Background) (j:EFInvariantJet):ℂ:= -j.vd/b.K

def efReadout (b:Background) (k:ℂ) (j:EFInvariantJet):EFComponents:=
  ⟨efVV b k j,efVU b k j,efUU b j,efVZ b k j,efGaugeV b k j,efGaugeU b j⟩

def rephasedInvariantJet (b:Background) (p:State) (k r:ℂ):EFInvariantJet:=
  ⟨r*p.Φ,r*efΦd b p k,r*efΦddExact b p k,r*p.V,r*efVd b p k⟩

lemma efReadout_vv (b:Background) (p:State) (k r:ℂ):
    (efReadout b k (rephasedInvariantJet b p k r)).vv=r*regularVV b p k:=by
  unfold efReadout efVV efVVPart rephasedInvariantJet regularVV regularVVPart
  dsimp only
  ring
lemma efReadout_vu (b:Background) (p:State) (k r:ℂ):
    (efReadout b k (rephasedInvariantJet b p k r)).vu=r*regularVU b p k:=by
  unfold efReadout efVU efUU efVVPart rephasedInvariantJet regularVU regularUU regularVVPart
  dsimp only
  ring
lemma efReadout_uu (b:Background) (p:State) (k r:ℂ):
    (efReadout b k (rephasedInvariantJet b p k r)).uu=r*regularUU b p k:=by
  unfold efReadout efUU rephasedInvariantJet regularUU
  dsimp only
  ring
lemma efReadout_vz (b:Background) (p:State) (k r:ℂ):
    (efReadout b k (rephasedInvariantJet b p k r)).vz=r*regularVZ b p k:=by
  unfold efReadout efVZ rephasedInvariantJet regularVZ
  dsimp only
  ring
lemma efReadout_gaugeV (b:Background) (p:State) (k r:ℂ):
    (efReadout b k (rephasedInvariantJet b p k r)).gaugeV=r*regularGaugeV b p k:=by
  unfold efReadout efGaugeV rephasedInvariantJet regularGaugeV
  dsimp only
  ring
lemma efReadout_gaugeU (b:Background) (p:State) (k r:ℂ):
    (efReadout b k (rephasedInvariantJet b p k r)).gaugeU=r*regularGaugeU b p k:=by
  unfold efReadout efGaugeU rephasedInvariantJet regularGaugeU
  dsimp only
  ring

/-- All six nonzero transformed fields equal the regular invariant
readout, including the actual inverse optical phase multiplier. -/
theorem ef_readout_all (b:Background) (N:Nonzero b) (p:State) (k r:ℂ)
    (K:k^2= -b.K) (C:compatC b p=0) (D:compatD b p=0):
    let e:=efReadout b k (rephasedInvariantJet b p k r)
    e.vv=r*transformedVV b p k ∧ e.vu=r*transformedVU b p k ∧
    e.uu=r*transformedUU b p k ∧ e.vz=r*transformedVZ b p k ∧
    e.gaugeV=r*transformedGaugeV b p ∧ e.gaugeU=r*transformedGaugeU b p k:=by
  dsimp only
  rw [efReadout_vv,efReadout_vu,efReadout_uu,efReadout_vz,efReadout_gaugeV,efReadout_gaugeU,
    metricVV_elimination b N p k K C D,metricVU_elimination b N p k K C D,
    metricUU_elimination b N p k K C D,metricVZ_elimination b N p k K C,
    gaugeV_elimination b N p k C,gaugeU_elimination b N p k]
  simp

/-- At a physical nonextremal RN horizon f=0, all six
coefficients are explicit finite rational expressions in
the actual EF invariant jets, and do not use divided f.
In particular the time field and gauge-v normal value are
independent of the second derivative at the horizon. -/
theorem ef_horizon_values (b:Background) (k:ℂ) (j:EFInvariantJet) (F:b.f=0):
    (efReadout b k j).vv= -b.x^2*(b.fp/2+efFrequency b k)*j.φ ∧
    (efReadout b k j).vz= -(b.w*b.x/b.q+k*b.x^2/2)*j.φ ∧
    (efReadout b k j).gaugeV= -efFrequency b k/b.q^2*(b.x*j.φ-j.v/b.a)-
      b.a*b.x^2/2*j.φ ∧
    (efReadout b k j).gaugeU= -j.vd/b.K:=by
  unfold efReadout efVV efVZ efGaugeV efGaugeU
  dsimp only
  rw [F]
  simp <;> constructor <;> ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
