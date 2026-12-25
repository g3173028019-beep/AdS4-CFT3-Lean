import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinal
/-!
# Full longitudinal electric RN source chart

EJL (arXiv:1005.4075), (4.13)–(4.18) specify the
invariant metric/electric sources and normal coefficient rows.
We retain all metric source components, including the independent
transverse normal metric source. The physical two master
solutions already established at arbitrary causal frequency
continue to solve this full invariant graph; the additional
normal-coefficient dependence is a local contact.
-/
noncomputable section
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

structure MetricSources where
  tt : ℂ
  tx : ℂ
  xx : ℂ
  yy : ℂ

structure ElectricSources where
  atSource : ℂ
  axSource : ℂ

def invMetric (a q w:ℂ) (M:MetricSources):ℂ:=
  a*(2*w*q*M.tx+w^2*M.xx-q^2*M.tt+(q^2-w^2)*M.yy)

def invElectric (a q w:ℂ) (A:ElectricSources):ℂ:=
  a*q*(q*A.atSource+w*A.axSource)

/-- Multiplying the published source relation for Φ^(0) by K. -/
def fullTrace (a K ν c:ℂ) (M:MetricSources) (E J:ℂ):ℂ:=
  -(3/4:ℂ)*c*E-ν*K*J+c^2/4*M.yy-a*K/2*M.tt

def energyContact (a:ℂ) (M:MetricSources):ℂ:=(1+a)*M.yy
def chargeContact (a K ν:ℂ) (M:MetricSources) (h:ℂ):ℂ:=
  -a/(2*ν*K)*h+a/ν*M.yy-a/(2*ν)*M.tt

lemma root_sum (a K:ℝ):rootP a K+rootM a K=3*(1+a):=by
  unfold rootP rootM c0
  ring

lemma full_trace_contact {a K ν c e:ℂ} (k:K≠0) (n:ν≠0)
    (sum:c+e=3*(1+a)) (prod:c*e= -4*a*K)
    (M:MetricSources) (h E J:ℂ):
    fullTrace a K ν c M (E+energyContact a M) (J+chargeContact a K ν M h)=
      -(3/4:ℂ)*c*E-ν*K*J+a*h/2:=by
  unfold fullTrace energyContact chargeContact
  field_simp [k,n]
  linear_combination (norm:=ring) 2*c*M.yy*sum - 2*M.yy*prod

lemma full_traces_contact {a K ν:ℝ} (ha:0≤a) (K0:0<K) (ν0:ν≠0)
    (M:MetricSources) (h E J:ℂ):
    fullTrace a K ν (rootP a K) M (E+energyContact a M) (J+chargeContact a K ν M h)=
      -(3/4:ℂ)*(rootP a K:ℂ)*E-(ν:ℂ)*(K:ℂ)*J+(a:ℂ)*h/2 ∧
    fullTrace a K ν (rootM a K) M (E+energyContact a M) (J+chargeContact a K ν M h)=
      -(3/4:ℂ)*(rootM a K:ℂ)*E-(ν:ℂ)*(K:ℂ)*J+(a:ℂ)*h/2:=by
  have s:(rootP a K:ℂ)+(rootM a K:ℂ)=3*(1+(a:ℂ)):=by exact_mod_cast root_sum a K
  have p:(rootP a K:ℂ)*(rootM a K:ℂ)=-4*(a:ℂ)*(K:ℂ):=by exact_mod_cast root_product ha K0.le
  exact ⟨full_trace_contact (ofReal_ne_zero.mpr K0.ne') (ofReal_ne_zero.mpr ν0) s p M h E J,
    full_trace_contact (ofReal_ne_zero.mpr K0.ne') (ofReal_ne_zero.mpr ν0)
      (by rw [add_comm,s]) (by rw [mul_comm,p]) M h E J⟩

def fullEnergy (a:ℝ) (R:Readout) (M:MetricSources) (h z:ℂ):ℂ:=
  R.energy h z+energyContact a M

def fullCharge (a K ν:ℝ) (R:Readout) (M:MetricSources) (h z:ℂ):ℂ:=
  R.charge h z+chargeContact a K ν M h

/-- True regular global master solutions for arbitrary metric
sources, with no division by frequency. h,z represent the two
invariants, in particular invMetric and invElectric. -/
theorem actual_full_sources {a K ν:ℝ} {s:ℂ} (ha:0<a) (hot:a<3)
    (K0:0<K) (ν0:ν≠0) (causal:0≤s.re)
    (M:MetricSources) (h z:ℂ):
    let R:=densityResponse ha.le hot K0 causal ν
    ∃Y D X Q:ℝ→ℂ,
      Regular a K (rootP a K) s Y D ∧ Regular a K (rootM a K) s X Q ∧
      robin K (rootP a K) s Y D=sourcePlus a K ν h z ∧
      robin K (rootM a K) s X Q=sourceMinus a K ν h z ∧
      Y 0=fullTrace a K ν (rootP a K) M (fullEnergy a R M h z) (fullCharge a K ν R M h z) ∧
      X 0=fullTrace a K ν (rootM a K) M (fullEnergy a R M h z) (fullCharge a K ν R M h z):=by
  dsimp only
  obtain ⟨Y,D,X,Q,A,B,yr,xr,yt,xt⟩:=actual_two_master_sources ha hot K0 ν0 causal h z
  let R:=densityResponse ha.le hot K0 causal ν
  have C:=full_traces_contact ha.le K0 ν0 M h (R.energy h z) (R.charge h z)
  exact ⟨Y,D,X,Q,A,B,yr,xr,yt.trans C.1.symm,xt.trans C.2.symm⟩

/-- Uniqueness of the entire electric longitudinal density readout
from the full published UV normal coefficient rows. -/
theorem full_readout_unique {a K ν:ℝ} {s:ℂ} (ha:0<a) (hot:a<3)
    (K0:0<K) (ν0:ν≠0) (causal:0≤s.re)
    (M:MetricSources) (h z E J:ℂ) {Y D X Q:ℝ→ℂ}
    (A:Regular a K (rootP a K) s Y D) (B:Regular a K (rootM a K) s X Q)
    (yr:robin K (rootP a K) s Y D=sourcePlus a K ν h z)
    (xr:robin K (rootM a K) s X Q=sourceMinus a K ν h z)
    (yt:Y 0=fullTrace a K ν (rootP a K) M E J)
    (xt:X 0=fullTrace a K ν (rootM a K) M E J):
    let R:=densityResponse ha.le hot K0 causal ν
    E=fullEnergy a R M h z ∧ J=fullCharge a K ν R M h z:=by
  dsimp only
  let U:=E-energyContact a M
  let V:=J-chargeContact a K ν M h
  have hE:U+energyContact a M=E:=by unfold U;ring
  have hJ:V+chargeContact a K ν M h=J:=by unfold V;ring
  have C:=full_traces_contact ha.le K0 ν0 M h U V
  rw [hE,hJ] at C
  have hR:=longitudinal_readout_unique ha hot K0 ν0 causal h z U V A B yr xr
    (yt.trans C.1) (xt.trans C.2)
  unfold fullEnergy fullCharge
  rw [←hR.1,←hR.2,hE,hJ]
  exact ⟨rfl,rfl⟩

/-- Earlier h-only source choice is not a missing contact. -/
theorem metric_slice_contacts {a K ν:ℂ} (K0:K≠0) (ν0:ν≠0) (h:ℂ):
    energyContact a ⟨-h/K,0,0,0⟩=0 ∧
    chargeContact a K ν ⟨-h/K,0,0,0⟩ h=0:=by
  constructor
  · simp [energyContact]
  · unfold chargeContact
    dsimp
    field_simp [K0,ν0]
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

