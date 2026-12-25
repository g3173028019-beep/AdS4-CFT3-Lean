import AdS4CFT3.HydroElectricRNViscousEntropyCurrent
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A global neutral AdS4-brane first-gradient traveling shock

For the uncharged planar saddle `p=r³`, `η=r²`, `s=4πr²`, and
`β=4π/(3r)`. Charge and diffusive charge current vanish identically;
thus the global finite-amplitude stress solution satisfies the entire
neutral stationary first-order constitutive system. This is not an
existence assertion for a nonlinear asymptotically AdS bulk solution.
-/
noncomputable section
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Neutral

def ηOf (p : ℝ) := p^(2/3:ℝ)
def βOf (p : ℝ) := (4*Real.pi/3)*p^(-1/3:ℝ)
def σOf (p : ℝ) := 4*Real.pi*ηOf p

theorem brane_chart {r : ℝ} (rp : 0<r) :
    ηOf (r^3)=r^2 ∧ βOf (r^3)=4*Real.pi/(3*r) ∧ σOf (r^3)=4*Real.pi*r^2 := by
  have n:(r:ℝ)^3=r^(3:ℝ) := (Real.rpow_natCast ..).symm
  have e:ηOf (r^3)=r^2 := by unfold ηOf; rw [n,←Real.rpow_mul rp.le]; norm_num
  refine ⟨e,?_,by rw [σOf,e]⟩
  unfold βOf; rw [n,←Real.rpow_mul rp.le,show (3:ℝ)*(-1/3)= -1 by ring,Real.rpow_neg_one]; ring

theorem beta_pos {p : ℝ} (pp : 0<p) : 0<βOf p := mul_pos (by positivity) (Real.rpow_pos_of_pos pp _)

theorem eta_pos {p : ℝ} (pp : 0<p) : 0<ηOf p := Real.rpow_pos_of_pos pp _

theorem beta_deriv {p : ℝ} (pp : 0<p) : HasDerivAt βOf (-βOf p/(3*p)) p := by
  apply ((Real.hasDerivAt_rpow_const (p:=(-1/3:ℝ)) (Or.inl pp.ne')).const_mul (4*Real.pi/3)).congr_deriv
  unfold βOf; rw [Real.rpow_sub_one pp.ne']; ring

theorem euler_current {p : ℝ} (pp : 0<p) : 3*βOf p*p=σOf p := by
  unfold σOf βOf ηOf
  rw [show (2/3:ℝ)=(-1/3:ℝ)+1 by ring,Real.rpow_add_one pp.ne']; ring

theorem pressure_positive_closed {A B L R : ℝ} (ap : 0<A) (rp : 0<R) (rl : R<L)
    (lt : L<1) (l : stressAt A B L=0) : ∀v∈Icc R L,0<pressureAt A B v := by
  have lp:0<L := rp.trans rl
  have h:=((conserved_iff lp lt (pressureAt A B L) (stressAt A B L) A B).2 ⟨rfl,rfl⟩).1
  rw [energyFlux,l,sub_zero] at h
  have d:0<1-L^2 := by nlinarith [mul_pos (sub_pos.mpr lt) (show 0<1+L by positivity)]
  have eq:=(div_eq_iff d.ne').mp h
  have p:0<pressureAt A B L := by by_contra! n; nlinarith only [eq,mul_pos ap d,mul_nonpos_of_nonneg_of_nonpos lp.le (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ)≤3) n)]
  intro v hv; apply p.trans_le; unfold pressureAt; gcongr <;> first | exact rp.trans_le hv.1 | exact hv.2

/-- All fields are defined and nonsingular from the left reservoir to
the right one. The neutral equation of state fixes the viscosity on the
entire stress orbit, rather than supplying a freely adjustable function. -/
theorem front_exists {A B L R : ℝ} (ap : 0<A) (rp : 0<R) (rl : R<L) (lt : L<1)
    (l : stressAt A B L=0) (r : stressAt A B R=0) :
    ∃v:ℝ→ℝ, IsStressFront A B L R (ηOf ∘ pressureAt A B) v ∧ v 0=(L+R)/2 ∧
      StrictAnti v ∧ ∀x,0<pressureAt A B (v x) := by
  let η:=ηOf ∘ pressureAt A B
  have p:=pressure_positive_closed ap rp rl lt l
  have ep (z:ℝ) (hz:z∈Icc R L):0<η z := eta_pos (p z hz)
  have pc:ContinuousOn (pressureAt A B) (Icc R L) := fun z hz=>(pressure_slope (rp.trans_le hz.1).ne').continuousAt.continuousWithinAt
  have ec:ContinuousOn η (Icc R L) := pc.rpow_const (fun z hz=>Or.inl (p z hz).ne')
  obtain ⟨v,V,mid⟩:=physical_stress_front ap rp rl lt ec ep l r
  exact ⟨v,V,mid,decreasing_velocity V rp lt (fun z hz=>ep z (Ioo_subset_Icc_self hz)),
    fun x=>p _ (Ioo_subset_Icc_self (V.interior x))⟩

def reservoirEntropy (A B v : ℝ) := σOf (pressureAt A B v)*drift v

theorem neutral_entropy_derivative {A B L R : ℝ} {v : ℝ→ℝ}
    (V : IsStressFront A B L R (ηOf ∘ pressureAt A B) v) (rp : 0<R) (lp : L<1)
    (pp : ∀x,0<pressureAt A B (v x)) (x : ℝ) :
    HasDerivAt (reservoirEntropy A B ∘ v) (βOf (pressureAt A B (v x))*(stressAt A B (v x))^2/
      ηOf (pressureAt A B (v x))) x := by
  let p:=pressureAt A B ∘ v; let β:=βOf ∘ p
  let η:=ηOf (p x); let b:=stressAt A B (v x); let dv:=restFactor (v x)*b/η
  have vr:=V.interior x; have vp:0<v x := rp.trans vr.1; have vl:v x<1 := vr.2.trans lp
  have vel:HasDerivAt v dv x := V.ode x
  have pr:HasDerivAt p (-A/(2*(v x)^2)*dv) x := (pressure_slope vp.ne').comp x vel
  have bd:HasDerivAt β ((-βOf (p x)/(3*p x))*(-A/(2*(v x)^2)*dv)) x := (beta_deriv (pp x)).comp x pr
  have g:3*p x*((-βOf (p x)/(3*p x))*(-A/(2*(v x)^2)*dv))=0*0-β x*(-A/(2*(v x)^2)*dv) := by
    change _=0*0-βOf (p x)*_; have pn:p x≠0 := (pp x).ne'; field_simp [pn]; ring
  have E:=entropy_derivative (j:=0) (α:=fun _=>0) (κ:=0) vp vl (eta_pos (pp x)).ne' bd vel
    (hasDerivAt_const x (0:ℝ)) rfl (V.flux x).1 g rfl (by ring)
  have eq:entropyFlow 0 β p v (fun _=>0)=reservoirEntropy A B ∘ v := by
    funext z; unfold entropyFlow reservoirEntropy; change 3*βOf (p z)*p z*drift (v z)-0*0=σOf (p z)*drift (v z)
    rw [euler_current (p:=p z) (pp z)]; ring
  rw [eq] at E; simpa [production,β,p,Function.comp_def] using E

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Neutral
