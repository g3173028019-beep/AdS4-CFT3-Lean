import AdS4CFT3.ThermalHairPolarAdvancedRows
import AdS4CFT3.ThermalHairPolarAdvancedConstraints

/-!
# Indicial data for the two coupled regular incoming amplitudes

For a differentiable advanced wave the actual principal (r²S h′)′
has horizon limit R²k h′_H if S h″→0. The two leading Einstein–KG
rows then solve for the two first derivatives, with X_H fixed by the
shift constraint and Y_H by its regular momentum equation. Positive
surface gravity guarantees R²(k+2z)≠0 on the retarded half-plane.
This characterizes regular boundary jets; by itself it is not an
existence theorem for their global radial extension.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

theorem advanced_wave_limit {S : ℝ→ℝ} {h : ℝ→ℂ} {R k : ℝ} {a b z : ℂ}
    (s0 : Tendsto S (𝓝[>]R) (𝓝 0)) (s1 : Tendsto (deriv S) (𝓝[>]R) (𝓝 k))
    (u : Tendsto h (𝓝[>]R) (𝓝 a)) (p : Tendsto (deriv h) (𝓝[>]R) (𝓝 b))
    (w : Tendsto (fun r=>(S r:ℂ)*deriv (deriv h) r) (𝓝[>]R) (𝓝 0))
    (sd : ∀ r,R<r → DifferentiableAt ℝ S r) (hd : ∀ r,R<r → DifferentiableAt ℝ (deriv h) r) :
    Tendsto (advancedWave S z h) (𝓝[>]R) (𝓝 ((R:ℂ)^2*((k:ℂ)+2*z)*b+2*z*(R:ℂ)*a)) := by
  have rc:Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have sc:Tendsto (fun r : ℝ=>(S r:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp s0
  have sp:Tendsto (fun r : ℝ=>((deriv S r : ℝ):ℂ)) (𝓝[>]R) (𝓝 (k:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp s1
  have t:=((((((rc.const_mul 2).mul sc).add ((rc.pow 2).mul sp)).mul p).add ((rc.pow 2).mul w)).add
    (((rc.pow 2).const_mul (2*z)).mul p)).add ((rc.const_mul (2*z)).mul u)
  have v:(2*(R:ℂ)*0+(R:ℂ)^2*(k:ℂ))*b+(R:ℂ)^2*0+2*z*(R:ℂ)^2*b+2*z*(R:ℂ)*a=
      (R:ℂ)^2*((k:ℂ)+2*z)*b+2*z*(R:ℂ)*a:=by ring
  rw [v] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r e
  have c:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id' r)
  have d:HasDerivAt (fun t : ℝ=>(S t:ℂ)) ((deriv S r : ℝ):ℂ) r:=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (sd r e).hasDerivAt
  have j:=(((c.fun_pow 2).fun_mul d).fun_mul (hd r e).hasDerivAt).deriv
  unfold advancedWave polarMomentum; rw [j]; ring

def indicialDen (R k : ℝ) (z : ℂ) := (R:ℂ)^2*((k:ℂ)+2*z)

def scalarTipSlope (R d k lam γ p pp dp vp vpp : ℝ) (z X v : ℂ) :=
  (((d:ℂ)*((lam:ℂ)+(R:ℂ)^2*(vpp:ℂ))-2*z*(R:ℂ))*v-
    ((R:ℂ)^2*(p:ℂ)*(dp:ℂ)/(d:ℂ)-(R:ℂ)^2*(pp:ℂ)-2*(R:ℂ)*(p:ℂ))*X)/indicialDen R k z

def angularTipSlope (R d k lam γ dp vp : ℝ) (z X c v : ℂ) :=
  (((d:ℂ)*((lam:ℂ)+2)-2*z*(R:ℂ))*c+
    (1-(R:ℂ)*(dp:ℂ)/(d:ℂ))*X-2*(γ:ℂ)*(d:ℂ)*(R:ℂ)^2*(vp:ℂ)*v)/indicialDen R k z

def gaugeTip (k γ p : ℝ) (z c' v : ℂ) := (-c'-2*(γ:ℂ)*(p:ℂ)*v)/((k:ℂ)+z)

lemma indicial_den_ne {R k : ℝ} (r : 0<R) (k0 : 0<k) {z : ℂ} (p : 0≤z.re) :
    indicialDen R k z≠0 := mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr r.ne')) (Jost.tip_denominator k0 p)

lemma regular_gauge_den {k : ℝ} (k0 : 0<k) {z : ℂ} (p : 0≤z.re) : (k:ℂ)+z≠0 := by
  have pos:0<((k:ℂ)+z).re:=by simpa using add_pos_of_pos_of_nonneg k0 p
  exact fun h=>by simpa [h] using pos

/-- Leading necessary system at the horizon; λ>0 is the nonconstant
scalar harmonic sector, not the homogeneous scalar inverse problem. -/
structure IndicialSystem (R d k lam γ p pp dp vp vpp : ℝ)
    (z c v X Y cp up : ℂ) : Prop where
  shift : regularShiftRow d 0 dp k R lam γ p z X Y c cp v=0
  size : indicialDen R k z*cp+2*z*(R:ℂ)*c-(d:ℂ)*((lam:ℂ)+2)*c-
    (1-(R:ℂ)*(dp:ℂ)/(d:ℂ))*X+2*(γ:ℂ)*(d:ℂ)*(R:ℂ)^2*(vp:ℂ)*v=0
  scalar : indicialDen R k z*up+2*z*(R:ℂ)*v-(d:ℂ)*((lam:ℂ)+(R:ℂ)^2*(vpp:ℂ))*v+
    ((R:ℂ)^2*(p:ℂ)*(dp:ℂ)/(d:ℂ)-(R:ℂ)^2*(pp:ℂ)-2*(R:ℂ)*(p:ℂ))*X=0
  gauge : (2*(k:ℂ)+2*z)*Y= -2*cp-4*(γ:ℂ)*(p:ℂ)*v

theorem regular_jets_iff {R d k lam : ℝ} (rp : 0<R) (dp0 : 0<d) (lp : 0<lam) (kp : 0<k)
    (γ p pp dp vp vpp : ℝ) {z : ℂ} (zp : 0≤z.re) (c v X Y cp up : ℂ) :
    IndicialSystem R d k lam γ p pp dp vp vpp z c v X Y cp up ↔
    X=incomingX R d lam k z c ∧ cp=angularTipSlope R d k lam γ dp vp z X c v ∧
    up=scalarTipSlope R d k lam γ p pp dp vp vpp z X v ∧ Y=gaugeTip k γ p z cp v := by
  have n:=indicial_den_ne rp kp zp
  have g:=regular_gauge_den kp zp
  unfold angularTipSlope scalarTipSlope gaugeTip
  rw [eq_div_iff n,eq_div_iff n,eq_div_iff g]
  have h:=horizon_shift rp dp0 lp zp k dp γ p X Y c cp v
  constructor
  · intro H; refine ⟨h.mp H.shift,?_,?_,?_⟩
    · linear_combination H.size
    · linear_combination H.scalar
    · linear_combination H.gauge/2
  · rintro ⟨X0,A,B,C⟩; refine ⟨h.mpr X0,?_,?_,?_⟩
    · linear_combination A
    · linear_combination B
    · linear_combination 2*C

#print axioms regular_jets_iff
end AdS4CFT3.Scalar.Thermal.Polar
