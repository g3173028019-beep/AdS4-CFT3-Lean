import AdS4CFT3.ThermalHairPolarHorizonIndicial
import AdS4CFT3.ThermalHairPolarOrderedTipSecond
import AdS4CFT3.ThermalHairPolarHorizonFluxSlope

/-!
# The true horizon limits of the regular polar Einstein–KG coefficients

The calculation retains all fifteen background and perturbation traces
in one finite product. The shift equation has denominators r and D but
none of the four field equations divides by S at the horizon.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Filter Set
open scoped Topology

abbrev JetPacket := Fin 15→ℂ
def pack (r d s dp sp p pp Vp Vpp : ℝ) (X Y c cp v vp : ℂ) : JetPacket :=
  ![(r:ℂ),(d:ℂ),(s:ℂ),(dp:ℂ),(sp:ℂ),(p:ℂ),(pp:ℂ),(Vp:ℂ),(Vpp:ℂ),X,Y,c,cp,v,vp]

/-- The two canonical flux derivatives isolated on the left of the
conjugated wave equations; the factor 2z r h is distinct from the drag. -/
def scalarRHS (z : ℂ) (γ lam : ℝ) (a : JetPacket) :=
  (a 1*((lam:ℂ)+(a 0)^2*a 8)+4*(γ:ℂ)*(a 0)^2*a 2*(a 5)^2)*a 13-
    ((a 0)^2*a 5*(a 3/a 1)-(a 0)^2*a 6-2*a 0*a 5)*a 9-
    2*z*(a 0)^2*a 14-2*z*a 0*a 13

def angularRHS (z : ℂ) (γ lam : ℝ) (a : JetPacket) :=
  a 1*((lam:ℂ)+2)*a 11+(1-a 0*a 3/a 1)*a 9-
    (2*(γ:ℂ)*a 1*(a 0)^2*a 7-4*(γ:ℂ)*a 0*a 2*a 5)*a 13-
    2*z*(a 0)^2*a 12-2*z*a 0*a 11

def gaugeRHS (z : ℂ) (γ : ℝ) (a : JetPacket) :=
  -2*a 12-4*(γ:ℂ)*a 5*a 13-(2*a 4+a 2*a 3/a 1+2*z)*a 10

def shiftRHS (z : ℂ) (γ lam : ℝ) (a : JetPacket) :=
  (lam:ℂ)*a 1*(a 9+(a 2)^2*a 10)/(2*(a 0)^2)+z*(a 9/a 0-2*a 2*a 12+
    (a 4+a 2*a 3/a 1-2*a 2/a 0-2*z)*a 11-2*(γ:ℂ)*a 2*a 5*a 13)

set_option maxHeartbeats 900000 in
theorem rhs_continuous (z : ℂ) (γ lam : ℝ) {a : JetPacket} (rn : a 0≠0) (dn : a 1≠0) :
    ContinuousAt (scalarRHS z γ lam) a ∧ ContinuousAt (angularRHS z γ lam) a ∧
    ContinuousAt (gaugeRHS z γ) a ∧ ContinuousAt (shiftRHS z γ lam) a := by
  have half:2*(a 0)^2≠0:=mul_ne_zero two_ne_zero (pow_ne_zero _ rn)
  have ev (i : Fin 15) : ContinuousAt (fun w : JetPacket=>w i) a:=(continuous_apply i).continuousAt
  have co (q : ℂ) : ContinuousAt (fun _ : JetPacket=>q) a:=continuousAt_const
  exact ⟨(((((((ev 1).mul ((co ((lam:ℂ))).add (((ev 0).pow 2).mul (ev 8)))).add (((((co (4)).mul (co ((γ:ℂ)))).mul ((ev 0).pow 2)).mul (ev 2)).mul ((ev 5).pow 2))).mul (ev 13)).sub (((((((ev 0).pow 2).mul (ev 5)).mul ((ev 3).div (ev 1) dn)).sub (((ev 0).pow 2).mul (ev 6))).sub (((co (2)).mul (ev 0)).mul (ev 5))).mul (ev 9))).sub ((((co (2)).mul (co (z))).mul ((ev 0).pow 2)).mul (ev 14))).sub ((((co (2)).mul (co (z))).mul (ev 0)).mul (ev 13))),
    (((((((ev 1).mul ((co ((lam:ℂ))).add (co (2)))).mul (ev 11)).add (((co (1)).sub (((ev 0).mul (ev 3)).div (ev 1) dn)).mul (ev 9))).sub (((((((co (2)).mul (co ((γ:ℂ)))).mul (ev 1)).mul ((ev 0).pow 2)).mul (ev 7)).sub (((((co (4)).mul (co ((γ:ℂ)))).mul (ev 0)).mul (ev 2)).mul (ev 5))).mul (ev 13))).sub ((((co (2)).mul (co (z))).mul ((ev 0).pow 2)).mul (ev 12))).sub ((((co (2)).mul (co (z))).mul (ev 0)).mul (ev 11))),
    ((((co (-2)).mul (ev 12)).sub ((((co (4)).mul (co ((γ:ℂ)))).mul (ev 5)).mul (ev 13))).sub (((((co (2)).mul (ev 4)).add (((ev 2).mul (ev 3)).div (ev 1) dn)).add ((co (2)).mul (co (z)))).mul (ev 10))),
    (((((co ((lam:ℂ))).mul (ev 1)).mul ((ev 9).add (((ev 2).pow 2).mul (ev 10)))).div ((co (2)).mul ((ev 0).pow 2)) half).add ((co (z)).mul (((((ev 9).div (ev 0) rn).sub (((co (2)).mul (ev 2)).mul (ev 12))).add (((((ev 4).add (((ev 2).mul (ev 3)).div (ev 1) dn)).sub (((co (2)).mul (ev 2)).div (ev 0) rn)).sub ((co (2)).mul (co (z)))).mul (ev 11))).sub (((((co (2)).mul (co ((γ:ℂ)))).mul (ev 2)).mul (ev 5)).mul (ev 13)))))⟩

def fieldPacket (g : ℝ) (D S φ : ℝ→ℝ) (X Y c v : ℝ→ℂ) (r : ℝ) :=
  pack r (D r) (S r) (deriv D r) (deriv S r) (deriv φ r) (deriv (deriv φ) r)
    (qPotentialD g (φ r)) (profileMass g (φ r)) (X r) (Y r) (c r) (deriv c r) (v r) (deriv v r)

structure RegularTraces (R : ℝ) (X Y c v : ℝ→ℂ) (xH yH cH cpH vH vpH : ℂ) : Prop where
  shift : Tendsto X (𝓝[>]R) (𝓝 xH)
  gauge : Tendsto Y (𝓝[>]R) (𝓝 yH)
  size : Tendsto c (𝓝[>]R) (𝓝 cH)
  sizeD : Tendsto (deriv c) (𝓝[>]R) (𝓝 cpH)
  field : Tendsto v (𝓝[>]R) (𝓝 vH)
  fieldD : Tendsto (deriv v) (𝓝[>]R) (𝓝 vpH)

set_option maxHeartbeats 500000 in
theorem actual_packet_limit {g γ R k d v0 p : ℝ} {D S φ τ : ℝ→ℝ}
    (A : QPolarBackData g γ R D S φ) (G : Shear.ArealData R k d D S τ)
    (P : ∀ r,R<r → DifferentiableAt ℝ φ r) (ϕ : Tendsto φ (𝓝[>]R) (𝓝 v0))
    (ϕp : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p))
    {X Y c v : ℝ→ℂ} {xH yH cH cpH vH vpH : ℂ}
    (H : RegularTraces R X Y c v xH yH cH cpH vH vpH) :
    Tendsto (fieldPacket g D S φ X Y c v) (𝓝[>]R)
      (𝓝 (pack R d 0 (d*(γ*R*p^2)) k p (secondTip g γ R k d v0 p)
        (qPotentialD g v0) (profileMass g v0) xH yH cH cpH vH vpH)) := by
  have r:Tendsto (fun t : ℝ=>t) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have cv {f : ℝ→ℝ} {a : ℝ} (l : Tendsto f (𝓝[>]R) (𝓝 a)) :
      Tendsto (fun t=>(f t:ℂ)) (𝓝[>]R) (𝓝 (a:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp l
  have hd:=G.optical.tip
  have up:=(actual_potential_mass g v0).continuousAt.tendsto.comp ϕ
  have upp:=(show Continuous (profileMass g) by unfold profileMass;fun_prop).continuousAt.tendsto.comp ϕ
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact cv r
  · exact cv hd
  · exact cv G.tip_zero
  · exact cv (lapse_tip A hd ϕp)
  · exact cv G.radialTip
  · exact cv ϕp
  · exact cv (physical_tip_second A G P ϕ ϕp)
  · exact cv up
  · exact cv upp
  · exact H.shift
  · exact H.gauge
  · exact H.size
  · exact H.sizeD
  · exact H.field
  · exact H.fieldD

#print axioms actual_packet_limit
end AdS4CFT3.Scalar.Thermal.Polar
