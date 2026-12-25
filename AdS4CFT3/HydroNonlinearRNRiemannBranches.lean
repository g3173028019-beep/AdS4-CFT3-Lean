import AdS4CFT3.HydroNonlinearRNRiemannPressure
import AdS4CFT3.HydroNonlinearRNCenteredFan
import AdS4CFT3.HydroNonlinearRNTwoShockCollision

/-!
# Actual shock/rarefaction reconstruction on both sides of general data

The scalar matching pressure is connected to *physical RN states*.
The shock branch uses a unique entropy-producing horizon after a
Lorentz boost; the smooth branch keeps the charge tag and follows
the centered sound integral curve. The material contact matches the
pressure and rapidity, not necessarily the densities.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 570000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def restSound : ℝ := Real.sqrt 2/2
theorem rest_sound : 0<restSound ∧ restSound^2=1/2 ∧ 3*restSound*waveSlope=1 := by
  have h:Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  unfold restSound waveSlope; refine ⟨by positivity,?_,?_⟩ <;> nlinarith only [h]

/-- Compare rapidities in coordinates oriented from this outer
reservoir toward the center. The right problem is reflected. -/
inductive WaveLink (Q r v P R w : ℝ) : Prop
  | shock (z : ℝ) (compressed : 1<z) (physical : JumpSolution Q r z P R)
      (strength : v-w=jumpRapidity z)
      (front : ReservoirFront (Real.tanh (w-rapidity (rightStrain z))) Q r v P R w) :
      WaveLink Q r v P R w
  | smooth (tag : P=Q) (direction : v≤w) (lifted : R=waveRadius r v (-restSound) w) :
      WaveLink Q r v P R w

theorem choose_wave {Q r p v w : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (positive : 0<p)
    (law : v-w=waveCurve (Real.log (p/RN.pressure Q r))) :
    ∃P R:ℝ, 0<P ∧ P^2<3 ∧ 0<R ∧ RN.pressure P R=p ∧ WaveLink Q r v P R w := by
  let p₀:=RN.pressure Q r; let z:=p/p₀
  have p0:0<p₀ := by unfold p₀ RN.pressure; positivity
  have zp:0<z := div_pos positive p0
  have norm:z*p₀=p := div_mul_cancel₀ _ p0.ne'
  change v-w=waveCurve (Real.log z) at law
  by_cases k:1<z
  · have gap:v-w=jumpRapidity z := by
      rw [law,compression_side (Real.log_pos k).le,←compression_matches_front,Real.exp_log zp]
    obtain ⟨P,R,_,_,J⟩:=exact_compression qp rp hot k
    have e:=boost_shock J (w-rapidity (rightStrain z))
    have a:rapidity (leftStrain z)+(w-rapidity (rightStrain z))=v := by unfold jumpRapidity at gap; linarith
    have b:rapidity (rightStrain z)+(w-rapidity (rightStrain z))=w := by ring
    rw [a,b] at e
    exact ⟨P,R,J.positive_charge,J.subextremal,J.positive_radius,J.pressure_ratio.trans norm,
      .shock z k J gap e⟩
  · have logle:=Real.log_nonpos zp.le (le_of_not_gt k)
    rw [expansion_side logle] at law
    have e:v≤w := by have n:=mul_nonpos_of_nonneg_of_nonpos waveSlope_pos.le logle; linarith only [law,n]
    let R:=waveRadius r v (-restSound) w
    have pos:0<R := by unfold R waveRadius; positivity
    have scale:3*(-restSound)*(w-v)=Real.log z := by
      calc 3*(-restSound)*(w-v)=(3*restSound)*(v-w) := by ring
           _=Real.log z := by rw [law,←mul_assoc,rest_sound.2.2,one_mul]
    have press:RN.pressure Q R=p := by
      change wavePressure Q r v (-restSound) w=p
      rw [pressure_of_fan,scale,Real.exp_log zp]
      exact (mul_comm ..).trans norm
    exact ⟨Q,R,qp,hot,pos,press,.smooth rfl e rfl⟩

/-- Physical constitutive selection on both sides, for all finite
incoming rapidities. Nothing here assumes equal initial pressures. -/
theorem general_riemann_states {Q r X s : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (xp : 0<X) (sp : 0<s) (Hot : X^2<3) (v V : ℝ) :
    ∃p w P R Y S:ℝ,0<p ∧ 0<P ∧ P^2<3 ∧ 0<R ∧ 0<Y ∧ Y^2<3 ∧ 0<S ∧
      RN.pressure P R=p ∧ RN.pressure Y S=p ∧ WaveLink Q r v P R w ∧ WaveLink X s (-V) Y S (-w) := by
  have a:0<RN.pressure Q r := by unfold RN.pressure; positivity
  have b:0<RN.pressure X s := by unfold RN.pressure; positivity
  obtain ⟨⟨p,w⟩,⟨pos,L,K⟩,_⟩:=middle_primitives a b v V
  have H: -V-(-w)=waveCurve (Real.log (p/RN.pressure X s)) := by dsimp only at K; linarith
  obtain ⟨P,R,pp,h,Rp,e,t⟩:=choose_wave qp rp hot pos L
  obtain ⟨Y,S,yp,Ht,Sp,f,u⟩:=choose_wave xp sp Hot pos H
  exact ⟨p,w,P,R,Y,S,pos,pp,h,Rp,yp,Ht,Sp,e,f,t,u⟩

/-- Reconstruct the scalar wave law *from* any admitted physical link,
so uniqueness of pressure/rapidity is not a choice of parametrization. -/
theorem wave_implies_law {Q r v P R w : ℝ} (rp : 0<r) (L : WaveLink Q r v P R w) :
    v-w=waveCurve (Real.log (RN.pressure P R/RN.pressure Q r)) := by
  have a:0<RN.pressure Q r := by unfold RN.pressure; positivity
  cases L with
  | shock z zp J strength front =>
    rw [J.pressure_ratio,mul_div_cancel_right₀ _ a.ne',compression_side (Real.log_pos zp).le,
      ←compression_matches_front,Real.exp_log (zero_lt_one.trans zp),strength]
  | smooth tag direction lifted =>
    rw [tag,lifted]
    change v-w=waveCurve (Real.log (wavePressure Q r v (-restSound) w/RN.pressure Q r))
    rw [pressure_of_fan,mul_div_cancel_left₀ _ a.ne',Real.log_exp]
    have b:3*(-restSound)*(w-v)≤0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr direction)
      have h:=rest_sound.1; linarith
    rw [expansion_side b]
    linear_combination (norm:=ring) (w-v)*rest_sound.2.2

theorem wave_link_unique {Q r v p w P R Y S : ℝ}
    (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (pos : 0<p)
    (L : WaveLink Q r v P R w) (K : WaveLink Q r v Y S w)
    (a : RN.pressure P R=p) (b : RN.pressure Y S=p) : P=Y ∧ R=S := by
  cases L with
  | shock z zp J e _ =>
    cases K with
    | shock Z Zp H f _ =>
      have press:RN.pressure Q r≠0 := by unfold RN.pressure; positivity
      have zEq:z=Z := mul_right_cancel₀ press (J.pressure_ratio.symm.trans (a.trans (b.symm.trans H.pressure_ratio)))
      subst Z; exact jump_state_unique qp rp hot zp J H
    | smooth _ direction _ => have h:=rapidity_positive zp; linarith only [h,e,direction]
  | smooth t dir d =>
    cases K with
    | shock Z Zp J e _ => have h:=rapidity_positive Zp; linarith only [h,e,dir]
    | smooth t' _ d' => exact ⟨t.trans t'.symm,d.trans d'.symm⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
