import AdS4CFT3.HydroNonlinearRNWaveBudget

/-!
# Full future-light-cone balance and entropy onset for arbitrary charged data

Two independently constructed one-wave pieces meet at the contact.
In reflecting the right piece the momentum density is odd, but energy,
charge and entropy are even. The two contact fluxes cancel exactly.
The total entropy produced inside the cone is positive iff at least
one outer reservoir is compressed. For ordered pressure data this
gives a sharp criterion in the *two experimentally read incoming
pressures* and relative rapidity, independent of the outgoing states.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal.Channel

def parity : Channel → ℝ
  | .momentum => -1
  | _ => 1

theorem reflect_normal (k : Channel) (s Q r v : ℝ) :
    parity k*k.normal (-s) Q r (-v)= -k.normal s Q r v := by
  cases k <;> simp [normal,flux,dens,parity,energyLab,momentumLab,stressLab,densityLab,currentLab] <;> ring

theorem contact_balanced {Q r P R : ℝ} (w : ℝ) (p : RN.pressure Q r=RN.pressure P R) (k : Channel) :
    k.normal (Real.tanh w) Q r w=k.normal (Real.tanh w) P R w := by
  have t:=material_contact (RN.pressure Q r) (RN.numberDensity Q r) (RN.numberDensity P R)
    (RN.entropyDensity r) (RN.entropyDensity R) w
  cases k with
  | energy => simp [normal,flux,dens,p]
  | momentum => simp [normal,flux,dens,p]
  | carrier => exact t.2.2.1.trans t.2.2.2.1.symm
  | entropy => exact t.2.2.2.2

def coneMass (k : Channel) (Q r v X s V P R Y S w : ℝ) :=
  k.leftMass Q r v P R w+parity k*k.leftMass X s (-V) Y S (-w)
def coneProduction (Q r v X s V P R Y S w : ℝ) :=
  possibleAtom Q r v P R w+possibleAtom X s (-V) Y S (-w)

theorem cone_balance {Q r v X s V P R Y S w : ℝ} (rp : 0<r) (sp : 0<s)
    (L : WaveLink Q r v P R w) (K : WaveLink X s (-V) Y S (-w)) (p : RN.pressure P R=RN.pressure Y S)
    (k : Channel) :
    coneMass k Q r v X s V P R Y S w=k.normal (-1) Q r v-k.normal 1 X s V+
      (if k=.entropy then coneProduction Q r v X s V P R Y S w else 0) := by
  unfold coneMass coneProduction
  rw [left_budget rp L,left_budget sp K,Real.tanh_neg]
  have a:=reflect_normal k 1 X s V
  have b:=reflect_normal k (Real.tanh w) Y S w
  have h:=contact_balanced w p k
  have atom:parity k*(if k=.entropy then possibleAtom X s (-V) Y S (-w) else 0)=
      (if k=.entropy then possibleAtom X s (-V) Y S (-w) else 0) := by cases k <;> simp [parity]
  rw [mul_add,mul_sub,a,b,atom,h]
  by_cases e:k=.entropy <;> simp only [e,if_pos,if_neg,ite_true,ite_false] <;> ring

theorem cone_entropy_nonnegative {Q r v X s V P R Y S w : ℝ} (rp : 0<r) (sp : 0<s)
    (L : WaveLink Q r v P R w) (K : WaveLink X s (-V) Y S (-w)) :
    0≤coneProduction Q r v X s V P R Y S w ∧ (0<coneProduction Q r v X s V P R Y S w ↔
      RN.pressure Q r<RN.pressure P R ∨ RN.pressure X s<RN.pressure Y S) := by
  obtain ⟨a,ea⟩:=source_nonnegative rp L
  obtain ⟨b,eb⟩:=source_nonnegative sp K
  unfold coneProduction; refine ⟨add_nonneg a b,?_⟩
  rw [←ea,←eb]
  constructor
  · intro q; by_cases h:0<possibleAtom Q r v P R w
    · exact Or.inl h
    · right; have j:=le_of_not_gt h; linarith
  · rintro (i|i); exact add_pos_of_pos_of_nonneg i b; exact add_pos_of_nonneg_of_pos a i

/-- Without asking for a reconstructed middle cell or its temperature,
the incoming lab velocity and fixed-K rest-frame thermometers and
pressure moments already diagnose strict entropy production. -/
theorem spectral_entropy_onset {Q r X s v V P R Y S w p K H : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (xp : 0<X) (sp : 0<s) (Hot : X^2<3) (k : K≠0) (h : H≠0)
    (L : WaveLink Q r v P R w) (N : WaveLink X s (-V) Y S (-w)) (pos : 0<p)
    (le : RN.pressure Q r≤RN.pressure X s) (pL : RN.pressure P R=p) (pR : RN.pressure Y S=p) :
    0<coneProduction Q r v X s V P R Y S w ↔
      waveSlope*(Real.log (pressureReading K (dimensionalAxis hot r K))-
        Real.log (pressureReading H (dimensionalAxis Hot s H)))<v-V := by
  rw [(one_point_readback qp rp hot k).1,(one_point_readback xp sp Hot h).1]
  have a:0<RN.pressure Q r := by unfold RN.pressure; positivity
  have b:0<RN.pressure X s := by unfold RN.pressure; positivity
  obtain ⟨q,_⟩:=matching_endpoints (Real.log_le_log a le)
  have e:=links_give_equation rp sp L N pL pR pos
  rw [←q,←e,(match_strict ..).lt_iff_lt,Real.log_lt_log_iff a pos]
  rw [(cone_entropy_nonnegative rp sp L N).2,pL,pR]
  exact ⟨fun o=>o.elim id (fun H=>le.trans_lt H),Or.inl⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal.Channel
