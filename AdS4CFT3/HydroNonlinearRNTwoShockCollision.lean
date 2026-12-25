import AdS4CFT3.HydroNonlinearRNShockRapidity
import AdS4CFT3.HydroNonlinearRNBoostedFront

/-!
# Inhomogeneously charged head-on collision: shocks and a charge contact

Two branes with the same incoming rest pressure and rapidities ±u
need not have the same charge density. The pressure ratio is set by u
alone; the two independent entropy-admissible downstream states have
the same pressure and zero velocity, so a material contact between
them needs no external force. Each outer front is a real lab-frame
energy/momentum/current jump with strictly increasing normal entropy.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def outwardSpeed (z : ℝ) := Real.tanh (rapidity (rightStrain z))

theorem outward_bounds {z : ℝ} (zp : 1<z) : 0<outwardSpeed z ∧ outwardSpeed z^2<1/2 := by
  have h:=zero_lt_one.trans zp
  have pos:0<rightStrain z := by unfold rightStrain; positivity
  obtain ⟨d,D⟩:=rapidity_realizes pos
  have A:0<outwardSpeed z := by unfold outwardSpeed; rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos d (Real.cosh_pos _)
  refine ⟨A,?_⟩
  have b:=causal_speeds zp
  unfold outwardSpeed; rw [Real.tanh_eq_sinh_div_cosh,div_pow,Real.cosh_sq,D]
  simpa [speedSq,add_comm] using b.2.1

def ReservoirFront (s Q r y P R Y : ℝ) :=
  LabFront s (RN.pressure Q r) (RN.numberDensity Q r) (RN.entropyDensity r) y
    (RN.pressure P R) (RN.numberDensity P R) (RN.entropyDensity R) Y

theorem resting_downstream {u z Q r P R : ℝ} (gap : jumpRapidity z=u) (J : JumpSolution Q r z P R) :
    ReservoirFront (-outwardSpeed z) Q r u P R 0 := by
  have L:=boost_shock J (-rapidity (rightStrain z))
  rw [Real.tanh_neg,add_neg_cancel,←sub_eq_add_neg,show rapidity (leftStrain z)-rapidity (rightStrain z)=u from gap] at L
  exact L

structure Collision (Q r X s u P R Y S : ℝ) : Prop where
  left_rest : JumpSolution Q r (collisionContrast u) P R
  right_rest : JumpSolution X s (collisionContrast u) Y S
  equal_pressure : RN.pressure P R=RN.pressure Y S
  left_front : ReservoirFront (-outwardSpeed (collisionContrast u)) Q r u P R 0
  right_front : ReservoirFront (outwardSpeed (collisionContrast u)) Y S 0 X s (-u)

/-- The central material contact is distinguished from a third shock:
its normal charge and area fluxes vanish identically, but the two
charge tags need not coincide. -/
theorem center_contact {Q r X s u P R Y S : ℝ} (H : Collision Q r X s u P R Y S) :
    momentumLab (RN.pressure P R) 0=momentumLab (RN.pressure Y S) 0 ∧
    stressLab (RN.pressure P R) 0=stressLab (RN.pressure Y S) 0 ∧
    currentLab (RN.numberDensity P R) 0=currentLab (RN.numberDensity Y S) 0 ∧
    currentLab (RN.entropyDensity R) 0=currentLab (RN.entropyDensity S) 0 := by
  simp [momentumLab,stressLab,currentLab,H.equal_pressure]

theorem isobar_collision {Q r X s u : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (up : 0<u)
    (xp : 0<X) (sp : 0<s) (hot' : X^2<3) (balanced : RN.pressure Q r=RN.pressure X s) :
    ∃P R Y S:ℝ,P<Q ∧ Y<X ∧ r<R ∧ s<S ∧ Collision Q r X s u P R Y S := by
  obtain ⟨p,g⟩:=measured_contrast up
  obtain ⟨P,R,L,l,A⟩:=exact_compression qp rp hot p
  obtain ⟨Y,S,N,n,B⟩:=exact_compression xp sp hot' p
  have e:RN.pressure P R=RN.pressure Y S := by rw [A.pressure_ratio,B.pressure_ratio,balanced]
  refine ⟨P,R,Y,S,L,N,l,n,⟨A,B,e,resting_downstream g A,?_⟩⟩
  have t:=reflect_front (resting_downstream g B)
  simpa only [ReservoirFront,neg_neg,neg_zero] using t

theorem collision_unique {Q r X s u P R Y S P' R' Y' S' : ℝ}
    (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (up : 0<u)
    (xp : 0<X) (sp : 0<s) (hot' : X^2<3)
    (a : Collision Q r X s u P R Y S) (b : Collision Q r X s u P' R' Y' S') :
    P=P' ∧ R=R' ∧ Y=Y' ∧ S=S' := by
  have p:=(measured_contrast up).1
  obtain ⟨e,f⟩:=jump_state_unique qp rp hot p a.left_rest b.left_rest
  obtain ⟨g,h⟩:=jump_state_unique xp sp hot' p a.right_rest b.right_rest
  exact ⟨e,f,g,h⟩

theorem charge_memory {Q r X s u P R Y S : ℝ}
    (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (up : 0<u) (xp : 0<X) (sp : 0<s) (hot' : X^2<3)
    (a : Collision Q r X s u P R Y S) :
    (P=Y ↔ Q=X) ∧ (P<Y ↔ Q<X) := by
  have z:=(measured_contrast up).1
  have e:=(composition_of_jump rp z a.left_rest).2
  have f:=(composition_of_jump sp z a.right_rest).2
  have k:=(composition_bounds z).1
  have M:=hot_mem a.left_rest.positive_charge a.left_rest.subextremal
  have N:=hot_mem a.right_rest.positive_charge a.right_rest.subextremal
  have m:=hot_mem qp hot; have n:=hot_mem xp hot'
  constructor
  · constructor
    · intro eq; have eq':horizonComposition Q*compositionLoss (collisionContrast u)=
          horizonComposition X*compositionLoss (collisionContrast u) := by rw [←e,←f,eq]
      exact composition_strict.injOn m n (mul_right_cancel₀ k.ne' eq')
    · intro eq; apply composition_strict.injOn M N; rw [e,f,eq]
  · rw [←composition_strict.lt_iff_lt M N,←composition_strict.lt_iff_lt m n,e,f,mul_lt_mul_iff_left₀ k]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
