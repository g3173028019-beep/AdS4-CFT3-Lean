import AdS4CFT3.TwistedABJMActualRelativeDeterminantTransport
import AdS4CFT3.TwistedABJMActualRelativeTopologicalPrincipalWard
/-! # Actual principal determinant sector/moment source covariance

The exact joint real topological/chemical source absorption uses
a continuous matched choice of determinant normalization. At
τ(t)=τ exp(2π i u t), choose a(t)=a exp(2π i u t/k); after
absorbing into the effective principal angle direction, the
constant normalization a is recovered. Every determinant
sector projector or determinant moment of the actual entire
active index is therefore covariant on the full principal
real germ. No new phase branch or selection of a saddle.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

def principalDeterminantInsertedIndex(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(θ:PrincipalAnglePoint)(a:ℂ)(F:ℂ→ℂ):ℂ:=
  actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn (phaseFugacity_nonzero θ.val)
    (phaseFugacity_balanced θ.property) (principalHalfFugacity θ.val)
    (fun o=>F (actualNormalizedRelativeDet a o))

theorem relative_principal_det_inserted_absorb (θ:PrincipalAnglePoint)(s:ℝ)
    (P:-min (θ.val 0) (θ.val 1)<s∧s<min (θ.val 2) (θ.val 3))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(N k:ℕ)(τ a:ℂ)(F:ℂ→ℂ):
    principalDeterminantInsertedIndex g n Bn N k τ (relativeTopologicalPrincipalTilt θ s P) a F=
      principalDeterminantInsertedIndex g n Bn N k (τ*relativeUnitPhase ((k:ℝ)*s)) θ
        (a*relativeUnitPhase s) F:=by
  let c:=relativeUnitPhase s
  let t:=relativeUnitHalfPhase s
  let τ':=τ*relativeUnitPhase ((k:ℝ)*s)
  let Y:=phaseFugacity θ.val
  let H:=principalHalfFugacity θ.val
  have E:=actual_relative_det_inserted_transport (N:=N) (k:=k) (τ:=τ') (Y:=Y) (H:=H)
    (relative_unit_phase_nonzero s) (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property)
    (relative_unit_half_phase_nonzero s) (relative_unit_half_phase_square s) g n Bn (a*c) F
  have Q:relativeTopologicalHolonomy k c τ'=τ:=by
    unfold relativeTopologicalHolonomy c τ'
    rw [relative_unit_phase_nat_pow,mul_div_cancel_right₀ _ (relative_unit_phase_nonzero _)]
  rw [Q,mul_div_cancel_right₀ _ (relative_unit_phase_nonzero s)] at E
  rw [←relative_tilt_principal_half_fugacity θ.val s] at E
  let Θ:=relativeTopologicalPrincipalTilt θ s P
  let G:{Y':Flavors // (∀b,Y' b≠0)∧balanced Y'}→ℂ:=
    fun Y'=>actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn Y'.property.1 Y'.property.2
      (principalHalfFugacity Θ.val) (fun o=>F (actualNormalizedRelativeDet a o))
  have DY:(⟨phaseFugacity Θ.val,phaseFugacity_nonzero Θ.val,phaseFugacity_balanced Θ.property⟩:
    {Y':Flavors // (∀b,Y' b≠0)∧balanced Y'})=
      ⟨relativeTopologicalFlavor c Y,relative_topological_flavor_nonzero (relative_unit_phase_nonzero s)
          (phaseFugacity_nonzero θ.val),relative_topological_flavor_balanced (relative_unit_phase_nonzero s)
          (phaseFugacity_balanced θ.property)⟩:=
    Subtype.ext (relative_tilt_phase_fugacity θ.val s)
  exact (congrArg G DY).trans E

theorem relative_principal_joint_det_germ_identity {k:ℕ}(hk:0<k)(θ:PrincipalAnglePoint)(v:Angles)
    (VB:∑a:Fin 4,v a=0)(u:ℝ)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(N:ℕ)(τ a:ℂ)(F:ℂ→ℂ):
    (fun t:ℝ=>principalDeterminantInsertedIndex g n Bn N k (τ*relativeUnitPhase (u*t))
      (principalAngleRealGerm θ v t) (a*relativeUnitPhase (t*(u/(k:ℝ)))) F)=ᶠ[𝓝 0]
      (fun t:ℝ=>principalDeterminantInsertedIndex g n Bn N k τ
        (principalAngleRealGerm θ (relativeEffectiveDirection k v u) t) a F):=by
  let v':=relativeEffectiveDirection k v u
  let Θ:=principalAngleRealGerm θ v
  let Θ':=principalAngleRealGerm θ v'
  have VB':∑a:Fin 4,v' a=0:=relative_effective_direction_balance VB u
  filter_upwards [principal_angle_real_germ_eventual_line θ VB,
    principal_angle_real_germ_eventual_line θ VB'] with t E E'
  let s:=t*(u/(k:ℝ))
  have HE:relativeTiltAngles (Θ t).val s=(Θ' t).val:=by
    change relativeTiltAngles (principalAngleRealGerm θ v t).val s=(principalAngleRealGerm θ v' t).val
    rw [E,E']
    exact relative_tilt_affine_direction θ.val v (u/(k:ℝ)) t
  have P:-min ((Θ t).val 0) ((Θ t).val 1)<s∧s<min ((Θ t).val 2) ((Θ t).val 3):=by
    apply (relative_tilt_principal_iff (Θ t).property.2 s).mp
    rw [HE]
    exact (Θ' t).property
  have Q:relativeTopologicalPrincipalTilt (Θ t) s P=Θ' t:=Subtype.ext HE
  have H:=relative_principal_det_inserted_absorb (Θ t) s P g n Bn N k τ a F
  rw [Q] at H
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  have R:(k:ℝ)*s=u*t:=by unfold s;field_simp [K]
  rw [R] at H
  exact H.symm

theorem relative_principal_joint_normalization_valid {k:ℕ}(hk:0<k){τ a:ℂ}(A:a^k=τ)(u t:ℝ):
    (a*relativeUnitPhase (t*(u/(k:ℝ))))^k=τ*relativeUnitPhase (u*t):=by
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  rw [mul_pow,A,relative_unit_phase_nat_pow,show (k:ℝ)*(t*(u/(k:ℝ)))=u*t by field_simp [K]]

#print axioms relative_principal_det_inserted_absorb
#print axioms relative_principal_joint_det_germ_identity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
