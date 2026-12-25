import AdS4CFT3.TwistedABJMActualRelativeTopologicalPrincipalAngles
import AdS4CFT3.TwistedABJMStrictPrincipalFullIndexDirectionalResponse
/-! # Joint real chemical/topological Ward direction of the full physical index

A topological angle velocity u in τ(t)=τ exp(2π i u t) is exactly
absorbed by effective chemical velocity
v_eff = v+(u/k,u/k,-u/k,-u/k).
Both paths remain in the positive principal chamber for nearby t.
The original active signed sums coincide on this whole germ, not
only to leading order, without compactness hypotheses. At base points
with the previously explicit strict spectral-boundary exclusions, the
exact complete finite-N directional derivative now follows also for a
varying topological source, from the fixed-τ physical derivative.
This is not a theorem of differentiability at a chiral singularity or
of any large-N limit/derivative interchange. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

def relativeEffectiveDirection(k:ℕ)(v:Angles)(u:ℝ):Angles:=
  v+relativeRealTilt (u/(k:ℝ))

theorem relative_effective_direction_balance {k:ℕ}{v:Angles}(VB:∑a:Fin 4,v a=0)(u:ℝ):
    ∑a:Fin 4,relativeEffectiveDirection k v u a=0:=by
  unfold relativeEffectiveDirection
  simp only [Pi.add_apply,sum_add_distrib,VB,relative_real_tilt_sum,add_zero]

theorem relative_tilt_affine_direction(θ v:Angles)(a t:ℝ):
    relativeTiltAngles (principalAngleAffineLine θ v t) (t*a)=
      principalAngleAffineLine θ (v+relativeRealTilt a) t:=by
  funext i
  unfold relativeTiltAngles principalAngleAffineLine relativeRealTilt
  simp only [Pi.add_apply]
  split_ifs <;>ring

theorem relative_principal_joint_germ_identity {k:ℕ}(hk:0<k)(θ:PrincipalAnglePoint)(v:Angles)
    (VB:∑a:Fin 4,v a=0)(u:ℝ)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(N:ℕ)(τ:ℂ):
    (fun t:ℝ=>principalActiveIndex g n N k (τ*relativeUnitPhase (u*t))
      (principalAngleRealGerm θ v t))=ᶠ[𝓝 0]
      (fun t:ℝ=>principalActiveIndex g n N k τ
        (principalAngleRealGerm θ (relativeEffectiveDirection k v u) t)):=by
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
  have H:=relative_topological_principal_absorb (Θ t) s P g n Bn N k τ
  rw [Q] at H
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  have R:(k:ℝ)*s=u*t:=by unfold s;field_simp [K]
  rw [R] at H
  exact H.symm

theorem strict_principal_full_joint_directional_response
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ.val)
    (No:strictPhysicalBoundaryExcludedAtRank N k τ (phaseFugacity θ.val))
    (v:Angles)(VB:∑a:Fin 4,v a=0)(u:ℝ)(g:ℕ)(n:Fin 4→ℤ)
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let Y:=phaseFugacity θ.val
    let H:=principalHalfFugacity θ.val
    let ny:=phaseFugacity_nonzero θ.val
    let B:=phaseFugacity_balanced θ.property
    let A:=PrincipalActivePoint N k τ θ
    letI:Fintype A:=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
    let h:=principalDirectionLogSource (relativeEffectiveDirection k v u)
    HasDerivAt (fun t:ℝ=>principalActiveIndex g n N k (τ*relativeUnitPhase (u*t))
      (principalAngleRealGerm θ v t))
      (∑a:A,let z:=activeQuotientRepresentative ny B a
        rootRepresentativeWeight g n k τ Y H z.val*
          actualAllGenusOrbitalLogRate g n k Y H z.val (actualChemicalHolonomyDrift z.property h 0) h) 0:=by
  have D:=strict_principal_full_index_directional_response hN hk nt θ NR Ch No
    (relativeEffectiveDirection k v u) (relative_effective_direction_balance VB u) g n Bn
  exact D.congr_of_eventuallyEq (relative_principal_joint_germ_identity hk θ v VB u g n Bn N τ)

theorem relative_principal_null_effective_direction (k:ℕ)(hk:0<k)(u:ℝ):
    relativeEffectiveDirection k (relativeRealTilt (-(u/(k:ℝ)))) u=0:=by
  funext a
  unfold relativeEffectiveDirection relativeRealTilt
  simp only [Pi.add_apply,Pi.zero_apply]
  split_ifs <;>ring

theorem relative_principal_null_source_germ_constant {k:ℕ}(hk:0<k)(θ:PrincipalAnglePoint)
    (u:ℝ)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(N:ℕ)(τ:ℂ):
    (fun t:ℝ=>principalActiveIndex g n N k (τ*relativeUnitPhase (u*t))
      (principalAngleRealGerm θ (relativeRealTilt (-(u/(k:ℝ)))) t))=ᶠ[𝓝 0]
      (fun _=>principalActiveIndex g n N k τ θ):=by
  have E:=relative_principal_joint_germ_identity hk θ (relativeRealTilt (-(u/(k:ℝ))))
    (relative_real_tilt_sum _) u g n Bn N τ
  rw [relative_principal_null_effective_direction k hk u] at E
  apply E.trans
  apply Filter.Eventually.of_forall
  intro t
  have Z:principalAngleAffineLine θ.val 0 t=θ.val:=by funext a;simp [principalAngleAffineLine]
  have Q:principalAngleRealGerm θ 0 t=θ:=by
    unfold principalAngleRealGerm
    rw [dif_pos (by rw [Z];exact θ.property)]
    exact Subtype.ext Z
  simpa only [Q]

theorem relative_principal_null_source_derivative_zero {k:ℕ}(hk:0<k)(θ:PrincipalAnglePoint)
    (u:ℝ)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(N:ℕ)(τ:ℂ):
    HasDerivAt (fun t:ℝ=>principalActiveIndex g n N k (τ*relativeUnitPhase (u*t))
      (principalAngleRealGerm θ (relativeRealTilt (-(u/(k:ℝ)))) t)) 0 0:=
  (hasDerivAt_const (0:ℝ) (principalActiveIndex g n N k τ θ)).congr_of_eventuallyEq
    (relative_principal_null_source_germ_constant hk θ u g n Bn N τ)

#print axioms relative_principal_joint_germ_identity
#print axioms strict_principal_full_joint_directional_response
#print axioms relative_principal_null_source_derivative_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
