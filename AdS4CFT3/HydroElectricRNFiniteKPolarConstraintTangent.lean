import AdS4CFT3.HydroElectricRNFiniteKPolarEinsteinDProduct
/-!
# Tangency of the transport to the compatible component surface

C depends linearly on the scaled temporal gauge component t,
with coefficient −H q²/f; D depends linearly on the temporal
metric component T, with coefficient −H/2. These coefficients
are nonzero at every regular physical point.

For an actual partial trajectory satisfying C=D=0 and the
other four component slopes, the missing t,T slopes are
forced. The proof attaches infinitesimal linear corrections
to the two missing profiles at a point, applies the verified
constraint propagation identities to that genuine corrected
jet, and uses derivative uniqueness to show both corrections
must vanish. This avoids any new compatibility assumption.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

/-- An actual trajectory with only the temporal components'
slopes not yet identified with the full transport. -/
structure PartialJet (A:Profile) (u:ℝ) (τ θ:ℂ):Prop where
  regular : Nonzero (A.b u)
  fd : HasDerivAt A.f (A.b u).fp u
  Hd : HasDerivAt A.H (A.b u).Hd u
  Sd : HasDerivAt A.S (A.d u).S u
  Yd : HasDerivAt A.Y (A.d u).Y u
  Td : HasDerivAt A.T τ u
  Xd : HasDerivAt A.X (A.d u).X u
  td : HasDerivAt A.t θ u
  ld : HasDerivAt A.l (A.d u).l u
  φd : HasDerivAt A.Φ (A.d u).Φ u
  φdd : HasDerivAt A.Φd (A.d u).Φd u
  vd : HasDerivAt A.V (A.d u).V u
  vdd : HasDerivAt A.Vd (A.d u).Vd u

def corrected (A:Profile) (u:ℝ) (α β:ℂ):Profile:=
  { A with t := (fun r => A.t r+α*((r:ℂ)-(u:ℂ))), T := (fun r => A.T r+β*((r:ℂ)-(u:ℂ))) }

lemma corrected_b (A:Profile) (u r:ℝ) (α β:ℂ):
    (corrected A u α β).b r=A.b r:=rfl

lemma corrected_p (A:Profile) (u:ℝ) (α β:ℂ):
    (corrected A u α β).p u=A.p u:=by
  unfold corrected Profile.p
  simp

lemma corrected_d (A:Profile) (u:ℝ) (α β:ℂ):
    (corrected A u α β).d u=A.d u:=by
  unfold Profile.d
  rw [corrected_b,corrected_p]

lemma corrected_C (A:Profile) (u r:ℝ) (α β:ℂ):
    (corrected A u α β).C r=
      A.C r-A.H r*A.q^2/A.f r*α*((r:ℂ)-(u:ℂ)):=by
  dsimp [Profile.C,Profile.b,Profile.p,corrected,compatC,first,Background.K,State.W]
  ring

lemma corrected_D (A:Profile) (u r:ℝ) (α β:ℂ):
    (corrected A u α β).D r=
      A.D r-A.H r/2*β*((r:ℂ)-(u:ℂ)):=by
  dsimp [Profile.D,Profile.b,Profile.p,corrected,compatD,first,Background.K,
    radialFactor,invCombination,sumFactor,metricCombination]
  ring

/-- Correcting the two temporal slopes gives a genuine full
transport jet at the chosen point, without changing any values. -/
theorem PartialJet.corrected_actual {A:Profile} {u:ℝ} {τ θ:ℂ}
    (J:PartialJet A u τ θ):
    ActualJet (corrected A u ((A.d u).t-θ) ((A.d u).T-τ)) u:=by
  let α:ℂ:=(A.d u).t-θ
  let β:ℂ:=(A.d u).T-τ
  change ActualJet (corrected A u α β) u
  have b:=corrected_b A u u α β
  have d:=corrected_d A u α β
  have timeD:HasDerivAt (fun r=>A.t r+α*((r:ℂ)-(u:ℂ))) (A.d u).t u:=by
    apply (J.td.add (((clockD u).sub (hasDerivAt_const u (u:ℂ))).const_mul α)).congr_deriv
    unfold α;ring
  have metricD:HasDerivAt (fun r=>A.T r+β*((r:ℂ)-(u:ℂ))) (A.d u).T u:=by
    apply (J.Td.add (((clockD u).sub (hasDerivAt_const u (u:ℂ))).const_mul β)).congr_deriv
    unfold β;ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [b];exact J.regular
  · rw [b];exact J.fd
  · rw [b];exact J.Hd
  · rw [d];exact J.Sd
  · rw [d];exact J.Yd
  · rw [d];exact metricD
  · rw [d];exact J.Xd
  · rw [d];exact timeD
  · rw [d];exact J.ld
  · rw [d];exact J.φd
  · rw [d];exact J.φdd
  · rw [d];exact J.vd
  · rw [d];exact J.vdd

/-- The missing slopes are not independent once both constraint
curves vanish near the point. -/
theorem PartialJet.complete {A:Profile} {u:ℝ} {τ θ:ℂ}
    (J:PartialJet A u τ θ)
    (C:A.C=ᶠ[𝓝 u] fun _=>0) (D:A.D=ᶠ[𝓝 u] fun _=>0):
    ActualJet A u:=by
  let α:ℂ:=(A.d u).t-θ
  let β:ℂ:=(A.d u).T-τ
  let A':=corrected A u α β
  have B:ActualJet A' u:=J.corrected_actual
  have c0:A.C u=0:=C.eq_of_nhds
  have d0:A.D u=0:=D.eq_of_nhds
  have C':A'.C u=0:=by unfold A';simp only [corrected_C,c0,sub_self,mul_zero,sub_zero]
  have D':A'.D u=0:=by unfold A';simp only [corrected_D,d0,sub_self,mul_zero,sub_zero]
  have E:=B.constraint_derivatives
  simp only [C',D',mul_zero,add_zero] at E
  have h0:A.H u≠0:=J.regular.H
  have q0:A.q≠0:=J.regular.q
  have f0:A.f u≠0:=J.regular.f
  have hcoef:=((J.Hd.const_mul (A.q^2)).fun_div J.fd f0)
  have hC:HasDerivAt A'.C (-(A.H u*A.q^2/A.f u*α)) u:=by
    have e:HasDerivAt A.C 0 u:=(hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq C
    have h:=((hcoef.const_mul α).mul ((clockD u).sub (hasDerivAt_const u (u:ℂ))))
    apply ((e.sub h).congr_of_eventuallyEq ?_).congr_deriv
    · simp only [Pi.sub_apply,sub_self,mul_zero,add_zero]
      ring
    · filter_upwards [] with r
      change (corrected A u α β).C r=A.C r-α*(A.q^2*A.H r/A.f r)*((r:ℂ)-(u:ℂ))
      rw [corrected_C]
      ring
  have hD:HasDerivAt A'.D (-(A.H u/2*β)) u:=by
    have e:HasDerivAt A.D 0 u:=(hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq D
    have h:=(((J.Hd.div_const 2).const_mul β).mul ((clockD u).sub (hasDerivAt_const u (u:ℂ))))
    apply ((e.sub h).congr_of_eventuallyEq ?_).congr_deriv
    · simp only [Pi.sub_apply,sub_self,mul_zero,add_zero]
      ring
    · filter_upwards [] with r
      change (corrected A u α β).D r=A.D r-β*(A.H r/2)*((r:ℂ)-(u:ℂ))
      rw [corrected_D]
      ring
  have α0:α=0:=by
    have e:-(A.H u*A.q^2/A.f u*α)=0:=hC.unique E.1
    exact (mul_eq_zero.mp (neg_eq_zero.mp e)).resolve_left
      (div_ne_zero (mul_ne_zero h0 (pow_ne_zero 2 q0)) f0)
  have β0:β=0:=by
    have e:-(A.H u/2*β)=0:=hD.unique E.2
    exact (mul_eq_zero.mp (neg_eq_zero.mp e)).resolve_left (div_ne_zero h0 (by norm_num))
  have t:(A.d u).t=θ:=sub_eq_zero.mp α0
  have T:(A.d u).T=τ:=sub_eq_zero.mp β0
  exact ⟨J.regular,J.fd,J.Hd,J.Sd,J.Yd,(by rw [T];exact J.Td),J.Xd,(by rw [t];exact J.td),
    J.ld,J.φd,J.φdd,J.vd,J.vdd⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
