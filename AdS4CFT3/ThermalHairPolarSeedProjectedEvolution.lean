import AdS4CFT3.ThermalHairPolarSeedDifferentialRows

/-!
# Four independent projected radial equations for the stationary analytic seed

The Schur seed guarantees the scalar, area, shift, and scalar-normal
rows in advanced coordinates. After restoring the true optical phase
their stationary projections are C′, phi′, (J−H)′, and π′. The
individual lapse row is deliberately not included: the four-projection
map has a one-dimensional kernel. Reconstructing its last row needs
the derivative of the constraint, not component counting.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open scoped Topology

def liftWave (s h : ℝ→ℂ) (z : ℂ) (a : ℝ→Advanced) (r : ℝ):=stationary r (s r) z (h r) (a r)

structure ProjectedRows (w : ℝ→Cell) (t : ℝ) (v : Cell) : Prop where
  size : HasDerivAt (fun r=>w r 2) (v 2) t
  scalar : HasDerivAt (fun r=>w r 3) (v 3) t
  currentDifference : HasDerivAt (fun r=>w r 1-w r 0) (v 1-v 0) t
  normal : HasDerivAt (fun r=>w r 4) (v 4) t

theorem current_difference_value (r s z h : ℂ) (a : Advanced) :
    stationary r s z h a 1-stationary r s z h a 0=h*s*a.shift :=by
  dsimp [stationary,pack];ring

theorem actual_projected_rows {t : ℝ} {s h : ℝ→ℂ} {D S' Z p b M mix dLog γ lam z : ℂ} {a : ℝ→Advanced}
    (rn : (t:ℂ)≠0) (sn : s t≠0)
    (A : AdvancedJets t D (s t) Z p b M mix S' dLog γ lam z a t)
    (sj : HasDerivAt s S' t) (hj : HasDerivAt h (z/s t*h t) t)
    (back : Z=S'+s t*dLog) (mixing : mix=(t:ℂ)^2*(p*Z-D*b)/s t)
    (off : offSlope t D (s t) Z p γ lam z (liftWave s h z a t)=sizeNormal (s t) z (h t) (a t)) :
    ProjectedRows (liftWave s h z a) t (velocity t D (s t) Z p b M γ lam z (liftWave s h z a t)) :=by
  have tr:HasDerivAt (fun r : ℝ=>(r:ℂ)) 1 t:=by simpa using (hasDerivAt_id' t).ofReal_comp
  have q:=hj.fun_mul A.size;have v:=hj.fun_mul A.scalar
  obtain ⟨dy,y,eqY⟩:=A.shift;obtain ⟨dp',p',eqP⟩:=A.normal
  let w:=liftWave s h z a
  let F:=velocity t D (s t) Z p b M γ lam z (w t)
  have e: offSlope t D (s t) Z p γ lam z (w t)=sizeNormal (s t) z (h t) (a t):=off
  refine ⟨?_,?_,?_,?_⟩
  · apply q.congr_deriv
    change _=offSlope t D (s t) Z p γ lam z (w t);rw [e];dsimp [sizeNormal];ring
  · apply v.congr_deriv
    change _=h t*(t:ℂ)^2*(s t*(a t).normal+z*(a t).matter)/((t:ℂ)^2*s t)
    field_simp [rn,sn] <;> ring
  · have k:=((hj.fun_mul sj).fun_mul y)
    have d:HasDerivAt (fun r=>w r 1-w r 0) _ t:=k.congr_of_eventuallyEq
      (Eventually.of_forall (fun r=>current_difference_value r (s r) z (h r) (a r)))
    apply d.congr_deriv
    change _=(z*(w t 0+2*w t 2)-Z*w t 1)/s t-
      (z*w t 1/s t+2*offSlope t D (s t) Z p γ lam z (w t)+4*γ*p*w t 3-Z*w t 0/s t)
    rw [e];dsimp [w,liftWave,stationary,pack,sizeNormal];rw [back]
    linear_combination (norm:=field_simp [sn] <;> ring) h t*eqY
  · have k:=((hj.fun_mul (tr.fun_pow 2)).fun_mul ((sj.fun_mul p').fun_add (A.scalar.const_mul z)))
    apply k.congr_deriv
    change _=(z^2*(t:ℂ)^2/s t+D*(lam+(t:ℂ)^2*M)+4*γ*(t:ℂ)^2*s t*p^2)*(h t*(a t).matter)-
      (t:ℂ)^2*(p*Z-D*b)*(h t*(a t).lapse/s t)
    rw [mixing] at eqP
    linear_combination (norm:=field_simp [sn] <;> ring) h t*eqP

#print axioms actual_projected_rows
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
