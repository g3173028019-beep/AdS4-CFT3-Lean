import AdS4CFT3.HydroElectricRNFiniteKPolarEinsteinTrajectory
/-!
# Differentiation of the second compatible Einstein row

Each physical product and quotient inside D is differentiated
with its true derivative on an open radial trajectory. The
result is the exact dDerivative expression used in the
algebraic propagation identity.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

lemma ActualJet.radialD {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>radialFactor (A.b r)) (radialFactorD (A.b u)) u:=by
  have qn:A.q≠0:=J.regular.q
  apply (((((clockD u).pow 2).const_mul 4).div_const (A.q^2)).const_add 1).congr_deriv
  unfold radialFactorD Profile.b
  dsimp only
  field_simp [qn]
  ring

lemma ActualJet.sumFactor_derivative {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>sumFactor (A.b r)) (sumFactorD (A.b u)) u:=by
  have x0:(u:ℂ)≠0:=J.regular.x
  have q0:A.q≠0:=J.regular.q
  have fRatio:=J.fd.fun_div ((clockD u).const_mul (2:ℂ)) (mul_ne_zero (by norm_num) x0)
  have wRatio:HasDerivAt (fun r:ℝ=>A.w^2/(A.q^2*(r:ℂ)))
      (-A.w^2/(A.q^2*(u:ℂ)^2)) u:=by
    apply ((hasDerivAt_const u (A.w^2)).fun_div ((clockD u).const_mul (A.q^2))
      (mul_ne_zero (pow_ne_zero 2 q0) x0)).congr_deriv
    field_simp [q0,x0]
    ring
  apply (((J.fpD.div_const 4).sub fRatio).add wRatio).congr_deriv
  unfold sumFactorD Profile.b
  dsimp only
  field_simp [x0,q0]
  ring

lemma ActualJet.invCombination_derivative {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>invCombination (A.b r) (A.p r))
      (invCombinationD (A.b u) (A.p u)) u:=by
  have H0:A.H u≠0:=J.regular.H
  have hd:=J.Hdd
  have Q:HasDerivAt (fun r:ℝ=> (-(A.a*A.q^2)/2)*(r:ℂ)+A.f r*(A.b r).Hd/A.H r)
      (-(A.a*A.q^2)/2+((A.b u).fp*(A.b u).Hd+A.f u*(A.b u).Hdd)/A.H u-
        A.f u*(A.b u).Hd^2/(A.H u)^2) u:=by
    apply (((clockD u).const_mul (-(A.a*A.q^2)/2)).add ((J.fd.mul hd).fun_div J.Hd H0)).congr_deriv
    simp only [Pi.mul_apply]
    field_simp [H0]
    ring
  have QV:HasDerivAt (fun r=>4*A.f r/A.H r)
      (4*((A.b u).fp*A.H u-A.f u*(A.b u).Hd)/(A.H u)^2) u:=
    (J.fd.const_mul 4).fun_div J.Hd H0 |>.congr_deriv (by ring)
  apply ((((Q.mul J.φd).add (J.fd.mul J.φdd)).add (QV.mul J.vd)).congr_of_eventuallyEq ?_).congr_deriv
  · change _= (-(A.a*A.q^2)/2+((A.b u).fp*(A.b u).Hd+A.f u*(A.b u).Hdd)/A.H u-
      A.f u*(A.b u).Hd^2/(A.H u)^2)*A.Φ u+
      (-(A.a*A.q^2)*(u:ℂ)/2+A.f u*(A.b u).Hd/A.H u)*A.Φd u+
      (A.b u).fp*A.Φd u+A.f u*(A.d u).Φd+
      4*(((A.b u).fp*A.H u-A.f u*(A.b u).Hd)/(A.H u)^2*A.V u+A.f u/A.H u*A.Vd u)
    have e:(A.d u).Φ=A.Φd u:=rfl
    have v:(A.d u).V=A.Vd u:=rfl
    rw [e,v]
    ring
  · filter_upwards [] with r
    change (-(A.a*A.q^2)*(r:ℂ)/2+A.f r*(A.b r).Hd/A.H r)*A.Φ r+A.f r*A.Φd r+4*A.f r/A.H r*A.V r=
      ((-(A.a*A.q^2)/2)*(r:ℂ)+A.f r*(A.b r).Hd/A.H r)*A.Φ r+A.f r*A.Φd r+4*A.f r/A.H r*A.V r
    ring

lemma ActualJet.metricCombination_derivative {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>metricCombination (A.b r) (A.p r))
      (metricCombinationD (A.b u) (A.p u)) u:=by
  have F:A.f u≠0:=J.regular.f
  have q0:A.q≠0:=J.regular.q
  have h:HasDerivAt (fun r=>A.w^2/(A.q^2*A.f r))
      (-A.w^2*(A.b u).fp/(A.q^2*(A.f u)^2)) u:=by
    apply ((hasDerivAt_const u (A.w^2)).fun_div (J.fd.const_mul (A.q^2))
      (mul_ne_zero (pow_ne_zero 2 q0) F)).congr_deriv
    field_simp [F,q0]
    ring
  have k:HasDerivAt (fun r=>2*A.w/(A.q*A.f r))
      (-2*A.w*(A.b u).fp/(A.q*(A.f u)^2)) u:=by
    apply ((hasDerivAt_const u (2*A.w)).fun_div (J.fd.const_mul A.q)
      (mul_ne_zero q0 F)).congr_deriv
    field_simp [F,q0]
    ring
  apply ((J.Td.sub (h.mul J.Sd)).sub (k.mul J.Xd)).congr_deriv
  change _=(A.d u).T-A.w^2/(A.q^2*A.f u)*(A.d u).S+
    A.w^2*(A.b u).fp/(A.q^2*(A.f u)^2)*A.S u-
    2*A.w/(A.q*A.f u)*(A.d u).X+2*A.w*(A.b u).fp/(A.q*(A.f u)^2)*A.X u
  ring

lemma ActualJet.D_product_rule {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt A.D (dDerivative (A.b u) (A.p u)) u:=by
  have g:HasDerivAt (fun r:ℝ=>4*(A.f r*(r:ℂ))/(A.a*A.q^2))
      (4*((A.b u).fp*(u:ℂ)+A.f u)/(A.a*A.q^2)) u:=by
    apply (((J.fd.mul (clockD u)).const_mul 4).div_const (A.a*A.q^2)).congr_deriv
    ring
  have j:=((J.radialD.mul J.invCombination_derivative).add
    ((((clockD u).pow 2).const_mul 2).mul J.vd)).sub (g.mul J.vdd)
  have r:=((j.add (J.sumFactor_derivative.mul J.sumSlopeD)).sub
    ((J.Hd.div_const 2).mul J.metricCombination_derivative))
  apply (r.congr_of_eventuallyEq ?_).congr_deriv
  · change _=radialFactorD (A.b u)*invCombination (A.b u) (A.p u)+
      radialFactor (A.b u)*invCombinationD (A.b u) (A.p u)+
      4*(u:ℂ)*A.V u+2*(u:ℂ)^2*A.Vd u-
      4*(((A.b u).fp*(u:ℂ)+A.f u)/(A.a*A.q^2)*A.Vd u+
        A.f u*(u:ℂ)/(A.a*A.q^2)*(A.d u).Vd)+
      sumFactorD (A.b u)*(A.d u).S+sumFactor (A.b u)*(A.e u).S-
      (A.b u).Hd/2*metricCombination (A.b u) (A.p u)-
      A.H u/2*metricCombinationD (A.b u) (A.p u)
    have v:(A.d u).V=A.Vd u:=rfl
    rw [v]
    simp only [Pi.pow_apply]
    ring
  · filter_upwards [] with t
    change radialFactor (A.b t)*invCombination (A.b t) (A.p t)+2*(t:ℂ)^2*A.V t-
      4*A.f t*(t:ℂ)/(A.a*A.q^2)*A.Vd t+sumFactor (A.b t)*(A.d t).S-
      A.H t/2*metricCombination (A.b t) (A.p t)=
      radialFactor (A.b t)*invCombination (A.b t) (A.p t)+2*(t:ℂ)^2*A.V t-
      4*(A.f t*(t:ℂ))/(A.a*A.q^2)*A.Vd t+sumFactor (A.b t)*(A.d t).S-
      A.H t/2*metricCombination (A.b t) (A.p t)
    ring

theorem ActualJet.constraint_derivatives {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt A.C (cDiag (A.b u)*A.C u+cFromD (A.b u)*A.D u) u ∧
    HasDerivAt A.D (dFromC (A.b u)*A.C u+dDiag (A.b u)*A.D u) u:=by
  exact ⟨J.C_product_rule.congr_deriv (c_propagation _ J.regular _),
    J.D_product_rule.congr_deriv (d_propagation _ J.regular _)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
