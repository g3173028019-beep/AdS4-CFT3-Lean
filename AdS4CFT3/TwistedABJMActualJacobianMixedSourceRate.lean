import AdS4CFT3.TwistedABJMActualMixedChemicalHolonomyResponse
/-! # Exact mixed microscopic Jacobian derivative

The true normalized letter L, two log velocities v,w,
and its mixed log acceleration a give the mixed derivative
of the original chiral slope L/(1−L):
  L(1+L)vw/(1−L)^3 + La/(1−L)^2.
Orient the four actual flavors and sum over every edge.
The entire actual log-Jacobian mixed derivative is exactly
the same four-block edgeJacobian with zero diagonal-CS
source, as the level is fixed. It is symmetric in both
source directions when using the true mixed log-root drift.
This does not replace the determinant by a radial or
selected asymptotic surrogate. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix Filter
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}{z w v acc:CoeffPoint N}

def actualChiralSlopeMixedRate(s v w a:ℂ):ℂ:=s*(1+s)*v*w/(1-s)^3+s*a/(1-s)^2

theorem actual_chiral_slope_rate_derivative {st vt:ℂ→ℂ}{s v w a:ℂ}
    (S0:st 0=s)(V0:vt 0=w)(R:1-s≠0)(D:HasDerivAt st (s*v) 0)(A:HasDerivAt vt a 0):
    HasDerivAt (fun t=>actualChiralSlopeRate (st t) (vt t)) (actualChiralSlopeMixedRate s v w a) 0:=by
  have E:=(D.mul A).fun_div ((D.const_sub (1:ℂ)).pow 2) (by change (1-st 0)^2≠0;rw [S0];exact pow_ne_zero _ R)
  unfold actualChiralSlopeRate actualChiralSlopeMixedRate
  apply E.congr_deriv
  simp only [Pi.pow_apply,Pi.mul_apply,S0,V0,Nat.cast_ofNat,pow_one]
  field_simp [R] <;>ring

def actualTangentEdgeMixedRate(Y:Flavors)(r δ δ' α:ℂ)(h probe:Flavors):ℂ:=
  orientationDifference (fun a=>actualChiralSlopeMixedRate (normalizedLetter Y r a)
    (letterLogVelocity δ h a) (letterLogVelocity δ' probe a) α)

theorem actual_tangent_edge_mixed_rate_symmetric(Y:Flavors)(r δ δ' α:ℂ)(h probe:Flavors):
    actualTangentEdgeMixedRate Y r δ δ' α h probe=actualTangentEdgeMixedRate Y r δ' δ α probe h:=by
  unfold actualTangentEdgeMixedRate orientationDifference actualChiralSlopeMixedRate
  ring

theorem actual_tangent_edge_rate_path_derivative {r δ δ' α:ℂ}{h:Flavors}{Yt:ℂ→Flavors}{rt vt:ℂ→ℂ}
    (Y0:Yt 0=Y)(r0:rt 0=r)(v0:vt 0=δ')(ny:∀a,Y a≠0)(R:regular Y r)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (W:HasDerivAt rt (r*δ) 0)(A:HasDerivAt vt α 0)(probe:Flavors):
    HasDerivAt (fun t=>actualTangentEdgeRate (Yt t) (rt t) (vt t) probe)
      (actualTangentEdgeMixedRate Y r δ δ' α h probe) 0:=by
  have E(a:Fin 4):HasDerivAt (fun t=>actualChiralSlopeRate (normalizedLetter (Yt t) (rt t) a) (letterLogVelocity (vt t) probe a))
      (actualChiralSlopeMixedRate (normalizedLetter Y r a) (letterLogVelocity δ h a) (letterLogVelocity δ' probe a) α) 0:=by
    have VD:HasDerivAt (fun t=>letterLogVelocity (vt t) probe a) α 0:=by
      by_cases H:a.val<2
      · simpa only [letterLogVelocity,if_pos H] using A.sub_const (probe a)
      · simpa only [letterLogVelocity,if_neg H] using A.add_const (probe a)
    exact actual_chiral_slope_rate_derivative (by rw [Y0,r0]) (by rw [v0])
      (actual_normalized_matter_factor_nonzero Y r ny R a)
      (actual_normalized_letter_path_derivative Y0 r0 ny D W a) VD
  unfold actualTangentEdgeRate actualTangentEdgeMixedRate orientationDifference
  exact (((E 0).add (E 1)).sub (E 2)).sub (E 3)

def actualLogJacobianMixedRate(Y:Flavors)(z w v acc:CoeffPoint N)(h probe:Flavors):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
  edgeJacobian 0 (fun i j=>actualTangentEdgeMixedRate Y (z (.inr j)/z (.inl i))
    (w (.inr j)-w (.inl i)) (v (.inr j)-v (.inl i)) (acc (.inr j)-acc (.inl i)) h probe)

theorem actual_log_jacobian_mixed_rate_symm(Y:Flavors)(z w v acc:CoeffPoint N)(h probe:Flavors):
    actualLogJacobianMixedRate Y z w v acc h probe=actualLogJacobianMixedRate Y z v w acc probe h:=by
  unfold actualLogJacobianMixedRate
  apply congrArg (edgeJacobian 0)
  funext i j
  exact actual_tangent_edge_mixed_rate_symmetric _ _ _ _ _ _ _

theorem actual_log_jacobian_rate_path_derivative {Yt:ℂ→Flavors}{zt vt:ℂ→CoeffPoint N}{h:Flavors}
    (Y0:Yt 0=Y)(z0:zt 0=z)(v0:vt 0=v)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (W:∀i:CoeffIndex N,HasDerivAt (fun t=>zt t i) (z i*w i) 0)
    (A:∀i:CoeffIndex N,HasDerivAt (fun t=>vt t i) (acc i) 0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(probe:Flavors)(i j:CoeffIndex N):
    HasDerivAt (fun t=>actualLogJacobianRate (Yt t) (zt t) (vt t) probe i j)
      (actualLogJacobianMixedRate Y z w v acc h probe i j) 0:=by
  let f(i j:Fin N)(t:ℂ):ℂ:=actualTangentEdgeRate (Yt t) (zt t (.inr j)/zt t (.inl i)) (vt t (.inr j)-vt t (.inl i)) probe
  let c(i j:Fin N):ℂ:=actualTangentEdgeMixedRate Y (z (.inr j)/z (.inl i))
    (w (.inr j)-w (.inl i)) (v (.inr j)-v (.inl i)) (acc (.inr j)-acc (.inl i)) h probe
  have E(i j:Fin N):HasDerivAt (f i j) (c i j) 0:=by
    exact actual_tangent_edge_rate_path_derivative (r:=z (.inr j)/z (.inl i)) Y0 (by rw [z0])
      (by change vt 0 (.inr j)-vt 0 (.inl i)=_;rw [v0]) ny (R.2.2 i j) D (actual_pair_ratio_path_log_derivative z0 W i j (R.1 i))
      ((A (.inr j)).sub (A (.inl i))) probe
  rcases i with a|a <;>rcases j with b|b
  · by_cases Z:a=b
    · subst b
      simpa only [actualLogJacobianMixedRate,actualLogJacobianRate,edgeJacobian,Matrix.of_apply,if_pos rfl,if_true,zero_sub,f,c] using
        (HasDerivAt.fun_sum (fun b:Fin N=>fun _=>E a b)).const_sub (0:ℂ)
    · simpa only [actualLogJacobianMixedRate,actualLogJacobianRate,edgeJacobian,Matrix.of_apply,if_neg Z] using (hasDerivAt_const (0:ℂ) (0:ℂ))
  · exact E a b
  · exact (E b a).neg
  · by_cases Z:a=b
    · subst b
      simpa only [actualLogJacobianMixedRate,actualLogJacobianRate,edgeJacobian,Matrix.of_apply,if_pos rfl,if_true,zero_add,f,c] using
        (HasDerivAt.fun_sum (fun b:Fin N=>fun _=>E b a))
    · simpa only [actualLogJacobianMixedRate,actualLogJacobianRate,edgeJacobian,Matrix.of_apply,if_neg Z] using (hasDerivAt_const (0:ℂ) (0:ℂ))

#print axioms actual_chiral_slope_rate_derivative
#print axioms actual_log_jacobian_mixed_rate_symm
#print axioms actual_log_jacobian_rate_path_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
