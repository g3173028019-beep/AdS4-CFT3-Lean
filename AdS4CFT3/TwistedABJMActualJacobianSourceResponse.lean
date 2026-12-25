import AdS4CFT3.TwistedABJMActualChemicalHolonomyLinearResponse
import AdS4CFT3.TwistedABJMActualFlavorHalfTurnReflection
/-! # Exact actual log-Jacobian response along chemical and root paths

A normalized letter L has log velocity δ±h; its true
chiral slope L/(1−L) therefore has derivative
L(δ±h)/(1−L)^2. The four oriented sum gives the exact
microscopic tangentEdge derivative, with no uniform bound
assumed near poles. On regular differentiable paths the
entire log Jacobian varies by the same original four-block
edge construction with zero Chern–Simons derivative:
  dJ = edgeJacobian 0 dη.
For an actual local solution path, original ordinary
Jacobian agrees with this log Jacobian near the base, so
the derivative is of the actual physical determinant.
No Hessian replacement or omitted row-factor derivative. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix Filter
variable {N k:ℕ}{Y:Flavors}{τ:ℂ}{z w:CoeffPoint N}

def actualChiralSlopeRate(s v:ℂ):ℂ:=s*v/(1-s)^2

def actualTangentEdgeRate(Y:Flavors)(r δ:ℂ)(h:Flavors):ℂ:=
  orientationDifference (fun a=>actualChiralSlopeRate (normalizedLetter Y r a) (letterLogVelocity δ h a))

theorem actual_chiral_slope_path_derivative {st:ℂ→ℂ}{s v:ℂ}
    (S0:st 0=s)(R:1-s≠0)(D:HasDerivAt st (s*v) 0):
    HasDerivAt (fun t=>chiralSlope (st t)) (actualChiralSlopeRate s v) 0:=by
  have V:=D.div (D.const_sub (1:ℂ)) (by change 1-st 0≠0;rw [S0];exact R)
  apply V.congr_deriv
  rw [S0]
  unfold actualChiralSlopeRate
  field_simp [R] <;>ring

theorem actual_tangent_edge_path_derivative {r δ:ℂ}{h:Flavors}{Yt:ℂ→Flavors}{rt:ℂ→ℂ}
    (Y0:Yt 0=Y)(r0:rt 0=r)(ny:∀a,Y a≠0)(R:regular Y r)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:HasDerivAt rt (r*δ) 0):
    HasDerivAt (fun t=>tangentEdge (Yt t) (rt t)) (actualTangentEdgeRate Y r δ h) 0:=by
  let f(a:Fin 4)(t:ℂ):ℂ:=normalizedLetter (Yt t) (rt t) a
  let v(a:Fin 4):ℂ:=letterLogVelocity δ h a
  have f0(a:Fin 4):f a 0=normalizedLetter Y r a:=by dsimp only [f];rw [Y0,r0]
  have G(a:Fin 4):1-normalizedLetter Y r a≠0:=actual_normalized_matter_factor_nonzero Y r ny R a
  have E(a:Fin 4):HasDerivAt (fun t=>chiralSlope (f a t))
      (actualChiralSlopeRate (normalizedLetter Y r a) (v a)) 0:=
    actual_chiral_slope_path_derivative (f0 a) (G a) (actual_normalized_letter_path_derivative Y0 r0 ny D V a)
  have S:=(((E 0).add (E 1)).sub (E 2)).sub (E 3)
  have NY:∀ᶠt:ℂ in 𝓝 0,∀a:Fin 4,Yt t a≠0:=by
    apply Filter.eventually_all.mpr
    intro a
    exact (D a).continuousAt.eventually_ne (by rw [Y0];exact ny a)
  have NF:∀ᶠt:ℂ in 𝓝 0,∀a:Fin 4,normalizedMatterFactor (Yt t) (rt t) a≠0:=by
    apply Filter.eventually_all.mpr
    intro a
    exact (actual_normalized_factor_path_derivative Y0 r0 ny R D V a).continuousAt.eventually_ne
      (by rw [Y0,r0];exact G a)
  change HasDerivAt (fun t=>chiralSlope (f 0 t)+chiralSlope (f 1 t)-chiralSlope (f 2 t)-chiralSlope (f 3 t))
    (actualTangentEdgeRate Y r δ h) 0 at S
  apply S.congr_of_eventuallyEq
  filter_upwards [NY,NF] with t nt Ft
  exact actual_slope_orientations (Yt t) (rt t) ((actual_normalized_factor_regular_iff _ _ nt).mpr Ft) nt

def actualLogJacobianRate(Y:Flavors)(z w:CoeffPoint N)(h:Flavors):
    Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
  edgeJacobian 0 (fun i j=>actualTangentEdgeRate Y (z (.inr j)/z (.inl i)) (w (.inr j)-w (.inl i)) h)

theorem actual_log_jacobian_entry_path_derivative {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}
    (Y0:Yt 0=Y)(z0:zt 0=z)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(i j:CoeffIndex N):
    HasDerivAt (fun t=>originalLogJacobian (k:ℂ) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t)) i j)
      (actualLogJacobianRate Y z w h i j) 0:=by
  let f(a b:Fin N)(t:ℂ):ℂ:=tangentEdge (Yt t) (zt t (.inr b)/zt t (.inl a))
  let v(a b:Fin N):ℂ:=actualTangentEdgeRate Y (z (.inr b)/z (.inl a)) (w (.inr b)-w (.inl a)) h
  have E(a b:Fin N):HasDerivAt (f a b) (v a b) 0:=
    actual_tangent_edge_path_derivative Y0 (by rw [z0]) ny (R.2.2 a b) D
      (actual_pair_ratio_path_log_derivative z0 V a b (R.1 a))
  rcases i with a|a <;>rcases j with b|b
  · by_cases Z:a=b
    · subst b
      simpa only [originalLogJacobian,actualLogJacobianRate,edgeJacobian,Matrix.of_apply,if_pos rfl,if_true,zero_sub,
        lowerTuple,upperTuple,f,v] using (HasDerivAt.fun_sum (fun b:Fin N=>fun _=>E a b)).const_sub (k:ℂ)
    · simpa only [originalLogJacobian,actualLogJacobianRate,edgeJacobian,Matrix.of_apply,if_neg Z,
        lowerTuple,upperTuple] using (hasDerivAt_const (0:ℂ) (0:ℂ))
  · exact E a b
  · exact (E b a).neg
  · by_cases Z:a=b
    · subst b
      simpa only [originalLogJacobian,actualLogJacobianRate,edgeJacobian,Matrix.of_apply,if_pos rfl,if_true,zero_add,
        lowerTuple,upperTuple,f,v] using (HasDerivAt.fun_sum (fun b:Fin N=>fun _=>E b a)).const_add (k:ℂ)
    · simpa only [originalLogJacobian,actualLogJacobianRate,edgeJacobian,Matrix.of_apply,if_neg Z,
        lowerTuple,upperTuple] using (hasDerivAt_const (0:ℂ) (0:ℂ))

theorem actual_ordinary_jacobian_entry_path_derivative
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (B:∀ᶠt:ℂ in 𝓝 0,solutions k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t)))
    (i j:CoeffIndex N):
    HasDerivAt (fun t=>originalJacobian k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t)) i j)
      (actualLogJacobianRate Y z w h i j) 0:=by
  apply (actual_log_jacobian_entry_path_derivative (k:=k) Y0 z0 ny D V R i j).congr_of_eventuallyEq
  filter_upwards [B] with t S
  rw [original_on_solutions S]

#print axioms actual_tangent_edge_path_derivative
#print axioms actual_log_jacobian_entry_path_derivative
#print axioms actual_ordinary_jacobian_entry_path_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
