import AdS4CFT3.TwistedABJMPairedFlavorSusceptibility
/-! # Linear response of the two physical winding Wilson insertions
Along one genuinely continued, isolated Bethe vacuum, the winding m
Wilson loop has a computable derivative, a Cauchy-weighted sum over the
other node times the occupied m-th powers. This is a gauge-invariant
observable, unlike the individual log coordinates. No unreduced
complex phase or unverified global deformation of the vacuum sum is used. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {N k:ℕ}
private theorem derivative_of_one_wound_root (m k:ℕ)(z:ℂ){g:ℂ→ℂ}{v:ℂ}
    (h:HasDerivAt g v 0)(z0:g 0=0):
    HasDerivAt (fun t=>(z*Complex.exp (g t/(k:ℂ)))^m) (z^m*((m:ℂ)*(v/(k:ℂ)))) 0:=by
  have expr:(fun t=>(z*Complex.exp (g t/(k:ℂ)))^m)=
      (fun t=>z^m*Complex.exp ((m:ℂ)*(g t/(k:ℂ)))):=by
    funext t;rw [mul_pow,Complex.exp_nat_mul]
  rw [expr]
  simpa only [z0,zero_div,mul_zero,Complex.exp_zero,one_mul] using
    ((((h.div_const (k:ℂ)).const_mul (m:ℂ)).cexp).const_mul (z^m))

theorem true_orbital_Wilson_mass_response (m:ℕ){a b τ:ℂ}(hk:0<k)(na:a≠0)(nb:b≠0)(x y:Fin N→ℂ)
    (nx:∀i,x i≠0)(X:∀i,x i^k=1)(Y:∀j,τ*y j^k=1)(R:∀i j,regular (reciprocalFlavor a b) (y j/x i))
    {G:ℂ→PairedLogSpace N}(H:PairedPhysicalGerm k a b τ x y G):
    HasDerivAt (fun t=>∑i:Fin N,(shiftedLower k x (G t) i)^m)
      (∑i:Fin N,x i^m*((m:ℂ)*((-(∑j:Fin N,pairedNormalScore a b (y j/x i)))/(k:ℂ)))) 0 ∧
    HasDerivAt (fun t=>∑j:Fin N,(shiftedUpper k y (G t) j)^m)
      (∑j:Fin N,y j^m*((m:ℂ)*((-(∑i:Fin N,pairedNormalScore a b (y j/x i)))/(k:ℂ)))) 0:=by
  obtain ⟨low,high⟩:=actual_log_drift_of_every_root hk na nb x y nx X Y R H
  have dg(q:Fin N⊕Fin N):HasDerivAt (fun t=>G t q) (deriv G 0 q) 0:=
    (ContinuousLinearMap.proj q:PairedLogSpace N→L[ℂ]ℂ).hasFDerivAt.comp_hasDerivAt 0 H.2.1.differentiableAt.hasDerivAt
  have zero(q:Fin N⊕Fin N):G 0 q=0:=by rw [H.1];rfl
  constructor
  · apply HasDerivAt.fun_sum;intro i _
    exact derivative_of_one_wound_root m k (x i) ((dg (.inl i)).congr_deriv (low i)) (zero (.inl i))
  · apply HasDerivAt.fun_sum;intro j _
    exact derivative_of_one_wound_root m k (y j) ((dg (.inr j)).congr_deriv (high j)) (zero (.inr j))

#print axioms true_orbital_Wilson_mass_response
end AdS4CFT3.Twisted.CyclicSector

