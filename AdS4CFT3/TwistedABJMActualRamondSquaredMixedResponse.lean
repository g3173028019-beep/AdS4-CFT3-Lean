import AdS4CFT3.TwistedABJMActualMixedChemicalHolonomyResponse
import AdS4CFT3.TwistedABJMActualRamondMatterLogResponse
/-! # Gauge-lift-independent exact mixed Ramond logarithmic response

The true Ramond log score depends only on the square s of
the actual half-ratio, s=Y_a x/y for the lower doublet,
s=Y_a y/x for the upper. Thus the first log rate is
(1+s)/(1−s) times the physical half-log velocity ℓ.
Along another genuine source direction, the derivative is
  4s ℓ₁ℓ₂/(1−s)^2 + (1+s)/(1−s) ℓ_acc,
where ℓ_acc is half the appropriate relative mixed log-root
acceleration (constant source exponent has zero derivative).
This formula retains all N² actual matter pairs and is
symmetric in the two source directions by the verified
microscopic mixed response. No chosen square-root sign or
coefficient approximation enters the logarithmic Hessian. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}{z w v acc:CoeffPoint N}

def physicalRamondSquaredRatio(Y:Flavors)(x y:ℂ)(a:Fin 4):ℂ:=
  if a.val<2 then Y a*(x/y) else Y a*(y/x)

def physicalRamondSquaredScore(s:ℂ):ℂ:=(1+s)/(1-s)

theorem actual_ramond_half_square_score(Y H:Flavors)(L:PhysicalHalfLift Y H)
    {p q x y:ℂ}(P:p^2=x)(Q:q^2=y)(a:Fin 4):
    physicalRamondLogScore (physicalHalfRatio H p q a)=physicalRamondSquaredScore (physicalRamondSquaredRatio Y x y a):=by
  unfold physicalRamondLogScore physicalRamondSquaredScore physicalRamondSquaredRatio
  rw [physical_halfRatio_square L P Q]

def actualRamondSquaredMatterLogRate(Y:Flavors)(z v:CoeffPoint N)(probe:Flavors)(a:Fin 4):ℂ:=
  ∑i:Fin N,∑j:Fin N,physicalRamondSquaredScore (physicalRamondSquaredRatio Y (z (.inl i)) (z (.inr j)) a)*
    physicalHalfLetterLogRate probe (v (.inl i)) (v (.inr j)) a

theorem actual_ramond_squared_matter_log_rate_eq(Y H:Flavors)(L:PhysicalHalfLift Y H)(z v:CoeffPoint N)(probe:Flavors)(a:Fin 4):
    actualRamondMatterLogRate H (chosenLowerGaugeLift z) (chosenUpperGaugeLift z) probe (lowerTuple v) (upperTuple v) a=
      actualRamondSquaredMatterLogRate Y z v probe a:=by
  unfold actualRamondMatterLogRate actualRamondSquaredMatterLogRate
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [actual_ramond_half_square_score Y H L (chosenLowerGaugeLift_square z i) (chosenUpperGaugeLift_square z j)]
  rfl

theorem actual_ramond_squared_ratio_denominator_ne_zero(L:PhysicalHalfLift Y H)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(i j:Fin N)(a:Fin 4):
    1-physicalRamondSquaredRatio Y (z (.inl i)) (z (.inr j)) a≠0:=by
  let p:=chosenLowerGaugeLift z i
  let q:=chosenUpperGaugeLift z j
  have E: (physicalHalfRatio H p q a)^2=physicalRamondSquaredRatio Y (z (.inl i)) (z (.inr j)) a:=
    physical_halfRatio_square L (chosenLowerGaugeLift_square z i) (chosenUpperGaugeLift_square z j) a
  have nz:liftedRamond H p q a≠0:=lifted_pair_nonzero L (chosenLowerGaugeLift_square z i) (chosenUpperGaugeLift_square z j)
    (R.1 i) (R.2.1 j) (regular_homogeneous_edge (R.1 i) (R.2.2 i j)) a
  intro T
  apply nz
  change physicalHalfRatio H p q a/(1-(physicalHalfRatio H p q a)^2)=0
  rw [E,T,div_zero]

theorem actual_ramond_squared_ratio_path_derivative {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}
    (Y0:Yt 0=Y)(z0:zt 0=z)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀i:CoeffIndex N,HasDerivAt (fun t=>zt t i) (z i*w i) 0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(i j:Fin N)(a:Fin 4):
    HasDerivAt (fun t=>physicalRamondSquaredRatio (Yt t) (zt t (.inl i)) (zt t (.inr j)) a)
      (physicalRamondSquaredRatio Y (z (.inl i)) (z (.inr j)) a*
        (2*physicalHalfLetterLogRate h (w (.inl i)) (w (.inr j)) a)) 0:=by
  by_cases E:a.val<2
  · simp only [physicalRamondSquaredRatio,physicalHalfLetterLogRate,if_pos E]
    have Q:HasDerivAt (fun t=>zt t (.inl i)/zt t (.inr j))
        ((z (.inl i)/z (.inr j))*(w (.inl i)-w (.inr j))) 0:=by
      have F:=(V (.inl i)).fun_div (V (.inr j)) (by rw [z0];exact R.2.1 j)
      rw [z0] at F
      apply F.congr_deriv
      field_simp [R.2.1 j] <;>ring
    have L:=(D a).mul Q
    rw [Y0,z0] at L
    exact L.congr_deriv (by ring)
  · simp only [physicalRamondSquaredRatio,physicalHalfLetterLogRate,if_neg E]
    have L:=(D a).mul (actual_pair_ratio_path_log_derivative z0 V i j (R.1 i))
    rw [Y0,z0] at L
    exact L.congr_deriv (by ring)

theorem actual_ramond_squared_score_derivative {st:ℂ→ℂ}{s v:ℂ}(S0:st 0=s)(R:1-s≠0)
    (D:HasDerivAt st (s*v) 0):
    HasDerivAt (fun t=>physicalRamondSquaredScore (st t)) (2*s*v/(1-s)^2) 0:=by
  have E:=((D.const_add (1:ℂ))).fun_div (D.const_sub (1:ℂ)) (by rw [S0];exact R)
  rw [S0] at E
  unfold physicalRamondSquaredScore
  apply E.congr_deriv
  field_simp [R] <;>ring

def physicalRamondMixedPairScore(Y:Flavors)(z w v acc:CoeffPoint N)(h probe:Flavors)(i j:Fin N)(a:Fin 4):ℂ:=
  let s:=physicalRamondSquaredRatio Y (z (.inl i)) (z (.inr j)) a
  let ℓ:=physicalHalfLetterLogRate h (w (.inl i)) (w (.inr j)) a
  let ℓ':=physicalHalfLetterLogRate probe (v (.inl i)) (v (.inr j)) a
  let ℓacc:=physicalHalfLetterLogRate (fun _=>0) (acc (.inl i)) (acc (.inr j)) a
  4*s*ℓ*ℓ'/(1-s)^2+physicalRamondSquaredScore s*ℓacc

theorem physical_ramond_mixed_pair_score_symm(Y:Flavors)(z w v acc:CoeffPoint N)(h probe:Flavors)(i j:Fin N)(a:Fin 4):
    physicalRamondMixedPairScore Y z w v acc h probe i j a=physicalRamondMixedPairScore Y z v w acc probe h i j a:=by
  unfold physicalRamondMixedPairScore
  ring

def actualRamondMatterMixedLogRate(Y:Flavors)(z w v acc:CoeffPoint N)(h probe:Flavors)(a:Fin 4):ℂ:=
  ∑i:Fin N,∑j:Fin N,physicalRamondMixedPairScore Y z w v acc h probe i j a

theorem actual_ramond_mixed_pair_log_rate_derivative {Yt:ℂ→Flavors}{zt vt:ℂ→CoeffPoint N}{h:Flavors}
    (Y0:Yt 0=Y)(z0:zt 0=z)(v0:vt 0=v)(L:PhysicalHalfLift Y H)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (W:∀i:CoeffIndex N,HasDerivAt (fun t=>zt t i) (z i*w i) 0)
    (A:∀i:CoeffIndex N,HasDerivAt (fun t=>vt t i) (acc i) 0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(probe:Flavors)(i j:Fin N)(a:Fin 4):
    HasDerivAt (fun t=>physicalRamondSquaredScore (physicalRamondSquaredRatio (Yt t) (zt t (.inl i)) (zt t (.inr j)) a)*
      physicalHalfLetterLogRate probe (vt t (.inl i)) (vt t (.inr j)) a)
      (physicalRamondMixedPairScore Y z w v acc h probe i j a) 0:=by
  let f(t:ℂ):ℂ:=physicalRamondSquaredRatio (Yt t) (zt t (.inl i)) (zt t (.inr j)) a
  let s:=physicalRamondSquaredRatio Y (z (.inl i)) (z (.inr j)) a
  let ℓ:=physicalHalfLetterLogRate h (w (.inl i)) (w (.inr j)) a
  have f0:f 0=s:=by simp only [f,s,Y0,z0]
  have F:=actual_ramond_squared_score_derivative f0 (actual_ramond_squared_ratio_denominator_ne_zero L R i j a)
    (actual_ramond_squared_ratio_path_derivative Y0 z0 D W R i j a)
  have V:HasDerivAt (fun t=>physicalHalfLetterLogRate probe (vt t (.inl i)) (vt t (.inr j)) a)
      (physicalHalfLetterLogRate (fun _=>0) (acc (.inl i)) (acc (.inr j)) a) 0:=by
    by_cases E:a.val<2
    · simp only [physicalHalfLetterLogRate,if_pos E,zero_add]
      exact (((A (.inl i)).const_add (probe a)).sub (A (.inr j))).div_const 2
    · simp only [physicalHalfLetterLogRate,if_neg E,zero_add]
      exact (((A (.inr j)).const_add (probe a)).sub (A (.inl i))).div_const 2
  have G:=F.mul V
  rw [f0,v0] at G
  apply G.congr_deriv
  unfold physicalRamondMixedPairScore
  change (2*s*(2*ℓ)/(1-s)^2)*_+_=_
  ring

theorem actual_complete_ramond_mixed_log_rate_derivative {Yt:ℂ→Flavors}{zt vt:ℂ→CoeffPoint N}{h:Flavors}
    (Y0:Yt 0=Y)(z0:zt 0=z)(v0:vt 0=v)(L:PhysicalHalfLift Y H)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (W:∀i:CoeffIndex N,HasDerivAt (fun t=>zt t i) (z i*w i) 0)
    (A:∀i:CoeffIndex N,HasDerivAt (fun t=>vt t i) (acc i) 0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(probe:Flavors)(a:Fin 4):
    HasDerivAt (fun t=>actualRamondSquaredMatterLogRate (Yt t) (zt t) (vt t) probe a)
      (actualRamondMatterMixedLogRate Y z w v acc h probe a) 0:=by
  unfold actualRamondSquaredMatterLogRate actualRamondMatterMixedLogRate
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact actual_ramond_mixed_pair_log_rate_derivative Y0 z0 v0 L D W A R probe i j a

#print axioms actual_ramond_squared_matter_log_rate_eq
#print axioms actual_complete_ramond_mixed_log_rate_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
