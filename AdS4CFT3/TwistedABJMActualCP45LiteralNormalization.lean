import AdS4CFT3.TwistedABJMActualSplitLegacyBranchEquivalence
/-! # Independent replay of the literal CP45 physical handle formulas

The explicit definitions here are, term for term, the archived
TwistedAbelianFlavor.scattering, TwistedFlavorPhysical.logPrime,
fourRows, pairScore, ordinaryFour, fourMatter, denominator,
fourHandle; TwistedBetheJacobian.jMatrix; and TwistedPairedWeight
cartanAt and vectorAt, with the old Cartan := Fin N ⊕ Fin N.

The archive's historical absolute selected-coefficient endpoint was
kernel checked at checkpoint45. This module independently checks the
literal formula normalization without rebuilding its 350-node
historical dependency closure. It does NOT import or claim a fresh
kernel check of the old named constants; their definitions are compared
in the accompanying source audit. No abstract scattering, determinant
orientation, missing Cartan factor, or unsigned substitute enters.
-/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Matrix

def cp45LiteralScattering(Y:Flavors)(r:ℂ):ℂ:=
  (Y 0*Y 1)*((1-Y 2*r)*(1-Y 3*r)/((Y 0-r)*(Y 1-r)))

def cp45LiteralLogPrime(Y:Flavors)(r:ℂ):ℂ:=
  -Y 2/(1-Y 2*r)-Y 3/(1-Y 3*r)+1/(Y 0-r)+1/(Y 1-r)

def cp45LiteralScore(Y:Flavors)(r:ℂ):ℂ:=r*cp45LiteralLogPrime Y r

theorem cp45_literal_scattering_eq(Y:Flavors)(r:ℂ):cp45LiteralScattering Y r=matter Y r:=rfl

theorem cp45_literal_score_eq(Y:Flavors)(r:ℂ)(ny:∀a,Y a≠0)(R:regular Y r):
    cp45LiteralScore Y r=tangentEdge Y r:=by
  let fA(s:ℂ):ℂ:=1-Y 2*s
  let fB(s:ℂ):ℂ:=1-Y 3*s
  let fC(s:ℂ):ℂ:=Y 0-s
  let fD(s:ℂ):ℂ:=Y 1-s
  have An:fA r≠0:=(mul_ne_zero_iff.mp R.1).1
  have Bn:fB r≠0:=(mul_ne_zero_iff.mp R.1).2
  have Cn:fC r≠0:=(mul_ne_zero_iff.mp R.2).1
  have Dn:fD r≠0:=(mul_ne_zero_iff.mp R.2).2
  have Ad:HasDerivAt fA (-Y 2) r:=by unfold fA;simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (Y 2)).const_sub 1
  have Bd:HasDerivAt fB (-Y 3) r:=by unfold fB;simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (Y 3)).const_sub 1
  have Cd:HasDerivAt fC (-1) r:=by unfold fC;exact (hasDerivAt_id' r).const_sub _
  have Dd:HasDerivAt fD (-1) r:=by unfold fD;exact (hasDerivAt_id' r).const_sub _
  have E1:=logDeriv_fun_mul r An Bn Ad.differentiableAt Bd.differentiableAt
  have E2:=logDeriv_fun_mul r Cn Dn Cd.differentiableAt Dd.differentiableAt
  have F:=logDeriv_fun_div (f:=fun s=>fA s*fB s) (g:=fun s=>fC s*fD s) r (mul_ne_zero An Bn) (mul_ne_zero Cn Dn)
    (Ad.mul Bd).differentiableAt (Cd.mul Dd).differentiableAt
  have G:=logDeriv_const_mul (f:=fun s=>fA s*fB s/(fC s*fD s)) r (Y 0*Y 1) (mul_ne_zero (ny _) (ny _))
  have H:logDeriv (matter Y) r=cp45LiteralLogPrime Y r:=by
    change logDeriv (fun s=>(Y 0*Y 1)*(fA s*fB s/(fC s*fD s))) r=_
    rw [G,F,E1,E2]
    simp only [logDeriv_apply,Ad.deriv,Bd.deriv,Cd.deriv,Dd.deriv]
    unfold fA fB fC fD cp45LiteralLogPrime
    ring
  unfold cp45LiteralScore tangentEdge
  rw [H]

def cp45LiteralRows{kN:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint kN)(u:CoeffIndex kN):ℂ:=match u with
  | .inl i=>z (.inl i)^k*(∏j:Fin kN,cp45LiteralScattering Y (z (.inr j)/z (.inl i)))
  | .inr j=>τ*(z (.inr j)^k*(∏i:Fin kN,cp45LiteralScattering Y (z (.inr j)/z (.inl i))))

def cp45LiteralMatrix {N:ℕ}(k:ℂ)(g:Fin N→Fin N→ℂ):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
  fun u v=>match u,v with
  | .inl i,.inl j=>if i=j then k-∑l:Fin N,g i l else 0
  | .inl i,.inr j=>g i j
  | .inr j,.inl i=> -g i j
  | .inr j,.inr l=>if j=l then k+∑i:Fin N,g i j else 0

def cp45LiteralOrdinary{N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
  Matrix.diagonal (cp45LiteralRows k τ Y z)*
    cp45LiteralMatrix (k:ℂ) (fun i j=>cp45LiteralScore Y (z (.inr j)/z (.inl i)))

def cp45LiteralMatter{N:ℕ}(Y:Flavors)(z:CoeffPoint N)(i j:Fin N):ℂ:=
  (z (.inr j)-Y 0*z (.inl i))*(z (.inr j)-Y 1*z (.inl i))*
    (z (.inl i)-Y 2*z (.inr j))*(z (.inl i)-Y 3*z (.inr j))

def cp45LiteralVector{N:ℕ}(z:CoeffPoint N)(i j:Fin N):ℂ:=
  if i=j then 1 else (1-z (.inl j)/z (.inl i))*(1-z (.inr j)/z (.inr i))

def cp45LiteralDenominator{N:ℕ}(z:CoeffPoint N):ℂ:=
  (∏i:Fin N,(z (.inl i)*z (.inr i))^N)*(∏i:Fin N,∏j:Fin N,cp45LiteralVector z i j)

def cp45LiteralHandle{N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):ℂ:=
  (-1:ℂ)^(N^2)*(cp45LiteralOrdinary k τ Y z).det^2*
    (∏i:Fin N,∏j:Fin N,cp45LiteralMatter Y z i j)/(cp45LiteralDenominator z)^2

theorem cp45_literal_rows_eq{N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):
    cp45LiteralRows k τ Y z=diagonalRows k τ Y (lowerTuple z) (upperTuple z):=by
  funext u
  cases u <;>rfl

theorem cp45_literal_matrix_eq{N:ℕ}(k:ℂ)(g:Fin N→Fin N→ℂ):
    cp45LiteralMatrix k g=edgeJacobian k g:=by
  ext i j
  cases i <;>cases j <;>simp [cp45LiteralMatrix,edgeJacobian]

theorem cp45_literal_ordinary_eq{N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N)
    (ny:∀a,Y a≠0)(R:∀i j:Fin N,regular Y (z (.inr j)/z (.inl i))):
    cp45LiteralOrdinary k τ Y z=originalJacobian k τ Y (lowerTuple z) (upperTuple z):=by
  unfold cp45LiteralOrdinary originalJacobian originalLogJacobian
  rw [cp45_literal_rows_eq,cp45_literal_matrix_eq]
  have Q: (fun i j:Fin N=>cp45LiteralScore Y (z (.inr j)/z (.inl i)))=
      (fun i j:Fin N=>tangentEdge Y (upperTuple z j/lowerTuple z i)):=by
    funext i j
    exact cp45_literal_score_eq Y _ ny (R i j)
  rw [Q]
  ext i j
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l hl
  congr 1
  all_goals first | rfl | (by_cases e:i=l <;>simp [Matrix.diagonal_apply,e]) | (cases l <;>cases j <;>simp [edgeJacobian])

theorem cp45_literal_denominator_eq{N:ℕ}(z:CoeffPoint N):
    cp45LiteralDenominator z=fullDenominator (lowerTuple z) (upperTuple z):=by
  have V(i j:Fin N):cp45LiteralVector z i j=
      vectorEntry (lowerTuple z) i j*vectorEntry (upperTuple z) i j:=by
    by_cases E:i=j
    · subst j;simp [cp45LiteralVector,vectorEntry]
    · simp [cp45LiteralVector,vectorEntry,E,Ne.symm E,lowerTuple,upperTuple]
  unfold cp45LiteralDenominator fullDenominator cartanWeight vectorWeyl
  simp only [Fintype.card_fin,V,Finset.prod_mul_distrib,lowerTuple,upperTuple]

theorem cp45_literal_handle_eq{N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N)
    (ny:∀a,Y a≠0)(R:∀i j:Fin N,regular Y (z (.inr j)/z (.inl i))):
    cp45LiteralHandle k τ Y z=handleElement k τ Y (lowerTuple z) (upperTuple z):=by
  unfold cp45LiteralHandle handleElement
  rw [cp45_literal_ordinary_eq k τ Y z ny R,cp45_literal_denominator_eq,Fintype.card_fin]
  rfl

#print axioms cp45_literal_score_eq
#print axioms cp45_literal_ordinary_eq
#print axioms cp45_literal_handle_eq
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
