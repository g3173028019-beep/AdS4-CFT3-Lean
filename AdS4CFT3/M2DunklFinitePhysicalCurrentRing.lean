import AdS4CFT3.M2DunklFiniteWeylTraceMoments
/-! # The physical finite-N protected operator algebra acting on symmetric waves
A scalar readout must live on observables, not be a cyclic functional
on every endomorphism of the full polynomial space. We restrict each
actual symmetrized mixed current to its invariant state space and form
the subalgebra it generates. Equalities on all those states now give
equalities in the genuine operator-image algebra (not a faithfulness
claim about the abstract universal M2 presentation). -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

theorem coefficient_relabels (g:Weyl N)(c:ℂ)(i:Fin N)(n j:ℕ)(P:Wave N):
    relabel g ((((formalPencil (coordinate i) (D c i))^n).coeff j) P)=
      (((formalPencil (coordinate (g i)) (D c (g i)))^n).coeff j) (relabel g P):=by
  induction n generalizing j P with
  | zero=>
    by_cases h:j=0
    · subst j;simp
    · simp [Polynomial.coeff_one,h]
  | succ n ih=>
    cases j with
    | zero=>
      simp only [pow_succ',polar_rec_zero,Module.End.mul_apply,coordinate_relabels,ih]
    | succ j=>
      simp only [pow_succ',polar_rec_succ,LinearMap.add_apply,map_add,Module.End.mul_apply,
        coordinate_relabels,dunkl_covariant,ih]

theorem raw_coeff_spherical (c:ℂ)(d j:ℕ):WeylScalar (rawMixed N c d j):=by
  intro g P
  simp only [rawMixed,formalMeasuredMoment,Polynomial.finsetSum_coeff,LinearMap.sum_apply,
    map_sum,coefficient_relabels]
  exact Equiv.sum_comp g (fun i=>(((formalPencil (coordinate i) (D c i))^d).coeff j) (relabel g P))

theorem actual_mixed_spherical (c:ℂ)(a b:ℕ):WeylScalar (mixedTrace N c a b):=by
  intro g P
  simp only [mixedTrace,LinearMap.smul_apply,map_smul,raw_coeff_spherical c (a+b) a g P]

abbrev SymWave (n:ℕ):=MvPolynomial.symmetricSubalgebra (Fin n) ℂ
abbrev BosonicEnd (n:ℕ):=Module.End ℂ (SymWave n)

def onSymmetric (T:Endo N)(h:WeylScalar T):BosonicEnd N where
  toFun P:=⟨T P,protected_image h _ P.property⟩
  map_add' P Q:=Subtype.ext (map_add T P.val Q.val)
  map_smul' z P:=Subtype.ext (map_smul T z P.val)

def physicalJ (N:ℕ)(c:ℂ)(a b:ℕ):BosonicEnd N:=onSymmetric (mixedTrace N c a b) (actual_mixed_spherical c a b)

def currentAlgebra (N:ℕ)(c:ℂ):Subalgebra ℂ (BosonicEnd N):=
  Algebra.adjoin ℂ (Set.range fun ab:ℕ×ℕ=>physicalJ N c ab.1 ab.2)

def currentJ (N:ℕ)(c:ℂ)(a b:ℕ):currentAlgebra N c:=
  ⟨physicalJ N c a b,Algebra.subset_adjoin (show _∈Set.range (fun ab:ℕ×ℕ=>physicalJ N c ab.1 ab.2) from ⟨(a,b),rfl⟩)⟩

theorem currentJ_on_wave (c:ℂ)(a b:ℕ)(P:SymWave N):
    (((currentJ N c a b : BosonicEnd N) P):Wave N)=mixedTrace N c a b P:=rfl

theorem current_ext (c:ℂ)(A B:currentAlgebra N c)
    (eq:∀P:SymWave N,((((A:BosonicEnd N) P):Wave N))=(((B:BosonicEnd N) P):Wave N)):A=B:=by
  apply Subtype.ext;apply LinearMap.ext;intro P;exact Subtype.ext (eq P)

theorem rank_is_central (c:ℂ):mixedTrace N c 0 0=(N:Endo N):=by
  rw [normalized_position,←current_position_pure c 0,spherical_constant]

theorem current_zero_zero (c:ℂ):currentJ N c 0 0=(N:currentAlgebra N c):=by
  apply current_ext;intro P
  change mixedTrace N c 0 0 P=((N:BosonicEnd N) P:SymWave N).val
  rw [rank_is_central,Module.End.natCast_apply,Module.End.natCast_apply];rfl

#print axioms actual_mixed_spherical
#print axioms current_zero_zero
end AdS4CFT3.M2DunklFinite
