import AdS4CFT3.TwistedABJMQuotientRootRealization
/-! # The regular coefficient map is exactly the independent Weyl quotient
Two distinct-root gauge spectra have the same monic coefficients
if and only if they differ by independent permutations of the
two gauge nodes. Each regular original vacuum yields a regular
zero of the symmetric quotient equations, and the complex root
realization theorem supplies the converse. Thus quotient
coordinates do not duplicate Weyl orbits or discard arbitrary
regular physical solutions. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N:ℕ}

theorem characteristic_permutation (x:Fin N→ℂ)(e:Equiv.Perm (Fin N)):
    characteristic (x∘e)=characteristic x:=by
  unfold characteristic
  exact Equiv.prod_comp e (fun i=>X-C (x i))

theorem same_characteristic_yields_permutation {x y:Fin N→ℂ}
    (nx:Function.Injective x)(H:characteristic x=characteristic y):
    ∃e:Equiv.Perm (Fin N),x=y∘e:=by
  have root(i:Fin N):∃j:Fin N,x i=y j:=by
    have E:(characteristic y).eval (x i)=0:=by rw [←H,characteristic_at_root]
    rw [characteristic_eval,Finset.prod_eq_zero_iff] at E
    obtain ⟨j,_,E⟩:=E
    exact ⟨j,sub_eq_zero.mp E⟩
  choose f E using root
  have inj:Function.Injective f:=by
    intro i j H
    exact nx ((E i).trans ((congrArg y H).trans (E j).symm))
  let e:=Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨e,funext E⟩

def WeylEquivalent(z w:CoeffPoint N):Prop:=
  ∃ex ey:Equiv.Perm (Fin N),lowerTuple z=lowerTuple w∘ex∧upperTuple z=upperTuple w∘ey

theorem coefficientMap_permutation_invariant {z w:CoeffPoint N}(H:WeylEquivalent z w):
    coefficientMap z=coefficientMap w:=by
  obtain ⟨ex,ey,X,Y⟩:=H
  unfold coefficientMap
  rw [X,Y,characteristic_permutation,characteristic_permutation]

theorem coefficientMap_equal_iff_Weyl {z w:CoeffPoint N}
    (X:Function.Injective (lowerTuple z))(Z:Function.Injective (upperTuple z)):
    coefficientMap z=coefficientMap w↔WeylEquivalent z w:=by
  constructor
  · intro E
    have L:characteristic (lowerTuple z)=characteristic (lowerTuple w):=by
      rw [←coefficientMap_lower_characteristic z,←coefficientMap_lower_characteristic w,E]
    have U:characteristic (upperTuple z)=characteristic (upperTuple w):=by
      rw [←coefficientMap_upper_characteristic z,←coefficientMap_upper_characteristic w,E]
    obtain ⟨ex,hex⟩:=same_characteristic_yields_permutation X L
    obtain ⟨ey,hey⟩:=same_characteristic_yields_permutation Z U
    exact ⟨ex,ey,hex,hey⟩
  · exact coefficientMap_permutation_invariant

theorem characteristic_roots_nodup_of_injective {x:Fin N→ℂ}(H:Function.Injective x):
    (characteristic x).roots.Nodup:=by
  have E:characteristic x=∏a∈(univ.image x),(X-C a):=by
    unfold characteristic
    rw [prod_image]
    · intro i _ j _ eq
      exact H eq
  rw [E,roots_prod_X_sub_C]
  exact (univ.image x).nodup

theorem root_of_characteristic_is_actual {x:Fin N→ℂ}{a:ℂ}(H:(characteristic x).IsRoot a):
    ∃i:Fin N,a=x i:=by
  change (characteristic x).eval a=0 at H
  rw [characteristic_eval,prod_eq_zero_iff] at H
  obtain ⟨i,_,H⟩:=H
  exact ⟨i,sub_eq_zero.mp H⟩

theorem original_regular_root_quotientRegular {Y:Flavors}{z:CoeffPoint N}
    (X:Function.Injective (lowerTuple z))(Z:Function.Injective (upperTuple z))
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    quotientRootRegular Y (coefficientMap z):=by
  unfold quotientRootRegular
  rw [coefficientMap_lower_characteristic,coefficientMap_upper_characteristic]
  refine ⟨characteristic_roots_nodup_of_injective X,characteristic_roots_nodup_of_injective Z,?_,?_,?_⟩
  · intro a H
    obtain ⟨i,E⟩:=root_of_characteristic_is_actual H
    rw [E]
    exact R.1 i
  · intro b H
    obtain ⟨j,E⟩:=root_of_characteristic_is_actual H
    rw [E]
    exact R.2.1 j
  · intro a b A B
    obtain ⟨i,E⟩:=root_of_characteristic_is_actual A
    obtain ⟨j,F⟩:=root_of_characteristic_is_actual B
    rw [E,F]
    exact regular_homogeneous_edge (R.1 i) (R.2.2 i j)

def OriginalRegularVacuum(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):Prop:=
  Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z)∧
  configurationRegular Y (lowerTuple z) (upperTuple z)∧solutions k τ Y (lowerTuple z) (upperTuple z)

def RegularQuotientVacuum(k:ℕ)(τ:ℂ)(Y:Flavors)(c:CoeffPoint N):Prop:=
  quotientRootRegular Y c∧quotientRows k τ Y c=0

theorem true_finite_Weyl_quotient_surjects {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (c:CoeffPoint N):
    RegularQuotientVacuum k τ Y c↔∃z:CoeffPoint N,OriginalRegularVacuum k τ Y z∧coefficientMap z=c:=by
  constructor
  · rintro ⟨R,Q⟩
    obtain ⟨z,E,X,Z,H,S⟩:=genuine_root_realization_of_quotient_zero ny B c Q R
    exact ⟨z,⟨X,Z,H,S⟩,E⟩
  · rintro ⟨z,⟨X,Z,R,S⟩,rfl⟩
    exact ⟨original_regular_root_quotientRegular X Z R,true_vacuum_zero_quotient_rows ny B z X Z R S⟩

#print axioms coefficientMap_equal_iff_Weyl
#print axioms true_finite_Weyl_quotient_surjects
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
