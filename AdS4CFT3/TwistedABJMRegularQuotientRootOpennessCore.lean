import AdS4CFT3.TwistedABJMMonicRootBound
import AdS4CFT3.TwistedABJMQuotientWeylOrbits
/-! # Actual root regularity is stable for an ordered limiting spectrum
The full node characteristic carries every root with multiplicity;
a regular coefficient point therefore forces any realization
to have the same distinct, nonzero, matter-regular spectrum.
For a convergent family of ordered roots, all these finite
strict conditions persist by continuity of the original four
homogeneous chiral polynomials. No selected logarithmic chart
or positivity of scattering is required. -/
noncomputable section
open scoped Classical Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial
variable {N:ℕ}
variable {ι:Type*}{F:Filter ι}

theorem characteristic_roots_complete_multiset (x:Fin N→ℂ):
    (characteristic x).roots=(List.ofFn x:Multiset ℂ):=by
  have E:((List.ofFn x:Multiset ℂ).map (fun a=>X-C a)).prod=characteristic x:=by
    change ((List.ofFn x).map (fun a=>X-C a)).prod=_
    rw [List.map_ofFn,List.prod_ofFn]
    rfl
  rw [←E,roots_multiset_prod_X_sub_C]

theorem characteristic_nodup_roots_implies_injective {x:Fin N→ℂ}
    (H:(characteristic x).roots.Nodup):Function.Injective x:=by
  rw [characteristic_roots_complete_multiset,Multiset.coe_nodup,List.nodup_ofFn] at H
  exact H

theorem any_realization_of_regular_quotient {Y:Flavors}{c z:CoeffPoint N}(E:coefficientMap z=c)
    (R:quotientRootRegular Y c):
    Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z)∧
      configurationRegular Y (lowerTuple z) (upperTuple z):=by
  rw [←E] at R
  unfold quotientRootRegular at R
  rw [coefficientMap_lower_characteristic,coefficientMap_upper_characteristic] at R
  obtain ⟨X,Z,NX,NZ,D⟩:=R
  have L(i:Fin N):(characteristic (lowerTuple z)).IsRoot (lowerTuple z i):=characteristic_at_root _ _
  have U(j:Fin N):(characteristic (upperTuple z)).IsRoot (upperTuple z j):=characteristic_at_root _ _
  exact ⟨characteristic_nodup_roots_implies_injective X,characteristic_nodup_roots_implies_injective Z,
    ⟨fun i=>NX _ (L i),fun j=>NZ _ (U j),fun i j=>homogeneous_edge_implies_ratio_regular (NX _ (L i)) (D _ _ (L i) (U j))⟩⟩

theorem actual_root_injectivity_eventually (x:ι→Fin N→ℂ)(ξ:Fin N→ℂ)
    (H:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(I:Function.Injective ξ):
    ∀ᶠt in F,Function.Injective (x t):=by
  have pair:∀ᶠt in F,∀i j:Fin N,i≠j→x t i≠x t j:=by
    apply eventually_all.mpr;intro i
    apply eventually_all.mpr;intro j
    by_cases eq:i=j
    · exact .of_forall (fun _ H=>False.elim (H eq))
    · have T: Tendsto (fun t=>x t i-x t j) F (𝓝 (ξ i-ξ j)):=(H i).sub (H j)
      exact (T.eventually_ne (sub_ne_zero.mpr (fun P=>eq (I P)))).mono (fun t H _ E=>H (sub_eq_zero.mpr E))
  filter_upwards [pair] with t P
  intro i j E
  by_contra h
  exact P i j h E

theorem actual_root_regularity_eventually {Y₀:Flavors}{z₀:CoeffPoint N}
    (Y:ι→Flavors)(z:ι→CoeffPoint N)(HY:Tendsto Y F (𝓝 Y₀))(HZ:Tendsto z F (𝓝 z₀))
    (X:Function.Injective (lowerTuple z₀))(Z:Function.Injective (upperTuple z₀))
    (R:configurationRegular Y₀ (lowerTuple z₀) (upperTuple z₀)):
    ∀ᶠt in F,Function.Injective (lowerTuple (z t))∧Function.Injective (upperTuple (z t))∧
      configurationRegular (Y t) (lowerTuple (z t)) (upperTuple (z t)):=by
  have flavor(a:Fin 4):Tendsto (fun t=>Y t a) F (𝓝 (Y₀ a)):=
    ((continuous_apply a).continuousAt.tendsto).comp HY
  have root(u:CoeffIndex N):Tendsto (fun t=>z t u) F (𝓝 (z₀ u)):=
    ((continuous_apply u).continuousAt.tendsto).comp HZ
  have XI:=actual_root_injectivity_eventually (fun t=>lowerTuple (z t)) (lowerTuple z₀)
    (fun i=>root (.inl i)) X
  have ZI:=actual_root_injectivity_eventually (fun t=>upperTuple (z t)) (upperTuple z₀)
    (fun j=>root (.inr j)) Z
  have NX:∀ᶠt in F,∀i:Fin N,z t (.inl i)≠0:=
    eventually_all.mpr (fun i=>(root (.inl i)).eventually_ne (R.1 i))
  have NZ:∀ᶠt in F,∀j:Fin N,z t (.inr j)≠0:=
    eventually_all.mpr (fun j=>(root (.inr j)).eventually_ne (R.2.1 j))
  have Edge:∀ᶠt in F,∀i j:Fin N,regularEdge (Y t) (z t (.inl i)) (z t (.inr j)):=by
    apply eventually_all.mpr;intro i
    apply eventually_all.mpr;intro j
    have Q:=regular_homogeneous_edge (R.1 i) (R.2.2 i j)
    have num:Tendsto (fun t=>edgeNum (Y t) (z t (.inl i)) (z t (.inr j))) F
      (𝓝 (edgeNum Y₀ (z₀ (.inl i)) (z₀ (.inr j)))):=
      ((root (.inl i)).sub ((flavor 2).mul (root (.inr j)))).mul
      ((root (.inl i)).sub ((flavor 3).mul (root (.inr j))))
    have den:Tendsto (fun t=>edgeDen (Y t) (z t (.inl i)) (z t (.inr j))) F
      (𝓝 (edgeDen Y₀ (z₀ (.inl i)) (z₀ (.inr j)))):=
      (((flavor 0).mul (root (.inl i))).sub (root (.inr j))).mul
      (((flavor 1).mul (root (.inl i))).sub (root (.inr j)))
    exact (num.eventually_ne Q.1).and (den.eventually_ne Q.2)
  filter_upwards [XI,ZI,NX,NZ,Edge] with t xi zi nx nz edge
  exact ⟨xi,zi,nx,nz,fun i j=>homogeneous_edge_implies_ratio_regular (nx i) (edge i j)⟩

#print axioms any_realization_of_regular_quotient
#print axioms actual_root_regularity_eventually
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
