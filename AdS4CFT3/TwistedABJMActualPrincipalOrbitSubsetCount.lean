import AdS4CFT3.TwistedABJMActualPrincipalCanonicalLabelCount
import AdS4CFT3.TwistedABJMActualPrincipalLabelExclusion
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
/-! # Polynomial strict-principal Weyl/center active-vacuum count

Canonical angle gauge permits exactly N+2k+2 possible label integers
per node. Weyl-distinct configurations cannot repeat a label in either
node (global true log injection and an actual transposition). Thus the
two unordered sets are N-element subsets of this N+2k+2 alphabet.
For fixed physical integer level k the exact orbit count is bounded
by choose(N+2k+2,N)^2 ≤ (N+1)^(4k+4). This is polynomial in rank;
unlike raw labelled counting it counts physical orbits. It neither
classifies the other angular sheets nor controls weights/coherence.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N k:ℕ}

theorem actual_equal_injective_label_sets_permutation {A:Type*}[DecidableEq A]
    (x y:Fin N→A)(X:Function.Injective x)(Y:Function.Injective y)
    (H:Finset.univ.image x=Finset.univ.image y):
    ∃e:Equiv.Perm (Fin N),x=y∘e:=by
  have P(i:Fin N):∃j,y j=x i:=by
    have I:x i∈Finset.univ.image y:=by rw [←H];exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,J⟩:=Finset.mem_image.mp I
    exact ⟨j,J⟩
  choose f F using P
  have inj:Function.Injective f:=by
    intro i j E
    apply X
    rw [←F i,←F j,E]
  have surj:Function.Surjective f:=by
    intro j
    have J:y j∈Finset.univ.image x:=by rw [H];exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    obtain ⟨i,_,I⟩:=Finset.mem_image.mp J
    exact ⟨i,Y ((F i).trans I)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,funext fun i=>(F i).symm⟩

def actualPrincipalActiveWeylCenterRelated(k:ℕ)(z w:CoeffPoint N):Prop:=
  ∃σ π:Equiv.Perm (Fin N),∃e:ℂ,e^k=1∧
    (∀i,z (.inl i)=e*w (.inl (σ i)))∧(∀j,z (.inr j)=e*w (.inr (π j)))

def actualPrincipalLabelSubsets(N k:ℕ):Finset (Finset (Fin (N+2*k+2))):=
  (Finset.univ:Finset (Fin (N+2*k+2))).powersetCard N

theorem actual_principal_canonical_active_subset_code {I:Type*}[Fintype I]
    (hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(i0:Fin N)(w:I→CoeffPoint N)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)(T: -Real.pi≤η.im∧η.im≤Real.pi)
    (W:∀a,w a∈actualPrincipalCanonicalVacua k η θ i0)
    (Regular:∀a,actualLogChartDistinct (w a))
    (Distinct:∀a b,actualPrincipalActiveWeylCenterRelated k (actualExpCartanLogPoint (w a))
        (actualExpCartanLogPoint (w b))→a=b):
    ∃f:I→(actualPrincipalLabelSubsets N k)×(actualPrincipalLabelSubsets N k),Function.Injective f:=by
  have V(a:I):∃n:CoeffIndex N→ℤ,actualPrincipalIntegerLabel k η θ (w a) n:=
    (actual_principal_vacuum_iff_labels k η θ (w a) (W a).1).mp (W a).2.1
  choose n L using V
  have G(a:I)(u:CoeffIndex N):-(N:ℤ)-(k:ℤ)-1<n a u∧n a u<(k:ℤ)+2:=
    actual_principal_gauge_fixed_label_range hk η θ (w a) i0 P Bal (W a).1 T (W a).2.2 (L a) u
  have pos(a:I)(u:CoeffIndex N):0≤n a u+(N:ℤ)+(k:ℤ):=by have :=(G a u).1;omega
  have bound(a:I)(u:CoeffIndex N):(n a u+(N:ℤ)+(k:ℤ)).toNat<N+2*k+2:=by
    have h:=Int.toNat_of_nonneg (pos a u);have U:n a u<(k:ℤ)+2:=(G a u).2;omega
  let code(a:I)(u:CoeffIndex N):Fin (N+2*k+2):=
    ⟨(n a u+(N:ℤ)+(k:ℤ)).toNat,bound a u⟩
  have eqcode(a b:I)(u v:CoeffIndex N)(E:code a u=code b v):n a u=n b v:=by
    have V:=congrArg Fin.val E
    change (n a u+(N:ℤ)+(k:ℤ)).toNat=(n b v+(N:ℤ)+(k:ℤ)).toNat at V
    have A:=Int.toNat_of_nonneg (pos a u)
    have B:=Int.toNat_of_nonneg (pos b v)
    omega
  have C1(a:I):Function.Injective (fun i:Fin N=>code a (.inl i)):=by
    intro i j E
    exact actual_principal_lower_label_injective hk η θ (w a) (n a) (W a).1 (L a) (Regular a)
      (eqcode a a _ _ E)
  have C2(a:I):Function.Injective (fun j:Fin N=>code a (.inr j)):=by
    intro i j E
    exact actual_principal_upper_label_injective hk η θ (w a) (n a) (W a).1 (L a) (Regular a)
      (eqcode a a _ _ E)
  let low(a:I):actualPrincipalLabelSubsets N k:=
    ⟨Finset.univ.image (fun i:Fin N=>code a (.inl i)),by
      unfold actualPrincipalLabelSubsets
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by rw [Finset.card_image_of_injective _ (C1 a)];simp⟩⟩
  let up(a:I):actualPrincipalLabelSubsets N k:=
    ⟨Finset.univ.image (fun j:Fin N=>code a (.inr j)),by
      unfold actualPrincipalLabelSubsets
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by rw [Finset.card_image_of_injective _ (C2 a)];simp⟩⟩
  let f(a:I):(actualPrincipalLabelSubsets N k)×(actualPrincipalLabelSubsets N k):=(low a,up a)
  refine ⟨f,?_⟩
  intro a b E
  have EL:Finset.univ.image (fun i:Fin N=>code a (.inl i))=
      Finset.univ.image (fun i:Fin N=>code b (.inl i)):=
    congrArg Subtype.val (congrArg Prod.fst E)
  have EU:Finset.univ.image (fun j:Fin N=>code a (.inr j))=
      Finset.univ.image (fun j:Fin N=>code b (.inr j)):=
    congrArg Subtype.val (congrArg Prod.snd E)
  obtain ⟨σ,LS⟩:=actual_equal_injective_label_sets_permutation _ _ (C1 a) (C1 b) EL
  obtain ⟨π,US⟩:=actual_equal_injective_label_sets_permutation _ _ (C2 a) (C2 b) EU
  have E'(u:CoeffIndex N):n a u=actualPrincipalWeylLabel σ π (n b) u+(0:ℤ):=by
    rw [add_zero]
    cases u with
    | inl i=>exact eqcode a b _ _ (congrFun LS i)
    | inr j=>exact eqcode a b _ _ (congrFun US j)
  obtain ⟨e,hk',L',U'⟩:=actual_principal_label_orbit_physical_center hk η θ
    (W b).1 (W a).1 (L b) (L a) σ π 0 E'
  exact Distinct a b ⟨σ,π,e,hk',L',U'⟩

theorem actual_principal_canonical_active_subset_count {I:Type*}[Fintype I]
    (hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(i0:Fin N)(w:I→CoeffPoint N)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)(T: -Real.pi≤η.im∧η.im≤Real.pi)
    (W:∀a,w a∈actualPrincipalCanonicalVacua k η θ i0)
    (Regular:∀a,actualLogChartDistinct (w a))
    (Distinct:∀a b,actualPrincipalActiveWeylCenterRelated k (actualExpCartanLogPoint (w a))
        (actualExpCartanLogPoint (w b))→a=b):
    Fintype.card I≤(Nat.choose (N+2*k+2) N)^2∧Fintype.card I≤(N+1)^(4*k+4):=by
  obtain ⟨f,F⟩:=actual_principal_canonical_active_subset_code hk η θ i0 w P Bal T W Regular Distinct
  have E:=Fintype.card_le_of_injective f F
  have C:Fintype.card (actualPrincipalLabelSubsets N k)=Nat.choose (N+2*k+2) N:=by
    rw [Fintype.card_coe]
    unfold actualPrincipalLabelSubsets
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  rw [Fintype.card_prod,C,←pow_two] at E
  refine ⟨E,E.trans ?_⟩
  have D:Nat.choose (N+2*k+2) N=Nat.choose (N+(2*k+2)) (2*k+2):=by
    rw [Nat.add_assoc]
    exact Nat.choose_symm_add
  calc
    _=(Nat.choose (N+(2*k+2)) (2*k+2))^2:=by rw [D]
    _≤((N+1)^(2*k+2))^2:=Nat.pow_le_pow_left (Nat.choose_add_le_add_one_pow N (2*k+2)) _
    _=_:=by rw [←pow_mul];congr 1;omega

#print axioms actual_principal_canonical_active_subset_count
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
