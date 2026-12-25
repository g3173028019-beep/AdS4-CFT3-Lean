import AdS4CFT3.TwistedABJMActualPrincipalCanonicalLabelCount
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
/-! # Linear-in-rank strict-strip Weyl/center orbit entropy

Gauge-fixed physical label integers occupy a set of size at most
R=N+2k+4. Record the two multisets of N labels, not the labelled
vectors. Equal multisets yield independent node permutations
(by exact equal-fiber equivalences), hence physical Weyl/center
related vacua by the true global log injection. Any family of
distinct physical strict-strip orbits therefore injects into
Sym(Fin R,N) × Sym(Fin R,N), and has cardinal at most
choose(2N+2k+3,N)^2 ≤ 2^(4N+4k+6).
At fixed level its entropy is at most O(N) within this chamber.
This count is not a bound on all other actual angular strips and
does not give a cancellation or dominance theorem.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem actual_equal_label_multisets_permutation {A:Type*}[DecidableEq A]
    (x y:Fin N→A)(H:(List.ofFn x:Multiset A)=(List.ofFn y:Multiset A)):
    ∃e:Equiv.Perm (Fin N),x=y∘e:=by
  have C(v:A):Fintype.card {i:Fin N//x i=v}=Fintype.card {j:Fin N//y j=v}:=by
    have E:=congrArg (Multiset.count v) H
    rw [Multiset.coe_count,Multiset.coe_count,List.count_ofFn,List.count_ofFn] at E
    simpa only [Fintype.card_subtype] using E
  let f(v:A):{i:Fin N//x i=v}≃{j:Fin N//y j=v}:=Fintype.equivOfCardEq (C v)
  let e:=Equiv.ofFiberEquiv f
  exact ⟨e,funext fun i=>(Equiv.ofFiberEquiv_map f i).symm⟩

def actualPrincipalWeylCenterRelated(k:ℕ)(z w:CoeffPoint N):Prop:=
  ∃σ π:Equiv.Perm (Fin N),∃e:ℂ,e^k=1∧
    (∀i,z (.inl i)=e*w (.inl (σ i)))∧(∀j,z (.inr j)=e*w (.inr (π j)))

theorem actual_principal_canonical_orbit_multiset_code {I:Type*}[Fintype I]
    (hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(i0:Fin N)(w:I→CoeffPoint N)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)(T: -Real.pi≤η.im∧η.im≤Real.pi)
    (W:∀a,w a∈actualPrincipalCanonicalVacua k η θ i0)
    (Distinct:∀a b,actualPrincipalWeylCenterRelated k (actualExpCartanLogPoint (w a))
        (actualExpCartanLogPoint (w b))→a=b):
    ∃f:I→Sym (Fin (N+2*k+4)) N×Sym (Fin (N+2*k+4)) N,Function.Injective f:=by
  have V(a:I):∃n:CoeffIndex N→ℤ,actualPrincipalIntegerLabel k η θ (w a) n:=
    (actual_principal_vacuum_iff_labels k η θ (w a) (W a).1).mp (W a).2.1
  choose n L using V
  have G(a:I)(u:CoeffIndex N):-(N:ℤ)-(k:ℤ)-1<n a u∧n a u<(k:ℤ)+2:=
    actual_principal_gauge_fixed_label_range hk η θ (w a) i0 P Bal (W a).1 T (W a).2.2 (L a) u
  have pos(a:I)(u:CoeffIndex N):0≤n a u+(N:ℤ)+(k:ℤ)+1:=by have :=(G a u).1;omega
  have bound(a:I)(u:CoeffIndex N):(n a u+(N:ℤ)+(k:ℤ)+1).toNat<N+2*k+4:=by
    have h:=Int.toNat_of_nonneg (pos a u);have U: n a u<(k:ℤ)+2:=(G a u).2;omega
  let code(a:I)(u:CoeffIndex N):Fin (N+2*k+4):=
    ⟨(n a u+(N:ℤ)+(k:ℤ)+1).toNat,bound a u⟩
  have eqcode(a b:I)(u v:CoeffIndex N)(E:code a u=code b v):n a u=n b v:=by
    have V:=congrArg Fin.val E
    change (n a u+(N:ℤ)+(k:ℤ)+1).toNat=(n b v+(N:ℤ)+(k:ℤ)+1).toNat at V
    have A:=Int.toNat_of_nonneg (pos a u)
    have B:=Int.toNat_of_nonneg (pos b v)
    omega
  let low(a:I):Sym (Fin (N+2*k+4)) N:=⟨List.ofFn (fun i:Fin N=>code a (.inl i)),by simp⟩
  let up(a:I):Sym (Fin (N+2*k+4)) N:=⟨List.ofFn (fun j:Fin N=>code a (.inr j)),by simp⟩
  let f(a:I):Sym (Fin (N+2*k+4)) N×Sym (Fin (N+2*k+4)) N:=(low a,up a)
  refine ⟨f,?_⟩
  intro a b E
  have EL:(List.ofFn (fun i:Fin N=>code a (.inl i)):Multiset (Fin (N+2*k+4)))=
      (List.ofFn (fun i:Fin N=>code b (.inl i)):Multiset (Fin (N+2*k+4))):=
    congrArg Sym.toMultiset (congrArg Prod.fst E)
  have EU:(List.ofFn (fun j:Fin N=>code a (.inr j)):Multiset (Fin (N+2*k+4)))=
      (List.ofFn (fun j:Fin N=>code b (.inr j)):Multiset (Fin (N+2*k+4))):=
    congrArg Sym.toMultiset (congrArg Prod.snd E)
  obtain ⟨σ,LS⟩:=actual_equal_label_multisets_permutation _ _ EL
  obtain ⟨π,US⟩:=actual_equal_label_multisets_permutation _ _ EU
  have E'(u:CoeffIndex N):n a u=actualPrincipalWeylLabel σ π (n b) u+(0:ℤ):=by
    rw [add_zero]
    cases u with
    | inl i=>exact eqcode a b _ _ (congrFun LS i)
    | inr j=>exact eqcode a b _ _ (congrFun US j)
  obtain ⟨e,hk',L',U'⟩:=actual_principal_label_orbit_physical_center hk η θ
    (W b).1 (W a).1 (L b) (L a) σ π 0 E'
  exact Distinct a b ⟨σ,π,e,hk',L',U'⟩

theorem actual_principal_canonical_orbit_multiset_count {I:Type*}[Fintype I]
    (hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(i0:Fin N)(w:I→CoeffPoint N)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)(T: -Real.pi≤η.im∧η.im≤Real.pi)
    (W:∀a,w a∈actualPrincipalCanonicalVacua k η θ i0)
    (Distinct:∀a b,actualPrincipalWeylCenterRelated k (actualExpCartanLogPoint (w a))
        (actualExpCartanLogPoint (w b))→a=b):
    Fintype.card I≤(Nat.choose (2*N+2*k+3) N)^2∧Fintype.card I≤2^(4*N+4*k+6):=by
  obtain ⟨f,F⟩:=actual_principal_canonical_orbit_multiset_code hk η θ i0 w P Bal T W Distinct
  have E:=Fintype.card_le_of_injective f F
  have C:Fintype.card (Sym (Fin (N+2*k+4)) N)=Nat.choose (2*N+2*k+3) N:=by
    rw [Sym.card_sym_eq_choose,Fintype.card_fin]
    congr 1
    omega
  rw [Fintype.card_prod,C,←pow_two] at E
  refine ⟨E,E.trans ?_⟩
  calc
    _≤(2^(2*N+2*k+3))^2:=Nat.pow_le_pow_left (Nat.choose_le_two_pow _ _) _
    _=_:=by rw [←pow_mul];congr 1;omega

#print axioms actual_principal_canonical_orbit_multiset_count
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
