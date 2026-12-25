import AdS4CFT3.TwistedABJMActualAllGenusCenterWeights
import AdS4CFT3.TwistedABJMActualAllGenusSupportEntropy
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.GroupAction.Quotient
/-! # True center multiplet count and phase-aligned current full index

The common center acts on the current active regular
Bethe orbit set. A fixed center dilation necessarily
has c^N=1 by the actual nonzero lower determinant.
Thus for coprime N,k, every center multiplet contains
exactly k distinct Weyl orbits. Their signed all-genus
weights are identical, so they can be combined *before*
comparing saddles. This is not a max-modulus or
large-rank noncancellation statement for different
center multiplets. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_center_fixed_has_rank_root {c:ℂ}(nc:c≠0)(C:c^k=1)
    (o:Quotient (activeWeylSetoid N k τ Y))(F:actualCenterOrbit nc C o=o):c^N=1:=by
  revert F
  refine Quotient.inductionOn o ?_
  intro z F
  have E:WeylEquivalent (actualCenterPoint c z.val) z.val:=
    (activeWeylSetoid_is_original_permutation _ _).mp (Quotient.exact F)
  obtain ⟨ex,ey,X,Z⟩:=E
  have P:(∏i:Fin N,lowerTuple z.val i)≠0:=
    prod_ne_zero_iff.mpr (fun i _=>z.property.1.2.2.1.1 i)
  have Q:=congrArg (fun v:Fin N→ℂ=>∏i:Fin N,v i) X
  simp only [actual_center_lower,Function.comp_apply,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at Q
  rw [Equiv.prod_comp ex (fun i=>lowerTuple z.val i)] at Q
  exact mul_right_cancel₀ P (Q.trans (one_mul _).symm)

theorem actual_center_root_phase(a:rootsOfUnity k ℂ):(a.val:ℂ)^k=1:=
  congrArg (fun t:ℂˣ=>(t:ℂ)) a.property

def actualCenterGroupOrbit(a:rootsOfUnity k ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):
    Quotient (activeWeylSetoid N k τ Y):=actualCenterOrbit (Units.ne_zero a.val) (actual_center_root_phase a) o

instance actualCenterGroupAction:MulAction (rootsOfUnity k ℂ) (Quotient (activeWeylSetoid N k τ Y)) where
  smul:=actualCenterGroupOrbit
  one_smul:=fun o=>actual_center_one_orbit o
  mul_smul:=fun a b o=>(actual_center_orbit_mul (Units.ne_zero a.val) (actual_center_root_phase a)
    (Units.ne_zero b.val) (actual_center_root_phase b) o).symm

theorem actual_center_group_fixed_coprime(cop:Nat.Coprime N k)
    (o:Quotient (activeWeylSetoid N k τ Y))(a:rootsOfUnity k ℂ)(F:a•o=o):a=1:=by
  have n:=actual_center_fixed_has_rank_root (Units.ne_zero a.val) (actual_center_root_phase a) o F
  have dn:orderOf a.val∣N:=orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using n))
  have dk:orderOf a.val∣k:=orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using actual_center_root_phase a))
  have h:orderOf a.val=1:=Nat.eq_one_of_dvd_one (cop ▸ Nat.dvd_gcd dn dk)
  exact Subtype.ext (orderOf_eq_one_iff.mp h)

theorem actual_center_group_free_at_coprime(cop:Nat.Coprime N k)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    Function.Injective (fun a:rootsOfUnity k ℂ=>a•o):=by
  intro a b eq
  change a•o=b•o at eq
  have on:(b⁻¹*a)•o=o:=by rw [mul_smul,eq,←mul_smul,inv_mul_cancel,one_smul]
  have one:=actual_center_group_fixed_coprime cop o (b⁻¹*a) on
  have E:=congrArg (fun x:rootsOfUnity k ℂ=>b*x) one
  simpa only [←mul_assoc,mul_inv_cancel,one_mul,mul_one] using E

def actualCenterFreeBlockEquiv(cop:Nat.Coprime N k)(o:Quotient (activeWeylSetoid N k τ Y)):
    rootsOfUnity k ℂ≃MulAction.orbit (rootsOfUnity k ℂ) o:=
  Equiv.ofBijective (fun a=>⟨a•o,MulAction.mem_orbit o a⟩)
    ⟨fun _ _ h=>actual_center_group_free_at_coprime cop o (congrArg Subtype.val h),
      fun ⟨p,⟨a,h⟩⟩=>⟨a,Subtype.ext h⟩⟩

theorem actual_center_coprime_block_count(hk:0<k)(cop:Nat.Coprime N k)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    Nat.card (MulAction.orbit (rootsOfUnity k ℂ) o)=k:=by
  rw [←Nat.card_congr (actualCenterFreeBlockEquiv cop o)]
  letI:NeZero k:=⟨hk.ne'⟩
  exact Complex.card_rootsOfUnity k

theorem actual_center_block_weights (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(o:Quotient (activeWeylSetoid N k τ Y))
    (p:MulAction.orbit (rootsOfUnity k ℂ) o):
    physicalWeylOrbitalWeight g n Bn ny B H p.val=physicalWeylOrbitalWeight g n Bn ny B H o:=by
  obtain ⟨a,A⟩:=p.property
  rw [←A]
  exact actual_center_orbital_weight (Units.ne_zero a.val) (actual_center_root_phase a) g n Bn ny B o

theorem actual_level_divides_all_genus_orbit_card(hk:0<k)(cop:Nat.Coprime N k)
    (ny:∀a,Y a≠0)(B:balanced Y):k∣actualActiveOrbitCard N k τ Y:=by
  let G:=rootsOfUnity k ℂ
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let Q:=MulAction.orbitRel.Quotient G X
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype Q:=Fintype.ofFinite _
  letI (b:Q):Fintype (MulAction.orbit G b.out):=Fintype.ofFinite _
  have E:=Fintype.card_congr (MulAction.selfEquivSigmaOrbits G X)
  rw [Fintype.card_sigma] at E
  have cardBlock (b:Q):Fintype.card (MulAction.orbit G b.out)=k:=by
    rw [←Nat.card_eq_fintype_card];exact actual_center_coprime_block_count hk cop b.out
  refine ⟨Fintype.card Q,?_⟩
  change Nat.card X=_
  rw [Nat.card_eq_fintype_card,E]
  simp only [cardBlock,sum_const,card_univ,nsmul_eq_mul];exact Nat.mul_comm _ _

theorem actual_coprime_center_full_signed_index(hk:0<k)(cop:Nat.Coprime N k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):
    let G:=rootsOfUnity k ℂ
    let X:=Quotient (activeWeylSetoid N k τ Y)
    let Q:=MulAction.orbitRel.Quotient G X
    letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype Q:=Fintype.ofFinite _
    originalActiveAllGenusIndex g n Bn N k τ ny B H=
      (k:ℂ)*∑q:Q,physicalWeylOrbitalWeight g n Bn ny B H q.out:=by
  let G:=rootsOfUnity k ℂ
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let Q:=MulAction.orbitRel.Quotient G X
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype Q:=Fintype.ofFinite _
  letI (b:Q):Fintype (MulAction.orbit G b.out):=Fintype.ofFinite _
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let e:=MulAction.selfEquivSigmaOrbits G X
  have cardBlock (b:Q):Fintype.card (MulAction.orbit G b.out)=k:=by
    rw [←Nat.card_eq_fintype_card];exact actual_center_coprime_block_count hk cop b.out
  unfold originalActiveAllGenusIndex
  change (∑o:X,w o)=(k:ℂ)*∑q:Q,w q.out
  calc
    _=(∑p:Σ b:Q,MulAction.orbit G b.out,w p.2.val):=by
      exact (Equiv.sum_comp e.symm w).symm
    _=∑b:Q,∑p:MulAction.orbit G b.out,w p.val:=Fintype.sum_sigma _
    _=∑b:Q,(k:ℂ)*w b.out:=by
      apply sum_congr rfl
      intro b _
      simp_rw [w,actual_center_block_weights g n Bn ny B H b.out]
      rw [sum_const,card_univ,nsmul_eq_mul,cardBlock]
    _=_:= (mul_sum _ _ _).symm

#print axioms actual_center_fixed_has_rank_root
#print axioms actual_level_divides_all_genus_orbit_card
#print axioms actual_coprime_center_full_signed_index
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
