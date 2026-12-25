import AdS4CFT3.TwistedFlavorFullCenterAction
import Mathlib.GroupTheory.GroupAction.Quotient
/-! # The physical center multiplets and the quotient count
The complete regular Weyl support is partitioned a second time by the
level-k center action. The distinct positive canonical copies must not be
counted as competing saddles. At coprime rank and level EVERY center
multiplet has exactly k Weyl orbits and all carry the same original
complex handle. At noncoprime rank the possible stabilizer is kept. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
open Complex Finset Set Abelian Physical

instance centerGroupAction {N k:ℕ}{τ:ℂ}{Y:Four}:MulAction (rootsOfUnity k ℂ) (Orbit N k τ Y) where
  smul:=centerAt
  one_smul:=center_one
  mul_smul:=fun a b q=>(center_comp a b q).symm

theorem free_at_coprime {N k:ℕ}(hk:0<k)(cop:Nat.Coprime N k){τ:ℂ}{Y:Four}(yn:∀j,Y j≠0)
    (q:Orbit N k τ Y):Function.Injective (fun a:rootsOfUnity k ℂ=>centerAt a q):=by
  intro a b eq
  change centerAt a q=centerAt b q at eq
  have on:centerAt (b⁻¹*a) q=q:=by rw [←center_comp,eq,center_comp,inv_mul_cancel,center_one]
  have one:=coprime_no_fixed hk cop yn q (b⁻¹*a) on
  have u:=congrArg (fun x:rootsOfUnity k ℂ=>b*x) one
  simpa only [←mul_assoc,mul_inv_cancel,one_mul,mul_one] using u

/-- A free multiplet is bijective with the center phases, not with all
Weyl classes. The restriction to a chosen multiplet is essential. -/
def freeBlockEquiv {N k:ℕ}{τ:ℂ}{Y:Four}(q:Orbit N k τ Y)
    (free:Function.Injective (fun a:rootsOfUnity k ℂ=>centerAt a q)):
    rootsOfUnity k ℂ≃MulAction.orbit (rootsOfUnity k ℂ) q:=
  Equiv.ofBijective (fun a=>⟨centerAt a q,MulAction.mem_orbit q a⟩)
    ⟨fun _ _ h=>free (congrArg Subtype.val h),fun ⟨p,⟨a,h⟩⟩=>⟨a,Subtype.ext h⟩⟩

theorem coprime_center_count {N k:ℕ}(hk:0<k)(cop:Nat.Coprime N k){τ:ℂ}{Y:Four}(yn:∀j,Y j≠0)(q:Orbit N k τ Y):
    Nat.card (MulAction.orbit (rootsOfUnity k ℂ) q)=k:=by
  rw [←Nat.card_congr (freeBlockEquiv q (free_at_coprime hk cop yn q))]
  letI:NeZero k:=⟨hk.ne'⟩
  exact Complex.card_rootsOfUnity k

theorem all_block_weights {N k:ℕ}{τ:ℂ}{Y:Four}(q:Orbit N k τ Y)
    (t:MulAction.orbit (rootsOfUnity k ℂ) q):weight t.val=weight q:=by
  obtain ⟨a,ha⟩:=t.property
  change centerAt a q=t.val at ha;rw [←ha,center_weight]

/-- All distinct members of a free center block add before any
comparison to the other vacua; there is no assumption on those. -/
theorem aligned_center_sum {N k:ℕ}(hk:0<k){τ:ℂ}{Y:Four}(q:Orbit N k τ Y)
    (free:Function.Injective (fun a:rootsOfUnity k ℂ=>centerAt a q))(h:ℤ):
    letI :NeZero k:=⟨hk.ne'⟩
    letI :Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    letI :Fintype (MulAction.orbit (rootsOfUnity k ℂ) q):=Fintype.ofEquiv _ (freeBlockEquiv q free)
    (∑p:MulAction.orbit (rootsOfUnity k ℂ) q,weight p.val^h)=(k:ℂ)*weight q^h:=by
  letI :NeZero k:=⟨hk.ne'⟩
  letI :Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  letI :Fintype (MulAction.orbit (rootsOfUnity k ℂ) q):=Fintype.ofEquiv _ (freeBlockEquiv q free)
  simp_rw [all_block_weights]
  rw [sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
    ←Nat.card_congr (freeBlockEquiv q free),Complex.card_rootsOfUnity]

/-- Divisibility of the true nonzero Bethe-vacuum count at coprime
rank and level. This is independent of all weight positivity. -/
theorem level_divides_all_orbits {N k:ℕ}(hk:0<k)(cop:Nat.Coprime N k){τ:ℂ}{Y:Four}(yn:∀j,Y j≠0):
    k∣Nat.card (Orbit N k τ Y):=by
  classical
  let G:=rootsOfUnity k ℂ;let X:=Orbit N k τ Y
  let Q:=MulAction.orbitRel.Quotient G X
  letI:Finite X:=finite_support hk yn
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype Q:=Fintype.ofFinite _
  letI (b:Q):Fintype (MulAction.orbit G b.out):=Fintype.ofFinite _
  have e:=Fintype.card_congr (MulAction.selfEquivSigmaOrbits G X)
  rw [Fintype.card_sigma] at e
  have c(b:Q):Fintype.card (MulAction.orbit G b.out)=k:=by
    rw [←Nat.card_eq_fintype_card];exact coprime_center_count hk cop yn b.out
  refine ⟨Fintype.card Q,?_⟩
  change Nat.card X=_
  rw [Nat.card_eq_fintype_card,e];simp only [c,sum_const,card_univ,nsmul_eq_mul];exact Nat.mul_comm _ _

#print axioms level_divides_all_orbits
#print axioms aligned_center_sum
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
