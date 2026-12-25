import AdS4CFT3.LensFlatLine
/-! Unitary Wilson lines on the geometric ABJM lens. Characters classify
all homomorphisms from its actual based fundamental group into U(1),
not just assignments on the chosen Hopf family. The line built by
equivariant upstairs functions of weight t has holonomy character −t. -/
noncomputable section
namespace AdS4CFT3.LensCharacters
open Gravity LensCover LensWinding LensFundamental LensFlatLine
abbrev PiOne (k:ℕ) [NeZero k]:=FundamentalGroup (Lens k) (point k)
def cyc (k:ℕ) [NeZero k] (q:ℤ):PiOne k:=FundamentalGroup.fromPath (.mk (loop k q))
def label {k:ℕ} [NeZero k] (p:PiOne k):ZMod k:=(classify k p).toAdd
theorem label_cyc (k:ℕ) [NeZero k] (q:ℤ):label (cyc k q)=(q:ZMod k):=congrArg Multiplicative.toAdd (hopf_label k q)
theorem label_inj {k:ℕ} [NeZero k]:Function.Injective (@label k _):=Multiplicative.toAdd.injective.comp (classify k).injective
theorem all_wrappings (k:ℕ) [NeZero k] (p:PiOne k):∃q:ℤ,p=cyc k q:=by
  obtain ⟨q,h⟩:=ZMod.intCast_surjective (label p);exact ⟨q,label_inj ((label_cyc k q).trans h).symm⟩
theorem cyc_power (k:ℕ) [NeZero k] (q:ℤ):cyc k q=cyc k 1^q:=by
  apply label_inj;rw [label_cyc];change _=(classify k (cyc k 1^q)).toAdd
  rw [map_zpow,toAdd_zpow,←show label (cyc k 1)=(classify k (cyc k 1)).toAdd from rfl,label_cyc]
  simp [zsmul_eq_mul]
theorem generator_order (k:ℕ) [NeZero k]:cyc k 1^k=1:=by
  apply label_inj;change (classify k (cyc k 1^k)).toAdd=(classify k 1).toAdd
  rw [map_one,map_pow,toAdd_pow,←show label (cyc k 1)=(classify k (cyc k 1)).toAdd from rfl,label_cyc]
  simp [nsmul_eq_mul]

def character (k:ℕ) [NeZero k] (s:ZMod k):PiOne k→*Circle where
  toFun p:=ZMod.toCircle (label p*s)
  map_one':=by simp [label]
  map_mul' p q:=by simp only [label,map_mul,toAdd_mul,add_mul,AddChar.map_add_eq_mul]
theorem character_cyc (k:ℕ) [NeZero k] (s:ZMod k) (q:ℤ):character k s (cyc k q)=ZMod.toCircle s^q:=by
  change ZMod.toCircle (label (cyc k q)*s)=_
  rw [label_cyc,←zsmul_eq_mul,AddChar.map_zsmul_eq_zpow]
theorem generator (k:ℕ) [NeZero k] (s:ZMod k):character k s (cyc k 1)=ZMod.toCircle s:=by rw [character_cyc,zpow_one]
theorem injective (k:ℕ) [NeZero k]:Function.Injective (character k):=by
  intro s r h
  apply ZMod.injective_toCircle;simpa only [generator] using congrArg (fun χ:PiOne k→*Circle=>χ (cyc k 1)) h
theorem onto (k:ℕ) [NeZero k] (χ:PiOne k→*Circle):∃s:ZMod k,character k s=χ:=by
  let g:HopfGroup k:=⟨χ (cyc k 1),by change χ (cyc k 1)^k=1;rw [←map_pow,generator_order,map_one]⟩
  let s:=((ABJM.cyclicResidualEquiv k).symm g).toAdd
  have hs:ZMod.toCircle s=χ (cyc k 1):=congrArg Subtype.val ((ABJM.cyclicResidualEquiv k).apply_symm_apply g)
  refine ⟨s,?_⟩;ext1 p
  obtain ⟨q,rfl⟩:=all_wrappings k p
  rw [character_cyc,hs,cyc_power k q,map_zpow]
def charHom (k:ℕ) [NeZero k]:Multiplicative (ZMod k) →* (PiOne k→*Circle) where
  toFun s:=character k s.toAdd
  map_one':=by ext1 p;change ZMod.toCircle (label p*0)=1;simp
  map_mul' s r:=by
    ext1 p;change ZMod.toCircle (label p*(s.toAdd+r.toAdd))=ZMod.toCircle (label p*s.toAdd)*ZMod.toCircle (label p*r.toAdd)
    rw [mul_add,AddChar.map_add_eq_mul]
def allCharacters (k:ℕ) [NeZero k]:Multiplicative (ZMod k) ≃* (PiOne k→*Circle):=
  MulEquiv.ofBijective (charHom k)
    ⟨(injective k).comp Multiplicative.toAdd.injective,fun χ=>by obtain ⟨s,h⟩:=onto k χ;exact ⟨Multiplicative.ofAdd s,h⟩⟩

theorem geometric (k:ℕ) [NeZero k] (t:ℤ) (p:PiOne k) (f:line k t (point k)):
    carry t p.asHom f=(character k ((-t:ℤ):ZMod k) p:ℂ) • f:=by
  obtain ⟨q,rfl⟩:=all_wrappings k p
  change carry t (.mk (loop k q)) f=_
  rw [positive_hopf_loop,character_cyc,Circle.coe_zpow,ZMod.toCircle_intCast,RankOneBF.unitRoot,←Complex.exp_int_mul,←Complex.exp_int_mul]
  congr 2;push_cast;ring
end AdS4CFT3.LensCharacters
#print axioms AdS4CFT3.LensCharacters.allCharacters
#print axioms AdS4CFT3.LensCharacters.geometric
