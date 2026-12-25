import AdS4CFT3.TwistedABJMNeutralWindingShortBlockCore
import AdS4CFT3.TwistedABJMActualSignedWindingCenterProjection
import Mathlib.Data.ZMod.Basic
/-! # Genuine center-neutral signed Wilson products have short neutral generators

At Chern-Simons level k>0 a signed trace word has allowed center
charge if its integer total winding is divisible by k. The finite
cyclic zero-sum decomposition partitions its actual factors into
nonempty neutral trace words of length at most k. Evaluation at the
true original active Weyl spectrum is the product of those shorter
physical Wilson insertions; no averaging over genus or division by
an index is required. Primitive neutral words may be short while
interpolating functions require products of many such words.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualSignedWindingWordCharge(l:List (RelativeDetWilsonLabel N)):ℤ:=
  finiteWordCharge relativeDetWilsonWinding l

def actualSignedWindingWordValue(l:List (RelativeDetWilsonLabel N))
    (o:Quotient (activeWeylSetoid N k τ Y)):ℂ:=
  (l.map (actualRelativeDetWilsonCoordinates o)).prod

theorem actual_signed_winding_word_charge_mod(l:List (RelativeDetWilsonLabel N)):
    finiteWordCharge (fun i=>(relativeDetWilsonWinding i:ZMod k)) l=
      (actualSignedWindingWordCharge l:ZMod k):=by
  induction l with
  | nil=>simp [actualSignedWindingWordCharge,finiteWordCharge]
  | cons i l ih=>
    simp only [actualSignedWindingWordCharge,finiteWordCharge,List.map_cons,List.sum_cons,Int.cast_add] at ih ⊢
    rw [ih]

theorem actual_signed_winding_neutral_word_short_decomposition(hk:0<k)
    (l:List (RelativeDetWilsonLabel N))(D:(k:ℤ)∣actualSignedWindingWordCharge l):
    ∃blocks:List (List (RelativeDetWilsonLabel N)),
      (∀b∈blocks,0<b.length∧b.length≤k∧(k:ℤ)∣actualSignedWindingWordCharge b)∧
      blocks.flatten.Perm l:=by
  letI:NeZero k:=⟨hk.ne'⟩
  have R:finiteWordCharge (fun i=>(relativeDetWilsonWinding i:ZMod k)) l=0:=by
    rw [actual_signed_winding_word_charge_mod,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact D
  obtain ⟨bs,Bs,P⟩:=finite_neutral_word_decomposition _ l R
  refine ⟨bs,?_,P⟩
  intro b hb
  obtain ⟨L,U,Z⟩:=Bs b hb
  refine ⟨L,by simpa using U,?_⟩
  rw [actual_signed_winding_word_charge_mod,ZMod.intCast_zmod_eq_zero_iff_dvd] at Z
  exact Z

theorem actual_signed_winding_word_value_append(l r:List (RelativeDetWilsonLabel N))
    (o:Quotient (activeWeylSetoid N k τ Y)):
    actualSignedWindingWordValue (l++r) o=
      actualSignedWindingWordValue l o*actualSignedWindingWordValue r o:=by
  simp [actualSignedWindingWordValue]

theorem actual_signed_winding_word_value_flatten(bs:List (List (RelativeDetWilsonLabel N)))
    (o:Quotient (activeWeylSetoid N k τ Y)):
    actualSignedWindingWordValue bs.flatten o=
      (bs.map (fun b=>actualSignedWindingWordValue b o)).prod:=by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>simp only [List.flatten_cons,List.map_cons,List.prod_cons,
      actual_signed_winding_word_value_append,ih]

theorem actual_signed_winding_neutral_word_short_generators(hk:0<k)
    (l:List (RelativeDetWilsonLabel N))(D:(k:ℤ)∣actualSignedWindingWordCharge l):
    ∃blocks:List (List (RelativeDetWilsonLabel N)),
      (∀b∈blocks,0<b.length∧b.length≤k∧(k:ℤ)∣actualSignedWindingWordCharge b)∧
      ∀o:Quotient (activeWeylSetoid N k τ Y),
        actualSignedWindingWordValue l o=
          (blocks.map (fun b=>actualSignedWindingWordValue b o)).prod:=by
  obtain ⟨bs,Bs,P⟩:=actual_signed_winding_neutral_word_short_decomposition hk l D
  refine ⟨bs,Bs,?_⟩
  intro o
  rw [←actual_signed_winding_word_value_flatten]
  exact (P.map (actualRelativeDetWilsonCoordinates o)).prod_eq.symm

#print axioms actual_signed_winding_neutral_word_short_generators
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
