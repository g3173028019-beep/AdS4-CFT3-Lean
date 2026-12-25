import AdS4CFT3.D4FluxEightCliffordChiralRealization
import AdS4CFT3.D4FluxActualFormCentralDeckParity

/-! # Actual central character of the round spinor / vector-spinor branches

On the genuine Fock realization the spin weight is total
occupation number minus two. Its central parity is exactly
the ambient semispinor chirality bit. The null polynomial
coordinates have parity of total degree, and an additional
vector index contributes one odd unit. The positive spherical
branch uses normal Clifford transform of the opposite input
chirality; its geometric charge is retained because the
normal (slash) operator intertwines the Hopf action.

Consequently, for any chosen fixed physical output Weyl
chirality b, the polynomial character of all six bulk
fermionic families at common level N has parity N+b.
For the even chirality this is the same parity as the
nine bosonic branches. With the physical chirality fixed,
the alternative spin structure at k=2j changes the deck
character to m=j, not the Weyl chirality. Thus the spin
structure and orientation are separate inputs, rather
than silently applying a bosonic deck condition.
-/
namespace AdS4CFT3.D4FluxActualFermionCentralCharacter
open D4FluxEightCliffordChiralRealization (Ket occ)
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualFormCentralDeckParity (polynomial_parity)
set_option backward.isDefEq.respectTransparency false

def chiralityBit (b:Bool):ℤ:=if b then 1 else 0
def fockWeight (b:Bool) (s:Ket):ℤ:=
  (occ b s 0:ℤ)+(occ b s 1:ℤ)+(occ b s 2:ℤ)+(occ b s 3:ℤ)-2
def character (b:Bool) (s:Ket) (e:Axis→₀ℕ):ℤ:=polynomialWeight e+fockWeight b s
def vectorCharacter (b:Bool) (s:Ket) (e:Axis→₀ℕ) (i:Axis):ℤ:=character b s e+weight i

theorem chirality_swap (b:Bool):chiralityBit (!b)=1-chiralityBit b:=by cases b <;>decide
theorem occupation_parity : ∀b:Bool,∀s:Ket,(2:ℤ)∣fockWeight b s-chiralityBit b:=by decide
theorem vector_parity : ∀i:Axis,(2:ℤ)∣weight i-1:=by decide

theorem spinor_parity (b:Bool) (s:Ket) (e:Axis→₀ℕ):
    (2:ℤ)∣character b s e-(e.degree:ℤ)-chiralityBit b:=by
  obtain ⟨u,U⟩:=polynomial_parity e
  obtain ⟨v,V⟩:=occupation_parity b s
  refine ⟨u+v,?_⟩
  unfold character
  omega

theorem transverse_parity (b:Bool) (s:Ket) (e:Axis→₀ℕ) (i:Axis):
    (2:ℤ)∣vectorCharacter b s e i-(e.degree:ℤ)-chiralityBit b-1:=by
  obtain ⟨u,U⟩:=spinor_parity b s e
  obtain ⟨v,V⟩:=vector_parity i
  refine ⟨u+v,?_⟩
  unfold vectorCharacter
  omega

inductive Branch
  | lightRS | heavyRS | lightTrace | lightTransverse | heavyTransverse | heavyTrace
  deriving DecidableEq

def present (f:Branch) (N:ℕ):Prop:=
  match f with
  | .lightRS | .lightTrace=>True
  | .heavyRS | .lightTransverse=>1≤N
  | .heavyTransverse | .heavyTrace=>2≤N
def degree (f:Branch) (N:ℕ):ℕ:=
  match f with
  | .lightRS | .lightTransverse=>N
  | .heavyRS | .heavyTransverse=>N-1
  | .lightTrace=>N+1
  | .heavyTrace=>N-2
def inputChirality (f:Branch) (b:Bool):Bool:=
  match f with
  | .lightRS | .heavyTrace | .heavyTransverse=>b
  | .heavyRS | .lightTrace | .lightTransverse=> !b
def slots (f:Branch):ℤ:=
  match f with
  | .lightTransverse | .heavyTransverse=>1
  | _=>0

theorem level_parity (f:Branch) (b:Bool) (N:ℕ) (h:present f N):
    (2:ℤ)∣((degree f N):ℤ)+chiralityBit (inputChirality f b)+slots f-(N:ℤ)-chiralityBit b:=by
  cases f <;>cases b <;>simp [present,degree,inputChirality,slots,chiralityBit] at h ⊢ <;>omega

theorem ordinary_branch_character (f:Branch) (b:Bool) (N:ℕ) (s:Ket) (e:Axis→₀ℕ)
    (h:present f N) (hs:slots f=0) (he:e.degree=degree f N):
    (2:ℤ)∣character (inputChirality f b) s e-(N:ℤ)-chiralityBit b:=by
  obtain ⟨u,U⟩:=spinor_parity (inputChirality f b) s e
  obtain ⟨v,V⟩:=level_parity f b N h
  rw [he] at U
  rw [hs] at V
  refine ⟨u+v,?_⟩
  omega

theorem transverse_branch_character (f:Branch) (b:Bool) (N:ℕ) (s:Ket) (e:Axis→₀ℕ) (i:Axis)
    (h:present f N) (hs:slots f=1) (he:e.degree=degree f N):
    (2:ℤ)∣vectorCharacter (inputChirality f b) s e i-(N:ℤ)-chiralityBit b:=by
  obtain ⟨u,U⟩:=transverse_parity (inputChirality f b) s e i
  obtain ⟨v,V⟩:=level_parity f b N h
  rw [he] at U
  rw [hs] at V
  refine ⟨u+v,?_⟩
  omega

theorem deck_character_iff {q N m:ℤ} (b:Bool)
    (h:(2:ℤ)∣q-N-chiralityBit b):
    ((2:ℤ)∣q-m)↔(2:ℤ)∣N+chiralityBit b-m:=by
  obtain ⟨a,A⟩:=h
  constructor
  · rintro ⟨t,T⟩
    refine ⟨t-a,?_⟩
    omega
  · rintro ⟨t,T⟩
    refine ⟨t+a,?_⟩
    omega

end D4FluxActualFermionCentralCharacter
#print axioms AdS4CFT3.D4FluxActualFermionCentralCharacter.ordinary_branch_character
#print axioms AdS4CFT3.D4FluxActualFermionCentralCharacter.transverse_branch_character
