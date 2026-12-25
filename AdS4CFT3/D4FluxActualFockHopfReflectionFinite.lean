import AdS4CFT3.D4FluxRaritaHopfNullClifford

/-! # Actual Weyl reflection of all four Hopf planes

Reflect the real imaginary-coordinate axis in each of the four
complex planes. This is the orientation-preserving orthogonal
transformation reversing the Hopf circle. Its Spin lift in the
actual Fock realization is the product of the four odd-axis
Clifford matrices. That product complements every occupation bit,
preserves Weyl chirality, and has only real signs, squaring to
identity. Check explicitly that it intertwines each actual null
Clifford matrix with its dual and negates the actual Fock charge.
This core records the finite permutation and sign identities; the separate actual linear Clifford lift supplies the operator statement.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFockHopfReflection
open D4FluxEightCliffordChiralRealization (Ket S flip phase roots root_add G)
open D4FluxRaritaHopfNullClifford (dual coefficient spinWeight)
open D4FluxChiralRaritaTwoFormRank (Axis)
set_option backward.isDefEq.respectTransparency false

def mirrorKet (s:Ket):Ket:=flip 7 (flip 5 (flip 3 (flip 1 s)))

def mirrorPhase (c:Bool) (s:Ket):Fin 4:=
  phase c 1 s+phase (!c) 3 (flip 1 s)+
    phase c 5 (flip 3 (flip 1 s))+
      phase (!c) 7 (flip 5 (flip 3 (flip 1 s)))

def mirrorSign (c:Bool) (s:Ket):ℤ:=if mirrorPhase c s=0 then 1 else -1

theorem mirror_phase_even : ∀(c:Bool)(s:Ket),mirrorPhase c s=0∨mirrorPhase c s=2:=by decide

theorem sign_as_root (c:Bool) (s:Ket):roots (mirrorPhase c s)=(mirrorSign c s:ℂ):=by
  rcases mirror_phase_even c s with H|H <;>simp [mirrorSign,H,roots]

theorem mirror_involution : ∀s:Ket,mirrorKet (mirrorKet s)=s:=by decide
theorem mirror_sign_product : ∀(c:Bool)(s:Ket),mirrorSign c s*mirrorSign c (mirrorKet s)=1:=by decide

theorem mirror_spinWeight : ∀(c:Bool)(s:Ket),spinWeight c (mirrorKet s)= -spinWeight c s:=by decide

theorem mirror_permutation : ∀(i:Axis)(s:Ket),flip i (mirrorKet s)=mirrorKet (flip (dual i) s):=by decide


end D4FluxActualFockHopfReflection
#print axioms AdS4CFT3.D4FluxActualFockHopfReflection.mirror_spinWeight
#print axioms AdS4CFT3.D4FluxActualFockHopfReflection.mirror_sign_product
