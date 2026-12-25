import AdS4CFT3.D4FluxRaritaTransverseJet

/-! # A concrete eight-component Clifford realization of the seven-frame RS projector

Use three fermion occupation bits (eight complex spin states). Six
Clifford directions toggle one bit with the preceding Jordan-Wigner
parity phase; the seventh acts by total parity. The phases are exact
fourth roots of unity. Check their finite permutations and signed
products rather than leaving the Clifford representation as an input.
This realizes the actual eight trace and forty-eight gamma-traceless
internal complex polarizations. No condition on a global transverse
eigenfunction is inferred from a finite fiber computation. -/
noncomputable section
namespace AdS4CFT3.D4FluxSevenFrameVectorSpinor
open D4FluxRaritaTransverseJet (Axis)
open D4FluxInternalRaritaSchwingerProjection (Matrices Fiber)
abbrev Ket:=Fin 8
abbrev S:=Ket→ℂ
def occ (b:Ket) (a:ℕ):ℕ:=b.val/2^a%2
def flip (i:Axis) (b:Ket):Ket:=
  if i.val=6 then b else Fin.ofNat 8 (Nat.xor b.val (2^(i.val/2)))
def phase (i:Axis) (b:Ket):Fin 4:=
  if i.val=6 then Fin.ofNat 4 (2*(occ b 0+occ b 1+occ b 2)) else
    let a:=i.val/2
    let pre:ℕ:=if a=0 then 0 else if a=1 then occ b 0 else occ b 0+occ b 1
    Fin.ofNat 4 (2*pre+(if i.val%2=0 then 0 else 1+2*occ b a))
def roots:Fin 4→ℂ:=![1,Complex.I,-1,-Complex.I]
theorem root_add (a b:Fin 4):roots (a+b)=roots a*roots b:=by
  fin_cases a <;>fin_cases b <;>norm_num [roots,Complex.I_mul_I]
def G (i:Axis):S→ₗ[ℂ] S where
  toFun v:=fun b=>roots (phase i b)*v (flip i b)
  map_add' v w:=by ext b;simp [mul_add]
  map_smul' a v:=by ext b;simp [smul_eq_mul];ring
def totalPhase (i j:Axis) (b:Ket):Fin 4:=phase i b+phase j (flip i b)
def permuted (i j:Axis) (b:Ket):Ket:=flip j (flip i b)
theorem finite_square:∀(i:Axis)(b:Ket),totalPhase i i b=0 ∧permuted i i b=b:=by decide
theorem finite_anti:∀(i j:Axis)(b:Ket),i≠j →
    totalPhase i j b=2+totalPhase j i b ∧permuted i j b=permuted j i b:=by decide
theorem compose (i j:Axis) (b:Ket) (v:S):G i (G j v) b=roots (totalPhase i j b)*v (permuted i j b):=by
  change roots (phase i b)*(roots (phase j (flip i b))*v (permuted i j b))=_
  rw [totalPhase,root_add];ring
theorem clifford:D4FluxRaritaTransverseJet.full G :=by
  intro i j v;by_cases H:i=j
  · subst j;rw [if_pos rfl];funext b
    change G i (G i v) b+G i (G i v) b=2*v b
    rw [compose,(finite_square i b).1,(finite_square i b).2];simp [roots];ring
  · rw [if_neg H];funext b
    change G i (G j v) b+G j (G i v) b=0
    rw [compose,compose,(finite_anti i j b H).1,(finite_anti i j b H).2,root_add]
    change -1*_*_+_*_=0;ring
theorem actual_internal_rank:Module.finrank ℂ (LinearMap.ker (D4FluxInternalRaritaSchwingerProjection.trace G))=48:=by
  apply D4FluxInternalRaritaSchwingerProjection.actual_rank G (D4FluxRaritaTransverseJet.squares G clifford)
  simp [S,Ket,Module.finrank_pi]
theorem differential (J:D4FluxRaritaTransverseJet.Jet S) (H:∀j,D4FluxRaritaTransverseJet.traceJet G J j=0):
    D4FluxInternalRaritaSchwingerProjection.projector G (D4FluxRaritaTransverseJet.dirac G J)=
        D4FluxRaritaTransverseJet.dirac G J ↔D4FluxRaritaTransverseJet.divergence J=0:=
  D4FluxRaritaTransverseJet.preserve_iff G clifford J H
end AdS4CFT3.D4FluxSevenFrameVectorSpinor
#print axioms AdS4CFT3.D4FluxSevenFrameVectorSpinor.actual_internal_rank
#print axioms AdS4CFT3.D4FluxSevenFrameVectorSpinor.differential
