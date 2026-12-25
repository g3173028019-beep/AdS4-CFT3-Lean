import AdS4CFT3.D4FluxChiralRaritaTwoFormRank

/-! # Four occupation bits realize both eight-dimensional chiral spaces

Use the three independent bits as the label of each eight-dimensional
semispinor. Chirality fixes the fourth bit. Every ambient Euclidean
Clifford generator flips exactly one of the four bits and interchanges
the two chiral spaces; its phase is the Jordan-Wigner parity of the
preceding bits (with the usual factor i for the second axis in a pair).
This explicitly removes the abstract Clifford assumption from the
lowest transverse vector-spinor rank calculation. -/
noncomputable section
namespace AdS4CFT3.D4FluxEightCliffordChiralRealization
open D4FluxChiralRaritaTwoFormRank (Axis Clifford)
abbrev Ket:=Fin 8
abbrev S:=Ket→ℂ
def low (b:Ket) (r:ℕ):ℕ:=b.val/2^r%2
def occ (c:Bool) (b:Ket) (r:ℕ):ℕ:=
  if r=3 then ((if c then 1 else 0)+low b 0+low b 1+low b 2)%2
  else low b r
def flip (i:Axis) (b:Ket):Ket:=
  if i.val/2=3 then b else Fin.ofNat 8 (Nat.xor b.val (2^(i.val/2)))
def phase (c:Bool) (i:Axis) (b:Ket):Fin 4:=
  let a:=i.val/2
  let pre:=if a=0 then 0 else if a=1 then low b 0
    else if a=2 then low b 0+low b 1 else low b 0+low b 1+low b 2
  Fin.ofNat 4 (2*pre+(if i.val%2=0 then 0 else 1+2*occ c b a))
def roots:Fin 4→ℂ:=![1,Complex.I,-1,-Complex.I]
theorem root_add (a b:Fin 4):roots (a+b)=roots a*roots b:=by
  fin_cases a <;>fin_cases b <;>norm_num [roots,Complex.I_mul_I]

/-- G(c) is evaluated in chirality c, acting on the opposite space. -/
def G (c:Bool) (i:Axis):S→ₗ[ℂ] S where
  toFun v:=fun b=>roots (phase c i b)*v (flip i b)
  map_add' v w:=by ext b;simp [mul_add]
  map_smul' a v:=by ext b;simp [smul_eq_mul];ring
def total (c:Bool) (i j:Axis) (b:Ket):Fin 4:=
  phase c i b+phase (!c) j (flip i b)
def perm (i j:Axis) (b:Ket):Ket:=flip j (flip i b)
theorem finite_square:∀(c:Bool)(i:Axis)(b:Ket),total c i i b=0 ∧perm i i b=b:=by decide
theorem finite_anti:∀(c:Bool)(i j:Axis)(b:Ket),i≠j→
    total c i j b=2+total c j i b ∧perm i j b=perm j i b:=by decide
theorem compose (c:Bool) (i j:Axis) (b:Ket) (v:S):
    G c i (G (!c) j v) b=roots (total c i j b)*v (perm i j b):=by
  change roots (phase c i b)*(roots (phase (!c) j (flip i b))*v (perm i j b))=_
  rw [total,root_add];ring
theorem square (c:Bool) (i:Axis) (v:S):G c i (G (!c) i v)=v:=by
  funext b
  rw [compose,(finite_square c i b).1,(finite_square c i b).2]
  simp [roots]
theorem anti (c:Bool) (i j:Axis) (v:S) (h:i≠j):
    G c i (G (!c) j v)+G c j (G (!c) i v)=0:=by
  funext b
  change G c i (G (!c) j v) b+G c j (G (!c) i v) b=0
  rw [compose,compose,(finite_anti c i j b h).1,(finite_anti c i j b h).2,root_add]
  change -1*_*_+_*_=0
  ring
theorem mixed (c:Bool) (i j:Axis) (v:S):
    G c i (G (!c) j v)+G c j (G (!c) i v)=if i=j then (2:ℂ) • v else 0:=by
  by_cases H:i=j
  · subst j;rw [if_pos rfl,square]
    module
  · rw [if_neg H];exact anti c i j v H
def gamma (c:Bool):Clifford S S where
  p:=G c
  m:=G (!c)
  p_square a x:=square c a x
  m_square a x:=by simpa using square (!c) a x
  mixed i j x:=mixed c i j x
theorem lowest_chiral_rank (c:Bool):
    Module.finrank ℂ (LinearMap.ker (D4FluxChiralRaritaTwoFormRank.contraction (gamma c)))=160:=by
  apply D4FluxChiralRaritaTwoFormRank.family_rank
  all_goals simp [S,Ket,Module.finrank_pi]
end AdS4CFT3.D4FluxEightCliffordChiralRealization
#print axioms AdS4CFT3.D4FluxEightCliffordChiralRealization.lowest_chiral_rank
