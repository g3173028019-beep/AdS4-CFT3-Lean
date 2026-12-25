import AdS4CFT3.M2AllRankProtectedTriangleNetwork
/-!
# Exact compatible colors of the original six-slot quadratic triangle

For each of the eight physical sewings, the original validity
conditions identify the same directed pair of colors around all
three quadratic traces. A compatible coloring is exactly one
arbitrary ordered pair of rank-N colors. This includes equal colors
and all nonplanar contractions without additional rank constraints.
-/
noncomputable section
open scoped Classical
open AdS4CFT3.M2FIRankTwo.Ordered
namespace AdS4CFT3.M2AllRankOrdered
variable {N:ℕ}

def triangleActualColors (w:TriangleChoice) (p:TriangleColor N):Coloring N 6:=
  fun i=>if (triangleSlotEquiv.symm i).2=w (triangleSlotEquiv.symm i).1 then p.1 else p.2

@[simp] lemma triangle_colors_at (w:TriangleChoice) (p:TriangleColor N) (i:Fin 3) (b:Bool):
    triangleActualColors w p (triangleSlotEquiv (i,b))=
      if b=w i then p.1 else p.2:=by simp [triangleActualColors]

lemma triangle_bit_other (b c:Bool) (H:b≠c):b= !c:=by
  cases b <;> cases c <;>simp_all

lemma actual_triangle_colors_compatible (w:TriangleChoice) (p:TriangleColor N):
    validColors quadraticTriangleNetwork (liftTriangleChoice w) (triangleActualColors w p):=by
  intro j
  obtain ⟨⟨i,b⟩,rfl⟩:=triangleSlotEquiv.surjective j
  by_cases H:b=w i
  · subst b
    simp [pairingRule]
  · have H':b= !(w i):=triangle_bit_other b (w i) H
    subst b
    simp [pairingRule]

def triangleColorRow (w:TriangleChoice) (u:Coloring N 6) (i:Fin 3):TriangleColor N:=
  (u (triangleSlotEquiv (i,w i)),u (triangleSlotEquiv (i,!w i)))

lemma triangle_color_step (w:TriangleChoice) (u:Coloring N 6)
    (H:validColors quadraticTriangleNetwork (liftTriangleChoice w) u) (i:Fin 3):
    triangleColorRow w u i=triangleColorRow w u (nextSite i):=by
  have E:=H (triangleSlotEquiv (i,w i))
  simpa [triangleColorRow,pairingRule,Prod.ext_iff] using E

lemma triangle_color_row_constant (w:TriangleChoice) (u:Coloring N 6)
    (H:validColors quadraticTriangleNetwork (liftTriangleChoice w) u) (i:Fin 3):
    triangleColorRow w u i=triangleColorRow w u 0:=by
  have A:=triangle_color_step w u H 0
  have B:=triangle_color_step w u H 1
  have A':triangleColorRow w u 0=triangleColorRow w u 1:=A
  have B':triangleColorRow w u 1=triangleColorRow w u 2:=B
  fin_cases i
  · rfl
  · exact A'.symm
  · exact B'.symm.trans A'.symm

theorem actual_triangle_color_iff (w:TriangleChoice) (u:Coloring N 6):
    validColors quadraticTriangleNetwork (liftTriangleChoice w) u↔
      ∃p:TriangleColor N,triangleActualColors w p=u:=by
  constructor
  · intro H
    refine ⟨triangleColorRow w u 0,?_⟩
    funext j
    obtain ⟨⟨i,b⟩,rfl⟩:=triangleSlotEquiv.surjective j
    have E:=triangle_color_row_constant w u H i
    by_cases B:b=w i
    · subst b
      simpa [triangleColorRow] using (congrArg Prod.fst E).symm
    · have B':b= !(w i):=triangle_bit_other b (w i) B
      subst b
      simpa [triangleColorRow] using (congrArg Prod.snd E).symm
  · rintro ⟨p,rfl⟩
    exact actual_triangle_colors_compatible w p

lemma triangle_color_row_actual (w:TriangleChoice) (p:TriangleColor N) (i:Fin 3):
    triangleColorRow w (triangleActualColors w p) i=p:=by
  simp [triangleColorRow]

def triangleCompatibleColorEquiv (w:TriangleChoice):
    TriangleColor N≃{u:Coloring N 6//validColors quadraticTriangleNetwork (liftTriangleChoice w) u} where
  toFun p:=⟨triangleActualColors w p,actual_triangle_colors_compatible w p⟩
  invFun u:=triangleColorRow w u.val 0
  left_inv p:=triangle_color_row_actual w p 0
  right_inv u:=by
    obtain ⟨p,H⟩:=(actual_triangle_color_iff w u.val).mp u.property
    apply Subtype.ext
    change triangleActualColors w (triangleColorRow w u.val 0)=u.val
    rw [←H,triangle_color_row_actual]

end AdS4CFT3.M2AllRankOrdered
