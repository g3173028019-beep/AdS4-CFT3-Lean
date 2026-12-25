import AdS4CFT3.D4FluxRaritaHopfNullClifford

/-! # The genuine four independent Spin plane weights

Double the individual torus spin weight to retain an integer:
the actual occupation bit contributes 2 occ−1, while a null
coordinate in that plane contributes ±2. The actual null
Clifford matrix changes exactly the occupation of its own
plane and no other. The actual real Clifford bivector in
each individual complex plane is diagonal with eigenvalue
i(2 occ−1). This is the real Spin half-angle representation
input for distinct continuous plane rotations, not just
the previously verified sum of all four Hopf weights.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFockPlaneWeights
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxEightCliffordChiralRealization (Ket S occ flip phase roots G compose total perm)
open D4FluxRaritaHopfNullClifford (active vectorWeight spinWeight)
set_option backward.isDefEq.respectTransparency false

def even4 (a:Fin 4):Axis:=⟨2*a.val,by omega⟩
def odd4 (a:Fin 4):Axis:=⟨2*a.val+1,by omega⟩

def slotPlaneWeight (a:Fin 4) (i:Axis):ℤ:=
  if i.val/2=a.val then vectorWeight i else 0

def spinPlaneWeight2 (c:Bool) (s:Ket) (a:Fin 4):ℤ:=
  2*(occ c s a.val:ℤ)-1

theorem plane_step : ∀(c:Bool)(s:Ket)(i:Axis)(a:Fin 4),active c i s=true→
    spinPlaneWeight2 c s a=spinPlaneWeight2 (!c) (flip i s) a+2*slotPlaneWeight a i:=by decide

theorem slot_plane_sum : ∀i:Axis,(∑a:Fin 4,slotPlaneWeight a i)=vectorWeight i:=by decide
theorem spin_plane_sum : ∀(c:Bool)(s:Ket),(∑a:Fin 4,spinPlaneWeight2 c s a)=2*spinWeight c s:=by decide
theorem plane_bit : ∀(c:Bool)(s:Ket)(a:Fin 4),occ c s a.val=0∨occ c s a.val=1:=by decide

theorem plane_bivector_phase : ∀(c:Bool)(s:Ket)(a:Fin 4),
    total c (even4 a) (odd4 a) s=if occ c s a.val=0 then 3 else 1:=by decide

theorem plane_bivector_perm : ∀(s:Ket)(a:Fin 4),perm (even4 a) (odd4 a) s=s:=by decide

theorem actual_plane_generator (c:Bool) (a:Fin 4) (v:S) (s:Ket):
    G c (even4 a) (G (!c) (odd4 a) v) s=
      Complex.I*(spinPlaneWeight2 c s a:ℂ)*v s:=by
  rw [compose,plane_bivector_phase,plane_bivector_perm]
  rcases plane_bit c s a with H|H <;>simp [H,spinPlaneWeight2,roots] <;>ring

end D4FluxActualFockPlaneWeights
#print axioms AdS4CFT3.D4FluxActualFockPlaneWeights.plane_step
#print axioms AdS4CFT3.D4FluxActualFockPlaneWeights.actual_plane_generator
