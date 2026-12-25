import AdS4CFT3.D4FluxActualTensorCartanWeightBounds

/-! # True finite four-integer scalar harmonic window and congruence sectors

A nonzero homogeneous null coefficient of degree n lies in
the actual four-integer box [-n,n]^4. Build that finite box
from genuine integer coordinates and select a joint residue
in the four independent planes. This is a finite index set
for actual charge decomposition, not a formal state count.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarResidueWindow
open D4FluxActualTensorCartanWeightBounds (orbital_bound)
open D4FluxActualNullScalarCartanProjection (orbitWeight)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def boxCharge (n:ℕ) (p:Fin 4→Fin (2*n+1)):Fin 4→ℤ:=fun a=>(p a).val-(n:ℤ)

def weightBox (n:ℕ):Finset (Fin 4→ℤ):=Finset.univ.image (boxCharge n)

theorem box_mem_iff (n:ℕ) (q:Fin 4→ℤ):q∈weightBox n↔∀a:Fin 4,(q a).natAbs≤n:=by
  constructor
  · intro H
    obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp H
    intro a
    have E: (p a).val<2*n+1:=(p a).isLt
    unfold boxCharge
    omega
  · intro H
    let p:Fin 4→Fin (2*n+1):=fun a=>⟨(q a+(n:ℤ)).toNat,by have E:=H a;omega⟩
    apply Finset.mem_image.mpr
    refine ⟨p,Finset.mem_univ _,?_⟩
    funext a
    have E:=H a
    change (((q a+(n:ℤ)).toNat:ℕ):ℤ)-(n:ℤ)=q a
    omega

def residue (k:ℕ) (q r:Fin 4→ℤ):Prop:=∀a:Fin 4,(k:ℤ)∣r a-q a
local instance (k:ℕ) (q:Fin 4→ℤ):DecidablePred (residue k q):=fun _=>Classical.propDecidable _

def weightWindow (n k:ℕ) (q:Fin 4→ℤ):Finset (Fin 4→ℤ):=
  (weightBox n).filter (residue k q)

theorem window_mem (n k:ℕ) (q r:Fin 4→ℤ):
    r∈weightWindow n k q↔(∀a:Fin 4,(r a).natAbs≤n)∧residue k q r:=by
  rw [weightWindow,Finset.mem_filter,box_mem_iff]

theorem actual_degree_weight_in_box {n:ℕ} {e:Axis→₀ℕ} (D:e.degree=n):
    orbitWeight e∈weightBox n:=by
  apply (box_mem_iff _ _).mpr
  intro a
  exact D ▸ orbital_bound a e

theorem actual_degree_weight_in_window {n k:ℕ} {q:Fin 4→ℤ} {e:Axis→₀ℕ} (D:e.degree=n)
    (R:residue k q (orbitWeight e)):orbitWeight e∈weightWindow n k q:=by
  exact Finset.mem_filter.mpr ⟨actual_degree_weight_in_box D,R⟩

end D4FluxActualCartanScalarResidueWindow
#print axioms AdS4CFT3.D4FluxActualCartanScalarResidueWindow.actual_degree_weight_in_window
