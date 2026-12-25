import AdS4CFT3.D4FluxActualFermionCenterTransverseFilter

/-! # Actual physical central transverse Haar image

The directly checked pointwise character filter implies
that the actual negative and positive vector-spinor source
restrictions are all or zero. Define the resulting physical
Haar images and characterize their elements by the explicit
actual source and its geometric deck action. This is the
same restricted image as selecting the true field eigenspace.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFermionCenterHaarRanks
open D4FluxActualFermionCentralCharacter (chiralityBit)
open D4FluxActualVectorSpinFiniteSource (transverseSource)
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert TTlayer TTmap)
open D4FluxActualPositiveTransverseHaarRank (positiveTTmap)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def negCenter (b:Bool) (p:ℕ) (m:ℤ):Submodule ℂ Hilbert:=
  if (2:ℤ)∣(p:ℤ)+chiralityBit b+1-m then TTlayer b p else ⊥

def posCenter (b:Bool) (p:ℕ) (m:ℤ):Submodule ℂ Hilbert:=
  if (2:ℤ)∣(p:ℤ)+chiralityBit b+2-m then LinearMap.range (positiveTTmap b p) else ⊥

def centralTransverse (b:Bool) (p:ℕ) (m:ℤ):Bool→Submodule ℂ Hilbert
  | false=>negCenter b p m
  | true=>posCenter b p m

theorem negCenter_mem (b:Bool) (p:ℕ) (m:ℤ) (v:Hilbert):
    v∈negCenter b p m↔∃f:transverseSource b p,TTmap b p f=v∧hasCharacter b m (vectorRead p f.1):=by
  by_cases H:(2:ℤ)∣(p:ℤ)+chiralityBit b+1-m
  · rw [negCenter,if_pos H]
    change v∈LinearMap.range (TTmap b p)↔_
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨f,rfl,(negative_filter b p m f.1).mpr (Or.inl H)⟩
    · rintro ⟨f,E,_⟩
      exact ⟨f,E⟩
  · rw [negCenter,if_neg H,Submodule.mem_bot]
    constructor
    · rintro rfl
      refine ⟨0,map_zero _,?_⟩
      exact (negative_filter b p m 0).mpr (Or.inr rfl)
    · rintro ⟨f,E,C⟩
      have Z: f.1=0:=((negative_filter b p m f.1).mp C).resolve_left H
      have W:f=0:=Subtype.ext Z
      rw [W,map_zero] at E
      exact E.symm

theorem posCenter_mem (b:Bool) (p:ℕ) (m:ℤ) (v:Hilbert):
    v∈posCenter b p m↔∃f:transverseSource (!b) p,positiveTTmap b p f=v∧hasCharacter b m (vectorNormalRead b p f.1):=by
  by_cases H:(2:ℤ)∣(p:ℤ)+chiralityBit b+2-m
  · rw [posCenter,if_pos H]
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨f,rfl,(positive_filter b p m f.1).mpr (Or.inl H)⟩
    · rintro ⟨f,E,_⟩
      exact ⟨f,E⟩
  · rw [posCenter,if_neg H,Submodule.mem_bot]
    constructor
    · rintro rfl
      refine ⟨0,map_zero _,?_⟩
      exact (positive_filter b p m 0).mpr (Or.inr rfl)
    · rintro ⟨f,E,C⟩
      have Z: f.1=0:=((positive_filter b p m f.1).mp C).resolve_left H
      have W:f=0:=Subtype.ext Z
      rw [W,map_zero] at E
      exact E.symm

end D4FluxActualFermionCenterHaarRanks
#print axioms AdS4CFT3.D4FluxActualFermionCenterHaarRanks.posCenter_mem
