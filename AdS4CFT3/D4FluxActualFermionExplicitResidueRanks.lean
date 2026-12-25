import AdS4CFT3.D4FluxActualFermionBidegreeShellCount
import AdS4CFT3.D4FluxActualFermionNullCentralRanks
import AdS4CFT3.D4FluxRaritaHopfPhysicalTower
import AdS4CFT3.D4FluxRaritaHopfOrdinaryMultiplicity

/-! # Explicit all-level charged ordinary and transverse physical ranks

The earlier exact actual monogenic and tangency rank/nullity
theorems use finite cardinalities of allowed null spinor
shells. Substitute the independent actual bidegree shell
bijection. For a chosen deck spin character m, the ordinary
Dirac rank is the resolved degree-p Fock polynomial count
minus the opposite chirality one-degree-lower count. The
transverse rank is the sum of the four + and four − vector
slot ordinary ranks minus the three resolved Fischer
pieces of the tangency target. Both are true natural ranks,
not differences of unrelated character formulas.

The negative true physical transverse branch is the
injective real sphere restriction of this coefficient
kernel. The positive branch normal-multiplies an opposite
chirality real sphere field, preserving its actual allowed
charge and rank. As in the earlier polynomial charge
construction, the identification of equivariant spinor
fields with the desired lens spin structure is an explicit
geometric convention.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFermionExplicitResidueRanks
open D4FluxActualFermionBidegreeShellCount (Shell explicitShell exact_shell_count)
open D4FluxActualFermionNullCentralRanks (same_character)
open D4FluxRaritaHopfOrdinaryMultiplicity (Allowed rank_zero rank_succ)
open D4FluxRaritaHopfChargeKernelRank (NM mapT)
open D4FluxRaritaHopfFischerRank (refined_rank)
open D4FluxRaritaHopfPhysicalTower (K chargedField charged_field_rank cartKernel cartKernel_inj)
open D4FluxRaritaActualTowerPhysicalResidual (positiveMap positiveMap_inj)
open D4FluxRaritaActualTowerRank (Spin)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false

def residue (k:ℕ) (m:ℤ) (q:ℤ):Prop:=(k:ℤ)∣q-m
instance (k:ℕ) (m:ℤ):DecidablePred (residue k m):=fun q=>inferInstanceAs (Decidable ((k:ℤ)∣q-m))

def labelEquiv (b:Bool) (p k:ℕ) (m:ℤ):Allowed (residue k m) b p≃Shell b p k m where
  toFun x:=⟨x.1,by
    have H:=x.2
    unfold residue at H
    rw [same_character] at H
    exact H⟩
  invFun x:=⟨x.1,by
    unfold residue
    rw [same_character]
    exact x.2⟩
  left_inv x:=rfl
  right_inv x:=rfl

theorem actual_shell_count (b:Bool) (p k:ℕ) (m:ℤ):
    Fintype.card (Allowed (residue k m) b p)=explicitShell b p k m:=by
  rw [Fintype.card_congr (labelEquiv b p k m),exact_shell_count]

def ordinaryResidue (b:Bool) (p k:ℕ) (m:ℤ):ℕ:=
  explicitShell b p k m-(if p=0 then 0 else explicitShell (!b) (p-1) k m)

theorem ordinary_rank (b:Bool) (p k:ℕ) (m:ℤ):
    Module.finrank ℂ (NM (residue k m) b (p:ℂ))=ordinaryResidue b p k m:=by
  cases p
  · rw [ordinaryResidue,if_pos rfl,Nat.sub_zero]
    simpa only [actual_shell_count] using rank_zero (residue k m) b
  · have E:=rank_succ (residue k m) b p
    simp only [actual_shell_count] at E
    rw [ordinaryResidue,if_neg (by omega:p+1≠0),Nat.add_sub_cancel]
    exact Nat.eq_sub_of_add_eq E

theorem residue_shift (k:ℕ) (m t:ℤ):
    (fun q=>residue k m (q+t))=residue k (m-t):=by
  funext q
  unfold residue
  rw [show q+t-m=q-(m-t) by ring]

def transverseResidue (b:Bool) (p k:ℕ) (m:ℤ):ℕ:=
  4*ordinaryResidue b p k (m-1)+4*ordinaryResidue b p k (m+1)-
    (ordinaryResidue b (p+1) k m+ordinaryResidue (!b) p k m+
      ordinaryResidue b (p-1) k m)

theorem transverse_rank (b:Bool) (p k:ℕ) (m:ℤ) (hp:0<p):
    Module.finrank ℂ (K (residue k m) b p)=transverseResidue b p k m:=by
  have H:((p:ℂ)+1)=((p+1:ℕ):ℂ):=by push_cast;rfl
  have J:((p:ℂ)-1)=((p-1:ℕ):ℂ):=by
    rw [Nat.cast_sub (by omega:1≤p),Nat.cast_one]
  letI:FiniteDimensional ℂ (NM (residue k m) b ((p:ℂ)+1)):=by rw [H];infer_instance
  letI:FiniteDimensional ℂ (NM (residue k m) b ((p:ℂ)-1)):=by rw [J];infer_instance
  have E:=refined_rank (residue k m) b p
  rw [H,J,residue_shift k m 1,residue_shift k m (-1)] at E
  rw [show m-(-1)=m+1 by ring] at E
  simp only [ordinary_rank] at E
  unfold transverseResidue
  exact Nat.eq_sub_of_add_eq E

theorem actual_negative_rank (b:Bool) (p k:ℕ) (m:ℤ) (hp:0<p):
    Module.finrank ℂ (LinearMap.range (chargedField (residue k m) b p))=
      transverseResidue b p k m:=by
  rw [charged_field_rank,transverse_rank b p k m hp]

def chargedPositive (b:Bool) (p k:ℕ) (m:ℤ):K (residue k m) (!b) p→ₗ[ℂ](Sphere→Axis→Spin):=
  (positiveMap p b).comp (cartKernel (residue k m) (!b) p)

theorem actual_positive_rank (b:Bool) (p k:ℕ) (m:ℤ) (hp:0<p):
    Module.finrank ℂ (LinearMap.range (chargedPositive b p k m))=
      transverseResidue (!b) p k m:=by
  rw [chargedPositive,LinearMap.finrank_range_of_inj
    ((positiveMap_inj p b).comp (cartKernel_inj _ (!b) p)),transverse_rank (!b) p k m hp]

end D4FluxActualFermionExplicitResidueRanks
#print axioms AdS4CFT3.D4FluxActualFermionExplicitResidueRanks.actual_positive_rank
