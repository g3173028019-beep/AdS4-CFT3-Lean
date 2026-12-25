import AdS4CFT3.D4FluxActualFermionExplicitResidueRanks
import AdS4CFT3.D4FluxActualFermionAngularRankJoin
import AdS4CFT3.D4FluxActualFermionMassLevel

/-! # True finite charged physical fermion branch ranks at common KK levels

The actual null-coordinate Dirac kernel maps injectively
under the invertible polynomial coordinate transform to
the Cartesian ordinary monogenic kernel. Compose its
injective map with the genuine fixed-output-Weyl Hilbert
sphere representation. This constructs each actual
ordinary charged field image without a charge table.
The positive branch uses opposite chirality and the
geometric normal symmetry, exactly as the round Hilbert
representative. The corresponding transverse branch
images and ranks were independently constructed and
counted by the true null tangency kernel.

Summing their actual angular dimensions with the explicit
standard external local fermion polarizations gives the
six finite charged physical KK branch state counts as
the exact binomial shell/Fischer rank expression. The
spin-structure convention is one selected equivariant
deck character m, not a claim that any m is admissible
as the untwisted spin bundle.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFermionLensLevelCount
open D4FluxActualFermionExplicitResidueRanks
open D4FluxActualFermionAngularRankJoin (negRep_inj posRep_inj)
open D4FluxActualFermionLevelArithmetic (polarRS)
open D4FluxRaritaHopfChargeKernelRank (NM NM_mem)
open D4FluxRaritaHopfPolynomialDirac (liftSubst D_intertwiner lift_injective)
open D4FluxRaritaHopfTangencySurjectivity (lift_hom lift_chiral_pres)
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaChiralKernelRank (CM CM_mem)
open D4FluxOrdinarySphereHilbertCore (Hilb negRep posRep)
open D4FluxRaritaHopfPhysicalTower (chargedField)
set_option backward.isDefEq.respectTransparency false

def cartSpinor (b:Bool) (p k:ℕ) (m:ℤ):NM (residue k m) b (p:ℂ)→ₗ[ℂ]CM grading b (p:ℂ) where
  toFun f:=⟨liftSubst f.1,by
    have E:=(NM_mem _ _ _ _).mp f.2
    apply (CM_mem grading b _ _).mpr
    refine ⟨⟨lift_hom _ _ E.1.1,?_⟩,lift_chiral_pres b _ E.1.2⟩
    rw [D_intertwiner,E.2.2,map_zero]⟩
  map_add' f g:=Subtype.ext (map_add liftSubst f.1 g.1)
  map_smul' a f:=Subtype.ext (map_smul liftSubst a f.1)
theorem cartSpinor_inj (b:Bool) (p k:ℕ) (m:ℤ):Function.Injective (cartSpinor b p k m):=by
  intro f g H
  apply Subtype.ext
  exact lift_injective (congrArg Subtype.val H)
def negativeOrdinary (b:Bool) (p k:ℕ) (m:ℤ):NM (residue k m) b (p:ℂ)→ₗ[ℂ]Hilb:=
  (negRep b p).comp (cartSpinor b p k m)
def positiveOrdinary (b:Bool) (p k:ℕ) (m:ℤ):NM (residue k m) (!b) (p:ℂ)→ₗ[ℂ]Hilb:=
  (posRep b p).comp (cartSpinor (!b) p k m)

def angularOrdinary (b:Bool) (p k:ℕ) (m:ℤ) (s:Bool):ℕ:=
  if s then Module.finrank ℂ (LinearMap.range (positiveOrdinary b p k m))
  else Module.finrank ℂ (LinearMap.range (negativeOrdinary b p k m))
def angularTransverse (b:Bool) (p k:ℕ) (m:ℤ) (s:Bool):ℕ:=
  if s then Module.finrank ℂ (LinearMap.range (chargedPositive b p k m))
  else Module.finrank ℂ (LinearMap.range (chargedField (residue k m) b p))
theorem actual_ordinary_rank (b:Bool) (p k:ℕ) (m:ℤ) (s:Bool):
    angularOrdinary b p k m s=ordinaryResidue (if s then !b else b) p k m:=by
  cases s
  · change Module.finrank ℂ (LinearMap.range (negativeOrdinary b p k m))=ordinaryResidue b p k m
    rw [negativeOrdinary,LinearMap.finrank_range_of_inj
      ((negRep_inj b p).comp (cartSpinor_inj b p k m)),ordinary_rank]
  · change Module.finrank ℂ (LinearMap.range (positiveOrdinary b p k m))=ordinaryResidue (!b) p k m
    rw [positiveOrdinary,LinearMap.finrank_range_of_inj
      ((posRep_inj b p).comp (cartSpinor_inj (!b) p k m)),ordinary_rank]
theorem actual_transverse_rank (b:Bool) (p k:ℕ) (m:ℤ) (s:Bool) (hp:0<p):
    angularTransverse b p k m s=transverseResidue (if s then !b else b) p k m:=by
  cases s
  · exact actual_negative_rank b p k m hp
  · exact actual_positive_rank b p k m hp

def lensLightRS (b:Bool) (N k:ℕ) (m:ℤ):ℚ:=polarRS N*angularOrdinary b N k m false
def lensHeavyRS (b:Bool) (N k:ℕ) (m:ℤ):ℚ:=if 1≤N then 4*(angularOrdinary b (N-1) k m true:ℚ) else 0
def lensLightTrace (b:Bool) (N k:ℕ) (m:ℤ):ℚ:=2*(angularOrdinary b (N+1) k m true:ℚ)
def lensLightTransverse (b:Bool) (N k:ℕ) (m:ℤ):ℚ:=if 1≤N then 2*(angularTransverse b N k m true:ℚ) else 0
def lensHeavyTransverse (b:Bool) (N k:ℕ) (m:ℤ):ℚ:=if 2≤N then 2*(angularTransverse b (N-1) k m false:ℚ) else 0
def lensHeavyTrace (b:Bool) (N k:ℕ) (m:ℤ):ℚ:=if 2≤N then 2*(angularOrdinary b (N-2) k m false:ℚ) else 0

def actualLensFermion (b:Bool) (N k:ℕ) (m:ℤ):ℚ:=
  lensLightRS b N k m+lensHeavyRS b N k m+lensLightTrace b N k m+
    lensLightTransverse b N k m+lensHeavyTransverse b N k m+lensHeavyTrace b N k m

def residueCount (b:Bool) (N k:ℕ) (m:ℤ):ℚ:=
  polarRS N*ordinaryResidue b N k m+
    (if 1≤N then 4*(ordinaryResidue (!b) (N-1) k m:ℚ) else 0)+
    2*(ordinaryResidue (!b) (N+1) k m:ℚ)+
    (if 1≤N then 2*(transverseResidue (!b) N k m:ℚ) else 0)+
    (if 2≤N then 2*(transverseResidue b (N-1) k m:ℚ) else 0)+
    (if 2≤N then 2*(ordinaryResidue b (N-2) k m:ℚ) else 0)

theorem exact_fermion_lens_count (b:Bool) (N k:ℕ) (m:ℤ):
    actualLensFermion b N k m=residueCount b N k m:=by
  unfold actualLensFermion residueCount lensLightRS lensHeavyRS lensLightTrace
    lensLightTransverse lensHeavyTransverse lensHeavyTrace
  simp only [actual_ordinary_rank,Bool.false_eq_true,if_false,if_true]
  by_cases H:2≤N
  · have A:1≤N:=by omega
    simp only [if_pos H,if_pos A,actual_transverse_rank b N k m true (by omega),
      actual_transverse_rank b (N-1) k m false (by omega),Bool.false_eq_true,if_false,if_true]
  · by_cases A:1≤N
    · simp only [if_neg H,if_pos A,actual_transverse_rank b N k m true (by omega),if_true]
    · simp only [if_neg H,if_neg A]

end D4FluxActualFermionLensLevelCount
#print axioms AdS4CFT3.D4FluxActualFermionLensLevelCount.exact_fermion_lens_count
