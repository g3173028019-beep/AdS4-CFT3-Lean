import AdS4CFT3.D4FluxActualCartanHarmonicSpinRank
import AdS4CFT3.D4FluxActualCartanOrdinaryFischerRank
import AdS4CFT3.D4FluxActualCartanHopfProjection

/-! # True all-degree four-weight signed ordinary lens Haar rank

The independently counted scalar harmonic multiplicities at
shifted Fock weights give true harmonic spin ranks. Iterating
the actual restricted Fischer isomorphism yields the genuine
ordinary monogenic rank at each integer doubled Cartan
weight. The genuine Hopf cyclic quotient keeps the entire
individual character precisely when its summed charge
satisfies the prescribed lens congruence. Both signed physical
normal/unnormalized ordinary Haar embeddings are faithful,
so the exact recursively determined rank is that of the
genuine angular Hilbert layer.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanMonogenicHaarRank
open D4FluxActualCartanHarmonicSpinRank (harmonicMultiplicity true_harmonic_spin_cartan_rank)
open D4FluxActualCartanOrdinaryFischerRank (true_cartan_ground true_cartan_rank_recursion)
open D4FluxActualCartanOrdinaryFischerSpaces (monoCartan harmonicCartan)
open D4FluxActualCartanHopfProjection (cartanLens true_cartan_lens_rank)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxActualOrdinaryHaarRankFromFischer (WeylHilbert negativeRep positiveRep negative_inj positive_inj)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def monoMultiplicity (q:Fin 4→ℤ):ℕ→Bool→ℕ
  | 0,b=>harmonicMultiplicity b 0 q
  | n+1,b=>harmonicMultiplicity b (n+1) q-monoMultiplicity q n (!b)

theorem true_monogenic_rank (n:ℕ) (b:Bool) (q:Fin 4→ℤ):
    Module.finrank ℂ (monoCartan b n q)=monoMultiplicity q n b:=by
  induction n generalizing b with
  | zero=>rw [true_cartan_ground,true_harmonic_spin_cartan_rank];rfl
  | succ n IH=>
    have E:=true_cartan_rank_recursion b n q
    rw [IH (!b),true_harmonic_spin_cartan_rank] at E
    exact Nat.eq_sub_of_add_eq E

def signedInclusion (b:Bool) (n k:ℕ) (q:Fin 4→ℤ) (m:ℤ) (sgn:Bool):
    cartanLens (if sgn then !b else b) n k q m→ₗ[ℂ]MS (if sgn then !b else b) n where
  toFun f:=⟨f.val,f.2.1.1⟩
  map_add' f g:=Subtype.ext rfl
  map_smul' a f:=Subtype.ext rfl

theorem signedInclusion_inj (b:Bool) (n k:ℕ) (q:Fin 4→ℤ) (m:ℤ) (sgn:Bool):
    Function.Injective (signedInclusion b n k q m sgn):=by
  intro f g E
  exact Subtype.ext (congrArg (fun z:MS (if sgn then !b else b) n=>z.val) E)

def cartanHaar (b:Bool) (n k:ℕ) (q:Fin 4→ℤ) (m:ℤ) (sgn:Bool):
    cartanLens (if sgn then !b else b) n k q m→ₗ[ℂ]WeylHilbert:=by
  cases sgn
  · exact (negativeRep b n).comp (signedInclusion b n k q m false)
  · exact (positiveRep b n).comp (signedInclusion b n k q m true)

theorem cartanHaar_inj (b:Bool) (n k:ℕ) (q:Fin 4→ℤ) (m:ℤ) (sgn:Bool):
    Function.Injective (cartanHaar b n k q m sgn):=by
  cases sgn
  · exact (negative_inj b n).comp (signedInclusion_inj b n k q m false)
  · exact (positive_inj b n).comp (signedInclusion_inj b n k q m true)

theorem actual_signed_cartan_lens_rank (b:Bool) (n k:ℕ) (hk:0<k) (q:Fin 4→ℤ) (r m:ℤ) (sgn:Bool)
    (E:∑a:Fin 4,q a=2*r):
    Module.finrank ℂ (LinearMap.range (cartanHaar b n k q m sgn))=
      if (k:ℤ)∣r-m then monoMultiplicity q n (if sgn then !b else b) else 0:=by
  rw [LinearMap.finrank_range_of_inj (cartanHaar_inj b n k q m sgn),
    true_cartan_lens_rank _ n k hk q r m E,true_monogenic_rank]

end D4FluxActualCartanMonogenicHaarRank
#print axioms AdS4CFT3.D4FluxActualCartanMonogenicHaarRank.actual_signed_cartan_lens_rank
