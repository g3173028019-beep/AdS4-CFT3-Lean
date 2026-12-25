import AdS4CFT3.D4FluxUnitChargeScalarPair
import AdS4CFT3.D4FluxUnitChargeSpectatorIntegral

/-! # Positive unit monopole at its first ordinary-index grade, all k and N

No ground-state counting assumption: at absolute twice-grade k,
start with the full two-node one-loop Haar trace, eliminate exactly
the modes excluded by the saturated Gauss bound, and split the
remaining determinant into the two scalar polarizations and both
spectator root systems. The k-fold charged phase is canceled by
the actual CS character. The resulting coefficient is χₖ(r);
unrefined it is k+1, independent of the spectator rank. -/
noncomputable section
namespace AdS4CFT3.D4FluxUnitChargeGroundHaar
open MeasureTheory
open Polynomial (C)
open D4FluxNonabelianOrdinaryIndexShell (Flux Modes entry cost letter singletPhase residual pow_phase)
open D4FluxNonabelianHolonomyShell (projected stabilizer division)
open D4FluxSaturatedMagneticDeterminant (selected slack factors projected_selected)
open D4FluxCriticalGNOOscillators (classification positive_root unit_sizes)
open D4FluxFirstMagneticIndexWindow (up)
open D4FluxAnyRankResidualWeylIntegral (Color Root root)
open D4FluxUnitChargeSpectatorIntegral (retained spectator numerator)
open D4FluxUnitChargeScalarPair (boson h)
open D4FluxIndexHaarProjection (character Holonomy char_add char_zero probability edge atom)
open D4FluxRankTwoGroundCharacter (chi)
open Classical in
theorem vectors {n:ℕ} (k:ℕ) (r s:ℂ) (x:Holonomy (Color (n+1))):
    (∏a:Root (n+1),if slack (d:=k) (up n) (up n) (.inr a)=0 then ∑j,entry (d:=k) (up n) (up n) r s x (.inr a) j else 1)=C (spectator x) := by
  classical
  rw [spectator,map_prod];apply Finset.prod_congr rfl;intro a _
  have I:slack (d:=k) (up n) (up n) (.inr a)=0 ↔ retained a:=(classification _ _ _).trans (positive_root _)
  by_cases A:retained a
  · rw [if_pos (I.mpr A),if_pos A]
    have z:cost (d:=k) (up n) (up n) (.inr a)=0:=
      (residual _ _ a).2 ((classification _ _ _).mp (I.mpr A))
    change (∑j:Fin 2,entry (d:=k) (up n) (up n) r s x (.inr a) j)=_
    simp [Fin.sum_univ_two,entry,z,letter,D4FluxNonabelianOrdinaryIndexShell.gauge,map_sub];ring
  · rw [if_neg (A ∘ I.mp),if_neg A,map_one]
theorem coefficient {n:ℕ} (k:ℕ) (r s:ℂ) (x:Holonomy (Color (n+1))):
    (selected (d:=k) (up n) (up n) r s x).coeff k=spectator x*(chi k r*h x^k) := by
  classical
  simp only [selected,Fintype.prod_sum_type,factors]
  rw [D4FluxUnitChargeScalarPair.product,vectors,mul_comm (_*_) (C _),Polynomial.coeff_C_mul,D4FluxUnitChargeScalarPair.pair]
theorem cancellation {n:ℕ} (k:ℕ) (x:Holonomy (Color (n+1))):
    character (singletPhase k (up n) (up n)) x*h x^k=1 := by
  have z:singletPhase k (up n) (up n)+k • edge (true,(0:Fin (n+1))) (false,0) 1=0:=by
    funext a;rcases a with ⟨b,i⟩;cases b <;>by_cases e:i=0 <;>simp [singletPhase,up,edge,atom,Pi.single_apply,e]
  rw [h,pow_phase,←char_add,z,char_zero]
theorem centralizer (n:ℕ):stabilizer (up n)=n.factorial := by
  classical
  let fiber:=fun b:ℤ=>Finset.univ.filter (fun i:Fin (n+1)=>up n i=b)
  have S:Finset.univ.image (up n)⊆({0,1}:Finset ℤ):=by
    intro b hb;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hb
    by_cases e:i=0 <;>simp [up,Pi.single_apply,e]
  have eq (b:ℤ) (N:b∉Finset.univ.image (up n)):fiber b=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr;intro i hi
    exact N (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
  have A:fiber 0=Finset.univ.erase 0:=by
    ext i;by_cases e:i=0 <;>simp [fiber,up,Pi.single_apply,e]
  have B:fiber 1={0}:=by
    ext i;by_cases e:i=0 <;>simp [fiber,up,Pi.single_apply,e]
  change (∏b∈Finset.univ.image (up n),(fiber b).card.factorial)=_
  rw [Finset.prod_subset S (fun b _ nb=>by rw [eq b nb];rfl)]
  simp [A,B,Finset.card_erase_of_mem (Finset.mem_univ _)]
theorem ground (n k:ℕ) (r s:ℂ):projected k k (up n) (up n) r s=chi k r := by
  rw [projected_selected k k (up n) (up n) r s (by rw [(unit_sizes n).1];ring)]
  have E (x:Holonomy (Color (n+1))):character (singletPhase k (up n) (up n)) x*(selected (d:=k) (up n) (up n) r s x).coeff k=
      chi k r*spectator x:=by
    rw [coefficient];calc
      _=(chi k r*spectator x)*(character (singletPhase k (up n) (up n)) x*h x^k):=by ring
      _=_:=by rw [cancellation,mul_one]
  simp_rw [E];rw [integral_const_mul,numerator,division,centralizer]
  have nn:(n.factorial:ℂ)≠0:=by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp
theorem count (n k:ℕ):projected k k (up n) (up n) 1 1=(k+1:ℕ) := by rw [ground,D4FluxRankTwoGroundCharacter.dimension]
end AdS4CFT3.D4FluxUnitChargeGroundHaar
#print axioms AdS4CFT3.D4FluxUnitChargeGroundHaar.ground
