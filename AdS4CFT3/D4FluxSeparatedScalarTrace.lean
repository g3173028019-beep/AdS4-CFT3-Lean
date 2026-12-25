import AdS4CFT3.D4FluxSeparatedColorGauss
import AdS4CFT3.D4FluxUnitChargeScalarPair

/-! # Full signed Cartan trace of independently polarized magnetic colors

Take two bosons of identical gauge charge, opposite SU(2) weights,
on every isolated color. Fourier-project each color against its own
CS background pᵢ. All finite cutoff products are kept at first;
local Gauss fixes each occupancy sum, so the entire result occurs
at degree Σ pᵢ with flavor polynomial ∏ χ_{pᵢ}(rᵢ). Each rᵢ may
be chosen from the two physical flavor Cartans according to the
sign of that color's magnetic flux. -/
noncomputable section
namespace AdS4CFT3.D4FluxSeparatedScalarTrace
open MeasureTheory
open Polynomial (C X)
open RankOneBF (ch)
open D4FluxSeparatedColorGauss (phase Occup localDegree degree amount amplitude natural cancel balance shell)
open D4FluxAnyRankResidualWeylIntegral (Color)
open D4FluxIndexHaarProjection (Holonomy probability)
open D4FluxUnitChargeScalarPair (boson)
open D4FluxRankTwoGroundCharacter (chi hom)
abbrev Slot (d:ℕ):=Fin (d+1)×Fin (d+1)
def weight {d:ℕ} (r:ℂ) (z:Slot d):ℂ:=r^z.1.val*r⁻¹^z.2.val
def frequency {d:ℕ} (z:Slot d):ℕ:=z.1.val+z.2.val
def line {n:ℕ} (d:ℕ) (s:Fin n→ℤ) (r:Fin n→ℂ) (x:Holonomy (Color n)) (i:Fin n):Polynomial ℂ:=
  boson d (r i*ch (s i) (x (true,i)-x (false,i)))*boson d ((r i)⁻¹*ch (s i) (x (true,i)-x (false,i)))
def atom {n d:ℕ} (s:Fin n→ℤ) (r:Fin n→ℂ) (x:Holonomy (Color n)) (i:Fin n) (z:Slot d):Polynomial ℂ:=
  C (weight (r i) z*ch (s i*(frequency z:ℤ)) (x (true,i)-x (false,i)))*X^(frequency z)
def det {n:ℕ} (d:ℕ) (s:Fin n→ℤ) (r:Fin n→ℂ) (x:Holonomy (Color n)):Polynomial ℂ:=∏i,line d s r x i
theorem finite_line (d:ℕ) (a:ℂ):boson d a=∑u:Fin (d+1),C (a^u.val)*X^u.val:=by
  unfold boson;exact (Fin.sum_univ_eq_sum_range (fun j=>C (a^j)*X^j) _).symm
theorem one_site {n:ℕ} (d:ℕ) (s:Fin n→ℤ) (r:Fin n→ℂ) (x:Holonomy (Color n)) (i:Fin n):
    line d s r x i=∑z:Slot d,atom s r x i z := by
  rw [line,finite_line,finite_line,Finset.sum_mul,Fintype.sum_prod_type]
  simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _
  unfold atom weight frequency
  have E:ch (s i*((a.val+b.val:ℕ):ℤ)) (x (true,i)-x (false,i))=
      ch (s i) (x (true,i)-x (false,i))^a.val*ch (s i) (x (true,i)-x (false,i))^b.val:=by
    rw [←pow_add,D4FluxAbelianIndexOneLoop.power];push_cast;rw [mul_comm]
  rw [E,pow_add];simp only [map_mul,mul_pow,map_pow];ring
theorem combine {n d:ℕ} (s:Fin n→ℤ) (r:Fin n→ℂ) (x:Holonomy (Color n)) (v:Occup n d):
    (∏i,atom s r x i (v i))=C (amplitude r v*phase s (amount v) x)*X^(degree v) := by
  simp only [atom,Finset.prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum,amplitude,phase,degree,amount,frequency,weight,localDegree]
theorem coefficient {n:ℕ} (d D:ℕ) (s:Fin n→ℤ) (r:Fin n→ℂ) (x:Holonomy (Color n)):
    (det d s r x).coeff D=
      ∑v:Occup n d,if degree v=D then amplitude r v*phase s (amount v) x else 0 := by
  unfold det;simp_rw [one_site];rw [Fintype.prod_sum];simp_rw [combine]
  rw [Polynomial.finsetSum_coeff];simp only [Polynomial.coeff_C_mul_X_pow];simp [eq_comm]
theorem integrate {n:ℕ} (d D:ℕ) (s:Fin n→ℤ) (S:∀i,s i≠0) (r:Fin n→ℂ) (p:Fin n→ℕ):
    (∫x,phase s (-natural p) x*(det d s r x).coeff D ∂probability (Color n))=
      ∑v:Occup n d,if degree v=D ∧ (∀i,localDegree v i=p i) then amplitude r v else 0 := by
  classical
  have I (v:Occup n d):
      Integrable (fun x:Holonomy (Color n)=>phase s (-natural p) x*(if degree v=D then amplitude r v*phase s (amount v) x else 0)) (probability (Color n)):=by
    by_cases H:degree v=D
    · simp_rw [if_pos H,mul_left_comm (phase s (-(natural p)) _) (amplitude r v),←D4FluxSeparatedColorGauss.add,D4FluxSeparatedColorGauss.fourier]
      exact (D4FluxIndexHaarProjection.integrable _).const_mul _
    · simp [H]
  simp_rw [coefficient,Finset.mul_sum];rw [integral_finsetSum _ (fun i _=>I i)]
  apply Finset.sum_congr rfl;intro v _;by_cases H:degree v=D
  · simp only [H,ite_true,true_and];exact D4FluxSeparatedColorGauss.projected s p S r v
  · simp [H]
theorem local_trace {d p:ℕ} (H:p≤d) (r:ℂ):
    (∑z:Slot d,if frequency z=p then weight r z else 0)=chi p r := by
  classical
  rw [Fintype.sum_prod_type]
  have inner (i:Fin (d+1)):(∑j:Fin (d+1),if frequency (i,j)=p then weight r (i,j) else 0)=
      if i.val≤p then r^i.val*r⁻¹^(p-i.val) else 0:=by
    by_cases L:i.val≤p
    · let j:Fin (d+1):=⟨p-i.val,by omega⟩
      rw [if_pos L,Finset.sum_eq_single j]
      · simp [j,weight,frequency,Nat.add_sub_of_le L]
      · intro b _ ne;have N:frequency (i,b)≠p:=by intro eq;apply ne;apply Fin.ext;change i.val+b.val=p at eq;change b.val=p-i.val;omega
        simp [N]
      · simp
    · rw [if_neg L];apply Finset.sum_eq_zero;intro b _
      rw [if_neg (by change i.val+b.val≠p;omega)]
  simp_rw [inner];rw [Fin.sum_univ_eq_sum_range (fun i=>if i≤p then r^i*r⁻¹^(p-i) else 0) _]
  unfold chi hom
  rw [←Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _=>rfl);ext i;simp only [Finset.mem_filter,Finset.mem_range];omega
theorem allowed {n:ℕ} (d:ℕ) (r:Fin n→ℂ) (p:Fin n→ℕ) (P:∀i,p i≤d):
    (∑v:Occup n d,if ∀i,localDegree v i=p i then amplitude r v else 0)=∏i,chi (p i) (r i) := by
  classical
  calc
    _=∑v:Occup n d,∏i,if frequency (v i)=p i then weight (r i) (v i) else 0:=by
      apply Finset.sum_congr rfl;intro v _;by_cases H:∀i,localDegree v i=p i
      · rw [if_pos H];unfold amplitude
        apply Finset.prod_congr rfl;intro i _;rw [if_pos (show frequency (v i)=p i from H i)];rfl
      · rw [if_neg H];obtain ⟨i,N⟩:=not_forall.mp H
        symm;apply Finset.prod_eq_zero (Finset.mem_univ i);rw [if_neg (show frequency (v i)≠p i from N)]
    _=∏i,∑z:Slot d,if frequency z=p i then weight (r i) z else 0:=by rw [Fintype.prod_sum]
    _=_:=by simp_rw [local_trace (P _) _]
theorem physical {n:ℕ} (d D:ℕ) (s:Fin n→ℤ) (S:∀i,s i≠0) (r:Fin n→ℂ) (p:Fin n→ℕ) (P:∀i,p i≤d):
    (∫x,phase s (-natural p) x*(det d s r x).coeff D ∂probability (Color n))=
      if (∑i,p i)=D then ∏i,chi (p i) (r i) else 0 := by
  classical
  rw [integrate _ _ _ S];by_cases H:(∑i,p i)=D
  · rw [if_pos H,←allowed d r p P];apply Finset.sum_congr rfl;intro v _
    by_cases U:∀i,localDegree v i=p i
    · simp [U,shell v p ((balance v p).2 U),H]
    · simp [U]
  · rw [if_neg H];apply Finset.sum_eq_zero;intro v _
    rw [if_neg (fun e=>H ((shell v p ((balance v p).2 e.2)).symm.trans e.1))]
end AdS4CFT3.D4FluxSeparatedScalarTrace
#print axioms AdS4CFT3.D4FluxSeparatedScalarTrace.physical
