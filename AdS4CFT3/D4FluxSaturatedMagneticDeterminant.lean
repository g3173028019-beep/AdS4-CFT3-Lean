import AdS4CFT3.D4FluxNonabelianMagneticWindow

/-! # Saturation removes all nonminimal modes inside the actual Haar determinant

The difference between twice the excitation cost and the calibrated
magnetic color charge is nonnegative for every oscillator. If the
degree saturates the magnetic bound, a Fock state satisfying every
Gauss law may occupy only the oscillators of zero difference. We can
therefore set every other factor to one in the original polynomial
determinant *inside the projected coefficient*. This operation is
not asserted away from the magnetic ground threshold. It retains
all zero-degree Weyl roots obeying the equality test. -/
noncomputable section
namespace AdS4CFT3.D4FluxSaturatedMagneticDeterminant
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell
open D4FluxNonabelianMagneticWindow (calibration additive weighted bare localBound size)
open D4FluxIndexHaarProjection (Holonomy character char_add probability finite_terms)
open D4FluxAnyRankResidualWeylIntegral (Color)
open D4FluxNonabelianHolonomyShell (division gaugeWeight projected coefficient_gauss)
def slack {n d:ℕ} (m t:Flux n) (a:Modes n d):ℤ:=
  2*(cost m t a:ℤ)-calibration m t (D4FluxNonabelianOrdinaryIndexShell.gauge a)
theorem nonnegative {n d:ℕ} (m t:Flux n) (a:Modes n d):0≤slack m t a:=sub_nonneg.mpr (localBound m t a)
theorem budget {n d:ℕ} (k:ℕ) (m t:Flux n) (v:Fock n d) (G:gaugeWeight k m t v=0):
    (∑a:Modes n d,((v a).val:ℤ)*slack m t a)=2*(totalCost m t v:ℤ)-(k:ℤ)*(size m+size t) := by
  have C:=congrArg (calibration m t) G
  change calibration m t (singletPhase k m t+colorCharge v)=calibration m t 0 at C
  have Z:calibration m t 0=0:=by simp [calibration]
  rw [additive,bare,weighted,Z] at C
  simp only [slack,mul_sub,Finset.sum_sub_distrib]
  have E:(∑a:Modes n d,((v a).val:ℤ)*(2*(cost m t a:ℤ)))=2*(totalCost m t v:ℤ):=by
    unfold totalCost;push_cast;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro _ _;ring
  rw [E];linarith
theorem only_critical {n d:ℕ} (k:ℕ) (m t:Flux n) (v:Fock n d) (G:gaugeWeight k m t v=0)
    (B:2*(totalCost m t v:ℤ)=(k:ℤ)*(size m+size t)) (a:Modes n d) (A:(v a).val≠0):slack m t a=0 := by
  have all:=budget k m t v G;rw [B,sub_self] at all
  have bound:((v a).val:ℤ)*slack m t a≤∑u:Modes n d,((v u).val:ℤ)*slack m t u:=
    Finset.single_le_sum (f:=fun u=>((v u).val:ℤ)*slack m t u) (fun u _=>mul_nonneg (by positivity) (nonnegative m t u)) (Finset.mem_univ a)
  rw [all] at bound
  have pos:(0:ℤ)<(v a).val:=by exact_mod_cast Nat.pos_of_ne_zero A
  by_contra N;exact (not_lt_of_ge bound) (mul_pos pos (lt_of_le_of_ne (nonnegative m t a) (Ne.symm N)))
def activity {n d:ℕ} (m t:Flux n) (a:Modes n d):ℂ:=if slack m t a=0 then 1 else 0
def mask {n d:ℕ} (m t:Flux n) (v:Fock n d):ℂ:=∏a:Modes n d,(activity m t a)^(v a).val
theorem supported {n d:ℕ} (k:ℕ) (m t:Flux n) (v:Fock n d) (G:gaugeWeight k m t v=0)
    (B:2*(totalCost m t v:ℤ)=(k:ℤ)*(size m+size t)):mask m t v=1:=by
  unfold mask;apply Finset.prod_eq_one;intro a _
  by_cases H:(v a).val=0
  · simp [H]
  · simp [activity,only_critical k m t v G B a H]
def selected {n d:ℕ} (m t:Flux n) (l s:ℂ) (x:Holonomy (Color n)):Polynomial ℂ:=
  ∏a:Modes n d,∑j:Fin (maxOcc a+1),Polynomial.C ((activity m t a)^j.val)*entry m t l s x a j
theorem expansion {n d:ℕ} (m t:Flux n) (l s:ℂ) (x:Holonomy (Color n)):
    selected (d:=d) m t l s x=∑v:Fock n d,Polynomial.C (mask m t v*amplitude l s v*character (colorCharge v) x)*Polynomial.X^(totalCost m t v) := by
  rw [selected,Fintype.prod_sum];apply Finset.sum_congr rfl;intro v _
  simp only [Finset.prod_mul_distrib,←map_prod,grouped,mask,map_mul];ring
theorem energy {n d:ℕ} (m t:Flux n) (l s:ℂ) (x:Holonomy (Color n)):
    (selected (d:=d) m t l s x).coeff d=∑v∈shell d m t,mask m t v*amplitude l s v*character (colorCharge v) x := by
  rw [expansion,Polynomial.finsetSum_coeff,shell,Finset.sum_filter];apply Finset.sum_congr rfl;intro v _
  rw [Polynomial.coeff_C_mul_X_pow];by_cases H:d=totalCost m t v <;>simp [H,Ne.symm,eq_comm]
theorem projected_selected {n:ℕ} (d k:ℕ) (m t:Flux n) (l s:ℂ)
    (G:(k:ℤ)*(size m+size t)=2*d):
    projected d k m t l s=division m t*
      ∫x,character (singletPhase k m t) x*(selected (d:=d) m t l s x).coeff d ∂probability (Color n) := by
  classical
  have E (x:Holonomy (Color n)):
      character (singletPhase k m t) x*(selected (d:=d) m t l s x).coeff d=
        ∑v∈shell d m t,(mask m t v*amplitude l s v)*character (gaugeWeight k m t v) x:=by
    rw [energy,Finset.mul_sum];apply Finset.sum_congr rfl;intro v _;rw [gaugeWeight,char_add];ring
  rw [coefficient_gauss];simp_rw [E];rw [finite_terms];apply congrArg (fun z:ℂ=>division m t*z)
  apply Finset.sum_congr rfl;intro v hv;split_ifs with h
  · have D:totalCost m t v=d:=(Finset.mem_filter.mp hv).2
    rw [supported k m t v h (by rw [D,G]),one_mul]
  · rfl
theorem factors {n d:ℕ} (m t:Flux n) (l s:ℂ) (x:Holonomy (Color n)) (a:Modes n d):
    (∑j:Fin (maxOcc a+1),Polynomial.C ((activity m t a)^j.val)*entry m t l s x a j)=
    if slack m t a=0 then (∑j,entry m t l s x a j) else 1 := by
  classical
  split_ifs with H
  · simp [activity,H]
  · rw [Finset.sum_eq_single 0]
    · simp [activity,H,entry]
    · intro j _ hn;have ne:j.val≠0:=fun e=>hn (Fin.ext e);simp [activity,H,zero_pow ne]
    · simp
end AdS4CFT3.D4FluxSaturatedMagneticDeterminant
#print axioms AdS4CFT3.D4FluxSaturatedMagneticDeterminant.projected_selected
