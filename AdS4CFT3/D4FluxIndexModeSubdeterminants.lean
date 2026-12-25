import AdS4CFT3.D4FluxNonabelianHolonomyShell

/-! # Integrating a restricted subset of the true oscillator determinant

This is an exact decomposition tool for the *original* finite
ordinary-index product. It does not select physical states by hand:
it gives the Haar coefficient for any choice of oscillator factors
and retains an occupation mask in the fully projected Fock formula.
It is used to separate one-orientation contributions, whose Gaussian
color trace vanishes, from mixed mesonic contributions. -/
noncomputable section
namespace AdS4CFT3.D4FluxIndexModeSubdeterminants
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell
open D4FluxNonabelianHolonomyShell (division projected gaugeWeight)
open D4FluxAnyRankResidualWeylIntegral (Color)
open D4FluxIndexHaarProjection (Holonomy character char_add probability finite_terms)
def field {n d:ℕ} (K:Modes n d→Bool) (a:Modes n d):ℂ:=if K a then 1 else 0
def mask {n d:ℕ} (K:Modes n d→Bool) (v:Fock n d):ℂ:=∏a:Modes n d,(field K a)^(v a).val
def subst {n d:ℕ} (K:Modes n d→Bool) (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)):Polynomial ℂ:=
  ∏a:Modes n d,∑j:Fin (maxOcc a+1),Polynomial.C ((field K a)^j.val)*entry m t r s x a j
def determinant {n d:ℕ} (K:Modes n d→Bool) (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)):Polynomial ℂ:=
  ∏a:Modes n d,if K a then (∑j,entry m t r s x a j) else 1
theorem ordinary {n:ℕ} (d:ℕ) (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)):
    determinant (d:=d) (fun _=>true) m t r s x=loop d m t r s x := by simp [determinant,loop]
theorem binary {n d:ℕ} (K:Modes n d→Bool) (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)):subst K m t r s x=determinant K m t r s x := by
  unfold subst determinant;apply Finset.prod_congr rfl;intro a _
  cases A:K a with
  | true=>simp [field,A]
  | false=>
    rw [Finset.sum_eq_single 0]
    · simp [field,A,entry]
    · intro j _ ne;have h:j.val≠0:=fun g=>ne (Fin.ext g);simp [field,A,zero_pow h]
    · simp
theorem expansion {n d:ℕ} (K:Modes n d→Bool) (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)):
    determinant K m t r s x=∑v:Fock n d,
      Polynomial.C (mask K v*amplitude r s v*character (colorCharge v) x)*Polynomial.X^(totalCost m t v) := by
  rw [←binary,subst,Fintype.prod_sum];apply Finset.sum_congr rfl;intro v _
  simp only [Finset.prod_mul_distrib,←map_prod,grouped,mask,map_mul];ring
theorem coefficient {n d:ℕ} (K:Modes n d→Bool) (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)):
    (determinant K m t r s x).coeff d=∑v∈shell d m t,mask K v*amplitude r s v*character (colorCharge v) x := by
  rw [expansion,Polynomial.finsetSum_coeff,shell,Finset.sum_filter];apply Finset.sum_congr rfl;intro v _
  rw [Polynomial.coeff_C_mul_X_pow];by_cases H:d=totalCost m t v <;>simp [H,Ne.symm,eq_comm]
theorem haar {n d:ℕ} (K:Modes n d→Bool) (k:ℕ) (m t:Flux n) (r s:ℂ):
    (∫x,character (singletPhase k m t) x*(determinant K m t r s x).coeff d ∂probability (Color n))=
      ∑v∈shell d m t,if gaugeWeight k m t v=0 then mask K v*amplitude r s v else 0 := by
  classical
  have E (x:Holonomy (Color n)):
      character (singletPhase k m t) x*(determinant K m t r s x).coeff d=
        ∑v∈shell d m t,(mask K v*amplitude r s v)*character (gaugeWeight k m t v) x:=by
    rw [coefficient,Finset.mul_sum];apply Finset.sum_congr rfl;intro v _;rw [gaugeWeight,char_add];ring
  simp_rw [E];rw [finite_terms]
theorem support {n d:ℕ} (K:Modes n d→Bool) (v:Fock n d) (H:mask K v≠0) (a:Modes n d) (N:(v a).val≠0):K a=true := by
  cases A:K a with
  | true=>rfl
  | false=>
    apply False.elim;apply H;unfold mask
    apply Finset.prod_eq_zero (Finset.mem_univ a);simp [field,A,zero_pow N]
end AdS4CFT3.D4FluxIndexModeSubdeterminants
#print axioms AdS4CFT3.D4FluxIndexModeSubdeterminants.haar
