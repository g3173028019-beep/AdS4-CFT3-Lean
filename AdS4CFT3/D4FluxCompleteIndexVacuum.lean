import AdS4CFT3.D4FluxTwoNodeFourierFactorization
import AdS4CFT3.D4FluxIndexPerturbativeWindow

/-! # Constant term of the complete finite-rank ABJM ordinary index is one

Only the zero cocharacter can occur at D=0. All matter factors
have strictly positive excitation energy even for equal colors;
each binary adjoint numerator survives at zero energy and must be
integrated rather than deleted. The exact (n!)² Haar integral
cancels the (n!)⁻² residual division, leaving one identity state,
with arbitrary flavor parameters and all positive levels. -/
noncomputable section
namespace AdS4CFT3.D4FluxCompleteIndexVacuum
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell (Flux Modes loop entry maxOcc cost gauge letter)
open D4FluxNonabelianHolonomyShell (stabilizer division projected)
open D4FluxIndexHaarProjection (probability character Holonomy char_zero)
open D4FluxAnyRankResidualWeylIntegral (Color Root root density)
open D4FluxAbelianAllOrderFock (Local positive includeAtom)
theorem massive_matter {n:ℕ} (l s:ℂ) (x:Holonomy (Color n)) (i j:Fin n) (u:Local 0):
    (∑a,entry (0:Flux n) 0 l s x (.inl (i,j,u)) a).eval 0=1 := by
  classical
  rw [Polynomial.eval_finsetSum,Finset.sum_eq_single 0]
  · simp [entry]
  · intro b _ ne
    have pos:0<b.val:=Nat.pos_of_ne_zero (fun e=>ne (Fin.ext e))
    have c:0<cost (d:=0) (0:Flux n) 0 (.inl (i,j,u)):=by
      simp only [cost,Pi.zero_apply,sub_self,Int.natAbs_zero,mul_zero,add_zero];exact positive (includeAtom u)
    simp [entry,zero_pow (Nat.mul_pos pos c).ne']
  · simp
theorem residual_vector {n:ℕ} (l s:ℂ) (x:Holonomy (Color n)) (a:Root n):
    (∑j:Fin 2,entry (d:=0) (0:Flux n) 0 l s x (.inr a) j).eval 0=1-character (root a) x := by
  have z:cost (d:=0) (0:Flux n) 0 (.inr a)=0:=by simp [cost]
  simp [Fin.sum_univ_two,entry,z,letter,D4FluxNonabelianOrdinaryIndexShell.gauge];ring
theorem integrand (n:ℕ) (l s:ℂ) (x:Holonomy (Color n)):
    (loop 0 (0:Flux n) 0 l s x).coeff 0=density x:=by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [loop,Polynomial.eval_mul,Polynomial.eval_prod,Fintype.prod_sum_type]
  have one (a:Fin n×Fin n×Local 0):(∑b,entry (0:Flux n) 0 l s x (.inl a) b).eval 0=1:=massive_matter l s x a.1 a.2.1 a.2.2
  simp only [one,Finset.prod_const_one,one_mul,density]
  apply Finset.prod_congr rfl;intro a _;exact residual_vector l s x a
theorem group_order (n:ℕ):stabilizer (0:Flux n)=n.factorial := by
  cases n with
  | zero=>simp [stabilizer]
  | succ n=>simp [stabilizer,Pi.zero_def,Finset.image_const Finset.univ_nonempty]
theorem zero_sector (n k:ℕ) (l s:ℂ):projected 0 k (0:Flux n) 0 l s=1 := by
  unfold projected division;simp only [D4FluxIndexPerturbativeWindow.free_phase,char_zero,one_mul,integrand,group_order,D4FluxTwoNodeFourierFactorization.integral]
  rw [pow_two,inv_mul_cancel₀]
  exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos n).ne') (by exact_mod_cast (Nat.factorial_pos n).ne')
theorem identity (n k:ℕ) [NeZero k] (l s:ℂ):D4FluxCompleteIndexFiniteSum.full n k 0 l s=1 := by
  rw [D4FluxIndexPerturbativeWindow.perturbative n k 0 (NeZero.pos k),zero_sector]
end AdS4CFT3.D4FluxCompleteIndexVacuum
#print axioms AdS4CFT3.D4FluxCompleteIndexVacuum.identity
