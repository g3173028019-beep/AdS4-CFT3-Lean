import AdS4CFT3.D4FluxChargedQuadrupoleLensMoment

/-! # An explicit charge-zero (2,2) bulk KK quadrupole

The two radial terms subtracted from 15|z₁|⁴ are essential: subtracting
only its constant angular mean does not cancel the ambient trace.
Compute the mixed Laplacian in four complex variables, construct the
actual invariant harmonic subtype and restrict it to the physical lens.
This allows the degree-four cubic radial/action factor to be used for
the third external leg of the charged tree diagram. -/
noncomputable section
namespace AdS4CFT3.D4FluxChargedQuadrupoleHarmonic
open ABJM Gravity
open scoped ComplexConjugate
open D4FluxChargedQuadrupoleLensMoment (quadrupole rho)
open D4FluxNeutralLensToeplitzKernel (coordinates)
def s:MixedPolynomial:=MvPolynomial.X (.inl 0)*MvPolynomial.X (.inr 0)
def polynomial:MixedPolynomial:=(15:ℂ) • (s*s)-(10:ℂ) • (mixedRadius*s)+mixedRadius*mixedRadius
theorem s_biform:s∈biSpace 1 1:=
  (MvPolynomial.isWeightedHomogeneous_X ℂ biWeight (.inl (0:Fin 4))).mul
    (MvPolynomial.isWeightedHomogeneous_X ℂ biWeight (.inr (0:Fin 4)))
theorem s_square:s*s∈biSpace 2 2:=by
  have h:s.IsWeightedHomogeneous biWeight (1,1):=s_biform
  exact h.mul h
theorem weighted:polynomial∈biSpace 2 2:=
  (biSpace 2 2).add_mem ((biSpace 2 2).sub_mem ((biSpace 2 2).smul_mem _ s_square)
    ((biSpace 2 2).smul_mem _ (mixed_raise_mem s_biform))) (mixed_raise_mem mixedRadius_mem)
theorem trace_s:mixedTrace s=1 := by
  norm_num [mixedTrace_apply,s,Fin.sum_univ_four,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,Pi.single_apply]
theorem trace_square:mixedTrace (s*s)=4*s := by
  norm_num [mixedTrace_apply,s,Fin.sum_univ_four,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,Pi.single_apply] <;>ring
theorem trace_R:mixedTrace mixedRadius=4 := by
  rw [mixedTrace_apply]
  simp only [(pderiv_mixedRadius _).2,MvPolynomial.pderiv_X_self,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
theorem traceless:mixedTrace polynomial=0 := by
  rw [polynomial,map_add,map_sub,map_smul,map_smul,trace_square,
    biform_fischer_commutator s_biform,biform_fischer_commutator mixedRadius_mem,trace_s,trace_R]
  simp only [MvPolynomial.smul_eq_C_mul,map_ofNat];norm_num <;>ring
def mode (k:ℕ) [NeZero k]:invariantBiforms k 2 2:=
  ⟨⟨⟨polynomial,weighted⟩,traceless⟩,by rw [mixed_orbifold_sector,if_pos (by simp)];trivial⟩
theorem radius_unit (x:SevenSphere):mixedEval (fun i=>x.val i) mixedRadius=1 := by
  have h:=EuclideanSpace.norm_sq_eq x.val
  rw [mem_sphere_zero_iff_norm.mp x.property,one_pow] at h
  have p (z:ℂ):z*conj z=((‖z‖^2:ℝ):ℂ):=by rw [Complex.sq_norm];exact Complex.mul_conj z
  calc
    _=∑i,x.val i*conj (x.val i):=by simp [mixedEval,mixedRadius,Complex.star_def]
    _=∑i,((‖x.val i‖^2:ℝ):ℂ):=Finset.sum_congr rfl (fun i _=>p _)
    _=1:=by rw [←Complex.ofReal_sum,h.symm];rfl
theorem actual (k:ℕ) [NeZero k]:mixedLensRestriction k 2 2 (mode k)=quadrupole k := by
  funext t;induction t using Quotient.inductionOn with | _ x=>
    change mixedEval (fun i=>x.val i) polynomial=quadrupole k (Quotient.mk'' x)
    have r : MvPolynomial.eval (Sum.elim (fun i=>x.val i) (fun i=>conj (x.val i))) mixedRadius=1:=by
      simpa only [mixedEval,Complex.star_def] using radius_unit x
    unfold mixedEval
    simp only [polynomial,MvPolynomial.smul_eq_C_mul,map_add,map_sub,map_mul,MvPolynomial.eval_C,
      s,MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr,quadrupole,rho,coordinates,Complex.star_def]
    rw [r];ring
theorem nonzero (k:ℕ) [NeZero k]:mode k≠0 := by
  intro e;have n:=D4FluxChargedQuadrupoleLensMoment.normalized_norm k
  have z:quadrupole k=0:=by rw [←actual k,e,map_zero]
  rw [z] at n;norm_num at n
end AdS4CFT3.D4FluxChargedQuadrupoleHarmonic
#print axioms AdS4CFT3.D4FluxChargedQuadrupoleHarmonic.actual
