import AdS4CFT3.D4FluxActualScalarHarmonicTop

/-! # Exact round S⁷ scalar cubic triangle and parity selection

An actual coordinate multiplies a homogeneous harmonic into only the
two neighboring scalar harmonic degrees. Iterating this true
trace-subtraction identity proves the exact bandwidth and parity of
multiplication by *any* homogeneous polynomial on physical Haar
harmonics. In the harmonic-harmonic case, symmetry of the two
multipliers supplies the third triangle inequality. The result is
about actual scalar angular overlaps, not an assumption about OPE
selection or an interacting cubic AdS vertex. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarCubicAngularSelection
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (scalarHarmonic degree_zero_derivative)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarHaar_rep)
open D4FluxActualScalarHarmonicTop (top r2 coeffTop top_harmonic scalar_harmonic_derivative scalarRep_r2)
open D4FluxActualHaarHarmonicOrthogonality (different_degree)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open MvPolynomial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
def Outside (a b c:ℕ):Prop:=a+b<c ∨ a+c<b ∨ (a+b+c)%2≠0
theorem harmonic_pair_zero {b c:ℕ} {f g:P} (hf:scalarHarmonic b f)
    (hg:scalarHarmonic c g) (ne:b≠c):
    inner ℂ (scalarRep g) (scalarRep f)=0:=
  different_degree ne.symm ((scalarHaar_rep c _).mpr ⟨g,hg,rfl⟩)
    ((scalarHaar_rep b _).mpr ⟨f,hf,rfl⟩)
theorem coordinate_split_polynomial (b:ℕ) (i:Axis) (f:P):
    X i*f=top b i f+coeffTop b • (r2*pderiv i f):=by simp [top]
theorem monomial_selection (a:ℕ) {e:Axis→₀ℕ} (he:e.degree=a)
    {b c:ℕ} {f g:P} (hf:scalarHarmonic b f) (hg:scalarHarmonic c g)
    (h:Outside a b c):
    inner ℂ (scalarRep g) (scalarRep (monomial e 1*f))=0:=by
  induction a generalizing e b f with
  | zero=>
    have Z:e=0:=(Finsupp.degree_eq_zero_iff _).mp he
    subst e
    have ne:b≠c:=by intro E;subst b;unfold Outside at h;omega
    simpa using harmonic_pair_zero hf hg ne
  | succ a IH=>
    classical
    have nz:e≠0:=by rintro rfl;simp at he
    obtain ⟨i,hi⟩:∃i:Axis,e i≠0:=by
      by_contra! H;apply nz;ext l;exact H l
    let d:=e-Finsupp.single i 1
    have E:d+Finsupp.single i 1=e:=Finsupp.sub_add_single_one_cancel hi
    have D:d.degree=a:=by
      have H:=congrArg Finsupp.degree E
      rw [map_add,Finsupp.degree_single,he] at H
      omega
    have topOutside:Outside a (b+1) c:=by
      unfold Outside at h ⊢;omega
    have topPart:=IH D (top_harmonic hf i) topOutside
    have split:
        monomial e (1:ℂ)*f=monomial d 1*top b i f+
          coeffTop b • (r2*(monomial d 1*pderiv i f)):=by
      rw [←E,monomial_add_single,pow_one,mul_assoc,coordinate_split_polynomial b i f,
        mul_add,mul_smul_comm]
      rw [mul_left_comm (monomial d (1:ℂ)) r2]
    rw [split,map_add,map_smul,scalarRep_r2,inner_add_right,inner_smul_right,topPart,zero_add]
    by_cases H:b=0
    · subst b
      rw [degree_zero_derivative (by simpa using hf.1),mul_zero,map_zero,inner_zero_right,mul_zero]
    · have B:0<b:=Nat.pos_of_ne_zero H
      have lowOutside:Outside a (b-1) c:=by unfold Outside at h ⊢;omega
      rw [IH D (scalar_harmonic_derivative hf B i) lowOutside,mul_zero]
theorem actual_homogeneous_selection {a b c:ℕ} {p f g:P}
    (hp:p.IsHomogeneous a) (hf:scalarHarmonic b f) (hg:scalarHarmonic c g)
    (h:Outside a b c):
    inner ℂ (scalarRep g) (scalarRep (p*f))=0:=by
  classical
  rw [←p.support_sum_monomial_coeff,Finset.sum_mul,map_sum,inner_sum]
  apply Finset.sum_eq_zero;intro e he
  have D:e.degree=a:=by
    have E:=hp (mem_support_iff.mp he)
    simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using E
  have Q:monomial e (p.coeff e)=p.coeff e • monomial e (1:ℂ):=by
    rw [smul_eq_C_mul,C_mul_monomial,mul_one]
  rw [Q,smul_mul_assoc,map_smul,inner_smul_right,
    monomial_selection a D hf hg h,mul_zero]
theorem exact_scalar_cubic_selection {a b c:ℕ} {p f g:P}
    (hp:scalarHarmonic a p) (hf:scalarHarmonic b f) (hg:scalarHarmonic c g)
    (h:a+b<c ∨ a+c<b ∨ b+c<a ∨ (a+b+c)%2≠0):
    inner ℂ (scalarRep g) (scalarRep (p*f))=0:=by
  by_cases H:b+c<a
  · rw [mul_comm p f]
    exact actual_homogeneous_selection ((homogeneous_iff f b).mp hf.1) hp hg (Or.inr (Or.inl H))
  · apply actual_homogeneous_selection ((homogeneous_iff p a).mp hp.1) hf hg
    unfold Outside;omega
end AdS4CFT3.D4FluxActualScalarCubicAngularSelection
#print axioms AdS4CFT3.D4FluxActualScalarCubicAngularSelection.actual_homogeneous_selection
#print axioms AdS4CFT3.D4FluxActualScalarCubicAngularSelection.exact_scalar_cubic_selection
