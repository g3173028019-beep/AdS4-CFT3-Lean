import AdS4CFT3.M2DualPhysicalMassStrip
/-! # The actual two-complex-mass continuation on the physical ABJM tube
Both Fourier copies have their own damping margin. Keeping them
separate avoids losing half the true thermal width by bounding them with
one artificial total charge. Finite order source/charge insertions inherit
absolute convergence on every compact sub-tube. This continuation is
defined from the rigorously identified Fourier integral, not from
an undeformed integral over a complexified Chern–Simons contour. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset

variable {n:ℕ}
def singleComplexCharge (z:ℂ)(q:Vec n):ℂ:=Complex.exp (z*oneElectric q)
def massTubeTerm (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℂ)(w:DVec n):ℂ:=
  pairKernel l ρ w*(singleComplexCharge a w.2*singleComplexCharge b w.1)*
    (oneElectric w.2^r*oneElectric w.1^s)
def massTubeMoment (k n r s:ℕ)(a b:ℂ):ℂ:=
  ((n.factorial:ℂ)*(k:ℂ)^n)⁻¹*∑ρ:Perm n,sgn ρ*∫w:DVec n,massTubeTerm (csLevel k) ρ r s a b w
def rectangularEnvelope (n r s:ℕ)(δ ε:ℝ)(w:DVec n):ℝ:=
  insertedThermalTail ε s w.1*insertedThermalTail δ r w.2

theorem single_charge_continues_real_source (t:ℝ)(q:Vec n):singleComplexCharge (t:ℂ) q=twist (-π*t) q:=by
  unfold singleComplexCharge oneElectric twist char;congr 1;push_cast;ring

theorem real_tube_is_measured_moment (k n r s:ℕ)(a b:ℝ):
    massTubeMoment k n r s a b=fullMassMoment k n r s a b:=by
  have eq(ρ:Perm n):massTubeTerm (csLevel k) ρ r s a b=doubleInsertion (csLevel k) ρ r s a b:=by
    funext w;simp only [massTubeTerm,doubleInsertion,jointMassPhase,single_charge_continues_real_source];ring
  simp only [massTubeMoment,fullMassMoment,eq]

theorem exact_complex_charge_modulus (z:ℂ)(q:Vec n):
    ‖singleComplexCharge z q‖=exp (π*z.im*total q):=by
  rw [singleComplexCharge,Complex.norm_exp];congr 1
  simp only [oneElectric,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem one_sheet_compact_bound (z:ℂ)(q:Vec n)(r:ℕ){δ:ℝ}(hz:|z.im|≤δ):
    ‖dualSingle q‖*‖singleComplexCharge z q‖*‖oneElectric q‖^r ≤ insertedThermalTail δ r q:=by
  have H:π*z.im*total q≤π*δ*|total q|:=by
    have i:z.im*total q≤δ*|total q|:=calc
      _≤|z.im*total q|:=le_abs_self _
      _=|z.im| * |total q|:=abs_mul _ _
      _≤_:=mul_le_mul_of_nonneg_right hz (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left i pi_pos.le]
  rw [exact_complex_charge_modulus,insertedThermalTail,physicalThermalTail,mul_comm (‖oneElectric q‖^r)]
  gcongr

theorem full_compact_tensor_bound (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℂ){δ ε:ℝ}(ha:|a.im|≤δ)(hb:|b.im|≤ε)(w:DVec n):
    ‖massTubeTerm l ρ r s a b w‖≤rectangularEnvelope n r s δ ε w:=by
  have e:‖pairKernel l ρ w‖=‖dualSingle w.1‖*‖dualSingle w.2‖:=by
    simp [pairKernel,dualW,chars,norm_prod,char_norm]
  simp only [massTubeTerm,norm_mul,norm_pow,e,rectangularEnvelope]
  calc _=(‖dualSingle w.1‖*‖singleComplexCharge b w.1‖*‖oneElectric w.1‖^s)*
          (‖dualSingle w.2‖*‖singleComplexCharge a w.2‖*‖oneElectric w.2‖^r):=by ring
       _≤_:=mul_le_mul (one_sheet_compact_bound b w.1 s hb) (one_sheet_compact_bound a w.2 r ha)
         (by positivity) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (mul_nonneg (norm_nonneg _) (exp_pos _).le))

theorem rectangular_envelope_integrable (n r s:ℕ){δ ε:ℝ}(a0:0≤δ)(a1:δ<1)(b0:0≤ε)(b1:ε<1):
    Integrable (rectangularEnvelope n r s δ ε):=by
  rw [Measure.volume_eq_prod]
  exact (all_insertions_substrip n s b0 b1).mul_prod (all_insertions_substrip n r a0 a1)

theorem spatial_complex_charge (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℂ):Continuous (massTubeTerm l ρ r s a b):=by
  unfold massTubeTerm pairKernel singleComplexCharge oneElectric chars relFreq dualW dualSingle total char;fun_prop

theorem two_complex_charges_integrable (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℂ)(ha:|a.im|<1)(hb:|b.im|<1):
    Integrable (massTubeTerm l ρ r s a b):=
  (rectangular_envelope_integrable n r s (abs_nonneg _) ha (abs_nonneg _) hb).mono'
    (spatial_complex_charge l ρ r s a b).aestronglyMeasurable
    (.of_forall (full_compact_tensor_bound l ρ r s a b le_rfl le_rfl))

theorem elementary_holomorphic_step (z:ℂ)(q:Vec n):HasDerivAt (fun t:ℂ=>singleComplexCharge t q)
    (singleComplexCharge z q*oneElectric q) z:=by
  simpa only [singleComplexCharge,one_mul] using ((hasDerivAt_id' z).mul_const (oneElectric q)).cexp

theorem two_complex_A (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℂ)(w:DVec n):
    HasDerivAt (fun t:ℂ=>massTubeTerm l ρ r s t b w) (massTubeTerm l ρ (r+1) s a b w) a:=by
  have h:=(((elementary_holomorphic_step a w.2).mul_const (singleComplexCharge b w.1)).const_mul
    (pairKernel l ρ w)).mul_const (oneElectric w.2^r*oneElectric w.1^s)
  apply h.congr_deriv;simp only [massTubeTerm,pow_succ];ring

theorem two_complex_B (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℂ)(w:DVec n):
    HasDerivAt (fun t:ℂ=>massTubeTerm l ρ r s a t w) (massTubeTerm l ρ r (s+1) a b w) b:=by
  have h:=(((elementary_holomorphic_step b w.1).const_mul (singleComplexCharge a w.2)).const_mul
    (pairKernel l ρ w)).mul_const (oneElectric w.2^r*oneElectric w.1^s)
  apply h.congr_deriv;simp only [massTubeTerm,pow_succ];ring

#print axioms real_tube_is_measured_moment
#print axioms two_complex_charges_integrable
end AdS4CFT3.MassGas.TwoSource
