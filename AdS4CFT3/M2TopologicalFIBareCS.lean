import AdS4CFT3.M2AllLevelOriginalTwoMass
/-! # Physical diagonal GNO source in the original ABJM CS integral
The unit topological charge is one for common equal node flux M=1.
The corresponding source couples i ξ(Σx+Σy)/2 to the original angular
Cartan variables with opposite CS levels. At a strictly positive Abel
regulator both Gaussians are integrated on the same original real
contour. Multiplying the two Fourier characters displaces their
frequencies in opposite directions because the second Gaussian is
conjugated. In particular no shift of an undamped Fresnel contour and
no claim of translation-invariance of a finite regulator is required. -/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset
variable {n:ℕ}

def commonFI (e:ℝ)(z:DVec n):ℂ:=twist e z.1*twist e z.2
def originalFITerm (a ε e:ℝ)(σ τ:Perm n):ℂ:=
  ∫z:DVec n,posW a ε z*(commonFI e z*(links σ z*links τ z))
def originalTopologicalAbel (k n:ℕ)(ξ ε:ℝ):ℂ:=originalPref n*∫z:DVec n,
  posW (csLevel k) ε z*(commonFI (ξ/2) z*((hyperRatio z.1 z.2:ℂ)^2))
def shiftedGaussians (a ε e:ℝ)(σ τ:Perm n)(w:DVec n):ℂ:=
  ∏i:Fin n,paired a ε (plusFreq w i+e) (minusFreq σ τ w i-e)

theorem physical_FI_is_common_charge (ξ:ℝ)(z:DVec n):commonFI (ξ/2) z=char ((total z.1+total z.2)/2) ξ:=by
  unfold commonFI twist char;rw [←Complex.exp_add];congr 1;push_cast;ring

theorem original_common_source_integrable (a e:ℝ){ε:ℝ}(he:0<ε)(σ τ:Perm n):Integrable
    (fun z:DVec n=>posW a ε z*(commonFI e z*(links σ z*links τ z))):=by
  apply (posW_integrable (n:=n) a he).norm.mono'
  · have C:Continuous (@commonFI n e):=((twist_cont e).comp continuous_fst).mul ((twist_cont e).comp continuous_snd)
    have l(ρ:Perm n):Continuous (links ρ):=by unfold links link boltz;fun_prop (disch:=intros;positivity)
    exact ((posW_cont a ε).mul (C.mul ((l σ).mul (l τ)))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro z
    simp only [commonFI,norm_mul,twist_norm,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (links_bound σ z) (norm_nonneg _) (links_bound τ z))

theorem true_GNO_Weyl_expansion (k n:ℕ)(ξ:ℝ){ε:ℝ}(he:0<ε):
    originalTopologicalAbel k n ξ ε=originalPref n*∑σ:Perm n,∑τ:Perm n,
      (sgn σ*sgn τ)*originalFITerm (csLevel k) ε (ξ/2) σ τ:=by
  let G(σ τ:Perm n)(z:DVec n):ℂ:=(sgn σ*sgn τ)*(posW (csLevel k) ε z*(commonFI (ξ/2) z*(links σ z*links τ z)))
  have good(σ τ:Perm n):Integrable (G σ τ):=(original_common_source_integrable (csLevel k) (ξ/2) he σ τ).const_mul _
  have inside(z:DVec n):posW (csLevel k) ε z*(commonFI (ξ/2) z*((hyperRatio z.1 z.2:ℂ)^2))=
      ∑σ:Perm n,∑τ:Perm n,G σ τ z:=by
    rw [hyperRatio_sum z,pow_two,sum_mul]
    simp only [mul_sum];apply sum_congr rfl;intro σ _;apply sum_congr rfl;intro τ _;unfold G;ring
  unfold originalTopologicalAbel
  simp_rw [inside,integral_finsetSum _ (fun σ _=>integrable_finsetSum _ (fun τ _=>good σ τ)),
    integral_finsetSum _ (fun τ _=>good _ τ),G,integral_const_mul,originalFITerm]

theorem diagonal_source_reorders (e:ℝ)(σ τ:Perm n)(z w:DVec n):
    commonFI e z*phase σ τ z w=
      (∏i:Fin n,char (plusFreq w i+e) (z.1 i))*conj (∏i:Fin n,char (minusFreq σ τ w i-e) (z.2 i)):=by
  have neg(z:Vec n):twist e z=conj (twist (-e) z):=by simp only [twist,char_conj,neg_neg]
  rw [phase_reorder,commonFI,neg z.2]
  have left:twist e z.1*(∏i:Fin n,char (plusFreq w i) (z.1 i))=∏i:Fin n,char (plusFreq w i+e) (z.1 i):=by
    rw [twist_prod,←prod_mul_distrib]
    apply prod_congr rfl;intro i _;rw [char_add,add_comm]
  have right:twist (-e) z.2*(∏i:Fin n,char (minusFreq σ τ w i) (z.2 i))=∏i:Fin n,char (minusFreq σ τ w i-e) (z.2 i):=by
    rw [twist_prod,←prod_mul_distrib]
    apply prod_congr rfl;intro i _;rw [char_add,add_comm,sub_eq_add_neg]
  rw [←left,←right,map_mul];ring

theorem exact_GNO_Gaussian_transform {a ε:ℝ}(he:0<ε)(e:ℝ)(σ τ:Perm n)(w:DVec n):
    (∫z:DVec n,posW a ε z*(commonFI e z*phase σ τ z w))=shiftedGaussians a ε e σ τ w:=by
  let f(t x:ℝ):=char t x*wave a ε x
  have eq(z:DVec n):posW a ε z*(commonFI e z*phase σ τ z w)=
      (∏i:Fin n,f (plusFreq w i+e) (z.1 i))*conj (∏i:Fin n,f (minusFreq σ τ w i-e) (z.2 i)):=by
    rw [diagonal_source_reorders];simp only [f,posW,posSingle,prod_mul_distrib,map_mul];ring
  simp_rw [eq]
  rw [Measure.volume_eq_prod (Vec n) (Vec n),integral_prod_mul (μ:=volume) (ν:=volume)
    (fun p:Vec n=>∏i:Fin n,f (plusFreq w i+e) (p i))
    (fun q:Vec n=>conj (∏i:Fin n,f (minusFreq σ τ w i-e) (q i))),integral_conj,
    integral_fintype_prod_volume_eq_prod,integral_fintype_prod_volume_eq_prod,map_prod,←prod_mul_distrib]
  exact prod_congr rfl (fun i _=>coeff_paired he _ _)

theorem original_FI_kernel {a ε:ℝ}(he:0<ε)(e:ℝ)(σ τ:Perm n):
    originalFITerm a ε e σ τ=∫w:DVec n,dualW w*shiftedGaussians a ε e σ τ w:=by
  let G(z w:DVec n):ℂ:=posW a ε z*(commonFI e z*(dualW w*phase σ τ z w))
  have good:Integrable (Function.uncurry G) (volume.prod volume):=by
    apply ((posW_integrable (n:=n) a he).norm.mul_prod (@dualW_integrable n).norm).mono'
    · have C:Continuous (@commonFI n e):=((twist_cont e).comp continuous_fst).mul ((twist_cont e).comp continuous_snd)
      have hc:Continuous (Function.uncurry G):=((posW_cont a ε).comp continuous_fst).mul
        ((C.comp continuous_fst).mul ((dualW_cont.comp continuous_snd).mul (phase_cont σ τ)))
      exact hc.aestronglyMeasurable
    · exact .of_forall (fun w=>by simp [Function.uncurry,G,commonFI,phase_norm])
  calc
    _=∫z:DVec n,∫w:DVec n,G z w:=by unfold originalFITerm G;simp_rw [integral_const_mul,phase_inverse]
    _=∫w:DVec n,∫z:DVec n,G z w:=integral_integral_swap good
    _=_:=by
      apply integral_congr_ae;apply Filter.Eventually.of_forall;intro w
      have ef(z:DVec n):G z w=dualW w*(posW a ε z*(commonFI e z*phase σ τ z w)):=by dsimp [G];ring
      simp_rw [ef,integral_const_mul,exact_GNO_Gaussian_transform he]

#print axioms physical_FI_is_common_charge
#print axioms original_FI_kernel
end AdS4CFT3.MassGas.TwoSource

