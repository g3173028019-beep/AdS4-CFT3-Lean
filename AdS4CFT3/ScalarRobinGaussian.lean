import AdS4CFT3.ScalarRobinSpacetime
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Euclidean reflection positivity in the Gaussian/Wick closure of the
finite-coupling mixed scalar covariance. The input matrix entries are the
unregulated, actual spectral kernel integrated against spatial packets at
positive Euclidean times; at no point is an abstract reflection-positive
covariance substituted for that calculation. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real ComplexConjugate MeasureTheory Set Filter Matrix
open scoped Topology ComplexOrder ENNReal
noncomputable section

variable {ι P:Type*}[Fintype ι]

private theorem ones_psd:Matrix.PosSemidef (Matrix.of fun (_ _:ι)=>(1:ℂ)):=by
  simpa only[vecMulVec,of_apply,Pi.star_apply,star_one,mul_one] using
    (posSemidef_vecMulVec_star_self (fun _:ι=>(1:ℂ)))

/-- The degree-n pure Wick powers use a Hadamard power, NOT a matrix power. -/
theorem wickPower_psd {A:Matrix ι ι ℂ}(hA:A.PosSemidef)(n:ℕ):
    Matrix.PosSemidef (Matrix.of fun i j=>(A i j)^n) := by
  induction n with
  | zero => simpa using (ones_psd (ι:=ι))
  | succ n ih => simpa only[Matrix.hadamard,of_apply,pow_succ] using ih.hadamard hA

/-- Exponential is taken entrywise; summation in the closed PSD cone
certifies the reflection form simultaneously to every Gaussian order. -/
theorem wickExp_psd {A:Matrix ι ι ℂ}(hA:A.PosSemidef):
    Matrix.PosSemidef (Matrix.of fun i j=>Complex.exp (A i j)) := by
  let F:=fun n:ℕ=>(n.factorial:ℝ)⁻¹ • (Matrix.of fun i j=>(A i j)^n)
  apply PosSemidef.of_hasSum (f:=F) (L:=.unconditional ℕ) _ (fun n=>(wickPower_psd hA n).smul (by positivity : 0≤(n.factorial:ℝ)⁻¹))
  apply Pi.hasSum.mpr;intro i;apply Pi.hasSum.mpr;intro j
  simpa only[F,Matrix.of_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,←div_eq_inv_mul,←Complex.exp_eq_exp_ℂ] using
    (NormedSpace.expSeries_div_hasSum_exp (A i j))

/-- The reflected characteristic Gram differs from the normal-ordered
one by conjugate individual Gaussian factors (a positive congruence). -/
theorem wickGaussian_psd {A:Matrix ι ι ℂ}(hA:A.PosSemidef)(d:ι→ℂ):
    Matrix.PosSemidef (Matrix.of fun i j=>conj (d i)*Complex.exp (A i j)*d j) := by
  have H:=(posSemidef_vecMulVec_star_self d).hadamard (wickExp_psd hA)
  have e:(Matrix.of fun i j=>conj (d i)*Complex.exp (A i j)*d j)=(vecMulVec (star d) d).hadamard (Matrix.of fun i j=>Complex.exp (A i j)):=by
    ext i j;change conj (d i)*Complex.exp (A i j)*d j=conj (d i)*d j*Complex.exp (A i j);ring
  rw[e];exact H

theorem kernelMatrix_psd {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)
    (τ:ι→ℝ)(hτ:∀i,0<τ i):Matrix.PosSemidef (Matrix.of fun i j=>(timeKernel s f c q (τ i+τ j):ℂ)) := by
  apply posSemidef_iff_dotProduct_mulVec_of_complex.mpr;intro a
  have e:star a ⬝ᵥ (Matrix.of fun i j=>(timeKernel s f c q (τ i+τ j):ℂ)) *ᵥ a=reflectedGram s f c q τ a:=by
    simp only[Matrix.mulVec,dotProduct,reflectedGram]
    simp only[Matrix.of_apply,Finset.mul_sum,Pi.star_apply,Complex.star_def]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  rw[e];have H:=reflection_positivity hs ht hf hc hq τ hτ a
  exact Complex.nonneg_iff.mpr ⟨H.2,by rw[H.1];rfl⟩

variable [MeasurableSpace P]

theorem integral_matrix_psd {ν:Measure P}{Z:P→Matrix ι ι ℂ}
    (hI:∀i j,Integrable (fun p=>Z p i j) ν)(hP:∀ᵐ p ∂ν,(Z p).PosSemidef):
    Matrix.PosSemidef (Matrix.of fun i j=>∫p,Z p i j ∂ν) := by
  apply posSemidef_iff_dotProduct_mulVec_of_complex.mpr;intro a
  have h(i j:ι):Integrable (fun p=>star (a i)*(Z p i j*a j)) ν:=((hI i j).mul_const _).const_mul _
  have e:star a ⬝ᵥ (Matrix.of fun i j=>∫p,Z p i j ∂ν) *ᵥ a=∫p,star a ⬝ᵥ (Z p)*ᵥ a ∂ν:=by
    simp only[Matrix.mulVec,dotProduct];simp only[Matrix.of_apply,Finset.mul_sum,Pi.star_apply]
    rw[integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>h i j))]
    simp_rw[integral_finsetSum _ (fun j _=>h _ j),integral_const_mul,integral_mul_const]
  rw[e];exact integral_nonneg_of_ae (hP.mono (fun p hp=>hp.dotProduct_mulVec_nonneg a))

def spatialPacketOS (ν:Measure P)(s f c:ℝ)(q:P→ℝ)(τ:ι→ℝ)(a:ι→P→ℂ):Matrix ι ι ℂ:=
  fun i j=>∫p,conj (a i p)*a j p*(timeKernel s f c (q p) (τ i+τ j):ℂ) ∂ν

theorem packet_entry_integrable {ν:Measure P}{s f c u:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)
    {q:P→ℝ}(hq:Measurable q)(hn:∀p,0≤q p)(hu:0<u){v w:P→ℂ}(hv:MemLp v 2 ν)(hw:MemLp w 2 ν):
    Integrable (fun p=>conj (v p)*w p*(timeKernel s f c (q p) u:ℂ)) ν := by
  have hm:Measurable (fun p:P=>(timeKernel s f c (q p) u:ℂ)):=by
    have hQU:Measurable (fun p:P=>(q p,u)):=hq.prodMk (measurable_const (a:=u))
    have H:=(timeKernel_joint_measurable s f c).comp hQU
    have H' := Complex.measurable_ofReal.comp H
    simpa only[Function.comp_def] using H'
  have hab:Integrable (fun p=>‖v p‖*‖w p‖) ν:=hv.norm.integrable_mul hw.norm
  have h1:=Complex.continuous_conj.comp_aestronglyMeasurable hv.aestronglyMeasurable
  have h2:= (h1.mul hw.aestronglyMeasurable).mul hm.aestronglyMeasurable
  change Integrable (fun p=>conj (v p)*w p*(timeKernel s f c (q p) u:ℂ)) ν
  apply (hab.mul_const (1/(2*u*f))).mono' (h2.congr (Eventually.of_forall (fun _=>rfl)))
  apply Eventually.of_forall;intro p
  change ‖conj (v p)*w p*(timeKernel s f c (q p) u:ℂ)‖≤_
  obtain ⟨hpos,hb⟩:=timeKernel_uniform_bound hs ht hf hc (hn p) hu (le_refl u)
  rw[norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Entries of the actual reflection Gram, allowing an independent L²
spatial packet at each positive time. Lebesgue P=R², q(p)=|p|² gives the
mixed physical boundary correlator. One can take arbitrary finite linear
superpositions of these packets by congruence. -/
theorem spatialPacketOS_psd {ν:Measure P}{s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)
    {q:P→ℝ}(hq:Measurable q)(hn:∀p,0≤q p)(τ:ι→ℝ)(hτ:∀i,0<τ i)
    (a:ι→P→ℂ)(ha:∀i,MemLp (a i) 2 ν):
    (spatialPacketOS ν s f c q τ a).PosSemidef := by
  let Z:=fun (p:P)(i j:ι)=>conj (a i p)*a j p*(timeKernel s f c (q p) (τ i+τ j):ℂ)
  apply integral_matrix_psd (Z:=Z)
  · intro i j;exact packet_entry_integrable hs ht hf hc hq hn (add_pos (hτ i) (hτ j)) (ha i) (ha j)
  · apply Eventually.of_forall;intro p
    exact (posSemidef_vecMulVec_star_self (fun i=>a i p)).hadamard (kernelMatrix_psd hs ht hf hc (hn p) τ hτ)

theorem mixedGaussian_reflection_positive {ν:Measure P}{s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)
    {q:P→ℝ}(hq:Measurable q)(hn:∀p,0≤q p)(τ:ι→ℝ)(hτ:∀i,0<τ i)
    (a:ι→P→ℂ)(ha:∀i,MemLp (a i) 2 ν)(d:ι→ℂ):
    Matrix.PosSemidef (Matrix.of fun i j=>conj (d i)*Complex.exp (spatialPacketOS ν s f c q τ a i j)*d j) :=
  wickGaussian_psd (spatialPacketOS_psd hs ht hf hc hq hn τ hτ a ha) d

#print axioms mixedGaussian_reflection_positive
end
end AdS4CFT3.Scalar.RobinSpectral
