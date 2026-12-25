import AdS4CFT3.DistantDiskFLMDiracSeparated
import AdS4CFT3.DistantDiskFLMSpinorTail
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Actual AdS₄ massless Dirac image gives the CFT₃ spinor FLM coefficient

The normalizable image numerator slash(l)(1−Γ_z) at unit spatial
separation has two projected boundary spinor polarizations. Its
explicit Hilbert–Schmidt contraction after dividing the projector
factor 2 is exactly 2. The arbitrary finite conformal probe
weights and the Green scale 1/(2π²) cancel before taking the limit.
Together with the standard fermionic replica factor two this gives
the same 32/35 as the independently evaluated Lorentzian CFT trace.
-/
noncomputable section
open Real Complex Matrix Filter Set
open scoped Topology BigOperators
namespace AdS4CFT3.DistantDiskFLM.DiracImage

def hilbertSq (M0 : M) : ℝ := ∑i:Fin 4,∑j:Fin 4,Complex.normSq (M0 i j)
def projected (l : W) : M := (1/2:ℂ) • (boundarySlash l*((1:M)-gamma 0))
def probeNorm (L z a : ℝ) := 2*conformalFactor L z a
def normalizedImage (L : ℝ) (l : W) (z a x : ℝ) : M :=
  (1/(probeNorm L z a:ℂ)) • propagator L l z a x
def regularNormalized (l : W) (z a x : ℝ) : M := (1/2:ℂ) • regImage l z a x

theorem projected_norm (l : W) : hilbertSq (projected l)=2*spatialNorm l := by
  simp [hilbertSq,projected,boundarySlash,slash,gamma,perm,phase,spatialNorm,
    Matrix.mul_apply,Matrix.sub_apply,Matrix.one_apply,Fin.sum_univ_four,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;> ring

theorem physical_probe_pos {L z a : ℝ} (LP : 0<L) (Z : 0<z) (A : 0<a) : 0<probeNorm L z a := by
  unfold probeNorm conformalFactor; positivity

theorem normalized_factor {L z a : ℝ} (LP : 0<L) (Z : 0<z) (A : 0<a)
    {l : W} (N : spatialNorm l=1) {x : ℝ} (X : x≠0) :
    normalizedImage L l z a x=(x:ℂ)^3 • regularNormalized l z a x := by
  unfold normalizedImage regularNormalized; rw [actual_conformal_image N X,smul_smul,smul_smul,smul_smul]
  congr 1
  have F : (conformalFactor L z a:ℂ)≠0 := by
    have H : 0<conformalFactor L z a:=by unfold conformalFactor; positivity
    exact_mod_cast H.ne'
  unfold probeNorm; push_cast; field_simp [F] <;> ring

theorem actual_contraction_scale (x : ℝ) (M0 : M) :
    hilbertSq ((x:ℂ)^3 • M0)=x^6*hilbertSq M0 := by
  unfold hilbertSq; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  have H : Complex.normSq ((x:ℂ)^3)=x^6 := by rw [←Complex.ofReal_pow,Complex.normSq_ofReal]; ring
  simp only [Matrix.smul_apply,smul_eq_mul,Complex.normSq_mul,H]

theorem regPrincipal_entry_cont (l : W) (z a σ : ℝ) (i j : Fin 4) :
    Continuous (fun x=>regPrincipal l z a σ x i j) := by
  have C1 : Continuous (fun x:ℝ=>((1/(core z a σ x)^2:ℝ):ℂ)) := by
    apply Complex.continuous_ofReal.comp; unfold core; fun_prop (disch:=first | positivity | intro x; positivity)
  have C2 : Continuous (fun x:ℝ=>slash (scaledPoint l z a σ x) i j) := by
    unfold slash; simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply continuous_finsetSum; intro k _
    have H : Continuous (fun x:ℝ=>scaledPoint l z a σ x k) := by fin_cases k <;> simp [scaledPoint] <;> fun_prop
    exact (Complex.continuous_ofReal.comp H).mul_const _
  unfold regPrincipal; simp only [Matrix.smul_apply,smul_eq_mul]
  push_cast at C1; exact C1.mul C2

theorem regular_entry_cont (l : W) (z a : ℝ) (i j : Fin 4) :
    Continuous (fun x=>regularNormalized l z a x i j) := by
  unfold regularNormalized regImage; simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,Matrix.mul_apply]
  exact ((regPrincipal_entry_cont l z a 1 i j).sub
    (continuous_finsetSum _ (fun k _=>(regPrincipal_entry_cont l z a (-1) i k).mul_const _))).const_mul _

theorem measured_limit {L z a : ℝ} (LP : 0<L) (Z : 0<z) (A : 0<a)
    {l : W} (N : spatialNorm l=1) :
    Tendsto (fun x:ℝ=>hilbertSq (normalizedImage L l z a x)/x^6) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  have C : Continuous (fun x:ℝ=>hilbertSq (regularNormalized l z a x)) := by
    unfold hilbertSq
    exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>Complex.continuous_normSq.comp (regular_entry_cont l z a i j)))
  have H : hilbertSq (regularNormalized l z a 0)=2 := by
    unfold regularNormalized; rw [regular_zero]; change hilbertSq (projected l)=2; rw [projected_norm,N]; ring
  have D:=(C.continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto (s:=Ioi (0:ℝ)); rw [H] at D
  apply D.congr'; filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  rw [normalized_factor LP Z A N X.ne',actual_contraction_scale]; field_simp [X.ne']

def bulkExchange (L r R z a : ℝ) (l : W) (x : ℝ) :=
  2*coefficient (3/2)*(r*R)^3*hilbertSq (normalizedImage L l z a x)

theorem physical_dirac_tail {L z a r R : ℝ} (LP : 0<L) (Z : 0<z) (A : 0<a) {l : W} (N : spatialNorm l=1) :
    Tendsto (fun x:ℝ=>bulkExchange L r R z a l x/x^6) (𝓝[>] (0:ℝ)) (𝓝 (32/35*(r*R)^3)) := by
  have H:=(measured_limit LP Z A N).const_mul (2*coefficient (3/2)*(r*R)^3)
  rw [bf_and_unitarity.1,show (2*(8/35:ℝ)*(r*R)^3)*2=32/35*(r*R)^3 by ring] at H
  exact H.congr fun x=>by unfold bulkExchange; rw [bf_and_unitarity.1]; ring

#print axioms projected_norm
#print axioms physical_dirac_tail
end AdS4CFT3.DistantDiskFLM.DiracImage
