import AdS4CFT3.D4VacuumSpectralColorTags
import AdS4CFT3.D4VacuumEdgeTorus

/-! # A genuinely gauge-invariant readout of a chosen off-diagonal color mass

Insert two *dynamical* covariant color tags into the actual finite-color 2Υ
tensor, then take its Hilbert–Schmidt square. At a diagonal vacuum whose
smeared moment spectrum has simple support, the ordinary second derivative
reads a single ordered color block, not the sum over the entire excitation.
Combining the two orientations isolates exactly the gauge-horizontal
six-polarization discriminant. This is a local classical composite observable,
not a claim about a one-particle gauge-invariant quantum pole. -/
noncomputable section
namespace AdS4CFT3.D4VacuumGaugeResolvedResponse
open Matrix
open ABJM (UN ColorMatrix bifundamental normalizedPotential hilbertSchmidtSq)
open D4VacuumBiunitaryHessian (transform onTensor)
open D4VacuumMatterVariation (Field Tensor size project raw tangent)
open D4VacuumSpectralColorTags (Smear hadj tag projector momentL momentR level)
open D4VacuumFinitePotential (oneSide blockValue)
open D4VacuumColorBlocks (diagonalField block)
open D4CollectiveCSDiagonalVacua (V)

def cut {n : ℕ} (A B:ColorMatrix n) (T:Tensor n):Tensor n:=fun a b c=>A*T a b c*B
def readout {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) (Y:Field n):ℝ:=
  size (cut (tag w i (momentL s Y)) (tag w j (momentR s Y)) (project n (raw Y)))
theorem sandwich {n : ℕ} (p:UN n×UN n) (A M B:ColorMatrix n) :
    hadj p.1 A*bifundamental p M*hadj p.2 B=bifundamental p (A*M*B) := by
  simp only [hadj,bifundamental]
  calc
    _=p.1.val*A*(star p.1.val*p.1.val)*M*(star p.2.val*p.2.val)*B*star p.2.val:=by simp only [mul_assoc]
    _=_:=by simp only [Matrix.UnitaryGroup.star_mul_self,mul_one,mul_assoc]
theorem cut_covariant {n : ℕ} (p:UN n×UN n) (A B:ColorMatrix n) (T:Tensor n) :
    cut (hadj p.1 A) (hadj p.2 B) (onTensor p T)=onTensor p (cut A B T) := by
  funext a b c;apply sandwich
theorem invariant {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) :
    D4VacuumEdgeTorus.Invariant (readout s w i j) := by
  intro p Y
  simp only [readout,D4VacuumSpectralColorTags.left_covariant,D4VacuumSpectralColorTags.right_covariant,
    tag,D4VacuumSpectralColorTags.covariance,D4VacuumBiunitaryHessian.raw_transforms,
    D4VacuumBiunitaryHessian.proj_transforms,cut_covariant,D4VacuumBiunitaryHessian.size_invariant]

theorem cut_smul {n : ℕ} (A B:ColorMatrix n) (T:Tensor n) (t:ℝ) :
    cut A B (t • T)=t • cut A B T := by
  funext a b c;change A*(t • T a b c)*B=t • (A*T a b c*B)
  rw [Matrix.mul_smul,Matrix.smul_mul]
def slopeTensor {n : ℕ} (Y Z:Field n) (t:ℝ):Tensor n:=
  project n (tangent Y Z)+t • project n (tangent Z Y)+t^2 • project n (raw Z)
theorem exact_tensor {n : ℕ} {Y:Field n} (h:normalizedPotential Y=0) (Z:Field n) (t:ℝ) :
    project n (raw (Y+t • Z))=t • slopeTensor Y Z t := by
  rw [D4VacuumMatterVariation.actual_expansion,(D4VacuumMatterVariation.raw_zero Y).mp h,map_zero,zero_add]
  simp only [slopeTensor,smul_add,smul_smul,←pow_two,←pow_succ']
def remainder {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) (Y Z:Field n) (t:ℝ):ℝ:=
  size (cut (tag w i (momentL s (Y+t • Z))) (tag w j (momentR s (Y+t • Z))) (slopeTensor Y Z t))
theorem factor {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) {Y:Field n} (h:normalizedPotential Y=0) (Z:Field n) :
    (fun t:ℝ=>readout s w i j (Y+t • Z))=fun t=>t^2*remainder s w i j Y Z t := by
  funext t;rw [readout,exact_tensor h,cut_smul,D4VacuumMatterVariation.size_smul];rfl

theorem cut_entry {n : ℕ} (i j:Fin n) (T:Tensor n) (a b c:Fin 4) (p q:Fin n) :
    cut (projector i) (projector j) T a b c p q=if p=i then (if q=j then T a b c p q else 0) else 0 := by
  by_cases u:p=i <;> by_cases v:q=j <;>
    simp [cut,projector,Matrix.mul_diagonal,Matrix.diagonal_mul,u,v]
theorem cut_size {n : ℕ} (i j:Fin n) (T:Tensor n) :
    size (cut (projector i) (projector j) T)=∑a,∑b,∑c,Complex.normSq (T a b c i j) := by
  simp [size,hilbertSchmidtSq,cut_entry,apply_ite]
theorem initial_value {n : ℕ} (s:Smear) (v:Fin n→V) (i j:Fin n)
    (sep:Function.Injective (fun i=>level s (v i))) (Z:Field n) :
    remainder s (fun a=>level s (v a)) i j (diagonalField v) Z 0=oneSide v Z i j := by
  simp only [remainder,slopeTensor,zero_pow (by decide : 2≠0),zero_smul,add_zero,
    D4VacuumSpectralColorTags.left_diagonal,D4VacuumSpectralColorTags.right_diagonal,
    D4VacuumSpectralColorTags.projection sep,cut_size,D4VacuumFinitePotential.entry,
    oneSide,D4VacuumFlavorMetric.absSq]

/-- Entrywise smoothness avoids committing to any one of the equivalent
operator norms on finite-color matrices. -/
def SmoothMat {n : ℕ} (H:ℝ→ColorMatrix n) := ∀p q,ContDiff ℝ 2 (fun t=>H t p q)
theorem smooth_mul {n : ℕ} {A B:ℝ→ColorMatrix n} (a:SmoothMat A) (b:SmoothMat B) :
    SmoothMat (fun t=>A t*B t) := by
  intro p q
  have ha (k:Fin n):ContDiff ℝ 2 (fun t=>A t p k):=a p k
  have hb (k:Fin n):ContDiff ℝ 2 (fun t=>B t k q):=b k q
  simp only [Matrix.mul_apply];fun_prop

theorem smooth_interpolant {n : ℕ} (w:Fin n→ℂ) (i:Fin n) {H:ℝ→ColorMatrix n} (h:SmoothMat H) (ls:List (Fin n)) :
    SmoothMat (fun t=>D4VacuumSpectralColorTags.interpolate w i (H t) ls) := by
  induction ls with
  | nil=>intro p q;exact contDiff_const
  | cons j js ih=>
    by_cases e:j=i
    · simpa only [D4VacuumSpectralColorTags.interpolate,if_pos e] using ih
    · simp only [D4VacuumSpectralColorTags.interpolate,if_neg e]
      apply smooth_mul _ ih;intro p q
      have hp:=h p q
      simp only [D4VacuumSpectralColorTags.factor,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul];fun_prop

theorem smooth_tag {n : ℕ} (w:Fin n→ℂ) (i:Fin n) {H:ℝ→ColorMatrix n} (h:SmoothMat H) :
    SmoothMat (fun t=>tag w i (H t)) := smooth_interpolant w i h _

@[local fun_prop] private theorem smooth_complex (f:ℝ→ℝ) (h:ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun t=>(f t:ℂ)) := Complex.ofRealCLM.contDiff.comp h
@[local fun_prop] private theorem smooth_star (f:ℝ→ℂ) (h:ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun t=>star (f t)) := Complex.conjCLE.toContinuousLinearMap.contDiff.comp h
@[local fun_prop] private theorem smooth_real (f:ℝ→ℂ) (h:ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun t=>(f t).re) := Complex.reCLM.contDiff.comp h
@[local fun_prop] private theorem smooth_imag (f:ℝ→ℂ) (h:ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun t=>(f t).im) := Complex.imCLM.contDiff.comp h

theorem smooth_momentL {n : ℕ} (s:Smear) (Y Z:Field n) : SmoothMat (fun t:ℝ=>momentL s (Y+t • Z)) := by
  intro p q
  simp only [momentL,Matrix.sum_apply,Pi.add_apply,Pi.smul_apply,Matrix.smul_apply,Matrix.add_apply,
    Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Complex.real_smul,smul_eq_mul];fun_prop
theorem smooth_momentR {n : ℕ} (s:Smear) (Y Z:Field n) : SmoothMat (fun t:ℝ=>momentR s (Y+t • Z)) := by
  intro p q
  simp only [momentR,Matrix.sum_apply,Pi.add_apply,Pi.smul_apply,Matrix.smul_apply,Matrix.add_apply,
    Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Complex.real_smul,smul_eq_mul];fun_prop
theorem smooth_channel {n : ℕ} (Y Z:Field n) {L R:ℝ→ColorMatrix n} (hl:SmoothMat L) (hr:SmoothMat R) :
    ContDiff ℝ 2 (fun t:ℝ=>size (cut (L t) (R t) (slopeTensor Y Z t))) := by
  have ht (a b c:Fin 4):SmoothMat (fun t:ℝ=>slopeTensor Y Z t a b c):=by
    intro p q;simp only [slopeTensor,Pi.add_apply,Pi.smul_apply,Matrix.smul_apply,Matrix.add_apply,
      Complex.real_smul];fun_prop
  have hm (a b c:Fin 4) (p q:Fin n):ContDiff ℝ 2 (fun t:ℝ=>
      cut (L t) (R t) (slopeTensor Y Z t) a b c p q):=smooth_mul (smooth_mul hl (ht a b c)) hr p q
  unfold size hilbertSchmidtSq;simp only [Complex.normSq_apply];fun_prop

theorem smooth_remainder {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) (Y Z:Field n) :
    ContDiff ℝ 2 (remainder s w i j Y Z) :=
  smooth_channel Y Z (smooth_tag w i (smooth_momentL s Y Z)) (smooth_tag w j (smooth_momentR s Y Z))

theorem resolved_hessian {n : ℕ} (s:Smear) (v:Fin n→V)
    (sep:Function.Injective (fun i=>level s (v i))) (Z:Field n) (i j:Fin n) :
    deriv (deriv (fun t:ℝ=>readout s (fun a=>level s (v a)) i j (diagonalField v+t • Z))) 0=
      2*oneSide v Z i j := by
  rw [factor s (fun a=>level s (v a)) i j (Y:=diagonalField v) (ABJM.diagonal_vacuum v) Z,←initial_value s v i j sep Z]
  exact (D4VacuumActualHessian.second_of_double_root _ (smooth_remainder ..)).2

/-- Both orientations are physically tied. Each of the two source readouts
is a fully invariant single-field observable even for nondiagonal inputs. -/
theorem pair_response {n : ℕ} (s:Smear) (v:Fin n→V)
    (sep:Function.Injective (fun i=>level s (v i))) (Z:Field n) (i j:Fin n) :
    deriv (deriv (fun t:ℝ=>readout s (fun a=>level s (v a)) i j (diagonalField v+t • Z))) 0+
    deriv (deriv (fun t:ℝ=>readout s (fun a=>level s (v a)) j i (diagonalField v+t • Z))) 0=
      2*blockValue (v i) (v j) (block Z i j) := by
  rw [resolved_hessian s v sep,resolved_hessian s v sep,←mul_add,←D4VacuumFinitePotential.both_sides,
    D4VacuumFinitePotential.energy_value]

end AdS4CFT3.D4VacuumGaugeResolvedResponse
#print axioms AdS4CFT3.D4VacuumGaugeResolvedResponse.invariant
#print axioms AdS4CFT3.D4VacuumGaugeResolvedResponse.pair_response
