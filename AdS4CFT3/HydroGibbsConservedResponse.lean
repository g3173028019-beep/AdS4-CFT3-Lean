import AdS4CFT3.HydroGibbsZeroFrequencyAtom

/-!
# A conserved operator can have static fluctuations and zero retarded response

Perturbing H by a *commuting* source gives an ordinary finite exponential
family. We distinguish its actual thermodynamic derivative from a retarded
commutator at zero momentum. For every nonconstant diagonal observable the
former is positive, while the latter vanishes at every positive imaginary
frequency. Degenerate energy levels cause no difficulty.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.Planar.Hydro.Spectral.FiniteGaps

variable {ι : Type*} [Fintype ι]

/-- Finite unnormalised expectation for a source t with arbitrary
reference log weights L and real source vertex F. -/
def numerator (L F A : ι → ℝ) (t : ℝ) := ∑ i, Real.exp (L i+t*F i)*A i
def normalizer (L F : ι → ℝ) (t : ℝ) := ∑ i, Real.exp (L i+t*F i)
def mean (L F A : ι → ℝ) (t : ℝ) := numerator L F A t/normalizer L F t

def covariance (L F A B : ι → ℝ) (t : ℝ) :=
  mean L F (fun i => A i*B i) t - mean L F A t*mean L F B t

theorem normalizer_pos [Nonempty ι] (L F : ι → ℝ) (t : ℝ) :
    0<normalizer L F t :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

omit [Fintype ι] in
private theorem tiltD (L F : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun x => Real.exp (L i+x*F i)) (Real.exp (L i+t*F i)*F i) t := by
  have D := (((hasDerivAt_id' t).mul_const (F i)).const_add (L i)).exp
  simpa using D

theorem numerator_derivative (L F A : ι → ℝ) (t : ℝ) :
    HasDerivAt (numerator L F A) (numerator L F (fun i => A i*F i) t) t := by
  apply HasDerivAt.fun_sum
  intro i _
  apply ((tiltD L F i t).mul_const (A i)).congr_deriv
  ring

theorem normalizer_derivative (L F : ι → ℝ) (t : ℝ) :
    HasDerivAt (normalizer L F) (numerator L F F t) t := by
  apply HasDerivAt.fun_sum
  intro i _; exact tiltD L F i t

/-- Differentiation of a finite thermal mean, proved by differentiating
its numerator and normalization independently. -/
theorem mean_response [Nonempty ι] (L F A : ι → ℝ) (t : ℝ) :
    HasDerivAt (mean L F A) (covariance L F A F t) t := by
  have Z := (normalizer_pos L F t).ne'
  apply ((numerator_derivative L F A t).fun_div (normalizer_derivative L F t) Z).congr_deriv
  unfold covariance mean; field_simp [Z]

theorem massieu_first [Nonempty ι] (L F : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun x => Real.log (normalizer L F x)) (mean L F F t) t :=
  (normalizer_derivative L F t).log (normalizer_pos L F t).ne'

theorem massieu_second [Nonempty ι] (L F : ι → ℝ) (t : ℝ) :
    deriv (deriv (fun x => Real.log (normalizer L F x))) t = covariance L F F F t := by
  rw [show deriv (fun x => Real.log (normalizer L F x))=mean L F F from
    funext fun x => (massieu_first L F x).deriv]
  exact (mean_response L F F t).deriv

def probability (L F : ι → ℝ) (t : ℝ) (i : ι) :=
  Real.exp (L i+t*F i)/normalizer L F t

theorem probability_positive [Nonempty ι] (L F : ι → ℝ) (t : ℝ) (i : ι) :
    0<probability L F t i := div_pos (Real.exp_pos _) (normalizer_pos L F t)

theorem total_probability [Nonempty ι] (L F : ι → ℝ) (t : ℝ) :
    ∑ i, probability L F t i=1 := by
  unfold probability; rw [←Finset.sum_div]
  exact div_self (normalizer_pos L F t).ne'

theorem mean_sum (L F A : ι → ℝ) (t : ℝ) :
    mean L F A t=∑ i, probability L F t i*A i := by
  unfold mean numerator probability; rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _; ring

theorem centered_covariance [Nonempty ι] (L F A B : ι → ℝ) (t : ℝ) :
    covariance L F A B t=∑ i, probability L F t i*
      ((A i-mean L F A t)*(B i-mean L F B t)) := by
  let a := mean L F A t
  let b := mean L F B t
  let p := probability L F t
  have part (i : ι) : p i*((A i-a)*(B i-b)) =
      p i*(A i*B i)-(p i*A i)*b-(p i*B i)*a+p i*(a*b) := by ring
  change mean L F (fun i => A i*B i) t - a*b = ∑ i, p i*((A i-a)*(B i-b))
  simp_rw [part]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul]
  have Z : ∑ i, p i=1 := total_probability L F t
  have x : ∑ i, p i*A i=a := (mean_sum L F A t).symm
  have y : ∑ i, p i*B i=b := (mean_sum L F B t).symm
  rw [Z,x,y,mean_sum]
  ring

theorem variance_positive [Nonempty ι] (L F A : ι → ℝ) (t : ℝ)
    (varies : ∃ i j, A i≠A j) : 0<covariance L F A A t := by
  rw [centered_covariance]
  obtain ⟨i,j,ne⟩ := varies
  have non : ∃ k, A k≠mean L F A t := by
    by_contra! h
    exact ne ((h i).trans (h j).symm)
  obtain ⟨k,hk⟩ := non
  apply Finset.sum_pos'
  · intro l _
    exact mul_nonneg (probability_positive L F t l).le (mul_self_nonneg _)
  · exact ⟨k,Finset.mem_univ _,mul_pos (probability_positive L F t k)
      (mul_self_pos.mpr (sub_ne_zero.mpr hk))⟩

def energyLog (β : ℝ) (E : ι → ℝ) (i : ι) := -β*E i

theorem canonical_probability (β : ℝ) (E F : ι → ℝ) (i : ι) :
    probability (energyLog β E) F 0 i=population β E i := by
  simp [probability,energyLog,normalizer,population,Gibbs.partition]

/-- Center the operator before forming squared matrix elements; a constant
shift of every level cannot create a connected susceptibility. -/
def centeredDiagonal (β : ℝ) (E A : ι → ℝ) (i j : ι) : ℝ := by
  classical
  exact if i=j then (A i-mean (energyLog β E) A A 0)^2 else 0

theorem centered_atom [Nonempty ι] (β : ℝ) (E A : ι → ℝ) :
    Gibbs.intensity β E (centeredDiagonal β E A) 0 =
      covariance (energyLog β E) A A A 0 := by
  classical
  rw [←zeroAtom_eq,centered_covariance]; unfold zeroAtom
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single i]
  · simp [centeredDiagonal,canonical_probability,pow_two]
  · intro j _ ji
    by_cases g : E j-E i=0 <;> simp [g,centeredDiagonal,Ne.symm ji]
  · simp

/-- Canonical perturbation H(f)=H−f A. The static susceptibility is
the actual f derivative of the expectation, not a susceptibility named
after the desired relation. -/
def thermodynamicCurve (β : ℝ) (E A : ι → ℝ) (f : ℝ) : ℝ :=
  mean (energyLog β E) A A (β*f)

theorem conserved_fluctuation_contrast [Nonempty ι] {β : ℝ} (bp : 0<β)
    (E A : ι → ℝ) (varies : ∃ i j, A i≠A j) :
    deriv (thermodynamicCurve β E A) 0 = euclideanStatic β E (centeredDiagonal β E A) ∧
    0 < deriv (thermodynamicCurve β E A) 0 ∧
    ∀ η, regulated β E (centeredDiagonal β E A) η=0 := by
  classical
  have off (i j : ι) (g : E j-E i≠0) : centeredDiagonal β E A i j=0 := by
    have ne : i≠j := by rintro rfl; simp at g
    simp [centeredDiagonal,ne]
  obtain ⟨_,eu,re⟩ := conserved_static bp E _ off
  rw [centered_atom] at eu
  have l : HasDerivAt (fun f : ℝ => β*f) β 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul β
  have d := (mean_response (energyLog β E) A A (β*0)).comp 0 l
  have e : deriv (thermodynamicCurve β E A) 0 = β*covariance (energyLog β E) A A A 0 := by
    change deriv (fun x : ℝ => mean (energyLog β E) A A (β*x)) 0=_
    simpa only [Function.comp_def,mul_zero,mul_comm] using d.deriv
  rw [e,eu]
  exact ⟨rfl,mul_pos bp (variance_positive _ _ _ _ varies),re⟩

end AdS4CFT3.Planar.Hydro.Spectral.FiniteGaps
