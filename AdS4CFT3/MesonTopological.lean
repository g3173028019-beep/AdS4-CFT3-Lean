import AdS4CFT3.MesonGaussian
import AdS4CFT3.ProtectedOPE

/-! # Direct free twisted-Cartan correlations and their localization comparison
For ordered points on a real line, explicit position-dependent ABJM bilinears reduce the
finite Gaussian integral to the permanent of the skew sign matrix. No 1d Wick rule is
presupposed. The independent normalized S³ mass jets are imported from the mass integral. -/
namespace AdS4CFT3.MesonTopological
noncomputable section
open MesonGaussian MeasureTheory
open scoped BigOperators ComplexConjugate
def kron {ι κ : Type*} (u : ι → ℂ) (v : κ → ℂ) (p : ι × κ) := u p.1 * v p.2

theorem covariance_kron {ι κ : Type*} [Fintype ι] [Fintype κ] (u v : ι → ℂ) (x y : κ → ℂ) :
    covariance (kron u x) (kron v y) = covariance u v * covariance x y := by
  have he (i : ι) (j : κ) : kron u x (i,j) * conj (kron v y (i,j)) =
      (u i * conj (v i)) * (x j * conj (y j)) := by simp [kron];ring
  simp only [covariance,Fintype.sum_prod_type,he]
  rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum]

theorem covariance_add_l {ι : Type*} [Fintype ι] (u v w : ι → ℂ) :
    covariance (u+v) w = covariance u w + covariance v w := by
  simp [covariance,add_mul,Finset.sum_add_distrib]

theorem covariance_add_r {ι : Type*} [Fintype ι] (u v w : ι → ℂ) :
    covariance u (v+w) = covariance u v + covariance u w := by
  simp [covariance,mul_add,Finset.sum_add_distrib]

def basis {ι : Type*} [DecidableEq ι] (i j : ι) : ℂ := if j=i then 1 else 0

theorem covariance_basis_l {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (v : ι → ℂ) :
    covariance (basis i) v = conj (v i) := by simp [covariance,basis,ite_mul]

theorem covariance_basis_r {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (u : ι → ℂ) :
    covariance u (basis i) = u i := by simp [covariance,basis,apply_ite]

/-- A positive finite-dimensional Gram realization of any prescribed real symmetric
off-diagonal matrix, with no imposed or interpreted coincident variance. -/
def siteRow {ι : Type*} [DecidableEq ι] (K : ι → ι → ℝ) (i : ι) : ι × ι → ℂ :=
  kron (basis i) (fun s => (K i s:ℂ)/2) + kron (fun _ => 1) (basis i)

theorem site_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℝ) (hK : ∀ i j, K i j=K j i) {i j : ι} (hij : i≠j) :
    covariance (siteRow K i) (siteRow K j) = (K i j:ℂ) := by
  simp only [siteRow,covariance_add_l,covariance_add_r,covariance_kron,covariance_basis_l,
    covariance_basis_r,basis,ite_eq_right hij.symm,map_one,zero_mul,mul_zero,one_mul,
    add_zero,zero_add,map_div₀,map_ofNat,Complex.conj_ofReal]
  rw [hK j i];ring

def left (t : ℝ) : Fin 4 → ℂ := ![1,0,(t:ℂ),0]
def right (t : ℝ) : Fin 4 → ℂ := ![-(t:ℂ),0,1,0]

/-- The same neutral flavor-bilinear operator as on the 3d Gaussian lane, with the
Cartan topological polarization Q(t)Q̃(t). Signs choose the plus orientation of the line. -/
def twist (t : ℝ) : ABJM.ColorMatrix 4 := fun i j => left t i * conj (right t j)

theorem pol_covariance (s t : ℝ) : covariance (left s) (right t) = ((s-t:ℝ):ℂ) := by
  simp [covariance,left,right,Fin.sum_univ_four];ring

theorem twist_trace (t : ℝ) : (twist t).trace=0 := by
  change covariance (left t) (right t) = 0
  rw [pol_covariance];simp

theorem field_kron {ι : Type*} [Fintype ι] (u : ι → ℂ) (x : Fin 4 → ℂ) (z : ι × Fin 4 → ℂ) :
    field (kron u x) z = ∑ a, x a * field (flavorRow u a) z := by
  classical
  have h (a : Fin 4) : field (flavorRow u a) z = ∑ i, u i * z (i,a) := by
    simp [field,Fintype.sum_prod_type,flavorRow,ite_mul]
  simp_rw [h,Finset.mul_sum]
  simp only [field,Fintype.sum_prod_type,kron]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro i _;ring

theorem twisted_meson {ι : Type*} [Fintype ι] (u : ι → ℂ) (t : ℝ) (z : ι × Fin 4 → ℂ) :
    meson u (twist t) z = field (kron u (left t)) z * conj (field (kron u (right t)) z) := by
  rw [meson,ABJM.flavorPoly_eval,field_kron,field_kron,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro b _
  change (left t a * conj (right t b)) * (field (flavorRow u a) z * conj (field (flavorRow u b) z)) = _
  rw [map_mul];ring
def scale : ℝ := (4*Real.pi)⁻¹
def lineGreen (s t : ℝ) := (4*Real.pi*|s-t|)⁻¹

theorem lineGreen_symm (s t : ℝ) : lineGreen s t = lineGreen t s := by simp [lineGreen,abs_sub_comm]

def orderSign {ι : Type*} [LinearOrder ι] (i j : ι) : ℤ :=
  if i < j then -1 else if j < i then 1 else 0

theorem kernel_sign (s t : ℝ) :
    lineGreen s t * (s-t) = scale * orderSign s t := by
  rcases lt_trichotomy s t with h|h|h
  · simp only [lineGreen,scale,orderSign,ite_eq_left h,abs_of_neg (sub_neg.mpr h),Int.cast_neg,Int.cast_one]
    field_simp [Real.pi_ne_zero,sub_ne_zero.mpr h.ne]
  · subst t;simp [lineGreen,orderSign]
  · simp only [lineGreen,scale,orderSign,ite_eq_right h.not_gt,ite_eq_left h,abs_of_pos (sub_pos.mpr h),Int.cast_one,mul_one]
    field_simp [Real.pi_ne_zero,sub_ne_zero.mpr h.ne']

def sites {m : ℕ} (t : Fin m → ℝ) := siteRow (fun i j => lineGreen (t i) (t j))

theorem twisted_covariance {m : ℕ} (t : Fin m → ℝ) (ht : StrictMono t) (i j : Fin m) :
    covariance (kron (sites t i) (left (t i))) (kron (sites t j) (right (t j))) =
      (scale:ℂ) * (orderSign i j:ℂ) := by
  rw [covariance_kron,pol_covariance]
  by_cases h : i=j
  · subst j;simp [orderSign]
  · rw [sites,site_covariance _ (fun a b => lineGreen_symm _ _) h,← Complex.ofReal_mul,kernel_sign]
    norm_cast
    simp [orderSign,ht.lt_iff_lt]

def signMoment (m : ℕ) : ℤ := ∑ π : Equiv.Perm (Fin m), ∏ r, orderSign r (π r)

/-- A true probability integral, not a postulated topological correlation function. -/
def orderedMoment {m : ℕ} (t : Fin m → ℝ) : ℂ :=
  ∫ z, ∏ r, meson (sites t r) (twist (t r)) z ∂samples ((Fin m × Fin m) × Fin 4)

theorem ordered_permanent {m : ℕ} (t : Fin m → ℝ) (ht : StrictMono t) :
    orderedMoment t = (scale:ℂ)^m * (signMoment m:ℂ) := by
  unfold orderedMoment
  simp_rw [twisted_meson,Finset.prod_mul_distrib,← map_prod]
  change (∫ z, balance (fun r => kron (sites t r) (left (t r))) (fun r => kron (sites t r) (right (t r))) z
    ∂samples ((Fin m × Fin m) × Fin 4)) = _
  rw [gaussian_wick]
  simp only [twisted_covariance t ht,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,signMoment,Int.cast_sum,Int.cast_prod,Finset.mul_sum]

theorem sign_two : signMoment 2 = -1 := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1400000 in
theorem sign_four : signMoment 4 = 5 := by decide

theorem ordered_ratio (s : Fin 2 → ℝ) (hs : StrictMono s) (t : Fin 4 → ℝ) (ht : StrictMono t) :
    orderedMoment t / (orderedMoment s)^2 = 5 := by
  rw [ordered_permanent s hs,ordered_permanent t ht,sign_two,sign_four]
  have h : (scale:ℂ)≠0 := by exact_mod_cast (by unfold scale;positivity : scale≠0)
  push_cast;field_simp [h]
/-- The ordered positions really lie on a straight line in the original flat 3-space. -/
def axis (t : ℝ) : E3 := PiLp.single 2 (0:Fin 3) t

theorem green_on_axis (s t : ℝ) : green (axis s) (axis t) = lineGreen s t := by
  simp only [green,axis,← PiLp.single_sub,PiLp.norm_single,Real.norm_eq_abs,lineGreen]

open MassGas.Two MassGas.Protected
def massRatio (f : ℝ → ℝ) := iteratedDeriv 4 f 0 / (iteratedDeriv 2 f 0)^2

lemma ratio_of_jet {f : ℝ → ℝ} {a b : ℝ} (h : EvenJet4 f a b) :
    massRatio f = b/a^2 := by
  have h₂:= h.ev 2 (by decide);have h₄:=h.ev 4 (by decide)
  change iteratedDeriv 2 f 0 = a at h₂;change iteratedDeriv 4 f 0 = b at h₄
  rw [massRatio,h₂,h₄]

/-- Absolute calibration, not only equality of the dimensionless ratio. -/
theorem gaussian_localized_normalization (s : Fin 2 → ℝ) (hs : StrictMono s)
    (t : Fin 4 → ℝ) (ht : StrictMono t) :
    ((iteratedDeriv 2 freeFactor 0:ℝ):ℂ) = ((2*Real.pi^2:ℝ):ℂ)^2 * orderedMoment s ∧
    ((iteratedDeriv 4 freeFactor 0:ℝ):ℂ) = ((2*Real.pi^2:ℝ):ℂ)^4 * orderedMoment t := by
  have h₂ := free_jet.ev 2 (by decide);have h₄:=free_jet.ev 4 (by decide)
  change iteratedDeriv 2 freeFactor 0 = -Real.pi^2/4 at h₂
  change iteratedDeriv 4 freeFactor 0 = 5*Real.pi^4/16 at h₄
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [h₂,h₄,ordered_permanent _ hs,ordered_permanent _ ht,sign_two,sign_four]
  unfold scale;push_cast;constructor <;> field_simp [hp] <;> ring

/-- The direct free Gaussian projection and the independently evaluated rank-one
mass partition have identical normalized fourth correlation, for any ordered points. -/
theorem gaussian_localized_ratio (s : Fin 2 → ℝ) (hs : StrictMono s)
    (t : Fin 4 → ℝ) (ht : StrictMono t) :
    orderedMoment t/(orderedMoment s)^2 = (massRatio (fun m => RankOneMass.Z 1 0 m / RankOneMass.Z 1 0 0):ℂ) := by
  simp_rw [freeFactor_rank_one];rw [ordered_ratio _ hs _ ht,ratio_of_jet free_jet]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast;field_simp [hp] <;> ring

/-- Actual rank-two mass-integral ratios, without any SCFT Ward premise. -/
theorem interacting_mass_ratios :
    massRatio (MassGas.normPartition 1 2)=921/245 ∧
    massRatio (MassGas.normPartition 2 2)=18/5 ∧ massRatio stripped=21/5 := by
  rw [ratio_of_jet k1_jet,ratio_of_jet k2_jet,ratio_of_jet stripped_jet]
  constructor
  · field_simp [Real.pi_ne_zero] <;> ring
  · constructor <;> field_simp [Real.pi_ne_zero] <;> ring

/-- Only this interpretation of the rank-two function as an ordered SCFT four-point
component uses the external integrated supersymmetric Ward relation. -/
theorem ward_diagonal {f : ℝ → ℝ} {s b c : ℝ} (H : Bridge f s b c) (h₂ : iteratedDeriv 2 f 0 ≠ 0) :
    tensor s b c 0 0 0 0 = massRatio f := by
  rw [massRatio,H.four,mul_div_cancel_right₀ _ (pow_ne_zero 2 h₂)]


end
end AdS4CFT3.MesonTopological
#print axioms AdS4CFT3.MesonTopological.gaussian_localized_normalization
#print axioms AdS4CFT3.MesonTopological.interacting_mass_ratios

