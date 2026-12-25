import AdS4CFT3.SpinCorrelator
import AdS4CFT3.ScalarDictionary

/-! # Classical EAdS₄ Maxwell field and the transverse boundary current

The Poincaré metric g=(L/z)²δ enters the divergence of √g Fᵘᵛ. In four
bulk dimensions the two inverse metrics exactly cancel √g. We evaluate
this actual PDE in radial gauge on a real Fourier plane wave, keeping its
normal Gauss constraint as well as its three tangential equations. Momentum
k here is angular (cos(k·x)), not the cycles-per-unit Fourier variable.
-/

noncomputable section
namespace AdS4CFT3.Maxwell

open CFT.Spin Filter Real
open scoped Topology

abbrev Field := Fin 3 → ℝ → X → ℝ
abbrev Amplitude := Fin 3 → ℝ → ℝ

/-- Multiplying a covariant two-form component by √g and raising both
    indices in the Poincaré half-space. -/
def flux (L z F : ℝ) := (L/z)^4 * (z/L)^2 * (z/L)^2 * F

lemma flux_eq {L z : ℝ} (hL : 0<L) (hz : 0<z) (F : ℝ) : flux L z F=F := by
  unfold flux; field_simp [hL.ne',hz.ne']

/-- Lower-index curvatures of a potential with A_z=0; no field equation is
    built into these definitions. -/
def radialF (V : Field) (i : Fin 3) (z : ℝ) (x : X) := deriv (fun u => V i u x) z
def tangentialF (V : Field) (i j : Fin 3) (z : ℝ) (x : X) :=
  partialD i (V j z) x - partialD j (V i z) x

def normalResidual (L : ℝ) (V : Field) (z : ℝ) (x : X) :=
  ∑ i, partialD i (fun y => flux L z (-(radialF V i z y))) x
def tangentResidual (L : ℝ) (V : Field) (j : Fin 3) (z : ℝ) (x : X) :=
  deriv (fun u => flux L u (radialF V j u x)) z +
    ∑ i, partialD i (fun y => flux L z (tangentialF V i j z y)) x

def mode (k : X) (A : Amplitude) : Field := fun i z x => A i z*Real.cos (dot k x)

lemma cos_has (k x : X) (m : Fin 3) :
    PartialAt m (fun y => Real.cos (dot k y)) x (-Real.sin (dot k x)*k m) := by
  unfold PartialAt
  simp_rw [dot_shift]
  have h := ((hasDerivAt_const (0:ℝ) (dot k x)).fun_add ((hasDerivAt_id 0).mul_const (k m))).cos
  simpa using h

lemma sin_has (k x : X) (m : Fin 3) :
    PartialAt m (fun y => Real.sin (dot k y)) x (Real.cos (dot k x)*k m) := by
  unfold PartialAt
  simp_rw [dot_shift]
  have h := ((hasDerivAt_const (0:ℝ) (dot k x)).fun_add ((hasDerivAt_id 0).mul_const (k m))).sin
  simpa using h

lemma partial_sin (c : ℝ) (k x : X) (m : Fin 3) :
    partialD m (fun y => c*Real.sin (dot k y)) x = c*(Real.cos (dot k x)*k m) :=
  ((sin_has k x m).const_mul c).deriv

lemma partial_cos (c : ℝ) (k x : X) (m : Fin 3) :
    partialD m (fun y => c*Real.cos (dot k y)) x = c*(-Real.sin (dot k x)*k m) :=
  ((cos_has k x m).const_mul c).deriv

lemma mode_radialF (k : X) (A : Amplitude) (j : Fin 3) {z : ℝ}
    (hA : DifferentiableAt ℝ (A j) z) (x : X) :
    radialF (mode k A) j z x = deriv (A j) z*Real.cos (dot k x) :=
  (hA.hasDerivAt.mul_const _).deriv

lemma mode_tangentialF (k : X) (A : Amplitude) (i j : Fin 3) (z : ℝ) (x : X) :
    tangentialF (mode k A) i j z x = (k j*A i z-k i*A j z)*Real.sin (dot k x) := by
  unfold tangentialF mode
  rw [partial_cos,partial_cos]
  ring

/-- Gauss law is independent of the second-order mode equation. -/
theorem normal_mode {L z : ℝ} (hL : 0<L) (hz : 0<z) (k : X) (A : Amplitude)
    (hA : ∀ i, DifferentiableAt ℝ (A i) z) (x : X) :
    normalResidual L (mode k A) z x = dot k (fun i => deriv (A i) z)*Real.sin (dot k x) := by
  unfold normalResidual dot
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h : (fun y => flux L z (-(radialF (mode k A) i z y))) =
    (fun y => (-deriv (A i) z)*Real.cos (dot k y)) := by
    funext y; rw [flux_eq hL hz,mode_radialF k A i (hA i)]; ring
  rw [h,partial_cos]
  unfold dot; ring

theorem tangent_mode {L z : ℝ} (hL : 0<L) (hz : 0<z) (k : X) (A : Amplitude)
    (hA : ∀ i, Differentiable ℝ (A i)) (j : Fin 3) (hd : DifferentiableAt ℝ (deriv (A j)) z) (x : X) :
    tangentResidual L (mode k A) j z x =
      (deriv (deriv (A j)) z-sqr k*A j z+k j*dot k (fun i => A i z))*Real.cos (dot k x) := by
  have he : (fun u => flux L u (radialF (mode k A) j u x)) =ᶠ[𝓝 z]
      (fun u => deriv (A j) u*Real.cos (dot k x)) := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    rw [flux_eq hL ht,mode_radialF k A j (hA j t)]
  have hrad := he.deriv_eq.trans ((hd.hasDerivAt.mul_const _).deriv)
  unfold tangentResidual
  rw [hrad]
  have hh (i : Fin 3) :
      partialD i (fun y => flux L z (tangentialF (mode k A) i j z y)) x =
        (k i*A i z)*(k j*Real.cos (dot k x)) - (k i*k i)*(A j z*Real.cos (dot k x)) := by
    simp only [flux_eq hL hz,mode_tangentialF]
    rw [partial_sin]
    ring
  simp_rw [hh,Finset.sum_sub_distrib,← Finset.sum_mul]
  change _ + (dot k (fun i => A i z)*_ - sqr k*_) = _
  ring

def Solves (L : ℝ) (V : Field) : Prop :=
  ∀ z, 0<z → ∀ x, normalResidual L V z x=0 ∧ ∀ j, tangentResidual L V j z x=0

def longitudinal (k a : X) (i : Fin 3) := k i*dot k a/sqr k
def transverse (k a : X) (i : Fin 3) := a i-longitudinal k a i

lemma dot_longitudinal {k : X} (hk : k≠0) (a : X) : dot k (longitudinal k a)=dot k a := by
  let α := dot k a/sqr k
  calc
    _ = (∑ i, k i*k i)*α := by
      unfold dot longitudinal; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; dsimp [α,dot]; ring
    _ = _ := by change sqr k*(dot k a/sqr k)=_; field_simp [(sqr_pos hk).ne']

lemma dot_transverse {k : X} (hk : k≠0) (a : X) : dot k (transverse k a)=0 := by
  unfold dot transverse
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (dot_longitudinal hk a).symm

/-- Fixed-source regular mode: the longitudinal part is pure gauge and
    unchanged along z. No boundary condition improperly damps the gauge mode. -/
def regular (k a : X) : Amplitude := fun i z =>
  longitudinal k a i+transverse k a i*Scalar.profile (Scalar.momentumNorm k) z

lemma regular_has (k a : X) (i : Fin 3) (z : ℝ) :
    HasDerivAt (regular k a i)
      (transverse k a i*(-Scalar.momentumNorm k*Scalar.profile (Scalar.momentumNorm k) z)) z := by
  apply ((hasDerivAt_const z (longitudinal k a i)).fun_add
      ((Scalar.profile_hasDerivAt _ _).const_mul (transverse k a i))).congr_deriv
  ring

lemma regular_deriv (k a : X) (i : Fin 3) : deriv (regular k a i) =
    fun z => transverse k a i*(-Scalar.momentumNorm k*Scalar.profile (Scalar.momentumNorm k) z) := by
  funext z; exact (regular_has k a i z).deriv

lemma regular_second_has (k a : X) (i : Fin 3) (z : ℝ) :
    HasDerivAt (deriv (regular k a i))
      (transverse k a i*((Scalar.momentumNorm k)^2*Scalar.profile (Scalar.momentumNorm k) z)) z := by
  rw [regular_deriv]
  apply ((((Scalar.profile_hasDerivAt _ _).const_mul (-Scalar.momentumNorm k)).const_mul
    (transverse k a i))).congr_deriv
  ring

lemma momentum_sq (k : X) : (Scalar.momentumNorm k)^2 = sqr k := by
  rw [Scalar.momentumNorm_sq,sqr_sum,Fin.sum_univ_three]

lemma dot_scale (k a : X) (c : ℝ) : dot k (fun i => a i*c)=dot k a*c := by
  unfold dot; simp_rw [← mul_assoc]; rw [Finset.sum_mul]

lemma dot_add (k a b : X) : dot k (fun i => a i+b i)=dot k a+dot k b := by
  simp [dot,mul_add,Finset.sum_add_distrib]

theorem regular_Maxwell {k : X} (hk : k≠0) (a : X) {L : ℝ} (hL : 0<L) :
    Solves L (mode k (regular k a)) := by
  intro z hz x
  let q := Scalar.momentumNorm k
  have zd : dot k (fun i => deriv (regular k a i) z) = 0 := by
    simp_rw [regular_deriv]
    change dot k (fun i => transverse k a i*(-q*Scalar.profile q z))=0
    rw [dot_scale,dot_transverse hk,zero_mul]
  have zu : dot k (fun i => regular k a i z) = dot k a := by
    change dot k (fun i => longitudinal k a i+transverse k a i*Scalar.profile q z) = _
    rw [dot_add,dot_scale,dot_longitudinal hk,dot_transverse hk,zero_mul,add_zero]
  constructor
  · rw [normal_mode hL hz k _ (fun i => (regular_has k a i z).differentiableAt),zd,zero_mul]
  · intro j
    rw [tangent_mode hL hz k _ (fun i t => (regular_has k a i t).differentiableAt) j
      (regular_second_has k a j z).differentiableAt, (regular_second_has k a j z).deriv,
      zu,momentum_sq,regular]
    have hl : sqr k*longitudinal k a j = k j*dot k a := by
      unfold longitudinal; field_simp [(sqr_pos hk).ne']
    rw [← hl]; ring

theorem source_response (k a : X) (i : Fin 3) :
    regular k a i 0=a i ∧ -deriv (regular k a i) 0=Scalar.momentumNorm k*transverse k a i := by
  simp [regular_deriv,regular,Scalar.profile,transverse,mul_comm]


def projector (k : X) (i j : Fin 3) : ℝ := δ i j-k i*k j/sqr k

theorem transverse_as_matrix (k a : X) (i : Fin 3) :
    transverse k a i = ∑ j, projector k i j*a j := by
  have he (j : Fin 3) : projector k i j*a j =
    δ i j*a j-(k j*a j)*(k i/sqr k) := by unfold projector; ring
  simp_rw [he,Finset.sum_sub_distrib,← Finset.sum_mul]
  simp [transverse,longitudinal,δ,ite_mul,dot]
  ring

theorem pure_gauge_shift {k : X} (hk : k≠0) (a : X) (c : ℝ) (i : Fin 3) :
    transverse k (fun j => a j+k j*c) i = transverse k a i := by
  unfold transverse longitudinal
  rw [dot_add,dot_scale]
  change _ - k i*(dot k a+sqr k*c)/sqr k=_
  field_simp [(sqr_pos hk).ne']
  ring

/-- Extract both radial equations from the spacetime PDE at suitable positions.
    Evaluating only at x=0 would silently erase the normal Gauss constraint. -/
theorem equations_of_Maxwell {k : X} (hk : k≠0) {A : Amplitude} {L : ℝ} (hL : 0<L)
    (hA : ∀ i, Differentiable ℝ (A i)) (hd : ∀ i, Differentiable ℝ (deriv (A i)))
    (h : Solves L (mode k A)) {z : ℝ} (hz : 0<z) :
    dot k (fun i => deriv (A i) z)=0 ∧
    ∀ j, deriv (deriv (A j)) z=sqr k*A j z-k j*dot k (fun i => A i z) := by
  let x : X := fun i => k i*(π/(2*sqr k))
  have hp : dot k x = π/2 := by
    dsimp [x]; rw [dot_scale]
    change sqr k*(π/(2*sqr k))=_
    field_simp [(sqr_pos hk).ne']
  constructor
  · have he := (h z hz x).1
    rw [normal_mode hL hz k A (fun i => hA i z),hp,Real.sin_pi_div_two,mul_one] at he
    exact he
  · intro j
    have he := (h z hz 0).2 j
    rw [tangent_mode hL hz k A hA j (hd j z)] at he
    have hd0 : dot k 0 = 0 := by simp [dot]
    rw [hd0,Real.cos_zero,mul_one] at he
    linarith

lemma gauss_keeps_longitudinal {k : X} {A : Amplitude}
    (hA : ∀ i, Differentiable ℝ (A i)) (hg : ∀ z, 0<z → dot k (fun i => deriv (A i) z)=0)
    {z : ℝ} (hz : 0≤z) : dot k (fun i => A i z) = dot k (fun i => A i 0) := by
  let f := fun t : ℝ => dot k (fun i => A i t)
  have hj (t : ℝ) : HasDerivAt f (dot k (fun i => deriv (A i) t)) t := by
    exact HasDerivAt.fun_sum (fun i _ => (hA i t).hasDerivAt.const_mul (k i))
  rcases hz.eq_or_lt with rfl|hz
  · rfl
  · obtain ⟨t,ht,hv⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hz
      (continuous_iff_continuousAt.mpr fun t => (hj t).continuousAt).continuousOn
      (fun t ht => by simpa only [hg t ht.1] using hj t)
    have he : f z-f 0=0 := (div_eq_zero_iff.mp (by simpa using hv.symm)).resolve_right (by linarith)
    exact sub_eq_zero.mp he

/-- Regularity on the physical (transverse) branch fixes the response of
    *any* C² mode solving the genuine constrained Maxwell equation. No
    boundary constitutive law is assumed; the pure gauge branch is retained. -/
theorem forced_current_response {k : X} (hk : k≠0) {A : Amplitude} {L : ℝ} (hL : 0<L)
    (hA : ∀ i, Differentiable ℝ (A i)) (hd : ∀ i, Differentiable ℝ (deriv (A i)))
    (h : Solves L (mode k A))
    (hreg : ∀ j, Tendsto (fun t => A j t-longitudinal k (fun i => A i 0) j) atTop (𝓝 0)) :
    (∀ j, -deriv (A j) 0 = Scalar.momentumNorm k*∑ i, projector k j i*A i 0) ∧
    (∀ j z, 0 ≤ z → A j z = regular k (fun i => A i 0) j z) := by
  let a := fun i => A i 0
  have hq : 0<Scalar.momentumNorm k := lt_of_le_of_ne (Real.sqrt_nonneg _) (by
    intro hz
    have hh := momentum_sq k
    rw [← hz] at hh
    linarith [sqr_pos hk])
  have he (z : ℝ) (hz : 0<z) := equations_of_Maxwell hk hL hA hd h (z:=z) hz
  have hc (z : ℝ) (hz : 0≤z) := gauss_keeps_longitudinal hA (fun z hz => (he z hz).1) (z:=z) hz
  have hforce (j : Fin 3) :
      deriv (A j) 0 = -Scalar.momentumNorm k*transverse k a j ∧
      ∀ z, 0≤z → A j z = regular k a j z := by
    let u := fun z => A j z-longitudinal k a j
    have ur : deriv u=deriv (A j) := by
      funext z; exact ((hA j z).hasDerivAt.sub_const _).deriv
    have hu : Differentiable ℝ u := (hA j).sub_const _
    have hud : Differentiable ℝ (deriv u) := by rw [ur]; exact hd j
    have huode (z : ℝ) (hz : 0<z) : deriv (deriv u) z = (Scalar.momentumNorm k)^2*u z := by
      rw [ur,(he z hz).2 j,hc z hz.le,momentum_sq]
      dsimp [u,longitudinal,a]
      field_simp [(sqr_pos hk).ne']
    obtain ⟨hder,hprof⟩ := Scalar.regular_response_unique hq hu hud huode (hreg j)
    constructor
    · simpa [ur,u,transverse,a] using hder
    · intro z hz
      have H := hprof z hz
      change A j z-longitudinal k a j = (A j 0-longitudinal k a j)*_ at H
      unfold regular transverse
      change A j z=longitudinal k a j+(A j 0-longitudinal k a j)*_
      linarith
  constructor
  · intro j; rw [← transverse_as_matrix,(hforce j).1]; ring
  · intro j; exact (hforce j).2

end AdS4CFT3.Maxwell
