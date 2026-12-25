import AdS4CFT3.Dictionary
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Special conformal Ward operator on scalar contact diagrams
Nonexceptional Euclidean D=3 momenta, boundary scalar dimension 2.
Translations are eliminated by taking N−1 independent momenta; the last
magnitude is that of their sum. We differentiate the actual momentum
amplitudes along rays and use mixed directional derivatives. -/

namespace AdS4CFT3.ContactWard
open MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section

abbrev Vec := Fin 3 → ℝ

def dot (x y : Vec) : ℝ := x 0*y 0+x 1*y 1+x 2*y 2
def mag (x : Vec) : ℝ := Real.sqrt (dot x x)
def along (x h : Vec) (t : ℝ) : Vec := fun i => x i+t*h i

theorem mag_physical (x : Vec) : mag x = Scalar.momentumNorm x := by
  simp [mag,dot,Scalar.momentumNorm,pow_two]

@[simp] theorem along_zero (x h : Vec) : along x h 0 = x := by funext i; simp [along]
private theorem dot_symm (x y : Vec) : dot x y = dot y x := by unfold dot; ring
private theorem mag_sq (x : Vec) : (mag x)^2 = dot x x := by
  rw [mag_physical, Scalar.momentumNorm_sq]; unfold dot; ring

def normSlope (x h : Vec) : ℝ := dot x h / mag x

def normHess (x h k : Vec) : ℝ := (dot h k - normSlope x h * normSlope x k) / mag x

private theorem dot_along_hasDeriv (x h k : Vec) (t : ℝ) :
    HasDerivAt (fun s => dot (along x h s) k) (dot h k) t := by
  have hi (i : Fin 3) : HasDerivAt (fun s => x i+s*h i) (h i) t := by
    simpa using ((hasDerivAt_id t).mul_const (h i)).const_add (x i)
  simpa [dot,along,Pi.add_def] using
    (((hi 0).mul_const (k 0)).add ((hi 1).mul_const (k 1))).add ((hi 2).mul_const (k 2))

private theorem mag_along_hasDeriv (x h : Vec) (t : ℝ) (hx : 0 < mag (along x h t)) :
    HasDerivAt (fun s => mag (along x h s)) (normSlope (along x h t) h) t := by
  have hi (i : Fin 3) : HasDerivAt (fun s => x i+s*h i) (h i) t := by
    simpa using ((hasDerivAt_id t).mul_const (h i)).const_add (x i)
  have hs : HasDerivAt (fun s => dot (along x h s) (along x h s)) (2*dot (along x h t) h) t := by
    have ha := (((hi 0).mul (hi 0)).add ((hi 1).mul (hi 1))).add ((hi 2).mul (hi 2))
    change HasDerivAt (fun s => (x 0+s*h 0)*(x 0+s*h 0)+(x 1+s*h 1)*(x 1+s*h 1)+(x 2+s*h 2)*(x 2+s*h 2)) _ t
    apply ha.congr_deriv
    dsimp [along,dot]; ring
  have hn : dot (along x h t) (along x h t) ≠ 0 := mag_sq _ ▸ pow_ne_zero _ hx.ne'
  have hh := hs.sqrt hn
  apply hh.congr_deriv
  change (2*dot (along x h t) h)/(2*mag (along x h t)) = dot (along x h t) h/mag (along x h t)
  field_simp

private theorem mag_path_cont (x h : Vec) : Continuous (fun t => mag (along x h t)) := by
  unfold mag dot along
  fun_prop

private theorem normSlope_hasDeriv (x h k : Vec) (hx : 0 < mag x) :
    HasDerivAt (fun t => normSlope (along x h t) k) (normHess x h k) 0 := by
  have hr := mag_along_hasDeriv x h 0 (by simpa using hx)
  have hd := (dot_along_hasDeriv x h k 0).div hr (show mag (along x h 0) ≠ 0 by simpa using hx.ne')
  apply hd.congr_deriv
  simp only [along_zero]
  unfold normHess normSlope
  field_simp [hx.ne']

def Epath (rest : ℝ) (x P h : Vec) (t : ℝ) : ℝ :=
  rest + mag (along x h t) + mag (along P h t)

def D1 (f : ℝ → ℝ) (rest : ℝ) (x P k : Vec) : ℝ :=
  deriv (fun t => f (Epath rest x P k t)) 0

def D2 (f : ℝ → ℝ) (rest : ℝ) (x P h k : Vec) : ℝ :=
  deriv (fun t => D1 f rest (along x h t) (along P h t) k) 0

@[simp] private theorem Epath_zero (r : ℝ) (x P h : Vec) : Epath r x P h 0 = r+mag x+mag P := by
  simp [Epath]

private theorem Epath_jet (r : ℝ) (x P h : Vec) (hx : 0 < mag x) (hP : 0 < mag P) :
    HasDerivAt (Epath r x P h) (normSlope x h+normSlope P h) 0 := by
  change HasDerivAt (fun t => Epath r x P h t) _ 0
  have a := (mag_along_hasDeriv x h 0 (by simpa using hx)).const_add r
  have b := mag_along_hasDeriv P h 0 (by simpa using hP)
  simpa only [along_zero, Epath, Pi.add_def] using a.add b

theorem first_actual {f : ℝ → ℝ} (r : ℝ) (x P k : Vec)
    (hx : 0 < mag x) (hP : 0 < mag P) (hf : DifferentiableAt ℝ f (r+mag x+mag P)) :
    D1 f r x P k = deriv f (r+mag x+mag P)*(normSlope x k+normSlope P k) := by
  have h : HasDerivAt f (deriv f (r+mag x+mag P)) (Epath r x P k 0) := by simpa only [Epath_zero] using hf.hasDerivAt
  exact (h.comp 0 (Epath_jet r x P k hx hP)).deriv

/-- Chain rule for the true mixed directional derivative. No radial-symmetry
axiom or formal differentiation rule is inserted into the special Ward operator. -/
theorem second_actual {f : ℝ → ℝ} (r : ℝ) (x P h k : Vec)
    (hx : 0 < mag x) (hP : 0 < mag P) (hE : 0 < r+mag x+mag P)
    (hf : ∀ E : ℝ, 0 < E → DifferentiableAt ℝ f E)
    (hf2 : DifferentiableAt ℝ (deriv f) (r+mag x+mag P)) :
    D2 f r x P h k = deriv (deriv f) (r+mag x+mag P)*(normSlope x h+normSlope P h)*
      (normSlope x k+normSlope P k)+deriv f (r+mag x+mag P)*(normHess x h k+normHess P h k) := by
  let E := Epath r x P h
  have hcX := mag_path_cont x h
  have hcP := mag_path_cont P h
  have hcE : Continuous E := (continuous_const.add hcX).add hcP
  have hEp : 0 < E 0 := by simpa only [E,Epath_zero] using hE
  have hXp : 0 < mag (along x h 0) := by simpa using hx
  have hPp : 0 < mag (along P h 0) := by simpa using hP
  have heq : (fun t => D1 f r (along x h t) (along P h t) k) =ᶠ[𝓝 0]
      fun t => deriv f (E t)*(normSlope (along x h t) k+normSlope (along P h t) k) := by
    filter_upwards [hcX.continuousAt.tendsto.eventually (Ioi_mem_nhds hXp),
      hcP.continuousAt.tendsto.eventually (Ioi_mem_nhds hPp), hcE.continuousAt.tendsto.eventually (Ioi_mem_nhds hEp)] with t htX htP htE
    exact first_actual _ _ _ _ htX htP (hf _ htE)
  have h₁ : HasDerivAt (deriv f) (deriv (deriv f) (r+mag x+mag P)) (E 0) := by
    simpa [E] using hf2.hasDerivAt
  have h₂ := h₁.comp 0 (Epath_jet r x P h hx hP)
  have h₃ := (normSlope_hasDeriv x h k hx).add (normSlope_hasDeriv P h k hP)
  unfold D2
  rw [heq.deriv_eq]
  simpa [E,Function.comp_def, Pi.mul_def, Pi.add_def] using (h₂.mul h₃).deriv

/-- Unrolled Cartesian trace in exactly three Euclidean dimensions. -/
def trace3 (g : Fin 3 → ℝ) : ℝ := g 0+g 1+g 2
def axis (j : Fin 3) : Vec := fun i => if i=j then 1 else 0

private theorem dot_axis (x : Vec) (j : Fin 3) : dot x (axis j) = x j := by
  fin_cases j <;> simp [dot,axis]
private theorem axis_unit (j : Fin 3) : dot (axis j) (axis j) = 1 := by simp [dot_axis,axis]

private theorem normSlope_trace_sq (x : Vec) (hx : 0 < mag x) :
    trace3 (fun j => (normSlope x (axis j))^2) = 1 := by
  simp only [trace3,normSlope,dot_axis,div_pow,←add_div]
  apply (div_eq_one_iff_eq (pow_ne_zero _ hx.ne')).2
  rw [mag_sq]
  unfold dot
  ring

private theorem normSlope_trace_cross (x P : Vec) :
    trace3 (fun j => normSlope x (axis j)*normSlope P (axis j)) = dot x P/(mag x*mag P) := by
  simp only [trace3,normSlope,dot_axis,div_mul_div_comm,←add_div]
  rfl

private theorem trace_hess (x : Vec) (hx : 0 < mag x) :
    trace3 (fun j => normHess x (axis j) (axis j)) = 2/mag x := by
  have h := normSlope_trace_sq x hx
  unfold trace3 at h
  simp only [trace3,normHess,axis_unit,←add_div,←sq]
  congr 1
  linarith

private theorem trace_pair_sq (x P : Vec) (hx : 0 < mag x) (hP : 0 < mag P) :
    trace3 (fun j => (normSlope x (axis j)+normSlope P (axis j))^2) =
      2+2*dot x P/(mag x*mag P) := by
  calc
    _ = trace3 (fun j => (normSlope x (axis j))^2) +
      2*trace3 (fun j => normSlope x (axis j)*normSlope P (axis j)) +
      trace3 (fun j => (normSlope P (axis j))^2) := by unfold trace3; ring
    _ = _ := by rw [normSlope_trace_sq x hx,normSlope_trace_sq P hP,normSlope_trace_cross]; ring

private theorem normSlope_self (x : Vec) (hx : 0 < mag x) : normSlope x x = mag x := by
  unfold normSlope; rw [← mag_sq]; field_simp

/-- One leg's scalar special-conformal generator in d=3 and Δ=2,
contracted with an arbitrary Cartesian vector v. R includes all unchanged
external energy magnitudes. The last momentum magnitude is dependent. -/
def specialLeg (f : ℝ → ℝ) (r : ℝ) (x P v : Vec) : ℝ :=
  -2*D1 f r x P v + dot x v*trace3 (fun j => D2 f r x P (axis j) (axis j))
    -2*D2 f r x P x v

private theorem leg_reduction {f : ℝ → ℝ} (r : ℝ) (x P v : Vec)
    (hx : 0 < mag x) (hP : 0 < mag P) (hE : 0 < r+mag x+mag P)
    (hf : ∀ E : ℝ, 0 < E → DifferentiableAt ℝ f E)
    (hf2 : DifferentiableAt ℝ (deriv f) (r+mag x+mag P)) :
    specialLeg f r x P v =
      (-2*normSlope P v)*((mag x+normSlope P x)*deriv (deriv f) (r+mag x+mag P)
      +(1-normSlope P x/mag P)*deriv f (r+mag x+mag P)) := by
  let E := r+mag x+mag P
  let F := deriv f E
  let G := deriv (deriv f) E
  have ht : trace3 (fun j => D2 f r x P (axis j) (axis j)) =
      G*(2+2*dot x P/(mag x*mag P)) + F*(2/mag x+2/mag P) := by
    simp_rw [second_actual r x P _ _ hx hP hE hf hf2]
    calc
      _ = G*trace3 (fun j => (normSlope x (axis j)+normSlope P (axis j))^2)
          +F*(trace3 (fun j => normHess x (axis j) (axis j)) +
              trace3 (fun j => normHess P (axis j) (axis j))) := by
        dsimp only [G,F,E,trace3]; ring
      _ = _ := by rw [trace_pair_sq x P hx hP, trace_hess x hx, trace_hess P hP]
  unfold specialLeg
  rw [ht,first_actual r x P v hx hP (hf _ hE),second_actual r x P x v hx hP hE hf hf2,
    normSlope_self x hx]
  have hxx : normHess x x v = 0 := by
    unfold normHess
    rw [normSlope_self x hx]; unfold normSlope; field_simp; ring
  rw [hxx,zero_add]
  change -2*(F*(normSlope x v+normSlope P v))+
    dot x v*(G*(2+2*dot x P/(mag x*mag P))+F*(2/mag x+2/mag P)) -
    2*(G*(mag x+normSlope P x)*(normSlope x v+normSlope P v)+F*normHess P x v)
    = (-2*normSlope P v)*((mag x+normSlope P x)*G+(1-normSlope P x/mag P)*F)
  unfold normSlope normHess
  simp only [normSlope, dot_symm P x]
  field_simp [hx.ne', hP.ne']
  ring

def sumIndependent {n : ℕ} (p : Fin n → Vec) : Vec := fun j => ∑ i, p i j

def energy {n : ℕ} (p : Fin n → Vec) : ℝ := (∑ i, mag (p i))+mag (sumIndependent p)

def rest {n : ℕ} (p : Fin n → Vec) (i : Fin n) : ℝ := (∑ j, mag (p j))-mag (p i)

/-- Momentum-space special-conformal Ward operator after stripping overall
momentum-conserving delta and eliminating the final momentum. -/
def specialWard {n : ℕ} (f : ℝ → ℝ) (p : Fin n → Vec) (v : Vec) : ℝ :=
  ∑ i, specialLeg f (rest p i) (p i) (sumIndependent p) v

private theorem sumDot_slope {n : ℕ} (p : Fin n → Vec) (hP : 0 < mag (sumIndependent p)) :
    ∑ i, normSlope (sumIndependent p) (p i) = mag (sumIndependent p) := by
  let P := sumIndependent p
  have hd : ∑ i, dot P (p i) = dot P P := by
    change ∑ i, dot P (p i) = dot P (sumIndependent p)
    simp only [dot,sumIndependent,Finset.mul_sum,Finset.sum_add_distrib]
  change ∑ i, dot P (p i)/mag P = mag P
  rw [←Finset.sum_div,hd,←mag_sq]
  field_simp [show mag P ≠ 0 from hP.ne']

/-- For n independent external momenta (n+1 total insertions), every term
from the actual gradients/Hessians combines into a single ODE in E. -/
theorem specialWard_reduction {n : ℕ} {f : ℝ → ℝ} (p : Fin n → Vec) (v : Vec)
    (hp : ∀ i, 0 < mag (p i)) (hP : 0 < mag (sumIndependent p))
    (hf : ∀ E : ℝ, 0 < E → DifferentiableAt ℝ f E)
    (hf2 : DifferentiableAt ℝ (deriv f) (energy p)) :
    specialWard f p v = (-2*normSlope (sumIndependent p) v) *
      (energy p*deriv (deriv f) (energy p)+((n:ℝ)-1)*deriv f (energy p)) := by
  let P := sumIndependent p
  let Q := mag P
  let F := deriv f (energy p)
  let G := deriv (deriv f) (energy p)
  have hz (i : Fin n) : rest p i + mag (p i)+mag P = energy p := by unfold rest energy; dsimp [P]; ring
  have hem : 0 < energy p := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hp i).le) hP
  have hs : ∑ i, normSlope P (p i) = Q := sumDot_slope p hP
  have hQ : Q ≠ 0 := hP.ne'
  have hleg (i : Fin n) : specialLeg f (rest p i) (p i) P v =
      (-2*normSlope P v)*((mag (p i)+normSlope P (p i))*G + (1-normSlope P (p i)/Q)*F) := by
    have h := leg_reduction (rest p i) (p i) P v (hp i) hP (by rw [hz]; exact hem) hf (by rw [hz]; exact hf2)
    simpa only [hz,G,F,Q] using h
  unfold specialWard
  change (∑ i, specialLeg f (rest p i) (p i) P v) = _
  simp_rw [hleg]
  rw [←Finset.mul_sum, Finset.sum_add_distrib, ←Finset.sum_mul, ←Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hs, div_self hQ]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rfl

/-- Positive energy on nonexceptional external kinematics. -/
theorem energy_pos {n : ℕ} (p : Fin n → Vec) (hp : ∀ i, 0 < mag (p i))
    (hP : 0 < mag (sumIndependent p)) : 0 < energy p :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hp i).le) hP

/-- Recover the ODE from all three generator components; it suffices to
contract with the nonzero final momentum. -/
theorem specialWard_iff_ode {n : ℕ} {f : ℝ → ℝ} (p : Fin n → Vec)
    (hp : ∀ i, 0 < mag (p i)) (hP : 0 < mag (sumIndependent p))
    (hf : ∀ E : ℝ, 0 < E → DifferentiableAt ℝ f E)
    (hf2 : DifferentiableAt ℝ (deriv f) (energy p)) :
    (∀ v, specialWard f p v = 0) ↔
      energy p*deriv (deriv f) (energy p)+((n:ℝ)-1)*deriv f (energy p)=0 := by
  constructor
  · intro h
    have h1 := h (sumIndependent p)
    rw [specialWard_reduction p _ hp hP hf hf2,normSlope_self _ hP] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hP.ne')
  · intro h v
    rw [specialWard_reduction p v hp hP hf hf2,h,mul_zero]

/-- Real power answer for the nonresonant contact family. -/
def powerShape (C s x : ℝ) : ℝ := C * x ^ s

private theorem power_first (C s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerShape C s) (C*(s*x^(s-1))) x :=
  (Real.hasDerivAt_rpow_const (x:=x) (p:=s) (Or.inl hx.ne')).const_mul C

private theorem power_second (C s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (powerShape C s)) (C*(s*((s-1)*x^((s-1)-1)))) x := by
  have h := ((Real.hasDerivAt_rpow_const (x:=x) (p:=s-1) (Or.inl hx.ne')).const_mul s).const_mul C
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact (power_first C s ht).deriv

/-- All total-energy powers in the physical contact series are annihilated
by the special conformal generator, N=n+1. -/
theorem power_specialWard {n : ℕ} (p : Fin n → Vec) (C : ℝ) (v : Vec)
    (hp : ∀ i, 0 < mag (p i)) (hP : 0 < mag (sumIndependent p)) :
    specialWard (powerShape C (2-(n:ℝ))) p v = 0 := by
  let s : ℝ := 2-(n:ℝ)
  let E := energy p
  have hE : 0<E := energy_pos p hp hP
  have hd := power_second C s hE
  change specialWard (powerShape C s) p v = 0
  rw [specialWard_reduction p v hp hP (fun x hx => (power_first C s hx).differentiableAt) hd.differentiableAt]
  change (-2*normSlope (sumIndependent p) v)*(E*deriv (deriv (powerShape C s)) E+
    ((n:ℝ)-1)*deriv (powerShape C s) E)=0
  rw [hd.deriv,(power_first C s hE).deriv,Real.rpow_sub_one hE.ne' (s-1)]
  dsimp only [s]
  field_simp [hE.ne']
  ring

/-- External norm list of the momentum-conserving diagram. -/
def extEnergies {n : ℕ} (p : Fin n → Vec) : Fin (n+1) → ℝ :=
  Fin.cons (mag (sumIndependent p)) fun i => mag (p i)

@[simp] theorem ext_total {n : ℕ} (p : Fin n → Vec) :
    Dictionary.totalEnergy (extEnergies p) = energy p := by
  simp [Dictionary.totalEnergy,extEnergies,Fin.sum_univ_succ,energy,add_comm]

/-- The functions that obey the Ward identity are precisely these bulk
radial integrals, not auxiliary normalization conventions. -/
theorem contact_conformal {k : ℕ} (p : Fin (k+3) → Vec)
    (hp : ∀ i, 0 < mag (p i)) (hP : 0 < mag (sumIndependent p)) :
    (∫ z in Ioi (0:ℝ), Dictionary.contactDensity (extEnergies p) z) =
      powerShape (k.factorial:ℝ) (2-((k+3:ℕ):ℝ)) (energy p) ∧
    ∀ v, specialWard (powerShape (k.factorial:ℝ) (2-((k+3:ℕ):ℝ))) p v=0 := by
  constructor
  · have hE := energy_pos p hp hP
    rw [Dictionary.contact_nleg (k:=k) (extEnergies p) (by rwa [ext_total]), ext_total]
    unfold powerShape
    have he : (2:ℝ)-((k+3:ℕ):ℝ) = -((k+1:ℕ):ℝ) := by push_cast; ring
    rw [he,Real.rpow_neg hE.le,Real.rpow_natCast,div_eq_mul_inv]
  · exact fun v => power_specialWard p _ v hp hP

/-- Subtracted cubic shape; μ is fixed while differentiating external data. -/
def logShape (μ x : ℝ) : ℝ := Real.log μ - Real.log x

private theorem log_first (μ : ℝ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (logShape μ) (-x⁻¹) x := by
  change HasDerivAt (fun t => Real.log μ - Real.log t) (-x⁻¹) x
  simpa only [Pi.sub_def,zero_sub] using (hasDerivAt_const x (Real.log μ)).sub (Real.hasDerivAt_log hx.ne')

private theorem log_second (μ : ℝ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (deriv (logShape μ)) ((x^2)⁻¹) x := by
  have h : HasDerivAt (fun t : ℝ => -t⁻¹) ((x^2)⁻¹) x := by
    simpa only [Pi.neg_def,neg_neg] using (hasDerivAt_inv hx.ne').neg
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact (log_first μ ht).deriv

theorem cubic_specialWard (p : Fin 2 → Vec) (μ : ℝ) (v : Vec)
    (hp : ∀ i, 0 < mag (p i)) (hP : 0 < mag (sumIndependent p)) :
    specialWard (logShape μ) p v=0 := by
  have hE := energy_pos p hp hP
  rw [specialWard_reduction p v hp hP (fun x hx => (log_first μ hx).differentiableAt)
    (log_second μ hE).differentiableAt, (log_second μ hE).deriv, (log_first μ hE).deriv]
  apply mul_eq_zero_of_right
  push_cast
  field_simp [hE.ne']
  ring

/-- The cutoff difference of *actual* cubic AdS integrals obeys special
conformal symmetry, while momentum rescaling has additive anomaly −log λ. -/
theorem cubic_contact_conformal (p : Fin 2 → Vec) (r : Fin 3 → ℝ)
    (hp : ∀ i, 0 < mag (p i)) (hP : 0 < mag (sumIndependent p))
    (hr : 0 < Dictionary.totalEnergy r) :
    let μ := Dictionary.totalEnergy r
    Tendsto (fun e : ℝ × ℝ => ∫ z in e.1..e.2,
      Dictionary.contactDensity (extEnergies p) z-Dictionary.contactDensity r z)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (logShape μ (energy p))) ∧
    (∀ v, specialWard (logShape μ) p v=0) ∧
    (∀ l : ℝ, 0<l → logShape μ (l * energy p) = logShape μ (energy p)-Real.log l) := by
  dsimp only
  have hE := energy_pos p hp hP
  refine ⟨?_, fun v => cubic_specialWard p _ v hp hP, ?_⟩
  · have h := Dictionary.cubic_contact_difference (extEnergies p) r (by rwa [ext_total]) hr
    rwa [ext_total,Real.log_div hr.ne' hE.ne'] at h
  · intro l hl
    unfold logShape
    rw [Real.log_mul hl.ne' hE.ne']
    ring
/-- Vanishing of the stripped special conformal operators at every
nonexceptional external momentum tuple. Restricted to total-energy shapes,
not arbitrary functions of the momenta. -/
def OnShellWard (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ (p : Fin n → Vec), (∀ i, 0 < mag (p i)) →
    0 < mag (sumIndependent p) → ∀ v, specialWard f p v = 0

private def xAxis (a : ℝ) : Vec := fun j => if j=0 then a else 0

private theorem mag_xAxis {a : ℝ} (ha : 0 ≤ a) : mag (xAxis a)=a := by
  simp [mag,dot,xAxis,←sq,Real.sqrt_sq ha]

/-- Every E>0 is attained by nonexceptional momentum-conserving
configurations: n parallel equal positive incoming momenta and one
balancing outgoing one. The Ward test has no gap in its energy range. -/
theorem positive_energy_realized {n : ℕ} (hn : 0<n) {E : ℝ} (hE : 0<E) :
    ∃ p : Fin n → Vec, (∀ i, 0<mag (p i)) ∧ 0<mag (sumIndependent p) ∧ energy p=E := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  let a := E/(2*(n:ℝ))
  have ha : 0<a := div_pos hE (by positivity)
  let p : Fin n → Vec := fun _ => xAxis a
  have hP : sumIndependent p = xAxis ((n:ℝ)*a) := by
    funext j
    by_cases hj : j=0 <;> simp [sumIndependent,p,xAxis,hj]
  have hs : mag (sumIndependent p)=(n:ℝ)*a := by
    rw [hP,mag_xAxis (mul_pos hn' ha).le]
  have hi (i : Fin n) : mag (p i)=a := mag_xAxis ha.le
  refine ⟨p,fun i => (hi i).symm ▸ ha,hs.symm ▸ mul_pos hn' ha,?_⟩
  unfold energy
  simp only [hi,hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [a]; field_simp [hn'.ne']; ring

/-- Full characterization of the scalar generator on the positive-energy
ray. Necessity is obtained from actual external tuples at every E>0. -/
theorem onShellWard_iff {n : ℕ} (hn : 0<n) {f : ℝ → ℝ}
    (hf : ∀ x, 0<x → DifferentiableAt ℝ f x)
    (hf2 : ∀ x, 0<x → DifferentiableAt ℝ (deriv f) x) :
    OnShellWard n f ↔ ∀ x, 0<x →
      x*deriv (deriv f) x+((n:ℝ)-1)*deriv f x=0 := by
  constructor
  · intro hw x hx
    obtain ⟨p,hp,hP,hE⟩ := positive_energy_realized hn hx
    have h := (specialWard_iff_ode p hp hP hf (hf2 _ (energy_pos p hp hP))).1 (hw p hp hP)
    rwa [hE] at h
  · intro h p hp hP
    exact (specialWard_iff_ode p hp hP hf (hf2 _ (energy_pos p hp hP))).2 (h _ (energy_pos p hp hP))

/-- First integral of the positive-ray Euler equation: xᵃ f′ is constant.
This is proved using differentiability, not a choice of integration
constants or an assumed ODE solution. -/
private theorem ode_first_integral {a : ℝ} {f : ℝ → ℝ}
    (hf2 : ∀ x, 0<x → DifferentiableAt ℝ (deriv f) x)
    (hode : ∀ x, 0<x → x*deriv (deriv f) x+a*deriv f x=0) :
    ∃ C, ∀ x, 0<x → deriv f x=C*x^(-a) := by
  let g : ℝ → ℝ := fun x => x^a*deriv f x
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt g 0 x := by
    have h := (Real.hasDerivAt_rpow_const (x:=x) (p:=a) (Or.inl hx.ne')).mul (hf2 x hx).hasDerivAt
    apply h.congr_deriv
    calc
      (a*x^(a-1))*deriv f x+x^a*deriv (deriv f) x =
        (x^a/x)*(x*deriv (deriv f) x+a*deriv f x) := by
          rw [Real.rpow_sub_one hx.ne']; field_simp; ring
      _ = 0 := by rw [hode x hx,mul_zero]
  obtain ⟨C,hC⟩ := (show IsOpen (Ioi (0:ℝ)) from isOpen_Ioi).exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (f:=g) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv)
  refine ⟨C,fun x hx => ?_⟩
  have hc := hC x hx
  change x^a*deriv f x=C at hc
  rw [Real.rpow_neg hx.le,←hc]
  field_simp [(Real.rpow_pos_of_pos hx a).ne']

/-- Converse Ward classification: away from the cubic resonance the
*only* twice differentiable total-energy dependence allowed by special
conformal symmetry is a constant plus a power E^(3−N), N=n+1. This is
local to nonexceptional momenta and does not assert uniqueness outside
the total-energy ansatz. -/
theorem classify_nonresonant {n : ℕ} (hn : 0<n) (hne : n≠2) {f : ℝ → ℝ}
    (hf : ∀ x, 0<x → DifferentiableAt ℝ f x)
    (hf2 : ∀ x, 0<x → DifferentiableAt ℝ (deriv f) x)
    (hw : OnShellWard n f) :
    ∃ A B : ℝ, ∀ x, 0<x → f x=A+B*x^(2-(n:ℝ)) := by
  let a : ℝ := (n:ℝ)-1
  have hnae : (n:ℝ)≠2 := by exact_mod_cast hne
  have h1 : 1-a≠0 := by dsimp [a]; intro h; apply hnae; linarith
  have hode := (onShellWard_iff hn hf hf2).1 hw
  obtain ⟨C,hC⟩ := ode_first_integral (a:=a) hf2 hode
  let B := C/(1-a)
  let g := powerShape B (1-a)
  have hg (x : ℝ) (hx : 0<x) : HasDerivAt g (C*x^(-a)) x := by
    apply (Real.hasDerivAt_rpow_const (x:=x) (p:=1-a) (Or.inl hx.ne') |>.const_mul B).congr_deriv
    dsimp only [B]; rw [show (1-a)-1=-a by ring]
    field_simp
  obtain ⟨A,hA⟩ := (show IsOpen (Ioi (0:ℝ)) from isOpen_Ioi).exists_eq_add_of_deriv_eq isPreconnected_Ioi
    (f:=f) (g:=g) (fun x hx => (hf x hx).differentiableWithinAt)
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hC x hx).trans (hg x hx).deriv.symm)
  refine ⟨A,B,fun x hx => ?_⟩
  have ha := hA (show x∈Ioi (0:ℝ) from hx)
  change f x=B*x^(1-a)+A at ha
  rw [ha,add_comm,show 1-a=2-(n:ℝ) by dsimp [a]; ring]

/-- At the cubic resonance the allowed nonconstant dependence changes
from a power to a logarithm, with its additive contact ambiguity. -/
theorem classify_cubic {f : ℝ → ℝ}
    (hf : ∀ x, 0<x → DifferentiableAt ℝ f x)
    (hf2 : ∀ x, 0<x → DifferentiableAt ℝ (deriv f) x)
    (hw : OnShellWard 2 f) :
    ∃ A B : ℝ, ∀ x, 0<x → f x=A+B*Real.log x := by
  have hode := (onShellWard_iff (n:=2) (by decide) hf hf2).1 hw
  obtain ⟨B,hB⟩ := ode_first_integral (a:=1) hf2 (by norm_num at hode ⊢; exact hode)
  let g : ℝ → ℝ := fun x => B*Real.log x
  have hg (x : ℝ) (hx : 0<x) : HasDerivAt g (B*x^(-(1:ℝ))) x := by
    rw [Real.rpow_neg_one]
    exact (Real.hasDerivAt_log hx.ne').const_mul B
  obtain ⟨A,hA⟩ := (show IsOpen (Ioi (0:ℝ)) from isOpen_Ioi).exists_eq_add_of_deriv_eq isPreconnected_Ioi
    (f:=f) (g:=g) (fun x hx => (hf x hx).differentiableWithinAt)
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hB x hx).trans (hg x hx).deriv.symm)
  exact ⟨A,B,fun x hx => (hA (show x∈Ioi (0:ℝ) from hx)).trans (add_comm _ _)⟩
#print axioms contact_conformal
#print axioms cubic_contact_conformal
#print axioms classify_nonresonant
#print axioms classify_cubic
end
end AdS4CFT3.ContactWard

