import AdS4CFT3.ThermalHairStaticResponse
import AdS4CFT3.ThermalHairMorseIndex

/-!
# Exact driven static scalar response and its on-shell cost

With external mixed source j=κα−β, a single regular reference fixes
the entire static Green function at the boundary: α=j/(κ−κ*).
We distinguish existence (an explicit horizon-regular mode), uniqueness
on the exterior, and the independent variational minimum over the
whole finite-energy trial class. At κ=κ* the inverse does not exist.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qBFDrivenFactor (κ j : ℝ) (z : QBFTrace) := j/qBFRobinDrive κ z

def qBFDrivenField (κ j : ℝ) (z : QBFTrace) (f : ℝ → ℝ) (r : ℝ) := qBFDrivenFactor κ j z*f r

def qBFDrivenTrace (κ j : ℝ) (z : QBFTrace) := z.smul (qBFDrivenFactor κ j z)

lemma qBFDrivenFactor_normalizes {κ : ℝ} {z : QBFTrace} (S : z.source≠0)
    (K : κ≠z.response/z.source) (j : ℝ) :
    qBFRobinDrive κ (qBFDrivenTrace κ j z)=j := by
  have n : qBFRobinDrive κ z≠0 := by rw [qBFRobinDrive_factor S]; exact mul_ne_zero (sub_ne_zero.mpr K) S
  rw [qBFDrivenTrace,qBFRobinDrive_rescale,qBFDrivenFactor]; exact div_mul_cancel₀ j n

lemma qBFDrivenTrace_source {κ : ℝ} {z : QBFTrace} (S : z.source≠0) (j : ℝ) :
    (qBFDrivenTrace κ j z).source=j/(κ-z.response/z.source) := by
  unfold qBFDrivenTrace QBFTrace.smul qBFDrivenFactor
  rw [qBFRobinDrive_factor S]; field_simp [S]

/-- For κ≠κ*, every driven, regular static field is this explicit
multiple of the unit reference on the entire exterior; the statement
does not identify arbitrary unphysical extensions behind R. -/
theorem bf_static_driven_unique {R μ κ : ℝ} {D F U f : ℝ→ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (N : ∀ r, R<r → qBFJacobiPrincipal D F r≠0)
    (K : κ≠z.response/z.source) (j : ℝ) :
    QBFRegularStatic R μ D F U (qBFDrivenField κ j z f) (qBFDrivenTrace κ j z) ∧
    qBFRobinDrive κ (qBFDrivenTrace κ j z)=j ∧
    ∀ (v : ℝ→ℝ) (w : QBFTrace), QBFRegularStatic R μ D F U v w → qBFRobinDrive κ w=j →
      (∀ r, R<r → v r=qBFDrivenField κ j z f r) ∧ w=qBFDrivenTrace κ j z := by
  refine ⟨A.regular.rescale _,qBFDrivenFactor_normalizes A.source K j,?_⟩
  intro v w V h
  obtain ⟨c,C,H⟩ := bf_regular_static_line A V N
  have n : qBFRobinDrive κ z≠0 := by rw [qBFRobinDrive_factor A.source]; exact mul_ne_zero (sub_ne_zero.mpr K) A.source
  have e : c=qBFDrivenFactor κ j z := (eq_div_iff n).mpr (by simpa only [H,qBFRobinDrive_rescale] using h)
  exact ⟨fun r p => by rw [C r p,e]; rfl,by rw [H,e]; rfl⟩

/-- Completion of the square in the physical BF source coefficient:
this is the exact correction to the quadratic functional at fixed
mixed external source, not an expansion in j. -/
lemma bf_source_square_completion {d : ℝ} (D : d≠0) (j α : ℝ) :
    d*α^2-2*j*α+j^2/d=d*(α-j/d)^2 := by field_simp [D]; ring

theorem bf_driven_variational_bound {ι : Type*} {l : Filter ι} [NeBot l]
    {R μ κ α β E j : ℝ} {D F U f v : ℝ→ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (K : z.response/z.source<κ)
    (V : QBFQuadraticTrial R μ v α β) {lo hi : ι→ℝ}
    (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop)
    (Q : Tendsto (fun i => qBFRadialForm μ κ α D F U v (lo i) (hi i)) l (𝓝 E)) :
    -(j^2/(κ-z.response/z.source))≤E-2*j*α := by
  let d := κ-z.response/z.source
  have d0 : 0<d := sub_pos.mpr K
  have B := bf_sharp_robin_lower_bound A V L H Q
  have e := bf_source_square_completion d0.ne' j α
  change d*α^2≤E at B
  change -(j^2/d)≤E-2*j*α
  linarith [mul_nonneg d0.le (sq_nonneg (α-j/d))]

/-- The true regular driven mode attains the preceding lower bound;
the unshifted quadratic energy is positive and equals j times the
induced source coefficient. -/
theorem bf_driven_attains {ι : Type*} {l : Filter ι}
    {R μ κ j : ℝ} {D F U f : ℝ→ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (K : z.response/z.source<κ)
    {lo hi : ι→ℝ} (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop) :
    let v := qBFDrivenField κ j z f
    let α := (qBFDrivenTrace κ j z).source
    Tendsto (fun i => qBFRadialForm μ κ α D F U v (lo i) (hi i)) l (𝓝 (j^2/(κ-z.response/z.source))) ∧
    Tendsto (fun i => qBFRadialForm μ κ α D F U v (lo i) (hi i)-2*j*α) l
      (𝓝 (-(j^2/(κ-z.response/z.source)))) := by
  have T := bf_reference_line_energy (κ:=κ) (c:=qBFDrivenFactor κ j z) A L H
  have S := qBFDrivenTrace_source (κ:=κ) A.source j
  have n := (sub_pos.mpr K).ne'
  change qBFDrivenFactor κ j z*z.source=j/(κ-z.response/z.source) at S
  rw [S] at T
  have e : (κ-z.response/z.source)*(j/(κ-z.response/z.source))^2=j^2/(κ-z.response/z.source) := by field_simp [n]
  rw [e] at T
  dsimp only; rw [qBFDrivenTrace_source A.source]
  refine ⟨T,?_⟩
  have E := T.sub_const (2*j*(j/(κ-z.response/z.source)))
  have W : j^2/(κ-z.response/z.source)-2*j*(j/(κ-z.response/z.source))= -(j^2/(κ-z.response/z.source)) := by ring
  rw [W] at E; exact E

#print axioms bf_static_driven_unique
#print axioms bf_driven_variational_bound
#print axioms bf_driven_attains
end
end AdS4CFT3.Scalar.Thermal
