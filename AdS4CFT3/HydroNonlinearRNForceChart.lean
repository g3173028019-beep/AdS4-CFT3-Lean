import AdS4CFT3.HydroDensityGrandCanonicalDetector

/-!
# Exact finite-amplitude force chart of the charged AdS₄ plasma

The bulk temperature/chemical potential relations are inverted with no
linearization. The chart covers every real α=βμ and positive β; the
opposite root of the horizon quadratic is not a second physical saddle.
All subsequent cumulants differentiate this single pre-existing RN
thermodynamic potential, not an ansatz fitted to the linear response.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Grand RN Charge

def scale : ℝ := 4*Real.pi
def disc (α : ℝ) := Real.sqrt (scale^2+3*α^2)
def scaledRadius (α : ℝ) := (scale+disc α)/6
def chartRadius (β α : ℝ) := scaledRadius α/β
def chartCharge (α : ℝ) := α/(2*scaledRadius α)

theorem scale_pos : 0<scale := by unfold scale; positivity

theorem disc_pos (α : ℝ) : 0<disc α := by
  unfold disc; have p:=scale_pos; positivity

theorem square_disc (α : ℝ) : disc α^2=scale^2+3*α^2 := by
  unfold disc; exact Real.sq_sqrt (by positivity)

theorem radius_positive (α : ℝ) : 0<scaledRadius α := by
  unfold scaledRadius; have :=scale_pos; have :=disc_pos α; positivity

theorem horizon_quad (α : ℝ) :
    3*scaledRadius α^2-scale*scaledRadius α=α^2/4 := by
  unfold scaledRadius
  linear_combination (norm:=ring) (square_disc α)/12

theorem horizon_gap (α : ℝ) : (3-(chartCharge α)^2)*scaledRadius α=scale := by
  unfold chartCharge; have H:=(horizon_quad α)
  field_simp [(radius_positive α).ne']
  linear_combination (norm:=ring) 4*H

theorem admissible_chart (α : ℝ) : (chartCharge α)^2<3 := by
  have h:=horizon_gap α
  have p:0<(3-(chartCharge α)^2)*scaledRadius α := h.symm ▸ scale_pos
  exact sub_pos.mp ((mul_pos_iff_of_pos_right (radius_positive α)).mp p)

theorem force_at_chart {β : ℝ} (bp : 0<β) (α : ℝ) :
    βforce (chartCharge α) (chartRadius β α)=β ∧
    αforce (chartCharge α) (chartRadius β α)=α := by
  have d:scaledRadius α≠0 := (radius_positive _).ne'
  have hz:3-(chartCharge α)^2≠0 := (sub_pos.mpr (admissible_chart α)).ne'
  have t:horizonTemp (chartCharge α) (chartRadius β α)=1/β := by
    unfold horizonTemp chartRadius
    change (scaledRadius α/β)*(3-(chartCharge α)^2)/scale=1/β
    field_simp [bp.ne',scale_pos.ne']
    simpa only [mul_comm] using horizon_gap α
  have b:βforce (chartCharge α) (chartRadius β α)=β := by simp [βforce,t]
  refine ⟨b,?_⟩
  unfold αforce; rw [b]; unfold Thermo.chemical chartCharge chartRadius
  field_simp [bp.ne',d]

/-- The positive root is unique even at the neutral point, where
the competing solution of the quadratic has zero radius. -/
theorem unique_scaled_radius {α R : ℝ} (rp : 0<R)
    (eq : 3*R^2-scale*R=α^2/4) : R=scaledRadius α := by
  have h:=horizon_quad α
  have D:0<3*(R+scaledRadius α)-scale := by
    have rr:=radius_positive α
    have l:scale≤3*scaledRadius α := by
      by_contra! n
      have j:=mul_neg_of_neg_of_pos (sub_neg.mpr n) rr
      nlinarith only [sq_nonneg α,h,j]
    linarith
  have z:(R-scaledRadius α)*(3*(R+scaledRadius α)-scale)=0 := by
    linear_combination (norm:=ring) eq-h
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right D.ne')

theorem inverse_at_horizon {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) :
    let β:=βforce Q r; let α:=αforce Q r
    0<β ∧ chartCharge α=Q ∧ chartRadius β α=r := by
  let β:=βforce Q r; let α:=αforce Q r
  have bp:0<β := one_div_pos.mpr (Grand.temperature_positive rp hot)
  have hot':3-Q^2≠0 := (sub_pos.mpr hot).ne'
  have g:(3-Q^2)*(β*r)=scale := by
    unfold β βforce horizonTemp scale; field_simp [rp.ne',hot',Real.pi_ne_zero]
  have e:α=2*Q*(β*r) := by unfold α αforce β Thermo.chemical; ring
  have h:β*r=scaledRadius α := by
    apply unique_scaled_radius (mul_pos bp rp)
    rw [e,←g]; ring
  dsimp only; change 0<β ∧ chartCharge α=Q ∧ chartRadius β α=r
  refine ⟨bp,?_,?_⟩
  · unfold chartCharge; rw [←h,e]; field_simp [bp.ne',rp.ne']
  · unfold chartRadius; rw [←h]; field_simp [bp.ne']

def reducedMassieu (α : ℝ) := (scale^3+disc α^3)/54+scale*α^2/12

theorem reduced_eos (α : ℝ) :
    reducedMassieu α=(scaledRadius α)^3+α^2*scaledRadius α/4 := by
  unfold reducedMassieu scaledRadius
  linear_combination (norm:=ring) (disc α-scale)*(square_disc α)/72

theorem force_massieu {β : ℝ} (bp : 0<β) (α : ℝ) :
    Grand.massieu (chartCharge α) (chartRadius β α)=reducedMassieu α/β^2 := by
  unfold Grand.massieu; rw [(force_at_chart bp α).1,reduced_eos]
  unfold RN.pressure chartCharge chartRadius
  field_simp [bp.ne',(radius_positive α).ne']; ring

theorem force_density {β : ℝ} (bp : 0<β) (α : ℝ) :
    RN.numberDensity (chartCharge α) (chartRadius β α)=α*scaledRadius α/β^2 := by
  unfold RN.numberDensity chartCharge chartRadius
  field_simp [bp.ne',(radius_positive α).ne']

theorem force_energy {β : ℝ} (bp : 0<β) (α : ℝ) :
    Grand.energy (chartCharge α) (chartRadius β α)=2*reducedMassieu α/β^3 := by
  have m:=force_massieu bp α
  unfold Grand.massieu at m; rw [(force_at_chart bp α).1] at m
  unfold Grand.energy; field_simp [bp.ne'] at m ⊢; nlinarith only [m]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
