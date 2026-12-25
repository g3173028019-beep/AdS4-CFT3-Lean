import AdS4CFT3.TwistedABJMActualPrincipalPairedSineChamber
import AdS4CFT3.TwistedABJMActualPrincipalBranchInjectivity
import AdS4CFT3.TwistedABJMActualFourChiralAdmittance
/-! # Actual center angle margin certifies the entire strict log ball

The precise principal physical pair-angle strip was identified
by four intersecting angular inequalities. If every center pair
has distance α>0 from both ends, α≤π/2, the original four-letter
sine margin is sin α and hence the compact divisor lower bound
is (sin α)/2. Every log-ball perturbation of sup radius h moves
pair angles by at most 2h; if 2h<α it remains inside the true
strict convex strip. These are finite physical center-only
conditions for the new fixed-integer additive Newton proof,
without any paired ansatz or a regularity postulate over the ball.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set
variable {N:ℕ}

theorem actual_principal_edge_strip_interval(θ:Fin 4→ℝ)(s:ℂ):
    actualPrincipalEdgeStrip θ s↔actualPrincipalPairedLower θ<s.im∧s.im<actualPrincipalPairedUpper θ:=by
  unfold actualPrincipalEdgeStrip actualPrincipalPairedLower actualPrincipalPairedUpper
  simp only [max_lt_iff,lt_min_iff]
  constructor
  · rintro ⟨⟨A0,B0⟩,⟨A1,B1⟩,⟨A2,B2⟩,A3,B3⟩
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨⟨L0,L1⟩,L2,L3⟩,⟨U0,U1⟩,U2,U3⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def actualPrincipalCenterAngleMargin(θ:Fin 4→ℝ)(l:CoeffPoint N)(α:ℝ):Prop:=
  ∀i j,actualPrincipalPairedLower θ+α≤(actualPrincipalPairDifference l i j).im∧
    (actualPrincipalPairDifference l i j).im≤actualPrincipalPairedUpper θ-α

theorem actual_principal_center_margin_strip(θ:Fin 4→ℝ)(l:CoeffPoint N)
    {α:ℝ}(α0:0<α)(H:actualPrincipalCenterAngleMargin θ l α):
    actualPrincipalCartanStrip θ l:=by
  intro i j
  rw [actual_principal_edge_strip_interval]
  exact ⟨by linarith [(H i j).1],by linarith [(H i j).2]⟩

theorem actual_principal_pair_imag_distance(l w:CoeffPoint N){h:ℝ}
    (H:‖w-l‖≤h)(i j:Fin N):
    |(actualPrincipalPairDifference w i j).im-(actualPrincipalPairDifference l i j).im|≤2*h:=by
  have U:‖w (.inr j)-l (.inr j)‖≤h:=(norm_le_pi_norm (w-l) (.inr j)).trans H
  have L:‖w (.inl i)-l (.inl i)‖≤h:=(norm_le_pi_norm (w-l) (.inl i)).trans H
  have E:actualPrincipalPairDifference w i j-actualPrincipalPairDifference l i j=
      (w (.inr j)-l (.inr j))-(w (.inl i)-l (.inl i)):=by
    unfold actualPrincipalPairDifference;ring
  rw [←Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (by rw [E];exact (norm_sub_le _ _).trans (by linarith [U,L]))

theorem actual_principal_center_margin_ball(θ:Fin 4→ℝ)(l:CoeffPoint N)
    {α h:ℝ}(H:actualPrincipalCenterAngleMargin θ l α)(G:2*h<α):
    ∀w∈closedBall l h,actualPrincipalCartanStrip θ w:=by
  intro w hw i j
  have D:‖w-l‖≤h:=by rw [←dist_eq_norm];exact hw
  have E:=abs_le.mp (actual_principal_pair_imag_distance l w D i j)
  rw [actual_principal_edge_strip_interval]
  exact ⟨by linarith [E.1,(H i j).1],by linarith [E.2,(H i j).2]⟩

theorem actual_principal_center_sine_margin(θ:Fin 4→ℝ)(l:CoeffPoint N)
    {α:ℝ}(α0:0<α)(α2:α≤Real.pi/2)(H:actualPrincipalCenterAngleMargin θ l α):
    ∀i j,actualFourSinOrientedMargin (actualPhysicalAngleFugacity θ)
      (actualLogChartRatio l (.inl i) (.inr j)) (Real.sin α):=by
  intro i j
  let s:=actualPrincipalPairDifference l i j
  have S:=actual_principal_center_margin_strip θ l α0 H i j
  have Signs:=actual_principal_edge_sign_strict θ s S
  have Ch:=actual_principal_paired_uniform_margin θ α0 α2 s.im (H i j).1 (H i j).2
  have R:actualLogChartRatio l (.inl i) (.inr j)=Complex.exp s:=rfl
  rw [R]
  constructor
  · unfold actualOrientedChiralSigns
    simp_rw [←actual_principal_log_letter_normalized]
    exact ⟨Signs.1.le,Signs.2.1.le,Signs.2.2.1.le,Signs.2.2.2.le⟩
  · intro a
    rw [Complex.norm_exp,←actual_principal_log_letter_normalized,actual_principal_log_letter_imaginary,abs_mul,
      abs_of_pos (Real.exp_pos _),mul_comm (Real.sin α)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    fin_cases a
    · change Real.sin α≤|Real.sin (s.im-θ 0)|
      have L:=Ch.1
      exact (show Real.sin α≤ -Real.sin (s.im-θ 0) by linarith).trans (neg_le_abs _)
    · change Real.sin α≤|Real.sin (s.im-θ 1)|
      exact (show Real.sin α≤ -Real.sin (s.im-θ 1) by linarith [Ch.2.1]).trans (neg_le_abs _)
    · exact Ch.2.2.1.trans (le_abs_self _)
    · exact Ch.2.2.2.trans (le_abs_self _)

theorem actual_principal_sine_margin_compact_clearance(Y:Flavors)(l:CoeffPoint N)
    {σ D:ℝ}(σ0:0<σ)(B:D≤σ/2)
    (H:∀i j,actualFourSinOrientedMargin Y (actualLogChartRatio l (.inl i) (.inr j)) σ):
    actualCompactRadialClearance Y l D:=by
  intro i j I U a
  let r:=actualLogChartRatio l (.inl i) (.inr j)
  have N:1/2<‖r‖:=I
  have E:=mul_le_mul_of_nonneg_left N.le σ0.le
  calc
    D≤σ/2:=B
    _≤σ*‖r‖:=by linarith
    _≤|(normalizedLetter Y r a).im|:=(H i j).2 a
    _=|(1-normalizedLetter Y r a).im|:=by simp [Complex.sub_im]
    _≤_:=Complex.abs_im_le_norm _

theorem actual_principal_center_margin_compact_clearance(θ:Fin 4→ℝ)(l:CoeffPoint N)
    {α D:ℝ}(α0:0<α)(α2:α≤Real.pi/2)(H:actualPrincipalCenterAngleMargin θ l α)
    (B:D≤Real.sin α/2):
    actualCompactRadialClearance (actualPhysicalAngleFugacity θ) l D:=
  actual_principal_sine_margin_compact_clearance _ _
    (Real.sin_pos_of_pos_of_lt_pi α0 (by linarith [Real.pi_pos])) B
    (actual_principal_center_sine_margin θ l α0 α2 H)

#print axioms actual_principal_center_margin_ball
#print axioms actual_principal_center_margin_compact_clearance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
