import AdS4CFT3.TwistedABJMActualPairedMeshCandidate
/-! # Physical unwrapped paired-angle interval and its margin

For standard positive chemical angles 0<Δ_a<π, the actual
lower normalized phases are t−Δ_0,t−Δ_1 and the upper phases
t+Δ_2,t+Δ_3. Requiring the former to lie in [−π,0] and the latter
in [0,π] gives the precise intersection interval
 L=max(Δ₀−π,Δ₁−π,−Δ₂,−Δ₃),
 U=min(Δ₀,Δ₁,π−Δ₂,π−Δ₃).
It contains zero strictly. With distance η>0 from both ends,
η≤π/2, all four actual oriented sine margins are at least sin η.
Thus the inverse-free admittance criterion uses an actual known
principal angular chamber, not a postulated abstract sign cone.
Approaching its wall can shrink η and does not yield a uniform
large-rank residual estimate without further analysis.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex

def actualPrincipalPairedLower(θ:Fin 4→ℝ):ℝ:=
  max (max (θ 0-Real.pi) (θ 1-Real.pi)) (max (-θ 2) (-θ 3))

def actualPrincipalPairedUpper(θ:Fin 4→ℝ):ℝ:=
  min (min (θ 0) (θ 1)) (min (Real.pi-θ 2) (Real.pi-θ 3))

theorem actual_principal_paired_strictly_contains_zero(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi):
    actualPrincipalPairedLower θ<0∧0<actualPrincipalPairedUpper θ:=by
  unfold actualPrincipalPairedLower actualPrincipalPairedUpper
  exact ⟨max_lt (max_lt (sub_neg.mpr (P 0).2) (sub_neg.mpr (P 1).2))
      (max_lt (neg_neg_of_pos (P 2).1) (neg_neg_of_pos (P 3).1)),
    lt_min (lt_min (P 0).1 (P 1).1) (lt_min (sub_pos.mpr (P 2).2) (sub_pos.mpr (P 3).2))⟩

theorem actual_principal_paired_interval_iff(θ:Fin 4→ℝ)(t:ℝ):
    actualPrincipalPairedLower θ≤t∧t≤actualPrincipalPairedUpper θ↔
      (-Real.pi≤t-θ 0∧t-θ 0≤0)∧(-Real.pi≤t-θ 1∧t-θ 1≤0)∧
      (0≤t+θ 2∧t+θ 2≤Real.pi)∧(0≤t+θ 3∧t+θ 3≤Real.pi):=by
  unfold actualPrincipalPairedLower actualPrincipalPairedUpper
  simp only [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨⟨L0,L1⟩,L2,L3⟩,⟨U0,U1⟩,U2,U3⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨L0,U0⟩,⟨L1,U1⟩,⟨L2,U2⟩,L3,U3⟩
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem actual_sin_margin_on_pi_interval{η a:ℝ}(η0:0≤η)(η2:η≤Real.pi/2)
    (L:η≤a)(U:a≤Real.pi-η):Real.sin η≤Real.sin a:=by
  by_cases A:a≤Real.pi/2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) A L
  · rw [←Real.sin_pi_sub a]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

theorem actual_principal_paired_uniform_margin(θ:Fin 4→ℝ){η:ℝ}(η0:0<η)(η2:η≤Real.pi/2):
    actualUniformPairedAngleChamber θ (actualPrincipalPairedLower θ+η)
      (actualPrincipalPairedUpper θ-η) (Real.sin η):=by
  intro t L U
  unfold actualPrincipalPairedLower at L
  unfold actualPrincipalPairedUpper at U
  have L0:θ 0-Real.pi+η≤t:=by linarith [le_max_left (θ 0-Real.pi) (θ 1-Real.pi), le_max_left (max (θ 0-Real.pi) (θ 1-Real.pi)) (max (-θ 2) (-θ 3))]
  have L1:θ 1-Real.pi+η≤t:=by linarith [le_max_right (θ 0-Real.pi) (θ 1-Real.pi), le_max_left (max (θ 0-Real.pi) (θ 1-Real.pi)) (max (-θ 2) (-θ 3))]
  have L2: -θ 2+η≤t:=by linarith [le_max_left (-θ 2) (-θ 3), le_max_right (max (θ 0-Real.pi) (θ 1-Real.pi)) (max (-θ 2) (-θ 3))]
  have L3: -θ 3+η≤t:=by linarith [le_max_right (-θ 2) (-θ 3), le_max_right (max (θ 0-Real.pi) (θ 1-Real.pi)) (max (-θ 2) (-θ 3))]
  have U0:t≤θ 0-η:=by linarith [min_le_left (θ 0) (θ 1), min_le_left (min (θ 0) (θ 1)) (min (Real.pi-θ 2) (Real.pi-θ 3))]
  have U1:t≤θ 1-η:=by linarith [min_le_right (θ 0) (θ 1), min_le_left (min (θ 0) (θ 1)) (min (Real.pi-θ 2) (Real.pi-θ 3))]
  have U2:t≤Real.pi-θ 2-η:=by linarith [min_le_left (Real.pi-θ 2) (Real.pi-θ 3), min_le_right (min (θ 0) (θ 1)) (min (Real.pi-θ 2) (Real.pi-θ 3))]
  have U3:t≤Real.pi-θ 3-η:=by linarith [min_le_right (Real.pi-θ 2) (Real.pi-θ 3), min_le_right (min (θ 0) (θ 1)) (min (Real.pi-θ 2) (Real.pi-θ 3))]
  have S0:=actual_sin_margin_on_pi_interval η0.le η2 (by linarith:η≤θ 0-t) (by linarith:θ 0-t≤Real.pi-η)
  have S1:=actual_sin_margin_on_pi_interval η0.le η2 (by linarith:η≤θ 1-t) (by linarith:θ 1-t≤Real.pi-η)
  have S2:=actual_sin_margin_on_pi_interval η0.le η2 (by linarith:η≤t+θ 2) (by linarith:t+θ 2≤Real.pi-η)
  have S3:=actual_sin_margin_on_pi_interval η0.le η2 (by linarith:η≤t+θ 3) (by linarith:t+θ 3≤Real.pi-η)
  rw [show t-θ 0= -(θ 0-t) by ring,show t-θ 1= -(θ 1-t) by ring,Real.sin_neg,Real.sin_neg]
  exact ⟨by linarith,by linarith,S2,S3⟩

theorem actual_principal_paired_has_positive_interior_margin(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi):
    ∃η:ℝ,0<η∧η≤Real.pi/2∧actualPrincipalPairedLower θ+η<0∧0<actualPrincipalPairedUpper θ-η∧
      0<Real.sin η∧actualUniformPairedAngleChamber θ (actualPrincipalPairedLower θ+η)
        (actualPrincipalPairedUpper θ-η) (Real.sin η):=by
  obtain ⟨L,U⟩:=actual_principal_paired_strictly_contains_zero θ P
  let η:=min (-actualPrincipalPairedLower θ) (actualPrincipalPairedUpper θ)/2
  have D:0<min (-actualPrincipalPairedLower θ) (actualPrincipalPairedUpper θ):=lt_min (by linarith) U
  have η0:0<η:=by unfold η;positivity
  have ηL:=min_le_left (-actualPrincipalPairedLower θ) (actualPrincipalPairedUpper θ)
  have ηU:=min_le_right (-actualPrincipalPairedLower θ) (actualPrincipalPairedUpper θ)
  have B:actualPrincipalPairedUpper θ<Real.pi:=by
    unfold actualPrincipalPairedUpper
    exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (P 0).2)
  have η2:η≤Real.pi/2:=by unfold η;linarith
  have S:0<Real.sin η:=Real.sin_pos_of_pos_of_lt_pi η0 (by linarith [Real.pi_pos])
  refine ⟨η,η0,η2,?_,?_,S,actual_principal_paired_uniform_margin θ η0 η2⟩
  · unfold η;linarith
  · unfold η;linarith

#print axioms actual_principal_paired_interval_iff
#print axioms actual_principal_paired_has_positive_interior_margin
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
