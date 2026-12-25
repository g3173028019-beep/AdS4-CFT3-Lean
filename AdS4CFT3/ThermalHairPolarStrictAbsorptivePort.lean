import AdS4CFT3.ThermalHairPolarNewtonOptical

/-!
# Strict Newton-normalized longitudinal absorption for every nonzero source

The positive determinant of two unit-source entries is not by itself a
strict positivity proof for arbitrary complex correlated metric and
scalar drives. Evaluate the diagonal Hermitian optical form on the
actual wave; the two completed squares at its future horizon identify
the precise zero set. Invertibility is used for existence of a driven
wave. Strictness then follows because vanishing of both future
amplitudes forces both applied sources to vanish.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology ComplexConjugate

theorem diagonal_actual_norm (R d p γ lam : ℝ) (z : ℂ) (t : Advanced) :
    complexHorizonGram R d p γ lam z t t=(ingoingNorm R d p γ lam z t.size t.matter:ℂ) :=by
  rw [horizon_as_port];dsimp [portGram,ingoingNorm,horizonWeight]
  push_cast;simp only [←mul_assoc,←Complex.mul_conj]

theorem genuine_norm_positive {R d p γ lam : ℝ} (rp : 0<R) (dp : 0<d) (gp : 0<γ) (lp : 0<lam)
    {z C V : ℂ} (iz : z.re=0) (nontriv : ¬(C=0 ∧ V=0)) :
    0 < ingoingNorm R d p γ lam z C V :=by
  have n:ingoingNorm R d p γ lam z C V≠0:=fun e=>nontriv ((ingoingNorm_zero_iff R d p γ lam rp dp gp lp iz C V).mp e)
  apply lt_of_le_of_ne _ (Ne.symm n)
  have w:0≤d^2*lam*(lam+2)/(4*R^4):=by positivity
  exact add_nonneg (mul_nonneg gp.le (normSq_nonneg _)) (mul_nonneg w (normSq_nonneg _))

set_option maxHeartbeats 550000 in
theorem Realized.strict_mixed_absorption {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (gp : 0<γ) (lp : 0<lam) {z : ℂ} (iz : z.re=0) (nz : z≠0)
    {S : Sources} (E : Realized R γ lam d s Z p b mass log weight τ z S) (A₀ κ : ℝ) (m j : ℂ)
    (drive : ¬(m=0 ∧ j=0)) {G₄ N : ℝ} (gravity : 0<G₄) (harmonic : 0<N) :
    ∃W : ModePacket R γ lam d s Z p b mass log weight τ z,mixedSources κ W.boundary=(m,j) ∧
      let T:=scaledResponse (Newton.portScale G₄ N) (mixedResponse γ lam A₀ κ z)
      let dW:=normalizedDissipation T (mixedSources κ) z W.boundary W.boundary
      dW=(((Newton.portScale G₄ N)*R^2*ingoingNorm R d₀ p₀ γ lam z W.tip.size W.tip.matter:ℝ):ℂ) ∧
        dW.im=0 ∧ 0<dW.re :=by
  obtain ⟨W,S₀,W₁,W₂⟩:=E.actual_driver G gp lp iz nz κ m j
  have n:¬(W.tip.size=0 ∧ W.tip.matter=0):=by
    rintro ⟨x,y⟩;rw [x,y,mul_zero,mul_zero,zero_add] at W₁ W₂;exact drive ⟨W₁.symm,W₂.symm⟩
  have q:=genuine_norm_positive (p:=p₀) G.radial.radius G.lapse gp lp iz n
  have c:0<Newton.portScale G₄ N:=by dsimp [Newton.portScale];positivity [Newton.byork_positive gravity]
  refine ⟨W,S₀,?_⟩
  dsimp only;rw [scaled_antihermitian,W.physics.absorption_entry G lp iz nz W.physics A₀ κ,diagonal_actual_norm]
  have h:((Newton.portScale G₄ N:ℝ):ℂ)*((R:ℂ)^2*(ingoingNorm R d₀ p₀ γ lam z W.tip.size W.tip.matter:ℂ))=
      ((Newton.portScale G₄ N*R^2*ingoingNorm R d₀ p₀ γ lam z W.tip.size W.tip.matter:ℝ):ℂ):=by push_cast;ring
  have pos:0<Newton.portScale G₄ N*R^2*ingoingNorm R d₀ p₀ γ lam z W.tip.size W.tip.matter:=mul_pos (mul_pos c (sq_pos_of_pos G.radial.radius)) q
  refine ⟨h,?_,?_⟩
  · rw [h,ofReal_im]
  · rw [h,ofReal_re];exact pos

#print axioms Realized.strict_mixed_absorption
end AdS4CFT3.Scalar.Thermal.Polar.Flux
