import AdS4CFT3.ThermalHairPolarPhysicalAxis

/-!
# The genuine two-source optical theorem in Dirichlet and Robin schemes

These are the canonically normalized mixed Brown–York pressure and the
scalar density response, not the angular trace-free stress alone. General
coordinates change the scalar response by the determinant-of-volume
contact 2m times the equilibrium expectation. A real finite Legendre
transformation changes the real part of the work but not absorption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Complex
open scoped ComplexConjugate

/-- Trace-free angular eigenstress h/2 and raised-index momentum
−(j+zh)/2, with the geometric pressure set by the Codazzi equation. -/
def metricPressure (lam z h j : ℂ) := (1+lam/2)*(h/2)-z*(-(j+z*h)/2)
def robinDrive (κ α β : ℂ) := κ*α-β
def dirichletPressure (γ lam B₀ z h j α : ℂ) := metricPressure lam z h j+2*γ*B₀*α
def mixedPressure (γ lam A₀ z h j source : ℂ) := metricPressure lam z h j+2*γ*A₀*source
def scalarDensity (background m amplitude : ℂ) := amplitude+2*background*m
def sourceWork (γ m J P O : ℂ) := P*conj m+γ*O*conj J
def mixedWork (γ lam A₀ κ z m h j α β : ℂ) :=
  sourceWork γ m (robinDrive κ α β) (mixedPressure γ lam A₀ z h j (robinDrive κ α β)) (scalarDensity A₀ m α)
def dirichletWork (γ lam B₀ z m h j α β : ℂ) :=
  sourceWork γ m α (dirichletPressure γ lam B₀ z h j α) (scalarDensity B₀ m β)

/-- The fixed-coupling Legendre stress shift, including possible
nonzero background source, simplifies to the same mixed pressure. -/
theorem legendre_pressure (γ lam A₀ B₀ κ z h j α β : ℂ) :
    dirichletPressure γ lam B₀ z h j α+2*γ*(robinDrive κ A₀ B₀*α-A₀*β)=
      mixedPressure γ lam A₀ z h j (robinDrive κ α β) := by
  dsimp [dirichletPressure,mixedPressure,robinDrive];ring

theorem conjugate_pressure (lam : ℝ) {z : ℂ} (iz : z.re=0) (h j : ℂ) :
    conj (metricPressure lam z h j)=metricPressure lam (-z) (conj h) (conj j) := by
  have two:conj (2:ℂ)=2:=by simpa using Complex.conj_ofReal (2:ℝ)
  simp [metricPressure,pure_imaginary_conj iz,two]

theorem normalized_mixed_work (γ lam A₀ κ : ℝ) {z : ℂ} (iz : z.re=0) (m h j α β : ℂ) :
    boundaryValue γ lam z m h j α β (conj m) (conj h) (conj j) (conj α) (conj β)=
    2*(mixedWork γ lam A₀ κ z m h j α β-conj (mixedWork γ lam A₀ κ z m h j α β)) := by
  have two:conj (2:ℂ)=2:=by simpa using Complex.conj_ofReal (2:ℝ)
  dsimp only [mixedWork,sourceWork,mixedPressure,scalarDensity,robinDrive]
  simp only [map_add,map_mul,map_sub,Complex.conj_ofReal,two,Complex.conj_conj,conjugate_pressure lam iz]
  dsimp [boundaryValue,gravityLimit,metricPressure];ring

theorem normalized_dirichlet_work (γ lam B₀ : ℝ) {z : ℂ} (iz : z.re=0) (m h j α β : ℂ) :
    boundaryValue γ lam z m h j α β (conj m) (conj h) (conj j) (conj α) (conj β)=
    2*(dirichletWork γ lam B₀ z m h j α β-conj (dirichletWork γ lam B₀ z m h j α β)) := by
  have two:conj (2:ℂ)=2:=by simpa using Complex.conj_ofReal (2:ℝ)
  dsimp only [dirichletWork,sourceWork,dirichletPressure,scalarDensity]
  simp only [map_add,map_mul,map_sub,Complex.conj_ofReal,two,Complex.conj_conj,conjugate_pressure lam iz]
  dsimp [boundaryValue,gravityLimit,metricPressure];ring

theorem imaginary_work (z W : ℂ) (R N : ℝ) (E : 2*(W-conj W)= -4*z*(R:ℂ)^2*(N:ℂ)) :
    W.im= -z.im*R^2*N := by
  have H:=congrArg Complex.im E
  simp [Complex.mul_im,Complex.mul_re,Complex.sub_im,pow_two] at H
  linarith

theorem TracedMode.spectral_work {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (lp : 0<lam) {z m h j α β : ℂ} (iz : z.re=0) (nz : z≠0)
    {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (V : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z m h j α β w a t)
    (A₀ B₀ κ : ℝ) :
    (mixedWork γ lam A₀ κ z m h j α β).im= -z.im*R^2*ingoingNorm R d₀ p₀ γ lam z t.size t.matter ∧
    (dirichletWork γ lam B₀ z m h j α β).im= -z.im*R^2*ingoingNorm R d₀ p₀ γ lam z t.size t.matter := by
  have F:=V.absorptive_balance G lp iz nz
  exact ⟨imaginary_work z _ _ _ ((normalized_mixed_work γ lam A₀ κ iz m h j α β).symm.trans F),
    imaginary_work z _ _ _ ((normalized_dirichlet_work γ lam B₀ iz m h j α β).symm.trans F)⟩

theorem ingoingNorm_pos {R d p γ lam : ℝ} (rp : 0<R) (dp : 0<d) (gp : 0<γ) (lp : 0<lam)
    {z c v : ℂ} (iz : z.re=0) (n : ¬(c=0 ∧ v=0)) : 0 < ingoingNorm R d p γ lam z c v := by
  have ne : ingoingNorm R d p γ lam z c v≠0:=fun q=>n ((ingoingNorm_zero_iff R d p γ lam rp dp gp lp iz c v).mp q)
  apply lt_of_le_of_ne _ (Ne.symm ne)
  dsimp [ingoingNorm]
  exact add_nonneg (mul_nonneg gp.le (Complex.normSq_nonneg _)) (mul_nonneg (by positivity) (Complex.normSq_nonneg _))

set_option maxHeartbeats 650000 in
theorem TracedMode.strict_absorption {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (gp : 0<γ) (lp : 0<lam) {z m h j α β : ℂ} (iz : z.re=0) (up : 0<z.im)
    {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (V : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z m h j α β w a t)
    (A₀ B₀ κ : ℝ) (n : ¬(t.size=0 ∧ t.matter=0)) :
    (mixedWork γ lam A₀ κ z m h j α β).im<0 ∧ (dirichletWork γ lam B₀ z m h j α β).im<0 := by
  have nz:z≠0:=by intro e;rw [e] at up;norm_num at up
  have H:=V.spectral_work G lp iz nz A₀ B₀ κ
  have N:=ingoingNorm_pos (p:=p₀) G.radial.radius G.lapse gp lp iz n
  have hR:=G.radial.radius
  have a : -z.im*R^2*ingoingNorm R d₀ p₀ γ lam z t.size t.matter<0:=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr up) (sq_pos_of_pos hR)) N
  exact ⟨H.1.trans_lt a,H.2.trans_lt a⟩

#print axioms TracedMode.spectral_work
#print axioms TracedMode.strict_absorption
end AdS4CFT3.Scalar.Thermal.Polar.Flux
