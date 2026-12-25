import AdS4CFT3.ThermalHairPolarFluxRegularTip
import AdS4CFT3.ThermalHairPolarFluxUVScalar

/-!
# Matching the two genuine symplectic current endpoints

The UV limit follows from strong BF data and the subleading metric
traces. The horizon limit follows from finite advanced data and both
Einstein equations. Conservation makes these two independently calculated
expressions equal, including the mixing correction to scalar absorption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Complex Set Filter
open scoped Topology ComplexConjugate

def horizonPolynomial (γ z : ℂ) (q : Six × (Six × Six)) :=
  advancedPair (q.1 0) (q.1 2) (q.1 4) γ z (advFields q.2.1) (advFields q.2.2)

theorem horizonPolynomial_continuous (γ z : ℂ) : Continuous (horizonPolynomial γ z) := by
  unfold horizonPolynomial;dsimp [advancedPair,advFields];fun_prop

theorem exterior_to_horizon {R : ℝ} {d s Z p b h k : ℝ→ℂ} (G : Background R d s Z p b)
    {d₀ f p₀ b₀ γ lam z : ℂ} (O : HorizonGeometry R d s Z p b d₀ f p₀ b₀) (nz : z≠0)
    {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (A : Ingoing R d s Z p γ lam z w h a t) (B : Ingoing R d s Z p γ lam (-z) y k e u)
    (clock : ∀ᶠ r in 𝓝[>]R,h r*k r=1) :
    Tendsto (value d s Z p γ lam z w y) (𝓝[>]R) (𝓝 (advancedPair R 0 p₀ γ z t u)) := by
  have H:=((horizonPolynomial_continuous γ z).tendsto (geometryTip R d₀ f p₀ b₀,asFields t,asFields u)).comp
    (O.regular.prodMk_nhds (A.regular.prodMk_nhds B.regular))
  apply (show Tendsto (fun r : ℝ=>advancedPair r (s r) (p r) γ z (a r) (e r)) (𝓝[>]R) (𝓝 (advancedPair R 0 p₀ γ z t u)) by
    simpa [Function.comp_def,horizonPolynomial,geometry,geometryTip] using H).congr'
  filter_upwards [A.state,B.state,A.slope,B.slope,clock,self_mem_nhdsWithin] with r a0 e0 a1 e1 c er
  have rn:=Complex.ofReal_ne_zero.mpr (G.radius.trans er).ne';have sn:=G.positiveSpeed r er
  dsimp only [value]
  rw [←reduction_of_canonical_cut rn sn nz,a1,e1,a0,e0,regular_horizon_cancellation sn,c,one_mul]

theorem actual_two_end_balance {R : ℝ} {d s Z p b mass log weight h k : ℝ→ℂ} (G : Background R d s Z p b)
    (U : MetricInfinity d s Z p) (L : Scale log weight) {d₀ f p₀ b₀ γ lam : ℝ}
    (O : HorizonGeometry R d s Z p b d₀ f p₀ b₀) (dp : 0<d₀) (lp : 0<lam)
    {z m h₁ j₁ α β n h₂ j₂ α' β' : ℂ} (nz : z≠0) (iz : z.re=0)
    {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (W : OnShell R d s Z p b mass γ lam z w) (Y : OnShell R d s Z p b mass γ lam (-z) y)
    (A : Ingoing R d s Z p γ lam z w h a t) (B : Ingoing R d s Z p γ lam (-z) y k e u)
    (clock : ∀ᶠ r in 𝓝[>]R,h r*k r=1) (c : u.size=conj t.size) (v : u.matter=conj t.matter)
    (M : MetricTrace z w m h₁ j₁) (N : MetricTrace (-z) y n h₂ j₂)
    (S : BFPacket log weight s w α β) (T : BFPacket log weight s y α' β')
    (r1 : Tendsto (fun r : ℝ=>(r:ℂ)*w r 3) atTop (𝓝 0)) (r2 : Tendsto (fun r : ℝ=>(r:ℂ)*y r 3) atTop (𝓝 0)) :
    boundaryValue γ lam z m h₁ j₁ α β n h₂ j₂ α' β'=
      -4*z*(R:ℂ)^2*(ingoingNorm R d₀ p₀ γ lam z t.size t.matter:ℂ) := by
  have H:=exterior_to_horizon G O nz A B clock
  have sn : ∀ᶠ r in atTop,s r≠0:=by filter_upwards [eventually_gt_atTop R] with r e using G.positiveSpeed r e
  have D:=entire_UV_value (γ:=(γ:ℂ)) (lam:=(lam:ℂ)) U L sn nz M N S T r1 r2
  have cj:conj z= -z:=by apply Complex.ext <;> simp [iz]
  have hi:=horizon_norm R d₀ f p₀ γ lam G.radius dp lp iz cj (A.limit_rows G O W nz) (B.limit_rows G O Y (neg_ne_zero.mpr nz)) c v
  exact (match_ends G W Y nz H D).symm.trans hi

theorem no_incoming_drive_of_zero_flux {R d p γ lam : ℝ} (rp : 0<R) (dp : 0<d) (gp : 0<γ) (lp : 0<lam)
    {z C V : ℂ} (nz : z≠0) (iz : z.re=0) (zero : -4*z*(R:ℂ)^2*(ingoingNorm R d p γ lam z C V:ℂ)=0) :
    C=0 ∧ V=0 := by
  have c : (-(4:ℂ))*z*(R:ℂ)^2≠0:=mul_ne_zero (mul_ne_zero (by norm_num) nz) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr rp.ne'))
  have e:= (mul_eq_zero.mp zero).resolve_left c
  exact (ingoingNorm_zero_iff R d p γ lam rp dp gp lp iz C V).mp (Complex.ofReal_eq_zero.mp e)

#print axioms actual_two_end_balance
#print axioms no_incoming_drive_of_zero_flux
end AdS4CFT3.Scalar.Thermal.Polar.Flux
