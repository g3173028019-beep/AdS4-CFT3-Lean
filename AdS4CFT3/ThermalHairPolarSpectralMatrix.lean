import AdS4CFT3.ThermalHairPolarSourceWork
import AdS4CFT3.ThermalHairPolarFluxSuperposition

/-!
# The anti-Hermitian retarded response is a horizon Gram matrix

The two independent sources are boundary metric volume and the BF scalar
source in the chosen ensemble. The outputs are the pressure and the BF
density, including both equilibrium contact terms. This off-diagonal
optical identity is stronger than the two diagonal sign inequalities.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology ComplexConjugate

structure BoundaryColumn where
  m : ℂ
  h : ℂ
  j : ℂ
  α : ℂ
  β : ℂ

def sesqui (out src : ℂ × ℂ) := out.1*conj src.1+out.2*conj src.2
def mixedSources (κ : ℂ) (t : BoundaryColumn) := (t.m,robinDrive κ t.α t.β)
def mixedResponse (γ lam A₀ κ z : ℂ) (t : BoundaryColumn) :=
  (mixedPressure γ lam A₀ z t.h t.j (robinDrive κ t.α t.β),γ*scalarDensity A₀ t.m t.α)
def fixedSources (t : BoundaryColumn) := (t.m,t.α)
def fixedResponse (γ lam B₀ z : ℂ) (t : BoundaryColumn) :=
  (dirichletPressure γ lam B₀ z t.h t.j t.α,γ*scalarDensity B₀ t.m t.β)

def complexHorizonGram (R d p γ lam : ℝ) (z : ℂ) (a b : Advanced) :=
  (γ:ℂ)*(a.matter+(p:ℂ)*chi R d lam z*a.size)*conj (b.matter+(p:ℂ)*chi R d lam z*b.size)+
  angularWeight R d lam*(a.size/gap R d lam z)*conj (b.size/gap R d lam z)

theorem horizon_cross_gram {R d k p γ lam : ℝ} (rp : 0<R) (dp : 0<d) (lp : 0<lam) {z : ℂ} (iz : z.re=0)
    {a b : Advanced} (ta : TipRows R d k p γ lam z a) (tb : TipRows R d k p γ lam (-z) (advCC b)) :
    advancedPair R 0 p γ z a (advCC b)= -4*z*(R:ℂ)^2*complexHorizonGram R d p γ lam z a b := by
  have gp:=gap_real rp dp lp iz;have gm:=gap_real rp dp lp (z:=-z) (by simp [iz])
  have T:=horizon_factorization (Complex.ofReal_ne_zero.mpr rp.ne') ta tb gp gm
  rw [tip_pair];change (R:ℂ)^2*rawNormalized R p γ z a (advCC b)=_
  rw [T]
  dsimp only [complexHorizonGram,advCC]
  have q:=reflected_gap R d lam (pure_imaginary_conj iz)
  simp only [map_add,map_mul,Complex.conj_ofReal,map_div₀,q.1,q.2];ring

def crossBoundary (γ lam z : ℂ) (a b : BoundaryColumn) :=
  boundaryValue γ lam z a.m a.h a.j a.α a.β (conj b.m) (conj b.h) (conj b.j) (conj b.α) (conj b.β)

theorem mixed_cross_work (γ lam A₀ κ : ℝ) {z : ℂ} (iz : z.re=0) (a b : BoundaryColumn) :
    crossBoundary γ lam z a b=2*(sesqui (mixedResponse γ lam A₀ κ z a) (mixedSources κ b)-
      conj (sesqui (mixedResponse γ lam A₀ κ z b) (mixedSources κ a))) := by
  have two:conj (2:ℂ)=2:=by simpa using Complex.conj_ofReal (2:ℝ)
  dsimp only [mixedResponse,mixedSources,mixedPressure,sesqui,robinDrive,scalarDensity]
  simp only [map_add,map_mul,map_sub,Complex.conj_ofReal,two,Complex.conj_conj,conjugate_pressure lam iz]
  dsimp [crossBoundary,boundaryValue,gravityLimit,metricPressure];ring

theorem fixed_cross_work (γ lam B₀ : ℝ) {z : ℂ} (iz : z.re=0) (a b : BoundaryColumn) :
    crossBoundary γ lam z a b=2*(sesqui (fixedResponse γ lam B₀ z a) (fixedSources b)-
      conj (sesqui (fixedResponse γ lam B₀ z b) (fixedSources a))) := by
  have two:conj (2:ℂ)=2:=by simpa using Complex.conj_ofReal (2:ℝ)
  dsimp only [fixedResponse,fixedSources,dirichletPressure,sesqui,scalarDensity]
  simp only [map_add,map_mul,map_sub,Complex.conj_ofReal,two,Complex.conj_conj,conjugate_pressure lam iz]
  dsimp [crossBoundary,boundaryValue,gravityLimit,metricPressure];ring

theorem TracedMode.cross_optical {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (lp : 0<lam) {z : ℂ} (iz : z.re=0) (nz : z≠0)
    {A B : BoundaryColumn} {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (U : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z A.m A.h A.j A.α A.β w a t)
    (V : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z B.m B.h B.j B.α B.β y e u) :
    crossBoundary γ lam z A B= -4*z*(R:ℂ)^2*complexHorizonGram R d₀ p₀ γ lam z t u := by
  have rev:=V.physical.reflected iz
  have ri:=V.horizon.reflected iz
  have end₀:=exterior_to_horizon G.radial G.horizon nz U.horizon ri (Eventually.of_forall fun r=>clock_unit z iz _)
  have sn:∀ᶠ r in atTop,reField s r≠0:=by filter_upwards [eventually_gt_atTop R] with r er using G.radial.positiveSpeed r er
  have dy:Tendsto (fun r : ℝ=>(r:ℂ)*conjugateWave y r 3) atTop (𝓝 0):=by
    simpa [Function.comp_def,conjugateWave,cc] using Complex.continuous_conj.continuousAt.tendsto.comp V.decay
  have atBoundary:=entire_UV_value (γ:=(γ:ℂ)) (lam:=(lam:ℂ)) G.infinity G.scale sn nz U.geometry (V.geometry.reflected iz) U.scalar V.scalar.reflected U.decay dy
  exact (match_ends G.radial U.physical rev nz end₀ atBoundary).symm.trans
    (horizon_cross_gram G.radial.radius G.lapse lp iz (U.horizon.limit_rows G.radial G.horizon U.physical nz)
      (ri.limit_rows G.radial G.horizon rev (neg_ne_zero.mpr nz)))

theorem TracedMode.mixed_dissipative_pair {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (lp : 0<lam) {z : ℂ} (iz : z.re=0) (nz : z≠0)
    {A B : BoundaryColumn} {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (U : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z A.m A.h A.j A.α A.β w a t)
    (V : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z B.m B.h B.j B.α B.β y e u)
    (A₀ κ : ℝ) :
    sesqui (mixedResponse γ lam A₀ κ z A) (mixedSources κ B)-
      conj (sesqui (mixedResponse γ lam A₀ κ z B) (mixedSources κ A))=
    -2*z*(R:ℂ)^2*complexHorizonGram R d₀ p₀ γ lam z t u := by
  have h:=U.cross_optical G lp iz nz V
  rw [mixed_cross_work γ lam A₀ κ iz] at h
  linear_combination (norm:=ring) h/2

theorem TracedMode.dirichlet_dissipative_pair {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (lp : 0<lam) {z : ℂ} (iz : z.re=0) (nz : z≠0)
    {A B : BoundaryColumn} {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (U : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z A.m A.h A.j A.α A.β w a t)
    (V : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z B.m B.h B.j B.α B.β y e u)
    (B₀ : ℝ) :
    sesqui (fixedResponse γ lam B₀ z A) (fixedSources B)-
      conj (sesqui (fixedResponse γ lam B₀ z B) (fixedSources A))=
    -2*z*(R:ℂ)^2*complexHorizonGram R d₀ p₀ γ lam z t u := by
  have h:=U.cross_optical G lp iz nz V
  rw [fixed_cross_work γ lam B₀ iz] at h
  linear_combination (norm:=ring) h/2

#print axioms TracedMode.mixed_dissipative_pair
#print axioms TracedMode.dirichlet_dissipative_pair
end AdS4CFT3.Scalar.Thermal.Polar.Flux
