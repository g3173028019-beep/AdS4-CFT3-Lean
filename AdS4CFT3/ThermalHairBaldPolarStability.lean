import AdS4CFT3.ThermalHairBaldPolarEnds
import AdS4CFT3.ThermalHairBaldPolarPower

/-!
# No growing nonuniform scalar-type gravitational perturbation of the massless saddle

The inputs are the Einstein equations in areal Regge–Wheeler gauge,
regularity of the true advanced fields, and the usual stress boundary
expansion. Neither the master equation, a Neumann condition, nor an
energy integral is imposed. The fixed conformal metric supplies
Neumann; no condition on the independent scalar BF drive is needed to
exclude the *gravitational* component because φ=0 decouples it. This
asserts no finite-hair polar stability nor completeness of damped poles.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
open Set Filter Complex
open scoped Topology ComplexConjugate

theorem limits_of_work {F : Filter ℝ} {z U P : ℂ} {ψ p : ℝ→ℂ}
    (u : Tendsto ψ F (𝓝 U)) (v : Tendsto p F (𝓝 P)) :
    Tendsto (work z ψ p) F (𝓝 (conj z*(P*conj U)).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp ((v.mul (Complex.continuous_conj.continuousAt.tendsto.comp u)).const_mul (conj z))

/-- General driven response rather than only the source-free corollary.
The right endpoint is a genuine mixed stress and metric product. -/
theorem physical_passivity {M : ℝ→ℂ} {γ z m h j : ℂ} {lam : ℝ} {w : ℝ→Cell}
    {a : ℝ→Advanced} {t : Advanced} (lp : 0≤lam) (zp : 0<z.re) (E : Einstein M γ lam z w)
    (A : Ingoing 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) γ lam z w (phase z) a t)
    (B : MetricTrace z w m h j) :
    0≤(conj z*((1+(lam:ℂ)/2)*m*conj (boundaryMaster z h j))).re ∧
    ((conj z*((1+(lam:ℂ)/2)*m*conj (boundaryMaster z h j))).re=0 →
      ∀r : ℝ,1<r → w r 0=0 ∧ w r 1=0 ∧ w r 2=0) := by
  have zn:z≠0:=fun q=>by simpa only [q,Complex.zero_re,lt_irrefl] using zp
  have P:=true_master E zn
  obtain ⟨i₀,i₁⟩:=horizon_inputs A zn (phase_tip zp)
  obtain ⟨b₀,b₁⟩:=boundary_inputs B zn (lam:ℂ)
  have ir:Tendsto (work z (wave z w) (push lam z w)) (𝓝[>]1) (𝓝 0):=by
    simpa using limits_of_work (z:=z) i₀ i₁
  have uv:=limits_of_work (z:=z) b₀ b₁
  have middle:=work_bounds P lp zp.le ir uv 2 (by norm_num)
  refine ⟨middle.1.trans middle.2,?_⟩
  intro zero r er
  rw [zero] at uv
  obtain ⟨v,p⟩:=no_growing_master P lp zp ir uv r er
  have n : 1+(lam:ℂ)/2≠0:=by
    have h:1+lam/2≠0:=by linarith
    exact_mod_cast h
  exact zero_metric_of_zero_master (nonzero_radius er) (speed_nonzero er) zn n γ (w r) (E.hamiltonian r er) v p

theorem no_growing_einstein {M : ℝ→ℂ} {γ z h j : ℂ} {lam : ℝ} {w : ℝ→Cell}
    {a : ℝ→Advanced} {t : Advanced} (lp : 0<lam) (zp : 0<z.re) (E : Einstein M γ lam z w)
    (A : Ingoing 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) γ lam z w (phase z) a t)
    (B : MetricTrace z w 0 h j) :
    ∀r : ℝ,1<r → w r 0=0 ∧ w r 1=0 ∧ w r 2=0 := by
  apply (physical_passivity lp.le zp E A B).2;simp

/-- A nonzero gravitational solution in the open right half-plane cannot
have zero metric source. This is pointwise injectivity, not existence
of a unit-source solution or a claim about an independent KG scalar. -/
theorem nonzero_source_in_halfplane {M : ℝ→ℂ} {γ z m h j : ℂ} {lam : ℝ} {w : ℝ→Cell}
    {a : ℝ→Advanced} {t : Advanced} (lp : 0<lam) (zp : 0<z.re) (E : Einstein M γ lam z w)
    (A : Ingoing 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) γ lam z w (phase z) a t)
    (B : MetricTrace z w m h j) (drive : ∃r : ℝ,1<r ∧ (w r 0≠0 ∨ w r 1≠0 ∨ w r 2≠0)) : m≠0 := by
  intro q;subst m
  obtain ⟨r,er,v⟩:=drive;obtain ⟨x,y,c⟩:=no_growing_einstein lp zp E A B r er
  simpa [x,y,c] using v

#print axioms physical_passivity
#print axioms no_growing_einstein
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
