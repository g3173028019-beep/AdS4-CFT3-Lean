import AdS4CFT3.ThermalHairJostIntegrableEnds
import AdS4CFT3.ThermalHairJostLogarithmicJet
import AdS4CFT3.ThermalHairJostIndicialExistence

/-!
# Strong BF scattering output for the globally constructed ingoing seed

The two finite UV transfer data determine the source and response.
For the reference trace (α,β), quotient limit u, and bracket limit j,
the new trace is (αu, βu−j/α). Both the field and the logarithmically
weighted derivative condition are proved; a weaker unsubtracted
slope limit would not suffice for the BF symplectic flux.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter
open scoped Topology

variable {R k U0 : ℝ} {S U τ : ℝ→ℝ} {f ψ : ℝ→ℂ} {L α β : ℂ}

lemma bfX_factor {x : ℝ} (n : f x≠0) : bfX ψ x=bfX f x*quotient f ψ x := by
  unfold bfX quotient; field_simp [n]

lemma bfY_factor {x : ℝ} (F : DifferentiableAt ℝ f x) (H : DifferentiableAt ℝ ψ x) (n : f x≠0) :
    bfY ψ x=bfY f x*quotient f ψ x+(x:ℂ)*bfX f x*deriv (quotient f ψ) x := by
  have d:HasDerivAt (quotient f ψ) _ x:=H.hasDerivAt.fun_div F.hasDerivAt n
  rw [d.deriv]; unfold bfY bfX quotient; field_simp [n]; ring

theorem static_wave_strong_trace (G : Background R k U0 S U τ) (F : StaticWave R 0 S U f)
    (N : ∀ x,R<x → f x≠0) (V : Tendsto (fun x : ℝ=>S x/x^2) atTop (𝓝 1))
    (H : BFTrace f α β) (nonzero : α≠0) (Q : StaticWave R L S U ψ) :
    let u:=limUnder atTop (quotient f ψ); let j:=limUnder atTop (bracket S f ψ)
    BFTrace ψ (α*u) (β*u-j/α) := by
  let y:=quotient f ψ; let J:=bracket S f ψ
  let u:=limUnder atTop y; let j:=limUnder atTop J
  let t:=((α^2)⁻¹)*j
  obtain ⟨yUV,JUV⟩:=jacobi_transfer_limits G F N V H nonzero Q
  have d:∀ᶠ x in atTop,HasDerivAt y (alphaCoeff S f x*J x) x:=
    (eventually_gt_atTop R).mono (fun x e=>quotient_jet G Q F e (N x e))
  have K:Tendsto (fun x : ℝ=>(x:ℂ)*(logC x)^2*(alphaCoeff S f x*J x)) atTop (𝓝 t):=by
    have z:=((normalized_coeff_limits (L:=L) V H nonzero).1).mul JUV
    apply z.congr'; filter_upwards with x; dsimp only [J]; ring
  have corr:=complex_log_correction (Y:=y) yUV d K
  have A:β*u+α* (-t)=β*u-j/α:=by dsimp only [t]; field_simp [nonzero]; ring
  change BFTrace ψ (α*u) (β*u-j/α)
  constructor
  · have c:=(H.response.mul yUV).add (corr.const_mul α); rw [A] at c
    apply c.congr'
    filter_upwards [eventually_gt_atTop R] with x e
    rw [bfX_factor (ψ:=ψ) (N x e)]; dsimp only [y,u]; ring
  · have c:=((H.slope.mul yUV).add (corr.const_mul α)).add (H.leading.mul K)
    have zz:0*u+α* (-t)+α*t=0:=by ring
    rw [zz] at c
    apply c.congr'
    filter_upwards [eventually_gt_atTop R,eventually_gt_atTop (1:ℝ)] with x r e
    have n:=N x r
    have ln:logC x≠0:=Complex.ofReal_ne_zero.mpr (Real.log_pos e).ne'
    rw [bfY_factor (F.field x r) (Q.field x r) n,(quotient_jet G Q F r n).deriv]
    dsimp only [y,J]; field_simp [ln]; ring

/-- Complete horizon-to-boundary connection; the seed is normalized
before the trace is evaluated. This theorem does not claim the
source/drive can never vanish at an arbitrary Robin coupling. -/
theorem global_ingoing_BF_connection (G : Background R k U0 S U τ) (F : StaticWave R 0 S U f)
    (N : ∀ x,R<x → f x≠0) (V : Tendsto (fun x : ℝ=>S x/x^2) atTop (𝓝 1))
    (H : BFTrace f α β) (nonzero : α≠0) (z a : ℂ) (Z : 0≤z.re) :
    ∃ h A B,ExteriorSeed R (phase z τ) (load z U) (principal S) a h ∧ Master R z S U h ∧
      Tendsto (deriv h) (𝓝[>]R) (𝓝 (indicial R k U0 z a)) ∧ BFTrace (staticField z τ h) A B := by
  obtain ⟨h,E,M⟩:=G.exists_master_seed Z a
  exact ⟨h,_,_,E,M,E.regular_derivative G Z,static_wave_strong_trace G F N V H nonzero (M.static G)⟩

#print axioms static_wave_strong_trace
#print axioms global_ingoing_BF_connection
end AdS4CFT3.Scalar.Thermal.Jost
