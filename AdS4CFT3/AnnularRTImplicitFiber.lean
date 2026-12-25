import AdS4CFT3.AnnularRTUnsignedPatches
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Physical polar fibers from the implicit-function theorem

The angular fiber through a regular surface point is not proposed as
an independent family of curves. A nonzero actual angular derivative
makes a C¹ graph on which the angle is constant. Its tangent, and the
tangent of the other two embedding coordinates, have exactly the
Schur-complement velocities used in the H³ coarea Jacobian. The graph
is unique as a germ; this handles a genuine non-axisymmetric chart.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.AnnularRT

abbrev ChartLinear := ℝ×ℝ→L[ℝ]ℝ

theorem chart_basis_split (D : ChartLinear) (s x : ℝ) : D (s,x)=s*D (1,0)+x*D (0,1) := by
  have e : (s,x)=s • ((1,0):ℝ×ℝ)+x • ((0,1):ℝ×ℝ) := by simp
  rw [e,map_add,map_smul,map_smul]; rfl

theorem right_regular_invertible (D : ChartLinear) (nz : D (0,1)≠0) :
    (D ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let inv : ℝ→L[ℝ]ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (1/D (0,1))
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=inv)
  · ext
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,ContinuousLinearMap.id_apply,inv,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    rw [chart_basis_split D]; field_simp [nz]; simp
  · ext
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,ContinuousLinearMap.id_apply,inv,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    rw [chart_basis_split D]; field_simp [nz]

theorem graph_velocity {f : ℝ×ℝ→ℝ} {s x v : ℝ} {g : ℝ→ℝ} {D : ChartLinear}
    (F : HasFDerivAt f D (s,x)) (G : HasDerivAt g v s) (hit : g s=x) :
    HasDerivAt (fun t=>f (t,g t)) (D (1,0)+v*D (0,1)) s := by
  have a := (hasDerivAt_id' s).prodMk G
  have ff : HasFDerivAt f D (s,g s) := hit ▸ F
  apply (ff.comp_hasDerivAt s a).congr_deriv
  rw [chart_basis_split D]; ring

theorem actual_partials {f : ℝ×ℝ→ℝ} {p : ℝ×ℝ} {D : ChartLinear} (F : HasFDerivAt f D p) :
    deriv (fun s=>f (s,p.2)) p.1=D (1,0) ∧ deriv (fun x=>f (p.1,x)) p.2=D (0,1) := by
  obtain ⟨s,x⟩ := p
  constructor
  · simpa only [zero_mul,add_zero] using (graph_velocity F (hasDerivAt_const s x) rfl).deriv
  · exact (F.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))).deriv

theorem regular_level_graph {f : ℝ×ℝ→ℝ} {p : ℝ×ℝ} (F : ContDiffAt ℝ 1 f p)
    (nz : fderiv ℝ f p (0,1)≠0) :
    ∃g:ℝ→ℝ,g p.1=p.2 ∧ ContDiffAt ℝ 1 g p.1 ∧
      (∀ᶠ z in 𝓝 p,f z=f p ↔ g z.1=z.2) ∧ (∀ᶠ s in 𝓝 p.1,f (s,g s)=f p) ∧
      HasDerivAt g (-(fderiv ℝ f p (1,0))/fderiv ℝ f p (0,1)) p.1 := by
  let D := fderiv ℝ f p
  have I := right_regular_invertible D nz
  let g := F.implicitFunction (by decide) I
  have hit : g p.1=p.2 := F.implicitFunction_apply_self (by decide) I
  have smooth := F.contDiffAt_implicitFunction (by decide) I
  have dg : HasDerivAt g (deriv g p.1) p.1 := (smooth.differentiableAt (by decide)).hasDerivAt
  have onLevel : ∀ᶠ s in 𝓝 p.1,f (s,g s)=f p := F.eventually_apply_implicitFunction (by decide) I
  have d := graph_velocity (F.differentiableAt (by decide)).hasFDerivAt dg hit
  have k := (hasDerivAt_const p.1 (f p)).congr_of_eventuallyEq onLevel
  have eq := d.unique k
  refine ⟨g,hit,smooth,F.eventually_apply_eq_iff_implicitFunction (by decide) I,onLevel,dg.congr_deriv ?_⟩
  apply (eq_div_iff nz).mpr; linarith only [eq]

theorem local_level_tangent (m : PolarMap) {s x : ℝ}
    (F : ContDiffAt ℝ 1 (Function.uncurry m.θ) (s,x))
    (T : DifferentiableAt ℝ (Function.uncurry m.t) (s,x)) (U : DifferentiableAt ℝ (Function.uncurry m.u) (s,x))
    (R : (m.jet s x).φx≠0) (I : m.t s x∈Ioo (0:ℝ) 1) :
    ∃g:ℝ→ℝ,g s=x ∧ (∀ᶠ z in 𝓝 (s,x),m.θ z.1 z.2=m.θ s x ↔ g z.1=z.2) ∧
      VelocityAt (fun y=>m.immersed y (g y))
        (polarTangent (m.t s x) (m.u s x) (m.θ s x) ((m.jet s x).ts-(m.jet s x).φs*(m.jet s x).tx/(m.jet s x).φx)
          ((m.jet s x).us-(m.jet s x).φs*(m.jet s x).ux/(m.jet s x).φx) 0) s := by
  let D := fderiv ℝ (Function.uncurry m.θ) (s,x)
  have P := actual_partials (F.differentiableAt (by decide)).hasFDerivAt
  have S : (m.jet s x).φs=D (1,0) := P.1
  have X : (m.jet s x).φx=D (0,1) := P.2
  obtain ⟨g,hit,_,unique,onLevel,dg⟩ := regular_level_graph F (X ▸ R)
  have pT := actual_partials T.hasFDerivAt
  have pU := actual_partials U.hasFDerivAt
  have V := graph_velocity T.hasFDerivAt dg hit
  have W := graph_velocity U.hasFDerivAt dg hit
  have k := (hasDerivAt_const s (m.θ s x)).congr_of_eventuallyEq onLevel
  refine ⟨g,hit,unique,?_⟩
  have tv : HasDerivAt (fun y=>m.t y (g y)) ((m.jet s x).ts-(m.jet s x).φs*(m.jet s x).tx/(m.jet s x).φx) s := by
    apply V.congr_deriv
    change _=deriv (fun j=>m.t j x) s-(m.jet s x).φs*deriv (m.t s) x/(m.jet s x).φx
    rw [S,X,show deriv (fun j=>m.t j x) s=_ from pT.1,show deriv (m.t s) x=_ from pT.2]; ring
  have uv : HasDerivAt (fun y=>m.u y (g y)) ((m.jet s x).us-(m.jet s x).φs*(m.jet s x).ux/(m.jet s x).φx) s := by
    apply W.congr_deriv
    change _=deriv (fun j=>m.u j x) s-(m.jet s x).φs*deriv (m.u s) x/(m.jet s x).φx
    rw [S,X,show deriv (fun j=>m.u j x) s=_ from pU.1,show deriv (m.u s) x=_ from pU.2]; ring
  have z := true_polar_tangent (s:=s) (t:=fun y=>m.t y (g y)) (u:=fun y=>m.u y (g y)) (φ:=fun y=>m.θ y (g y)) (show m.t s (g s)∈Ioo (0:ℝ) 1 from hit ▸ I) tv uv k
  simpa only [hit,PolarMap.immersed] using z

#print axioms regular_level_graph
#print axioms local_level_tangent
end AdS4CFT3.AnnularRT
