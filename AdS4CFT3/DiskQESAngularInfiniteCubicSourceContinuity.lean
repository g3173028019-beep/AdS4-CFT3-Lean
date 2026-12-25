import AdS4CFT3.DiskQESAngularInfinitePhysicalCubicCurrent

/-!
# Locally continuous strong physical source of the true cubic correction

All six actual leading graph jets have continuous strip
representatives. The exact nonlinear cubic current is a
smooth polynomial in these jets with the genuine positive
polar Jacobi weights on any compact interior strip. Its two
divergence summands are continuous there. This identifies
the strong forcing represented by the completed weak
periodic cubic problem.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT
variable {ι : Type*}

theorem actual_infinite_cubic_source_continuous_on_strip {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {b c d : ℝ}
    (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1):
    ContinuousOn (fun x:ℝ×ℝ=>infiniteCubicSourceR n α j x.1 x.2) (Icc b c ×ˢ univ) ∧
    ContinuousOn (fun x:ℝ×ℝ=>infiniteCubicSourceA n α j x.1 x.2) (Icc b c ×ˢ univ) := by
  let S:=Icc b c ×ˢ (univ:Set ℝ)
  let r:=fun x:ℝ×ℝ=>infiniteModeR n α j x.1 x.2
  let e:=fun x:ℝ×ℝ=>infiniteModeA n α j x.1 x.2
  let rr:=fun x:ℝ×ℝ=>infiniteModeRR n α j x.1 x.2
  let ra:=fun x:ℝ×ℝ=>infiniteModeRA n α j x.1 x.2
  let aa:=fun x:ℝ×ℝ=>infiniteModeAA n α j x.1 x.2
  have Z:∀x∈S,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨B.trans_le X.1.1,X.1.2.trans_lt (CD.trans D)⟩
  have ⟨R,E,AA⟩:=actual_infinite_first_angular_jets_continuous_on_strip H α B BC CD D
  have RR:=actual_infinite_second_radial_continuous_on_strip H α B BC CD D
  have RA:=actual_infinite_mixed_jet_continuous_on_strip H α B BC CD D
  have T:ContinuousOn (fun x:ℝ×ℝ=>x.1) S:=continuous_fst.continuousOn
  have P:ContinuousOn (fun x:ℝ×ℝ=>radialWeight x.1) S:=fun x X=>
    ((jacobi_radial_weight_d (Z x X)).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have W:ContinuousOn (fun x:ℝ×ℝ=>angularWeight x.1) S:=fun x X=>
    ((jacobi_angular_weight_d (Z x X)).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have P1:ContinuousOn (fun x:ℝ×ℝ=> -2/x.1^3) S:=by
    intro x X
    have Y:ContinuousAt (fun t:ℝ=> -2/t^3) x.1:=by fun_prop (disch:=exact pow_ne_zero _ (Z x X).1.ne')
    exact (Y.comp continuous_fst.continuousAt).continuousWithinAt
  have W1:ContinuousOn (fun x:ℝ×ℝ=> -(2*x.1-4*x.1^3)/(x.1^2*(1-x.1^2))^2) S:=by
    intro x X
    have Y:ContinuousAt (fun t:ℝ=> -(2*t-4*t^3)/(t^2*(1-t^2))^2) x.1:=by
      fun_prop (disch:=exact pow_ne_zero _ (mul_pos (sq_pos_of_pos (Z x X).1)
        (Renyi.Disk.gap (Z x X).1.le (Z x X).2)).ne')
    exact (Y.comp continuous_fst.continuousAt).continuousWithinAt
  have Q:ContinuousOn (fun x:ℝ×ℝ=>quadratic x.1 (r x) (e x)) S:=
    ((P.mul (R.pow 2)).add (W.mul (E.pow 2))).div_const 2
  have U:ContinuousOn (fun x:ℝ×ℝ=>infiniteCubicMultiplier n α j x.1 x.2) S:=(T.pow 2).mul Q
  have UR:ContinuousOn (fun x:ℝ×ℝ=>infiniteCubicMultiplierR n α j x.1 x.2) S:=
    ((T.const_mul 2).mul Q).add (((T.pow 2).mul
      ((((P1.mul (R.pow 2)).add (P.mul ((R.const_mul 2).mul RR))).add (W1.mul (E.pow 2))).add
        (W.mul ((E.const_mul 2).mul RA)))).div_const 2)
  have UA:ContinuousOn (fun x:ℝ×ℝ=>infiniteCubicMultiplierA n α j x.1 x.2) S:=
    (T.pow 2).mul (((P.mul R).mul RA).add ((W.mul E).mul AA))
  have LR:ContinuousOn (fun x:ℝ×ℝ=>linearRadial (infiniteClosedGraph n α j) x.1 x.2) S:=by
    apply (P.mul R).congr
    intro x X
    change radialWeight x.1*graphRadial (infiniteClosedGraph n α j) x.1 x.2=radialWeight x.1*infiniteModeR n α j x.1 x.2
    rw [infinite_closed_radial_eq n α j (Z x X) x.2,infinite_radial_graph_eq H α (Z x X) x.2]
  have LA:ContinuousOn (fun x:ℝ×ℝ=>linearAngular (infiniteClosedGraph n α j) x.1 x.2) S:=by
    apply (W.mul E).congr
    intro x X
    change angularWeight x.1*graphAngular (infiniteClosedGraph n α j) x.1 x.2=angularWeight x.1*infiniteModeA n α j x.1 x.2
    rw [infinite_closed_angular_eq n α j (Z x X) x.2,infinite_angular_graph_eq H α (Z x X) x.2]
  have ⟨DR,DA⟩:=actual_infinite_current_derivatives_continuous_on_strip H α B BC CD D
  exact ⟨(UR.mul LR).add (U.mul DR),(UA.mul LA).add (U.mul DA)⟩

theorem actual_infinite_cubic_divergence_continuous_on_strip {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {b c d : ℝ}
    (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1):
    ContinuousOn (fun x:ℝ×ℝ=>infiniteCubicSourceR n α j x.1 x.2+infiniteCubicSourceA n α j x.1 x.2) (Icc b c ×ˢ univ) := by
  obtain ⟨R,A⟩:=actual_infinite_cubic_source_continuous_on_strip H α B BC CD D
  exact R.add A

#print axioms actual_infinite_cubic_divergence_continuous_on_strip
end AdS4CFT3.DiskQES.Angular
