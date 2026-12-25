import AdS4CFT3.HydroElectricRNFiniteKDyonicCombinedEinsteinLinearity
import Mathlib.Analysis.Complex.Basic
/-!
# Continuity of the complete covariant Einstein–Maxwell linearization

The direct arbitrary-matrix curvature kernel is polynomial
in the supplied inverse metric and its exact metric derivative
jets. In particular no determinant or blackening inverse
is implicit in these contractions. Prove scalar-entry
continuity in the full jet data before specializing to the
regular EF horizon. This avoids expanding sixteen tensor
rows separately and also applies to the nonextremal family.
-/
noncomputable section
open Set BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant

def TensorC (A:ℝ→Tensor) (X:Set ℝ):Prop:=∀i j,ContinuousOn (fun u=>A u i j) X
structure MetricJetC (G:ℝ→MetricJet) (X:Set ℝ):Prop where
  g:TensorC (fun u=>(G u).g) X
  W:TensorC (fun u=>(G u).W) X
  d:∀a,TensorC (fun u=>(G u).d a) X
  dd:∀a b,TensorC (fun u=>(G u).dd a b) X
structure VariationJetC (H:ℝ→VariationJet) (X:Set ℝ):Prop where
  h:TensorC (fun u=>(H u).h) X
  d:∀a,TensorC (fun u=>(H u).d a) X
  dd:∀a b,TensorC (fun u=>(H u).dd a b) X

variable {X:Set ℝ} {A B:ℝ→Tensor} {G:ℝ→MetricJet} {H:ℝ→VariationJet}
lemma TensorC.const (a:Tensor):TensorC (fun _=>a) X:=fun _ _=>continuousOn_const
lemma TensorC.mm (a:TensorC A X) (b:TensorC B X):TensorC (fun u=>mm (A u) (B u)) X:=by
  intro i j
  exact continuousOn_finsetSum _ (fun k _=>(a i k).mul (b k j))
lemma TensorC.trans (a:TensorC A X):TensorC (fun u=>trans (A u)) X:=fun i j=>a j i
lemma TensorC.trace (a:TensorC A X):ContinuousOn (fun u=>trace (A u)) X:=
  continuousOn_finsetSum _ (fun i _=>a i i)
lemma TensorC.plus (a:TensorC A X) (b:TensorC B X):TensorC (fun u=>tensorPlus (A u) (B u)) X:=
  fun i j=>(a i j).add (b i j)
lemma VariationJetC.plus (g:VariationJetC H X) {K:ℝ→VariationJet} (h:VariationJetC K X):
    VariationJetC (fun u=>variationPlus (H u) (K u)) X:=
  ⟨g.h.plus h.h,fun i=>(g.d i).plus (h.d i),fun i j=>(g.dd i j).plus (h.dd i j)⟩

lemma inverse_var_continuous (g:MetricJetC G X) (h:VariationJetC H X):
    TensorC (fun u=>inverseVar (G u) (H u)) X:=fun i j=>(((g.W.mm h.h).mm g.W) i j).neg
lemma inverse_d_continuous (g:MetricJetC G X) (a:I):
    TensorC (fun u=>inverseD (G u) a) X:=fun i j=>(((g.W.mm (g.d a)).mm g.W) i j).neg
lemma inverse_var_d_continuous (g:MetricJetC G X) (h:VariationJetC H X) (a:I):
    TensorC (fun u=>inverseVarD (G u) (H u) a) X:=by
  intro i j
  let v:=inverse_var_continuous g h
  exact ((((v.mm (g.d a)).mm g.W) i j).add (((g.W.mm (h.d a)).mm g.W) i j) |>.add
    (((g.W.mm (g.d a)).mm v) i j)).neg
lemma lower_continuous {d:ℝ→D1} (C:∀a,TensorC (fun u=>d u a) X) (i j k:I):
    ContinuousOn (fun u=>lower (d u) i j k) X:=
  ((((C j i k).add (C k i j)).sub (C i j k))).div_const 2
lemma lower_d_continuous {dd:ℝ→D2} (C:∀a b,TensorC (fun u=>dd u a b) X) (a i j k:I):
    ContinuousOn (fun u=>lowerD (dd u) a i j k) X:=
  ((((C a j i k).add (C a k i j)).sub (C a i j k))).div_const 2
lemma gamma_continuous (g:MetricJetC G X) (i j k:I):
    ContinuousOn (fun u=>gamma (G u) i j k) X:=
  continuousOn_finsetSum _ (fun l _=>(g.W i l).mul (lower_continuous g.d l j k))
lemma gamma_var_continuous (g:MetricJetC G X) (h:VariationJetC H X) (i j k:I):
    ContinuousOn (fun u=>gammaVar (G u) (H u) i j k) X:=
  continuousOn_finsetSum _ (fun l _=>((inverse_var_continuous g h i l).mul (lower_continuous g.d l j k)).add
    ((g.W i l).mul (lower_continuous h.d l j k)))
lemma gamma_var_d_continuous (g:MetricJetC G X) (h:VariationJetC H X) (a i j k:I):
    ContinuousOn (fun u=>gammaVarD (G u) (H u) a i j k) X:=
  continuousOn_finsetSum _ (fun l _=>(((inverse_var_d_continuous g h a i l).mul (lower_continuous g.d l j k)).add
    ((inverse_var_continuous g h i l).mul (lower_d_continuous g.dd a l j k))).add
    ((inverse_d_continuous g a i l).mul (lower_continuous h.d l j k)) |>.add
    ((g.W i l).mul (lower_d_continuous h.dd a l j k)))
lemma ric_var_continuous (g:MetricJetC G X) (h:VariationJetC H X) (i j:I):
    ContinuousOn (fun u=>RicVar (G u) (H u) i j) X:=by
  unfold RicVar
  apply continuousOn_finsetSum _
  intro l _
  refine ((gamma_var_d_continuous g h l l i j).sub (gamma_var_d_continuous g h j l i l)).add ?_
  exact continuousOn_finsetSum _ (fun m _=>(((gamma_var_continuous g h l l m).mul (gamma_continuous g m i j)).add
    ((gamma_continuous g l l m).mul (gamma_var_continuous g h m i j))).sub
    (((gamma_var_continuous g h l j m).mul (gamma_continuous g m i l)).add
    ((gamma_continuous g l j m).mul (gamma_var_continuous g h m i l))))
lemma square_f_continuous (g:MetricJetC G X) (f:TensorC A X):
    ContinuousOn (fun u=>squareF (G u).W (A u)) X:=(((f.trans.mm g.W).mm f).mm g.W).trace
lemma square_f_var_continuous (g:MetricJetC G X) (h:VariationJetC H X) (f:TensorC A X) (d:TensorC B X):
    ContinuousOn (fun u=>squareFVar (G u) (H u) (A u) (B u)) X:=by
  let v:=inverse_var_continuous g h
  exact (((((d.trans.mm g.W).mm f).mm g.W).trace.add
    ((((f.trans.mm v).mm f).mm g.W).trace)).add
    ((((f.trans.mm g.W).mm d).mm g.W).trace)).add
    ((((f.trans.mm g.W).mm f).mm v).trace)
lemma stress_var_continuous (g:MetricJetC G X) (h:VariationJetC H X) (f:TensorC A X) (d:TensorC B X) (i j:I):
    ContinuousOn (fun u=>stressVar (G u) (H u) (A u) (B u) i j) X:=by
  let v:=inverse_var_continuous g h
  exact (((((d.mm g.W).mm f.trans) i j).add (((f.mm v).mm f.trans) i j)).add
    (((f.mm g.W).mm d.trans) i j)).sub (((h.h i j).mul (square_f_continuous g f)).div_const 4) |>.sub
    (((g.g i j).mul (square_f_var_continuous g h f d)).div_const 4)

theorem EinsteinVar_continuous (g:MetricJetC G X) (h:VariationJetC H X) (f:TensorC A X) (d:TensorC B X)
    (a:ℂ) (i j:I):ContinuousOn (fun u=>EinsteinVar a (G u) (H u) (A u) (B u) i j) X:=
  ((ric_var_continuous g h i j).add ((h.h i j).const_mul 3)).sub
    ((stress_var_continuous g h f d i j).const_mul (2/a))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant
