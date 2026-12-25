import AdS4CFT3.HydroElectricRNDyonicDCMatter
/-!
# Actual Maxwell radial-density evolution in the driven dyonic plane

Mixed inverse metric and two-form variations are both included in
δ(√−g F^{ai}); the trace of the off-diagonal metric perturbation is
zero. The pieces linear in boundary time cancel from J^i. The time
derivative of √−g F^{ti}, however, is nonzero, which explains why the
raw radial electric current is *not* conserved for a thermal drive.
-/
noncomputable section
set_option maxHeartbeats 550000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCMaxwell
open DCGeometry Stationary Ricci AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor

def G (r U:ℝ) (i j:I):ℝ:=if i=j then (if i=0 then U else if i=1 then -U⁻¹ else (r^2)⁻¹) else 0
def XG (r U:ℝ) (H L:ℂ) (i j:I):ℝ:=
  if i=0 then -U/r^2*xy L j else if j=0 then -U/r^2*xy L i else
  if i=1 then 1/(U*r^2)*xy H j else if j=1 then 1/(U*r^2)*xy H i else 0
def F (r n b:ℝ) (i j:I):ℝ:=n/r^2*DCMatter.pair 0 1 i j+b*DCMatter.pair 2 3 i j
def XF (K T:ℂ) (i j:I):ℝ:=
  K.re*DCMatter.pair 0 2 i j+K.im*DCMatter.pair 0 3 i j+T.re*DCMatter.pair 1 2 i j+T.im*DCMatter.pair 1 3 i j

def fluxDensity (r:ℝ) (g dg f df:I→I→ℝ) (a i:I) (e:ℝ):ℝ:=
  r^2*∑m:I,∑k:I,(g a m+e*dg a m)*(g i k+e*dg i k)*(f m k+e*df m k)
def tangent (r:ℝ) (g dg f df:I→I→ℝ) (a i:I):ℝ:=
  r^2*∑m:I,∑k:I,((dg a m*g i k+g a m*dg i k)*f m k+g a m*g i k*df m k)

theorem true_variation (r:ℝ) (g dg f df:I→I→ℝ) (a i:I):
    HasDerivAt (fluxDensity r g dg f df a i) (tangent r g dg f df a i) 0:=by
  have d (x y:ℝ):HasDerivAt (fun e:ℝ=>x+e*y) y 0:=by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum;intro m _
  apply HasDerivAt.fun_sum;intro k _
  apply (((d _ _).fun_mul (d _ _)).fun_mul (d _ _)).congr_deriv;simp

def temporal (r U n b A:ℝ) (H L E Z:ℂ):ℂ:=
  (E-(A:ℂ)*Z)/(U:ℂ)-(b/(U*r^2):ℝ)*rot H-(n/r^2:ℝ)*L

theorem coordinate_projection {r U:ℝ} (rp:0<r) (up:0<U) (n b A:ℝ) (H L X E Z:ℂ) (i:I) (hi:i=2 ∨ i=3):
    let T:=-E+(A:ℂ)*Z
    let dens:=tangent r (G r U) (XG r U H L) (F r n b) (XF X T);
    -dens 0 i=xy (DCMatter.flux r U n b H L X) i ∧ dens 1 i=xy (temporal r U n b A H L E Z) i:=by
  rcases hi with rfl|rfl <;>constructor <;>
    norm_num [tangent,G,XG,F,XF,DCMatter.pair,DCMatter.flux,temporal,xy,rot,
      Fin.sum_univ_four,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im] <;>
    simp only [←Complex.ofReal_inv,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_div,Complex.ofReal_re,Complex.ofReal_im] <;>
    field_simp [rp.ne',up.ne'] <;>ring

theorem time_dependence {r U:ℝ} (rp:0<r) (up:0<U) (n b A t:ℝ) (H L X E Z:ℂ):
    let Ht:=H-(t:ℂ)*U*Z;let Xt:=X+(t:ℂ)*(n/r^2:ℝ)*Z
    DCMatter.flux r U n b Ht L Xt=DCMatter.flux r U n b H L X ∧
    temporal r U n b A Ht L E Z=temporal r U n b A H L E Z+(t:ℂ)*(b/r^2:ℝ)*rot Z:=by
  dsimp only;unfold DCMatter.flux temporal rot;push_cast;constructor <;>
    field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr up.ne'] <;>ring

theorem actual_maxwell_evolution {r U:ℝ} (rp:0<r) (up:0<U) (n b A:ℝ) (H L X E Z:ℂ):
    (∀t:ℝ,DCMatter.flux r U n b (H-(t:ℂ)*U*Z) L (X+(t:ℂ)*(n/r^2:ℝ)*Z)=DCMatter.flux r U n b H L X) ∧
    HasDerivAt (fun t:ℝ=>temporal r U n b A (H-(t:ℂ)*U*Z) L E Z) ((b/r^2:ℝ)*rot Z) 0:=by
  refine ⟨fun t=>(time_dependence rp up n b A t H L X E Z).1,?_⟩
  rw [funext (fun t=>(time_dependence rp up n b A t H L X E Z).2)]
  have C:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 0:=by simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
  apply (((C.mul_const (b/r^2:ℝ)).mul_const (rot Z)).const_add _).congr_deriv;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCMaxwell
