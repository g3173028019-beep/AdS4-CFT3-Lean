import AdS4CFT3.HydroElectricRNFiniteKThroatLadder
import AdS4CFT3.HydroElectricRNFiniteKIRDimensions
/-!
# Exact zero-temperature AdS₂ ingoing integral-dimension tower

At κ=0 the scaled radial lapse is 6R². For positive Laplace s,
t=s/(6R), the wave obeys t²ψ''−(t²+l(l+1))ψ=0. Factoring the
decaying horizon phase e^(−t) and using x=1/t leaves
x²P''+2(x+1)P'−l(l+1)P=0. The polynomial tower below proves the
half-integer modified Bessel solutions directly, with unit regular
horizon amplitude, and checks both actual radial momentum equations.
No T→0 limit of the global AdS₄ wave has been assumed.
-/
noncomputable section
open Real Complex Polynomial Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeThroat
open ThroatLadder (Poly eigen)

def op (l:ℕ) (P:Poly):Poly:=X^2*derivative (derivative P)+2*(X+1)*derivative P-C (eigen l)*P
def raise (l:ℕ) (P:Poly):Poly:=X^2*derivative P+(1+C ((l:ℂ)+1)*X)*P

theorem intertwine (l:ℕ) (P:Poly):
    op (l+1) (raise l P)=X^2*derivative (op l P)+(1+C ((l:ℂ)+1)*X+2*X)*op l P:=by
  unfold op raise eigen
  simp [derivative_mul,derivative_add,derivative_sub,derivative_pow, derivative_C,
    Polynomial.derivative_ofNat,Polynomial.derivative_X,Nat.cast_add,map_add,map_mul]
  rw [show (C (2:ℂ):Poly)=2 from map_natCast (C:ℂ→+*Poly) 2]
  ring

def mode:ℕ→Poly
  | 0=>1
  | l+1=>raise l (mode l)

theorem mode_solves (l:ℕ):op l (mode l)=0:=by
  induction l with
  | zero=>simp [mode,op,eigen]
  | succ l ih=>rw [mode,intertwine,ih];simp

theorem mode_tip (l:ℕ):(mode l).eval 0=1:=by
  induction l with
  | zero=>simp [mode]
  | succ l ih=>simp [mode,raise,ih]

def value (l:ℕ) (x:ℝ):ℂ:=(mode l).eval (x:ℂ)
def valueD (l:ℕ) (x:ℝ):ℂ:=(derivative (mode l)).eval (x:ℂ)
def valueDD (l:ℕ) (x:ℝ):ℂ:=(derivative (derivative (mode l))).eval (x:ℂ)

lemma value_deriv (l:ℕ) (x:ℝ):HasDerivAt (value l) (valueD l x) x:=
  (mode l).hasDerivAt (x:ℂ) |>.comp_ofReal
lemma value_second (l:ℕ) (x:ℝ):HasDerivAt (valueD l) (valueDD l x) x:=
  (derivative (mode l)).hasDerivAt (x:ℂ) |>.comp_ofReal

theorem value_equation (l:ℕ) (x:ℝ):
    (x:ℂ)^2*valueDD l x+2*((x:ℂ)+1)*valueD l x-eigen l*value l x=0:=by
  have q:=congrArg (fun P:Poly=>P.eval (x:ℂ)) (mode_solves l)
  simpa [op,value,valueD,valueDD,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_sub] using q

def ePhase (x:ℝ):ℂ:=Complex.exp (-(x:ℂ)⁻¹)
def shape (l:ℕ) (x:ℝ):ℂ:=ePhase x*value l x
def shapeMomentum (s:ℝ) (l:ℕ) (x:ℝ):ℂ:=(s:ℂ)*ePhase x*(value l x+(x:ℂ)^2*valueD l x)

lemma ePhaseD {x:ℝ} (H:0<x):HasDerivAt ePhase (ePhase x/(x:ℂ)^2) x:=by
  have u:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
  apply (((u.fun_inv (ofReal_ne_zero.mpr H.ne')).neg).cexp).congr_deriv
  unfold ePhase;simp only [Pi.neg_apply];ring

lemma shapeD {x:ℝ} (H:0<x) (l:ℕ):HasDerivAt (shape l) (ePhase x/(x:ℂ)^2*(value l x+(x:ℂ)^2*valueD l x)) x:=by
  apply ((ePhaseD H).fun_mul (value_deriv l x)).congr_deriv
  field_simp [ofReal_ne_zero.mpr H.ne'] <;>ring

lemma shapeMomentumD {x:ℝ} (H:0<x) (s:ℝ) (l:ℕ):
    HasDerivAt (shapeMomentum s l)
      ((s:ℂ)*(((x:ℂ)^2)⁻¹+eigen l)*shape l x) x:=by
  have v:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
  apply (((ePhaseD H).const_mul (s:ℂ)).fun_mul ((value_deriv l x).fun_add
    ((v.fun_pow 2).fun_mul (value_second l x)))).congr_deriv
  unfold shape;field_simp [ofReal_ne_zero.mpr H.ne']
  linear_combination (norm:=ring) (s:ℂ)*ePhase x*(x:ℂ)^2*value_equation l x

def xCoord (s R:ℝ):ℝ:=6*R/s
def radialWave (s:ℝ) (l:ℕ) (R:ℝ):ℂ:=shape l (xCoord s R)
def radialMomentum (s:ℝ) (l:ℕ) (R:ℝ):ℂ:=shapeMomentum s l (xCoord s R)

lemma xCoordD (s R:ℝ):HasDerivAt (xCoord s) (6/s) R:=by
  apply (((hasDerivAt_id' R).const_mul 6).div_const s).congr_deriv;simp
lemma xCoord_pos {s R:ℝ} (S:0<s) (H:0<R):0<xCoord s R:=by unfold xCoord;positivity

theorem actual_extreme_throat {s R:ℝ} (S:0<s) (H:0<R) (l:ℕ):
    HasDerivAt (radialWave s l) (radialMomentum s l R/(F2 0 R:ℂ)) R ∧
      HasDerivAt (radialMomentum s l) (((s:ℂ)^2/(F2 0 R:ℂ)+6*eigen l)*radialWave s l R) R:=by
  have s0:(s:ℂ)≠0:=ofReal_ne_zero.mpr S.ne'
  have R0:(R:ℂ)≠0:=ofReal_ne_zero.mpr H.ne'
  have x0:=xCoord_pos S H
  constructor
  · apply ((shapeD x0 l).scomp R (xCoordD s R)).congr_deriv
    unfold radialMomentum shapeMomentum F2 xCoord
    simp [Complex.real_smul];push_cast;field_simp [s0,R0] <;>ring
  · apply ((shapeMomentumD x0 s l).scomp R (xCoordD s R)).congr_deriv
    unfold radialWave F2 xCoord
    simp [Complex.real_smul];push_cast;field_simp [s0,R0] <;>ring

theorem regular_horizon {s:ℝ} (S:0<s) (l:ℕ):
    Tendsto (fun R:ℝ=>value l (xCoord s R)) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have z:xCoord s 0=0:=by simp [xCoord]
  have q:Tendsto (xCoord s) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have T:Tendsto (xCoord s) (𝓝[>](0:ℝ)) (𝓝 (xCoord s 0)):=(xCoordD s 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [z] at T
  have p:value l 0=1:=by simpa [value] using mode_tip l
  rw [←p];exact (value_deriv l 0).continuousAt.tendsto.comp q

theorem decaying_horizon {s:ℝ} (S:0<s) (l:ℕ):
    Tendsto (radialWave s l) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have r:Tendsto (fun R:ℝ=>R⁻¹) (𝓝[>](0:ℝ)) atTop:=tendsto_inv_nhdsGT_zero
  have p:Tendsto (fun R:ℝ=>-(xCoord s R)⁻¹) (𝓝[>](0:ℝ)) atBot:=by
    have q:=r.const_mul_atTop_of_neg (show -(s/6)<0 by linarith)
    apply q.congr'
    filter_upwards [self_mem_nhdsWithin] with R (H:0<R)
    unfold xCoord;field_simp [S.ne',H.ne'] <;>ring
  have E:Tendsto (fun R=>ePhase (xCoord s R)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have q:=Real.tendsto_exp_atBot.comp p
    simpa [ePhase,Complex.norm_exp,←ofReal_inv,Function.comp_def] using q
  change Tendsto (fun R=>ePhase (xCoord s R)*value l (xCoord s R)) _ _
  simpa only [zero_mul] using E.mul (regular_horizon S l)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeThroat
