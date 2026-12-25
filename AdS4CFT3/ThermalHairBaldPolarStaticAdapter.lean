import AdS4CFT3.ThermalHairBaldPolarBackward
import AdS4CFT3.ThermalHairBaldPolarStaticBoundary
import AdS4CFT3.ThermalHairBaldPolarEulerTraces
import Mathlib.Analysis.Calculus.LHopital

/-!
# Exact inverse of the undivided static Einstein pencil and its first UV correction

At zero frequency the usual constraint involving 1/z is not an equation.
Direct substitution into the polynomial Hamiltonian evolution proves
that the same smooth reconstruction actually solves the *undivided*
static problem. The first normal correction is derived from the bulk
ODE, not postulated as a boundary expansion: r(P-P∞) tends to −λU∞.
Together these facts preserve both the source and the subleading metric.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
open Set Filter Complex
open scoped Topology

theorem inverse_polynomial {r lam : ℂ} (rn : r≠0) (fr : f r≠0) (ln : lam+2≠0) (u p γ M : ℂ) :
    decodedD r lam 0 u p (p/f r) ((0^2/f r+lam/r^2)*u)=
      polynomialVelocity r 1 (f r) (2*r) 0 0 M γ lam 0 (decode r lam 0 u p) ∧
      lam*(decode r lam 0 u p) 1/(2*r^2)=0 :=by
  constructor
  · funext i;fin_cases i <;> dsimp [decode,decodedD,hCoeff,hCoeffD,polynomialVelocity,hamiltonLoad,pack] <;>
      field_simp [rn,fr,ln] <;> dsimp [f] <;> ring
  · simp [decode,pack]

theorem inverse_static {lam : ℂ} (n : lam+2≠0) {u p : ℝ→ℂ} (S : Propagates lam 0 u p) (γ : ℂ) (M : ℝ→ℂ) :
    Equations lam γ M (reconstruct lam 0 u p) :=by
  constructor
  · intro r er i
    apply (decoded_jet er lam 0 (S.field r er) (S.normal r er) i).congr_deriv
    exact congrFun (inverse_polynomial (nonzero_radius er) (speed_nonzero er) n (u r) (p r) γ (M r)).1 i
  · intro r er;exact (inverse_polynomial (nonzero_radius er) (speed_nonzero er) n (u r) (p r) γ (M r)).2

theorem round_trip_static {r lam : ℂ} (rn : r≠0) (fr : f r≠0) (ln : lam≠0) (nl : lam+2≠0) (u p : ℂ) :
    U r lam (decode r lam 0 u p)=u ∧ P r lam (decode r lam 0 u p)=p :=by
  dsimp [U,P,decode,hCoeff,pack];constructor <;> field_simp [rn,fr,ln,nl] <;> dsimp [f] <;> ring

theorem next_from_jet {p v : ℝ→ℂ} {P V : ℂ} (pl : Tendsto p atTop (𝓝 P)) (vl : Tendsto v atTop (𝓝 V))
    (der : ∀r : ℝ,1<r → HasDerivAt p (((r^2)⁻¹:ℝ) • v r) r) :
    Tendsto (fun r : ℝ=>(r:ℂ)*(p r-P)) atTop (𝓝 (-V)) :=by
  have real_projection (T : ℂ→L[ℝ]ℝ) : Tendsto (fun r : ℝ=>r*T (p r-P)) atTop (𝓝 (-T V)):=by
    let g:=fun r : ℝ=>r⁻¹;let q:=fun r : ℝ=> -(r^2)⁻¹
    have gp (r : ℝ) (er : r∈Ioi (1:ℝ)):HasDerivAt g (q r) r:=hasDerivAt_inv (zero_lt_one.trans er).ne'
    have qr (r : ℝ) (er : r∈Ioi (1:ℝ)):q r≠0:=neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (zero_lt_one.trans er).ne'))
    have jd (r : ℝ) (er : r∈Ioi (1:ℝ)):HasDerivAt (fun x=>T (p x-P)) ((r^2)⁻¹*T (v r)) r:=by
      have h:=T.hasFDerivAt.comp_hasDerivAt r ((der r er).sub_const P)
      simpa only [Function.comp_def,map_smul,smul_eq_mul] using h
    have zero:Tendsto (fun r=>T (p r-P)) atTop (𝓝 0):=by
      have h:=T.continuous.continuousAt.tendsto.comp (pl.sub_const P);simpa only [Function.comp_def,sub_self,map_zero] using h
    have limit:Tendsto (fun r : ℝ=>((r^2)⁻¹*T (v r))/q r) atTop (𝓝 (-T V)):=by
      apply (T.continuous.continuousAt.tendsto.comp vl).neg.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r er
      dsimp [q];field_simp [pow_ne_zero 2 er.ne'] <;> ring
    have h:=HasDerivAt.lhopital_zero_atTop_on_Ioi jd gp qr zero (tendsto_inv_atTop_zero (𝕜:=ℝ)) limit
    exact h.congr' (Eventually.of_forall (fun r=>by dsimp [g];rw [div_inv_eq_mul,mul_comm]))
  have R:=((Complex.continuous_ofReal.tendsto _).comp (real_projection Complex.reCLM))
  have I₀:=(((Complex.continuous_ofReal.tendsto _).comp (real_projection Complex.imCLM)).mul_const Complex.I)
  have f (r : ℝ):((r*(p r-P).re:ℝ):ℂ)+((r*(p r-P).im:ℝ):ℂ)*Complex.I=(r:ℂ)*(p r-P):=by
    push_cast;rw [mul_assoc,←mul_add,Complex.re_add_im]
  have g:((-(V.re):ℝ):ℂ)+((-(V.im):ℝ):ℂ)*Complex.I= -V:=by
    push_cast;rw [neg_mul,←neg_add,Complex.re_add_im]
  exact g ▸ (R.add I₀).congr' (Eventually.of_forall f)

theorem static_normal_correction {lam : ℂ} {u p : ℝ→ℂ} {A B : ℂ}
    (P : Propagates lam 0 u p) (U : Tendsto u atTop (𝓝 A)) (N : Tendsto p atTop (𝓝 B)) :
    Tendsto (fun r : ℝ=>(r:ℂ)*(p r-B)) atTop (𝓝 (-(lam*A))) :=by
  apply next_from_jet N (U.const_mul lam)
  intro r er;apply (P.normal r er).congr_deriv
  simp only [zero_pow (by decide : 2≠0),zero_div,zero_add,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
  ring

#print axioms inverse_static
#print axioms static_normal_correction
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
