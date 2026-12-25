import AdS4CFT3.ThermalBFTransfer

/-! The actual zero-balanced horizon Euler integral. Unlike s>0 its
boundary kernel is not dominated by betaRay(0,b); compact radial jets
are controlled instead by the correct integrable betaRay(a,b). -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def bfCore (a b:ℂ)(u y:ℝ):ℂ:=posPower a (y/(y+u))*posPower (-b) (1+y)/(y:ℂ)
lemma bfCore_eq_jet (a b:ℂ){u y:ℝ}(U:0<u)(Y:0<y):thermalJet a b 0 0 u y=bfCore a b u y:=by
  rw[thermalJet,bfCore,posPower_quot _ Y (add_pos Y U)]
  simp only[Complex.ofReal_zero,Nat.cast_zero,add_zero,sub_eq_add_neg,posPower_add,posPower_neg,posPower_one Y];ring
lemma bfCore_as_beta (a b:ℂ){u y:ℝ}(U:0<u)(Y:0<y):
    bfCore a b u y=betaRay a b y*posPower a ((1+y)/(y+u)):=by
  rw[←bfCore_eq_jet a b U Y,thermalJet,betaRay,posPower_quot _ (by positivity) (add_pos Y U)]
  simp only[Complex.ofReal_zero,add_zero,Nat.cast_zero]
  rw[neg_add_rev,posPower_add,posPower_neg,posPower_neg,posPower_neg];field_simp [posPower_ne]
lemma bfJet_meas (a b:ℂ)(s u:ℝ)(j:ℕ):Measurable (thermalJet a b s j u):=by
  unfold thermalJet;exact ((posPower_meas _).mul ((posPower_meas _).comp (measurable_const.add measurable_id))).mul ((posPower_meas _).comp (measurable_id.add_const u))
lemma bfJet_bound {a:ℂ}(A:0<a.re)(b:ℂ)(j:ℕ){u c y:ℝ}(C:0<c)(U:c≤u)(Y:0<y):
    ‖thermalJet a b 0 j u y‖≤((1+1/c)^a.re/c^j)*‖betaRay a b y‖:=by
  have V:0<y+u:=by linarith
  have Q:0<(1+y)/(y+u):=div_pos (by positivity) V
  have H:(1+y)/(y+u)≤1+1/c:=by
    apply (div_le_iff₀ V).mpr
    rw[show (1+1/c)*(y+u)=(c*(y+u)+(y+u))/c by field_simp[C.ne'] <;> ring]
    apply (le_div_iff₀ C).mpr;nlinarith only[C,U,Y, mul_pos C (C.trans_le U)]
  rw[jet_shift a b 0 j V,bfCore_eq_jet a b (C.trans_le U) Y,bfCore_as_beta a b (C.trans_le U) Y,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos V,norm_mul,posPower_norm _ Q]
  calc ‖betaRay a b y‖*((1+y)/(y+u))^a.re/(y+u)^j ≤ ‖betaRay a b y‖*(1+1/c)^a.re/c^j:=
           div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow Q.le H A.le) (norm_nonneg _)) (pow_pos C _) (pow_le_pow_left₀ C.le (by linarith) _)
       _=_:=by ring
theorem bfJet_int {a b:ℂ}(A:0<a.re)(B:0<b.re){u:ℝ}(U:0<u)(j:ℕ):IntegrableOn (thermalJet a b 0 j u) (Ioi 0):=by
  apply ((betaRay_integrable A B).norm.const_mul ((1+1/u)^a.re/u^j)).mono' (bfJet_meas a b 0 u j).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y Y;exact bfJet_bound A b j U le_rfl Y
lemma bfCore_int {a b:ℂ}(A:0<a.re)(B:0<b.re){u:ℝ}(U:0<u):IntegrableOn (bfCore a b u) (Ioi 0):=
  (bfJet_int A B U 0).congr_fun (fun y Y=>bfCore_eq_jet a b U Y) measurableSet_Ioi
lemma bfEuler_core (a b:ℂ){u:ℝ}(U:0<u):eulerMode a b 0 u=∫y in Ioi (0:ℝ),bfCore a b u y:=
  setIntegral_congr_fun measurableSet_Ioi (fun y Y=>bfCore_eq_jet a b U Y)

lemma reciprocal_jac {u y:ℝ}(U:0<u)(Y:0<y)(a b:ℂ):
    abs (-u/y^2) • bfCore a b u (u/y)=bfCore b a u y:=by
  have T:0<u/y:=div_pos U Y;have V:0<1+y:=by positivity
  have R:0<y+u:=add_pos Y U
  have h1:(u/y)/(u/y+u)=1/(1+y):=by field_simp [Y.ne',U.ne',V.ne'] <;> ring
  have h2:1+u/y=(y+u)/y:=by field_simp [Y.ne'] <;> ring
  rw[bfCore,bfCore,h1,h2,posPower_quot _ zero_lt_one V,posPower_at_one,one_mul,posPower_quot _ R Y,posPower_quot _ Y R,neg_neg,abs_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr U) (sq_pos_of_pos Y)),Complex.real_smul]
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr Y.ne',Complex.ofReal_ne_zero.mpr U.ne'] <;> ring

/-- Exact a↔b symmetry of the endpoint Euler integral via its Mellin
involution y↦u/y, without analytic continuation in any mass. -/
theorem bfEuler_symmetric (a b:ℂ){u:ℝ}(U:0<u):eulerMode a b 0 u=eulerMode b a 0 u:=by
  let t:ℝ→ℝ:=fun y=>u/y
  have I:t '' Ioi (0:ℝ)=Ioi 0:=by
    ext y;constructor
    · rintro ⟨z,Z,rfl⟩;exact div_pos U Z
    · intro Y;refine ⟨u/y,div_pos U Y,?_⟩;change u/(u/y)=y;field_simp [U.ne',(show 0<y from Y).ne']
  have J:InjOn t (Ioi 0):=fun x X y Y h=>by
    change u/x=u/y at h;have T:=(div_eq_div_iff (show 0<x from X).ne' (show 0<y from Y).ne').mp h;exact (mul_left_cancel₀ U.ne' T).symm
  have D:∀y∈Ioi (0:ℝ),HasDerivWithinAt t (-u/y^2) (Ioi 0) y:=by
    intro y Y;apply HasDerivAt.hasDerivWithinAt
    exact ((hasDerivAt_const y u).div (hasDerivAt_id' y) (show 0<y from Y).ne').congr_deriv (by simp)
  have V:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi D J (bfCore a b u)
  rw[I] at V;rw[bfEuler_core a b U,bfEuler_core b a U,V]
  exact setIntegral_congr_fun measurableSet_Ioi (fun y Y=>reciprocal_jac U Y a b)
#print axioms bfEuler_symmetric
end
end AdS4CFT3.Scalar.Thermal
