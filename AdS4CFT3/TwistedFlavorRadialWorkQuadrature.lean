import AdS4CFT3.TwistedFlavorHandleMacroscopicWork
/-!
# Closed endpoint quadrature for the continuum absolute radial work

The middle physical chamber crosses t=0. Replacing |t| by plus or
minus t throughout that chamber would give a wrong absolute moment
for nonsymmetric four-flavor data. Split at its exact affine zero.
The resulting expression has no quadratures, unknown moments, or
inverse differences of coincident *flavors*.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set MeasureTheory FlavorCertificate Independent
open AdS4CFT3.Twisted

def workPrimitive (a b l r u:ℝ) : ℝ :=
  a*l*u+(a*(r-l)+l*(b-a))*u^2/2+(b-a)*(r-l)*u^3/3
def crossFraction (a b:ℝ) : ℝ := -a/(b-a)

theorem work_primitive (a b l r u:ℝ) :
    (∫s in (0:ℝ)..u,mix a b s*mix l r s)=workPrimitive a b l r u := by
  have D(s:ℝ):HasDerivAt (workPrimitive a b l r) (mix a b s*mix l r s) s:=by
    let A:=a*l;let B:=a*(r-l)+l*(b-a);let C:=(b-a)*(r-l)
    have h:=(((hasDerivAt_id s).const_mul A).add ((((hasDerivAt_id s).pow 2).const_mul B).div_const 2)).add
      ((((hasDerivAt_id s).pow 3).const_mul C).div_const 3)
    convert h using 1
    · funext x;dsimp [workPrimitive,A,B,C]
    · dsimp [A,B,C,mix];ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>D s)
    ((show Continuous (fun s=>mix a b s*mix l r s) by unfold mix;fun_prop).intervalIntegrable _ _)]
  simp [workPrimitive]

theorem signed_affine_side {a b:ℝ} (l r:ℝ) :
    (b≤0→a≤0→(∫s in (0:ℝ)..1,|mix a b s| * mix l r s)= -workPrimitive a b l r 1) ∧
    (0≤a→0≤b→(∫s in (0:ℝ)..1,|mix a b s| * mix l r s)=workPrimitive a b l r 1) := by
  constructor
  · intro B A
    rw [←work_primitive,←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr;intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
    have sign:mix a b s≤0:=add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) A)
      (mul_nonpos_of_nonneg_of_nonpos hs.1 B)
    change |mix a b s| * mix l r s= -(mix a b s*mix l r s)
    rw [abs_of_nonpos sign,neg_mul]
  · intro A B;rw [←work_primitive]
    apply intervalIntegral.integral_congr;intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
    change |mix a b s| * mix l r s=mix a b s*mix l r s
    rw [abs_of_nonneg (show 0≤mix a b s from add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) A) (mul_nonneg hs.1 B))]

theorem crossed_affine_work {a b:ℝ} (A:a<0) (B:0<b) (l r:ℝ) :
    (∫s in (0:ℝ)..1,|mix a b s| * mix l r s)=
      workPrimitive a b l r 1-2*workPrimitive a b l r (crossFraction a b) := by
  let z:=crossFraction a b;let f:=fun s=>mix a b s*mix l r s;let g:=fun s=>|mix a b s| * mix l r s
  have pos:0<b-a:=by linarith
  have zp:0≤z:=div_nonneg (neg_nonneg.mpr A.le) pos.le
  have zo:z≤1:=(div_le_one pos).mpr (by linarith)
  have root:a+(b-a)*z=0:=by dsimp [z,crossFraction];field_simp [pos.ne'];ring
  have m(s:ℝ):mix a b s=a+(b-a)*s:=by unfold mix;ring
  have cf:Continuous f:=by unfold f mix;fun_prop
  have cg:Continuous g:=by unfold g mix;fun_prop
  have left:(∫s in (0:ℝ)..z,g s)= -(∫s in (0:ℝ)..z,f s):=by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr;intro s hs;rw [Set.uIcc_of_le zp] at hs
    have neg:mix a b s≤0:=by rw [m];linarith only [root,mul_le_mul_of_nonneg_left hs.2 pos.le]
    dsimp only [g,f];rw [abs_of_nonpos neg,neg_mul]
  have right:(∫s in z..(1:ℝ),g s)=∫s in z..(1:ℝ),f s:=by
    apply intervalIntegral.integral_congr;intro s hs;rw [Set.uIcc_of_le zo] at hs
    have non:0≤mix a b s:=by rw [m];linarith only [root,mul_le_mul_of_nonneg_left hs.1 pos.le]
    dsimp only [g,f];rw [abs_of_nonneg non]
  have fg:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cg.intervalIntegrable 0 z) (cg.intervalIntegrable z 1)
  have ff:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 z) (cf.intervalIntegrable z 1)
  rw [left,right] at fg
  have total:(∫s in (0:ℝ)..1,f s)=workPrimitive a b l r 1:=work_primitive .. 
  have mid:(∫s in (0:ℝ)..z,f s)=workPrimitive a b l r z:=work_primitive ..
  change (∫s in (0:ℝ)..1,g s)=workPrimitive a b l r 1-2*workPrimitive a b l r z
  linarith only [fg,ff,total,mid]

def absoluteMassFormula (D:Charges) (μ:ℝ) : ℝ :=
  let a:=tA D μ;let b:=tB D μ;let c:=tC D μ;let d:=tD D μ
  let l:=L D μ;let r:=R D μ
  (b-a)*(-workPrimitive a b 0 l 1)+
  (c-b)*(workPrimitive b c l r 1-2*workPrimitive b c l r (crossFraction b c))+
  (d-c)*workPrimitive c d r 0 1

theorem exact_absolute_mass_quadrature {D:Charges} (H:D.positive) (ord:D.ordered) {μ:ℝ} (hp:0<μ) :
    (∫t:ℝ,|t| * rho D μ t)=absoluteMassFormula D μ := by
  let a:=tA D μ;let b:=tB D μ;let c:=tC D μ;let d:=tD D μ
  let l:=L D μ;let r:=R D μ
  have A:a<0:=div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) H.2.2.1
  have B:b<0:=div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) H.2.2.2
  have C:0<c:=div_pos hp H.2.1;have D':0<d:=div_pos hp H.1
  have I:=evalSite_integral (F:=fun t r _=>|t| * r) H ord hp (by simp) (by unfold continuousTest;fun_prop)
  change (∫t:ℝ,|t| * rho D μ t)=(b-a)*(∫s in (0:ℝ)..1,|mix a b s| * mix 0 l s)+
    (c-b)*(∫s in (0:ℝ)..1,|mix b c s| * mix l r s)+(d-c)*(∫s in (0:ℝ)..1,|mix c d s| * mix r 0 s) at I
  rw [(signed_affine_side 0 l).1 B.le A.le,crossed_affine_work B C,
    (signed_affine_side r 0).2 C.le D'.le] at I;exact I

theorem level_radial_work {D:Charges} (H:D.positive) (ord:D.ordered) {k:ℝ} (hk:0<k) :
    k*(∫t:ℝ,|t| * rhoLevel D k t)=Real.sqrt k*absoluteMassFormula D (price D) := by
  let d:=Real.sqrt k;let μ:=price D;let f:=fun t:ℝ=>|t| * rho D μ t
  have dp:0<d:=Real.sqrt_pos.mpr hk;have sq:d^2=k:=Real.sq_sqrt hk.le
  have row(t:ℝ):|t| * rhoLevel D k t=f (d*t):=by
    dsimp [f,rhoLevel,d,μ];rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)];ring
  simp only [row,integral_scale dp]
  have I:(∫t:ℝ,f t)=absoluteMassFormula D μ:=exact_absolute_mass_quadrature H ord (price_pos H)
  rw [I,←sq,Real.sqrt_sq dp.le]
  change d^2*(d⁻¹*absoluteMassFormula D μ)=d*absoluteMassFormula D μ
  field_simp [dp.ne']

#print axioms level_radial_work
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
