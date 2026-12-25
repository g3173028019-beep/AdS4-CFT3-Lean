import AdS4CFT3.TwistedSaddle
/-! # Boundary-saturated Bethe tails, interpolation, and normalization
All of t,ρ,ρδv,Y are affine in the local parameter on each chamber. The
affine formulas also describe limiting configurations with a collapsed
tail, including equal fugacities, without singular inverse differences. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Charges MeasureTheory
theorem mid_bae_data {D:Charges}(H:D.positive)(μ u:ℝ):
    let (t,r,w):=midCell D μ u
    t=D.sum*w-D.e*r ∧ μ=D.e*w+D.T*r := by
  rcases H with ⟨ha,hb,hc,hd⟩
  simp only [midCell,mix,tB,tC,L,R,sum,e,T]
  constructor <;>field_simp [ha.ne',hb.ne',hc.ne',hd.ne', (add_pos ha hc).ne',
    (add_pos hb hc).ne',(add_pos ha hd).ne'] <;> ring
theorem left_bae_data {D:Charges}(H:D.positive)(μ u:ℝ):
    let (t,r,w,Y):=leftCell D μ u
    w=(-D.c)*r ∧ μ= -D.c*t+(-D.sum*D.c^2-2*D.e*D.c+D.T)*r ∧
      -Y=residual D t r w := by
  rcases H with ⟨ha,hb,hc,hd⟩
  simp only [leftCell,residual,mix,tA,tB,L,sum,e,T]
  refine ⟨by ring,?_,?_⟩ <;>field_simp [ha.ne',hb.ne',hc.ne',hd.ne',(add_pos ha hc).ne',(add_pos hb hc).ne'] <;> ring
theorem right_bae_data {D:Charges}(H:D.positive)(μ u:ℝ):
    let (t,r,w,Y):=rightCell D μ u
    w=D.a*r ∧ μ=D.a*t+(-D.sum*D.a^2+2*D.e*D.a+D.T)*r ∧
      Y=residual D t r w := by
  rcases H with ⟨ha,hb,hc,hd⟩
  simp only [rightCell,residual,mix,tC,tD,R,sum,e,T]
  refine ⟨by ring,?_,?_⟩ <;>field_simp [ha.ne',hb.ne',hc.ne',hd.ne',(add_pos ha hc).ne',(add_pos ha hd).ne'] <;> ring
theorem mid_voltage_strict {D:Charges}(H:D.positive){μ:ℝ}(hm:0<μ){u:ℝ}(hu:0<u)(hu':u<1):
    let (_,r,w):=midCell D μ u;
    -D.c<w/r ∧ w/r<D.a := by
  have hP:=(cell_positive H hm hu hu').2.1
  rcases H with ⟨ha,hb,hc,hd⟩
  have hl:0<L D μ:=by unfold L;positivity
  have hr:0<R D μ:=by unfold R;positivity
  change 0<mix (L D μ) (R D μ) u at hP
  simp only [midCell];rw [lt_div_iff₀ hP,div_lt_iff₀ hP];unfold mix
  constructor
  · nlinarith only [mul_pos (mul_pos hu hr) (add_pos ha hc)]
  · nlinarith only [mul_pos (mul_pos (sub_pos.mpr hu') hl) (add_pos ha hc)]
/-- Integrating in u∈[0,1], including the coordinate Jacobian, is the
integral in the physical eigenvalue coordinate t. -/
def cellMass (D:Charges)(μ:ℝ):ℝ:=
  (tB D μ-tA D μ)*(∫u in (0:ℝ)..1,(leftCell D μ u).2.1)+
  (tC D μ-tB D μ)*(∫u in (0:ℝ)..1,(midCell D μ u).2.1)+
  (tD D μ-tC D μ)*(∫u in (0:ℝ)..1,(rightCell D μ u).2.1)
theorem mix_integral (a b:ℝ):(∫u in (0:ℝ)..1,mix a b u)=(a+b)/2 := by
  have hh (u:ℝ):HasDerivAt (fun t:ℝ=>a*t+(b-a)*t^2/2) (mix a b u) u:=by
    convert ((hasDerivAt_id u).const_mul a).add ((((hasDerivAt_id u).pow 2).const_mul (b-a)).div_const 2) using 1 <;> simp only [Pi.add_def,Pi.pow_apply,id_eq] <;> dsimp [mix] <;>ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hh x)
    ((show Continuous (mix a b) by unfold mix;fun_prop).intervalIntegrable _ _)];ring
theorem mass_exact {D:Charges}(H:D.positive)(μ:ℝ):cellMass D μ=μ^2/(2*D.prod):=by
  rcases H with ⟨ha,hb,hc,hd⟩
  simp only [cellMass,leftCell,midCell,rightCell,mix_integral,tA,tB,tC,tD,L,R,prod]
  field_simp [ha.ne',hb.ne',hc.ne',hd.ne',(add_pos ha hc).ne',(add_pos hb hc).ne',(add_pos ha hd).ne'] <;>ring
theorem chemical_potential {D:Charges}(H:D.positive){μ:ℝ}(hm:0≤μ):
    cellMass D μ=1 ↔ μ=Real.sqrt (2*D.prod) := by
  have hp:0<D.prod:=by rcases H with ⟨ha,hb,hc,hd⟩;unfold prod;positivity
  rw [mass_exact H];constructor
  · intro hh;symm;apply (Real.sqrt_eq_iff_eq_sq (by positivity) hm).mpr
    rw [div_eq_iff (by positivity:2*D.prod≠0),one_mul] at hh;exact hh.symm
  · rintro rfl;rw [Real.sq_sqrt (by positivity),div_self (by positivity)]
#print axioms mid_bae_data
#print axioms left_bae_data
#print axioms chemical_potential
end AdS4CFT3.Twisted
