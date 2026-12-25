import AdS4CFT3.TwistedFlavorPhysicalPotential
import Mathlib.Analysis.Normed.Group.FunctionSeries
/-! # The actual four-flavor local interaction density
Uniform exponential bounds hold right up to the physical walls; the
dilog series, unlike its derivative, remains continuous even on the
closed unit disk. Radial integration of the actual pair kernel fixes
the quadratic macroscopic coefficient with no free additive constant. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Filter Finset MeasureTheory Chamber Chamber.Homotopy Independent RadialBethe
open scoped Topology
theorem disk_cont :ContinuousOn (fun x:ℝ×ℝ=>radial x.2 (-x.1)) {x|0≤x.1}:=by
  let f:=fun (n:ℕ)(x:ℝ×ℝ)=>liTerm x.2 (-x.1) n
  have e(n:ℕ):Continuous (f n):=by unfold f liTerm;fun_prop
  have bound(n:ℕ)(x:ℝ×ℝ)(h:0≤x.1):‖f n x‖≤1/(n:ℝ)^2:=by
    unfold f liTerm;rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (sq_nonneg _)) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (neg_nonpos.mpr h))) |>.trans (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _))
  have C:=continuousOn_tsum (s:={x:ℝ×ℝ|0≤x.1}) (u:=fun n:ℕ=>1/(n:ℝ)^2) (fun n=>(e n).continuousOn) (Real.summable_one_div_nat_pow.mpr (by decide:1<2)) bound
  exact C.congr (fun x hx=>inside (neg_nonpos.mpr hx))
theorem radial_int (θ:ℝ):IntegrableOn (fun s:ℝ=>radial θ (-s)) (Ioi 0):=by
  have H:Continuous (fun s:ℝ=>(s,θ)):=continuous_id.prodMk continuous_const
  have K:Set.MapsTo (fun s:ℝ=>(s,θ)) (Ioi 0) {z:ℝ×ℝ|0≤z.1}:=by intro x hx;change 0≤x;exact (show 0<x from hx).le
  have c:ContinuousOn (fun s:ℝ=>radial θ (-s)) (Ioi 0):=ContinuousOn.comp (g:=fun z:ℝ×ℝ=>radial z.2 (-z.1)) (f:=fun s:ℝ=>(s,θ)) disk_cont H.continuousOn K
  apply ((integrableOn_exp_neg_Ioi 0).const_mul zetaTwo).mono' (c.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa only [mul_comm] using radial_uniform_tail θ hx.le
theorem radial_mass {θ:ℝ}(h:θ∈Icc 0 (2*Real.pi)):
    2*(∫s:ℝ in Ioi 0,radial θ (-s))=g 1 Real.pi θ:=by
  have R: (∫s:ℝ in Ioi 0,radial θ (-s))=∫s:ℝ in Ioi 0,damped 2 (fun n=>Real.sin (n*θ)) s:=by
    apply setIntegral_congr_fun measurableSet_Ioi;intro t ht;change radial θ (-t)=_;rw [inside (neg_nonpos.mpr ht.le)]
    unfold small damped;apply tsum_congr;intro n;unfold liTerm dampTerm;ring
  rw [R];exact (microscopic_bethe_kernel h.1 h.2).1
def mass (p:Region)(q:ℝ):ℝ:=Real.pi^3/4-Real.pi*q^2-Real.pi*(p.α^2+p.β^2)/2+(p.α^2-p.β^2)*q
theorem closed_phases {p:Region}{q:ℝ}(h:q∈Icc (lower p) (upper p)):
    cPlus p q∈Icc 0 (2*Real.pi) ∧ cMinus p q∈Icc 0 (2*Real.pi) ∧ aMinus p q∈Icc 0 (2*Real.pi) ∧ aPlus p q∈Icc 0 (2*Real.pi):=by
  obtain ⟨l,u⟩:=h;unfold lower at l;unfold upper at u
  simp only [Set.mem_Icc,cPlus,cMinus,aMinus,aPlus];refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>linarith [p.total,p.α0,p.β0]
theorem V_integrable (p:Region)(q:ℝ):IntegrableOn (fun s:ℝ=>V p s q) (Ioi 0):=(((radial_int (cPlus p q)).add (radial_int (cMinus p q))).sub (radial_int (aMinus p q))).sub (radial_int (aPlus p q))
theorem V_mass {p:Region}{q:ℝ}(h:q∈Icc (lower p) (upper p)):2*(∫s:ℝ in Ioi 0,V p s q)=mass p q:=by
  obtain ⟨A,B,C,D⟩:=closed_phases h
  have add:IntegrableOn (fun s:ℝ=>radial (cPlus p q) (-s)+radial (cMinus p q) (-s)) (Ioi 0):=(radial_int _).add (radial_int _)
  have sub:IntegrableOn (fun s:ℝ=>radial (cPlus p q) (-s)+radial (cMinus p q) (-s)-radial (aMinus p q) (-s)) (Ioi 0):=add.sub (radial_int _)
  change 2*(∫s:ℝ in Ioi 0,radial (cPlus p q) (-s)+radial (cMinus p q) (-s)-radial (aMinus p q) (-s)-radial (aPlus p q) (-s))=_
  rw [integral_sub sub (radial_int _),integral_sub add (radial_int _),integral_add (radial_int _) (radial_int _),mul_sub,mul_sub,mul_add,radial_mass A,radial_mass B,radial_mass C,radial_mass D]
  unfold g mass cPlus cMinus aMinus aPlus;ring
def Vbound:ℝ:=4*zetaTwo
theorem V_exp (p:Region)(q:ℝ){s:ℝ}(hs:0≤s):|V p s q|≤Vbound*Real.exp (-s):=by
  have Z(θ:ℝ):|radial θ (-s)|≤Real.exp (-s)*zetaTwo:=by simpa only [Real.norm_eq_abs] using radial_uniform_tail θ hs
  have E(a b:ℝ):|a-b|≤|a|+|b|:=by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  let A:=radial (cPlus p q) (-s);let B:=radial (cMinus p q) (-s);let C:=radial (aMinus p q) (-s);let D:=radial (aPlus p q) (-s)
  change |A+B-C-D|≤4*zetaTwo*Real.exp (-s)
  have za:|A|≤_:=Z (cPlus p q);have zb:|B|≤_:=Z (cMinus p q);have zc:|C|≤_:=Z (aMinus p q);have zd:|D|≤_:=Z (aPlus p q)
  nlinarith [E (A+B-C) D,E (A+B) C,abs_add_le A B]
theorem radial_fall (p:Region)(q:ℝ):Tendsto (fun s:ℝ=>V p s q) atTop (𝓝 0):=by
  have H:Tendsto (fun s:ℝ=>Vbound*Real.exp (-s)) atTop (𝓝 0):=by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul Vbound
  apply squeeze_zero_norm' _ H;filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs;simpa only [Real.norm_eq_abs] using V_exp p q hs
theorem strict_decrease {p:Region}{q:ℝ}(h:Independent.allowed p q):StrictAnti (fun s=>V p s q):=by
  apply strictAnti_of_deriv_neg;intro s;rw [(V_t h s).deriv]
  have z:=Baryonic.chi_phase (sa_window h s);unfold phK;linarith [z.1]
theorem V_positive {p:Region}{q:ℝ}(h:Independent.allowed p q)(s:ℝ):0<V p s q:=by
  have D:=strict_decrease h;have lim:=radial_fall p q
  have ne:0≤V p (s+1) q:=le_of_tendsto lim ((eventually_ge_atTop (s+1)).mono (fun t ht=>D.antitone ht))
  exact ne.trans_lt (D (by linarith:s<s+1))
#print axioms V_mass
#print axioms V_exp
#print axioms V_positive
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

