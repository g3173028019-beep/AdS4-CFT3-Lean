import AdS4CFT3.TwistedShortRange
import Mathlib.Algebra.Field.GeomSum
/-! # Finite Bethe neighbours: their actual lattice sum, including endpoint loss
This step has no continuum eigenvalue integral as an input. For a locally
uniform sequence with mesh h in the blown-up separation, and m neighbours,
h→0⁺ and m h→∞ give the microscopic interaction polynomial at constant
local slope D and phase. Modes are uniformly dominated down to p=1. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Filter Set Finset
open scoped Topology
def meshMass (b h:ℝ)(m:ℕ):ℝ:=h*∑j∈Finset.range m,Real.exp (-b*h)^(j+1)
theorem mesh_as_exponentials (b h:ℝ)(m:ℕ):meshMass b h m=
    h*∑j∈Finset.range m,Real.exp (-b*h*(j+1)):=by
  unfold meshMass;congr 1;apply Finset.sum_congr rfl;intro i hi
  rw [←Real.exp_nat_mul];congr 1;push_cast;ring
theorem mesh_exact {b h:ℝ}(hb:0<b)(hh:0<h)(m:ℕ):meshMass b h m=
    h/(Real.exp (b*h)-1)*(1-Real.exp (-(b*h*(m:ℝ)))):=by
  let z:=Real.exp (-b*h)
  have hz:0<z:=Real.exp_pos _
  have hlt:z<1:=by dsimp [z];rw [Real.exp_lt_one_iff];nlinarith
  have hp:z^m=Real.exp (-(b*h*(m:ℝ))):=by dsimp [z];rw [←Real.exp_nat_mul];congr 1;ring
  have hi:Real.exp (b*h)=1/z:=by dsimp [z];rw [neg_mul,Real.exp_neg,one_div,inv_inv]
  change h*∑j∈Finset.range m,z^(j+1)=_
  simp_rw [pow_succ];rw [←Finset.sum_mul,geom_sum_eq hlt.ne,←hp,hi]
  field_simp [hz.ne',sub_ne_zero.mpr hlt.ne,sub_ne_zero.mpr hlt.ne'] <;>ring
theorem mesh_bounds {b h:ℝ}(hb:0<b)(hh:0<h)(m:ℕ):
    0≤meshMass b h m ∧ meshMass b h m≤1/b:=by
  refine ⟨by unfold meshMass;positivity,?_⟩
  rw [mesh_exact hb hh]
  have he:0<Real.exp (b*h)-1:=by rw [sub_pos,Real.one_lt_exp_iff];positivity
  calc
    _≤h/(Real.exp (b*h)-1)*1:= by gcongr;linarith [Real.exp_pos (-(b*h*(m:ℝ)))]
    _≤1/b:=by rw [mul_one,div_le_div_iff₀ he hb];nlinarith [Real.add_one_le_exp (b*h)]
theorem mesh_limit {b:ℝ}(hb:0<b){h:ℕ→ℝ}{m:ℕ→ℕ}
    (hh:Tendsto h atTop (𝓝[>] 0))(hm:Tendsto (fun N=>h N*(m N:ℝ)) atTop atTop):
    Tendsto (fun N=>meshMass b (h N) (m N)) atTop (𝓝 (1/b)):=by
  have hd:HasDerivAt (fun x:ℝ=>Real.exp (b*x)) b 0:=by
    simpa using (hasDerivAt_const_mul (x:=0) b).exp
  have hd':Tendsto (fun x:ℝ=>x/(Real.exp (b*x)-1)) (𝓝[>] 0) (𝓝 (1/b)):=by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using hd.tendsto_slope_zero_right.inv₀ hb.ne'
  have ht:Tendsto (fun N=>Real.exp (-(b*h N*(m N:ℝ)))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_assoc] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hm.const_mul_atTop hb)
  have hz:= (hd'.comp hh).mul (tendsto_const_nhds (x:=1) |>.sub ht)
  simp only [sub_zero,mul_one,Function.comp_def] at hz
  exact hz.congr' ((tendsto_nhdsWithin_iff.1 hh).2.mono fun N hN=>(mesh_exact hb hN (m N)).symm)
def latticeInteraction (p:ℕ)(A:ℕ→ℝ)(D h:ℝ)(m:ℕ):ℝ:=
  ∑'n:ℕ,A n/(n:ℝ)^p*meshMass (n*D) h m
theorem lattice_interaction_limit {p:ℕ}(hp:0<p)(A:ℕ→ℝ){M D:ℝ}
    (hb:∀n,|A n|≤M)(hD:0<D){h:ℕ→ℝ}{m:ℕ→ℕ}
    (hh:Tendsto h atTop (𝓝[>] 0))(hm:Tendsto (fun N=>h N*(m N:ℝ)) atTop atTop):
    Tendsto (fun N=>latticeInteraction p A D (h N) (m N)) atTop
      (𝓝 ((1/D)*(∑'n:ℕ,A n/(n:ℝ)^(p+1)))):=by
  unfold latticeInteraction;rw [←tsum_mul_left]
  have hs:Summable (fun n:ℕ=>(M/D)/(n:ℝ)^(p+1)):=by
    simpa only [div_eq_mul_inv,one_mul] using
      (Real.summable_one_div_nat_pow.mpr (show 1<p+1 by omega)).mul_left (M/D)
  apply tendsto_tsum_of_dominated_convergence hs
  · intro n;by_cases hn:n=0
    · simp [hn,zero_pow hp.ne',tendsto_const_nhds]
    · have hn':0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
      have hm':= (mesh_limit (mul_pos hn' hD) hh hm).const_mul (A n/(n:ℝ)^p)
      convert hm' using 1;rw [pow_succ];field_simp <;>ring
  · filter_upwards [(tendsto_nhdsWithin_iff.1 hh).2] with N hN
    intro n;by_cases hn:n=0
    · simp [hn,zero_pow hp.ne']
    · have hn':0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
      obtain ⟨l,u⟩:=mesh_bounds (mul_pos hn' hD) hN (m N)
      rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_nonneg (pow_nonneg hn'.le _),abs_of_nonneg l]
      have hM:0≤M:= (abs_nonneg _).trans (hb n)
      calc
        _≤M/(n:ℝ)^p*(1/(n*D)):=by gcongr;exact hb n
        _= _:=by rw [pow_succ];ring
theorem finite_neighbour_kernel {D θ:ℝ}(hD:0<D)(hl:0≤θ)(hr:θ≤2*Real.pi)
    {h:ℕ→ℝ}{m:ℕ→ℕ}(hh:Tendsto h atTop (𝓝[>] 0))(hm:Tendsto (fun N=>h N*(m N:ℝ)) atTop atTop):
    Tendsto (fun N=>2*latticeInteraction 2 (fun n=>Real.sin (n*θ)) D (h N) (m N)) atTop
      (𝓝 (g 1 Real.pi θ/D)) ∧
    Tendsto (fun N=>2*latticeInteraction 1 (fun n=>Real.cos (n*θ)) D (h N) (m N)) atTop
      (𝓝 (gp 1 Real.pi θ/D)):=by
  constructor
  · have h':=(lattice_interaction_limit (by norm_num:0<2) (fun n=>Real.sin (n*θ)) (fun _=>Real.abs_sin_le_one _) hD hh hm).const_mul 2
    rw [(tri_fourier hl hr).tsum_eq] at h';convert h' using 1;ring
  · have h':=(lattice_interaction_limit (by norm_num:0<1) (fun n=>Real.cos (n*θ)) (fun _=>Real.abs_cos_le_one _) hD hh hm).const_mul 2
    rw [(di_fourier hl hr).tsum_eq] at h';convert h' using 1;ring
#print axioms finite_neighbour_kernel
end AdS4CFT3.Twisted

