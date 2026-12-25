import AdS4CFT3.TwistedRankTwoRadial
import AdS4CFT3.TwistedPairedWeight
/-! # Exact solution of all four finite multiplicative BAEs at N=2, k=1
The interval root of the explicit scalar equation furnishes distinct
holonomies in each gauge group. Reality of the high-gauge equations and
reciprocity of the second low equation are identities of rational maps. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.RankTwo
open Complex Finset Set
def x0 (r:ℝ):ℂ:= -(r:ℂ)/(p r)
def two (r:ℝ):Fin 2→ℂ:=![x0 r,(x0 r)⁻¹]
theorem x_ne {r:ℝ}(hr:0<r):x0 r≠0:=div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hr.ne')) (p_nz _)
theorem norm_x {r:ℝ}(hr:0<r):‖x0 r‖=r:=by rw [x0,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hr.le,p_abs,div_one]
theorem x_conj (r:ℝ):starRingEnd ℂ (x0 r)= -(r:ℂ)*p r:=by rw [x0,map_div₀,map_neg,Complex.conj_ofReal,p_conj,div_inv_eq_mul]
theorem two_nz {r:ℝ}(hr:0<r)(i:Fin 2):two r i≠0:=by fin_cases i <;>simp [two,x_ne hr]
theorem two_injective {r:ℝ}(h:3≤r):Function.Injective (two r):=by
  have hr:0<r:=by linarith
  have neq:x0 r≠(x0 r)⁻¹:=by
    intro Q;have E:=congrArg norm Q;rw [norm_inv,norm_x hr] at E
    have H:=(mul_eq_one_iff_eq_inv₀ hr.ne').mpr E;nlinarith
  intro i j e;fin_cases i <;>fin_cases j <;>simp_all [two]
def z2 (r:ℝ):Point 2:=paired (two r)
def zratio (r:ℝ)(i j:Fin 2):ℂ:=z2 r (high j)/z2 r (low i)
theorem ratio00 {r:ℝ}(hr:0<r):zratio r 0 0=p r^2:=by
  have hrC:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  change starRingEnd ℂ (x0 r)/x0 r=_;rw [x_conj,x0];field_simp [p_nz,hrC]
theorem ratio01 {r:ℝ}(hr:0<r):zratio r 0 1=1/(r:ℂ)^2:=by
  have hrC:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  change starRingEnd ℂ ((x0 r)⁻¹)/x0 r=_;rw [map_inv₀,x_conj,x0];field_simp [p_nz,hrC]
theorem ratio10 (r:ℝ):zratio r 1 0=(zratio r 0 1)⁻¹:=by
  change starRingEnd ℂ (x0 r)/(x0 r)⁻¹=(starRingEnd ℂ ((x0 r)⁻¹)/x0 r)⁻¹
  rw [map_inv₀,inv_div,div_inv_eq_mul,div_inv_eq_mul,mul_comm]
theorem ratio11 (r:ℝ):zratio r 1 1=(zratio r 0 0)⁻¹:=by
  change starRingEnd ℂ ((x0 r)⁻¹)/(x0 r)⁻¹=(starRingEnd ℂ (x0 r)/x0 r)⁻¹
  rw [map_inv₀,inv_div,inv_div_inv]
theorem zratio_nonzero {r:ℝ}(hr:0<r)(i j:Fin 2):zratio r i j≠0:=by
  exact div_ne_zero (by simpa [z2,high,paired] using two_nz hr j) (two_nz hr i)
theorem low_mirror {r:ℝ}(hr:0<r):multiplicative 1 (z2 r) (low 1)=(multiplicative 1 (z2 r) (low 0))⁻¹:=by
  change (x0 r)⁻¹^1*(∏j:Fin 2,FiniteBethe.hyper (zratio r 1 j))= ((x0 r)^1*(∏j:Fin 2,FiniteBethe.hyper (zratio r 0 j)))⁻¹
  rw [Fin.prod_univ_two,Fin.prod_univ_two,ratio10,ratio11,
    hyper_reciprocal (zratio_nonzero hr 0 1),hyper_reciprocal (zratio_nonzero hr 0 0)];simp [mul_comm]
theorem finite_solution {r:ℝ}(h:3≤r)(hz:eqn r=0):z2 r∈solutionSet 2 1:=by
  have hr:0<r:=by linarith
  have e:(r:ℂ)*(((A r-B r)/(A r+B r):ℝ)^2:ℂ)=1:=by exact_mod_cast root_fixed h hz
  have L:multiplicative 1 (z2 r) (low 0)=1:=by
    change (x0 r)^1*(∏j:Fin 2,FiniteBethe.hyper (zratio r 0 j))=1
    rw [pow_one,Fin.prod_univ_two,ratio00 hr,ratio01 hr,p_scatter hr,minus_phase_diag h,x0]
    calc
      _=(r:ℂ)*(((A r-B r)/(A r+B r):ℝ)^2:ℂ):=by field_simp [p_nz]
      _=1:=e
  have F(i:Fin 2):multiplicative 1 (z2 r) (low i)=1 :=by
    fin_cases i
    · exact L
    · change multiplicative 1 (z2 r) (low 1)=1;rw [low_mirror hr,L,inv_one]
  intro u;cases u with
  | inl i=>exact F i
  | inr i=>
    have C:=paired_multiplicative 1 (two r) (two_nz hr) (low i)
    change starRingEnd ℂ (multiplicative 1 (z2 r) (low i))=multiplicative 1 (z2 r) (high i) at C
    rw [F i,map_one] at C;exact C.symm
theorem exists_finite_solution:∃r∈Icc (3:ℝ) 4,z2 r∈solutionSet 2 1 ∧ Function.Injective (two r):=by
  obtain ⟨r,hr,hz⟩:=root_interval;exact ⟨r,hr,finite_solution hr.1 hz,two_injective hr.1⟩
#print axioms exists_finite_solution
end AdS4CFT3.Twisted.AlgebraicBethe.RankTwo
