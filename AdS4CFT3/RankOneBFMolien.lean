import AdS4CFT3.RankOneBFProjection
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! Exact cyclic-holonomy sums for the shifted two-boson sector. Only
ordinary finite characters and a differentiated geometric sum are used.
The magnetic-flux prescription itself is in RankOneBFProjection. -/
noncomputable section
namespace AdS4CFT3.RankOneBFMolien
open Complex Filter RankOneBF
open scoped BigOperators Topology
def avg (k:ℕ) (f:ℂ→ℂ):ℂ:=(k:ℂ)⁻¹*∑j∈Finset.range k,f (unitRoot k^j)
theorem torsion (k:ℕ) [NeZero k] (j:ℕ):(unitRoot k^j)^k=1:=by
  rw [←pow_mul,Nat.mul_comm,pow_mul,show unitRoot k^k=1 from (Complex.isPrimitiveRoot_exp k (NeZero.ne k)).pow_eq_one,one_pow]
theorem no_pole (k:ℕ) [NeZero k] {y:ℂ} (hy:y^k≠1) (j:ℕ):1-y*unitRoot k^j≠0:=by
  intro z;apply hy
  have e:y*unitRoot k^j=1:=(sub_eq_zero.mp z).symm
  apply_fun (fun v:ℂ=>v^k) at e;simpa [mul_pow,torsion] using e
theorem monomial (k:ℕ) [NeZero k] (d:ℕ):avg k (fun r=>r^d)=if k∣d then 1 else 0:=by
  have e (j:ℕ):(unitRoot k^j)^d=(unitRoot k^d)^j:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  unfold avg;simp_rw [e];simpa only [zpow_natCast,Int.natCast_dvd_natCast] using unit_filter k (d:ℤ)
theorem geom_point (k:ℕ) [NeZero k] {y:ℂ} (hy:y^k≠1) (j:ℕ):
    (1-y*unitRoot k^j)⁻¹=(1-y^k)⁻¹*∑a∈Finset.range k,y^a*(unitRoot k^j)^a:=by
  have g:=geom_sum_mul_neg (y*unitRoot k^j) k
  rw [mul_pow,torsion,mul_one] at g
  simp only [mul_pow] at g
  have H:1-y^k≠0:=sub_ne_zero.mpr (Ne.symm hy)
  have W:=no_pole k hy j
  apply (mul_left_inj' W).mp;field_simp [W,H] <;>linear_combination -g
theorem avg_geom (k:ℕ) [NeZero k] {y:ℂ} (hy:y^k≠1):
    avg k (fun r=>(1-y*r)⁻¹)=(1-y^k)⁻¹:=by
  unfold avg;simp_rw [geom_point k hy];rw [←Finset.mul_sum,mul_left_comm,Finset.sum_comm,Finset.mul_sum]
  have f (a:ℕ):(k:ℂ)⁻¹*∑j∈Finset.range k,y^a*(unitRoot k^j)^a=y^a*(if k∣a then 1 else 0):=by
    rw [←Finset.mul_sum,mul_left_comm,←monomial];rfl
  simp_rw [f]
  have e (a:ℕ) (ha:a∈Finset.range k):(k∣a)↔a=0:=by
    have b:=Finset.mem_range.mp ha
    constructor
    · intro h;by_contra hn;exact (Nat.not_le_of_gt b) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
    · rintro rfl;exact dvd_zero _
  have c:(∑a∈Finset.range k,y^a*(if k∣a then 1 else 0))=1:=by
    calc
      _=∑a∈Finset.range k,if a=0 then (1:ℂ) else 0:=by
        apply Finset.sum_congr rfl;intro a ha;by_cases h:a=0 <;>simp [h,e a ha]
      _=_:=by simp [Nat.pos_of_ne_zero (NeZero.ne k)]
  rw [c,mul_one]
theorem distinct (k:ℕ) [NeZero k] {u v:ℂ} (hu:u^k≠1) (hv:v^k≠1) (ne:u≠v):
    avg k (fun r=>r/((1-u*r)*(1-v*r)))=
      ((1-u^k)⁻¹-(1-v^k)⁻¹)/(u-v):=by
  have q (j:ℕ): (unitRoot k^j)/((1-u*unitRoot k^j)*(1-v*unitRoot k^j))=
      ((1-u*unitRoot k^j)⁻¹-(1-v*unitRoot k^j)⁻¹)/(u-v):=by
    rw [inv_sub_inv (no_pole k hu j) (no_pole k hv j)];apply (eq_div_iff (sub_ne_zero.mpr ne)).2
    rw [div_mul_eq_mul_div];congr 1;ring
  rw [←avg_geom k hu,←avg_geom k hv];unfold avg;simp_rw [q];rw [←Finset.sum_div,Finset.sum_sub_distrib];ring
theorem degenerate (k:ℕ) [NeZero k] {y:ℂ} (hy:y^k≠1):
    avg k (fun r=>y*r/(1-y*r)^2)=k*y^k/(1-y^k)^2:=by
  have P (j:ℕ):HasDerivAt (fun x:ℂ=>(1-x*unitRoot k^j)⁻¹) (unitRoot k^j/(1-y*unitRoot k^j)^2) y:=by
    convert (((hasDerivAt_const y (1:ℂ)).sub ((hasDerivAt_id y).mul_const (unitRoot k^j))).inv (no_pole k hy j)) using 1 <;> first | rfl | (funext x;simp <;>ring) | (try simp <;>ring)
  have W:HasDerivAt (fun x:ℂ=>avg k (fun r=>(1-x*r)⁻¹)) (avg k (fun r=>r/(1-y*r)^2)) y:=
    (HasDerivAt.fun_sum (u:=Finset.range k) fun j _=>P j).const_mul _
  have h₀:1-y^k≠0:=sub_ne_zero.mpr (Ne.symm hy)
  have G:HasDerivAt (fun x:ℂ=>(1-x^k)⁻¹) ((k:ℂ)*y^(k-1)/(1-y^k)^2) y:=by
    convert (((hasDerivAt_const y (1:ℂ)).sub ((hasDerivAt_id y).pow k)).inv h₀) using 1 <;> first | rfl | (funext x;simp <;>ring) | (try simp <;>ring)
  have loc:∀ᶠ x in 𝓝 y,avg k (fun r=>(1-x*r)⁻¹)=(1-x^k)⁻¹:=by
    filter_upwards [(continuous_id.pow k).continuousAt.eventually_ne hy] with x hx;exact avg_geom k hx
  have H:=W.unique (G.congr_of_eventuallyEq loc)
  have E:y*y^(k-1)=y^k:=by rw [←pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne k))]
  have A:avg k (fun r=>y*r/(1-y*r)^2)=y*avg k (fun r=>r/(1-y*r)^2):=by
    unfold avg;simp_rw [mul_div_assoc];rw [←Finset.mul_sum];ring
  rw [A,H];linear_combination (k:ℂ)/(1-y^k)^2*E
theorem series (k:ℕ) [NeZero k] {y:ℂ} (h:‖y‖<1):
    HasSum (fun n:ℕ=>((k*n:ℕ):ℂ)*y^(k*n)) (avg k (fun r=>y*r/(1-y*r)^2)):=by
  have h':‖y^k‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg y) h (NeZero.ne k)
  have H:= (hasSum_coe_mul_geometric_of_norm_lt_one h').mul_left (k:ℂ)
  have nz:y^k≠1:=by intro e;rw [e,norm_one] at h';exact lt_irrefl _ h'
  rw [degenerate k nz];convert H using 1
  · funext n;push_cast;rw [pow_mul];ring
  · ring
end AdS4CFT3.RankOneBFMolien
#print axioms AdS4CFT3.RankOneBFMolien.degenerate
#print axioms AdS4CFT3.RankOneBFMolien.series
