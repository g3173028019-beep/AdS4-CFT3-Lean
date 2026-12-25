import AdS4CFT3.RankOneBFMolien
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! Absolutely convergent projected Fock supercharacters on any finite
list of zero-lines. Bosons have all nonnegative occupations; fermions
have two states, with a minus sign at occupation one. The discrete
charge projection is a theorem about the full infinite state sum. -/
noncomputable section
namespace AdS4CFT3.DiscreteFock
open MeasureTheory Complex Filter RankOneBF RankOneBFMolien
open scoped BigOperators Topology
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def box (M:ℕ):Finset (ι→ℕ):=Fintype.piFinset (fun _=>Finset.range (M+1))
theorem cofinal:Tendsto (box (ι:=ι)) atTop atTop:=by
  apply tendsto_atTop.mpr;intro s
  let N:=s.sup (fun x=>Finset.univ.sup x)
  filter_upwards [eventually_ge_atTop N] with M hM
  intro x hx;apply Fintype.mem_piFinset.mpr;intro i;apply Finset.mem_range.mpr
  exact Nat.lt_succ_of_le (((Finset.le_sup (f:=x) (Finset.mem_univ i)).trans (Finset.le_sup (f:=fun x=>Finset.univ.sup x) hx)).trans hM)
def tensor (f:ι→ℕ→ℂ) (p:ι→ℕ):ℂ:=∏i,f i (p i)
theorem tensor_abs (f:ι→ℕ→ℂ) (H:∀i,Summable fun n=>‖f i n‖):
    Summable fun p=>‖tensor f p‖:=by
  classical
  apply summable_of_sum_le (c:=∏i,∑'n,‖f i n‖) (fun _=>norm_nonneg _)
  intro s
  obtain ⟨M,hm⟩:∃M,s⊆box M:=(Filter.Tendsto.eventually cofinal (eventually_ge_atTop s)).exists
  calc
    _≤∑p∈box M,‖tensor f p‖:=Finset.sum_le_sum_of_subset_of_nonneg hm (by intros;positivity)
    _=∏i,∑n∈Finset.range (M+1),‖f i n‖:=by simp only [tensor,norm_prod,box];exact Finset.sum_prod_piFinset _ (fun i n=>‖f i n‖)
    _≤_:=Finset.prod_le_prod₀ (by intros;positivity) fun i _=>(H i).sum_le_tsum _ (fun _ _=>norm_nonneg _)
theorem tensor_series (f:ι→ℕ→ℂ) (S:ι→ℂ) (H:∀i,HasSum (f i) (S i)):
    HasSum (tensor f) (∏i,S i):=by
  have A:Summable (tensor f):=(tensor_abs f (fun i=>(H i).summable.norm)).of_norm
  have L:Tendsto (fun M=>∑p∈box M,tensor f p) atTop (𝓝 (∏i,S i)):=by
    simp only [box,tensor,Finset.sum_prod_piFinset]
    apply tendsto_finsetProd;intro i _;exact (H i).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have orig:Tendsto (fun M=>∑p∈box M,tensor f p) atTop (𝓝 (∑'p,tensor f p)):=A.hasSum.comp cofinal
  exact tendsto_nhds_unique orig L ▸ A.hasSum
def line (ferm:Bool) (x:ℂ) (n:ℕ):ℂ:=if ferm then (if n=0 then 1 else 0)+(if n=1 then -x else 0) else x^n
def single (ferm:Bool) (x:ℂ):ℂ:=if ferm then 1-x else (1-x)⁻¹
theorem line_series (ferm:Bool) {x:ℂ} (h:ferm=false→‖x‖<1):HasSum (line ferm x) (single ferm x):=by
  cases ferm with
  | false=>exact hasSum_geometric_of_norm_lt_one (h rfl)
  | true=>unfold line single;simpa only [if_true,sub_eq_add_neg] using (hasSum_ite_eq (0:ℕ) (1:ℂ)).add (hasSum_ite_eq (1:ℕ) (-x))
theorem monomial_line (f:Bool) (x r:ℂ) (q:ℤ) (n:ℕ):
    line f (x*r^q) n=line f x n*(r^q)^n:=by
  cases f with
  | false=>simp [line,mul_pow]
  | true=>by_cases h:n=0 <;>by_cases g:n=1 <;>simp [line,h,g,mul_comm]
def charge (q:ι→ℤ) (Q:ℤ) (p:ι→ℕ):ℤ:=Q+∑i,q i*(p i:ℤ)
def coefficient (f:ι→Bool) (x:ι→ℂ) (p:ι→ℕ):ℂ:=tensor (fun i=>line (f i) (x i)) p
def character (f:ι→Bool) (x:ι→ℂ) (q:ι→ℤ) (Q:ℤ) (r:ℂ):ℂ:=r^Q*∏i,single (f i) (x i*r^(q i))
theorem zproduct {ν:Type*} (s:Finset ν) (g:ν→ℤ) {r:ℂ} (nz:r≠0):∏i∈s,r^(g i)=r^(∑i∈s,g i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert a s h ih=>simp [h,ih,zpow_add₀ nz]
theorem mode_series (f:ι→Bool) (x:ι→ℂ) (q:ι→ℤ) (Q:ℤ) (r:ℂ) (unit:‖r‖=1)
    (h:∀i,f i=false→‖x i‖<1):
    HasSum (fun p:ι→ℕ=>coefficient f x p*r^(charge q Q p)) (character f x q Q r):=by
  have nz:r≠0:=by intro e;simp [e] at unit
  have hi (i:ι):f i=false→‖x i*r^(q i)‖<1:=by intro z;simpa [norm_mul,norm_zpow,unit] using h i z
  have T:=(tensor_series (fun i=>line (f i) (x i*r^q i)) _ (fun i=>line_series _ (hi i))).mul_left (r^Q)
  apply T.congr_fun;intro p;unfold coefficient charge tensor;simp_rw [monomial_line];rw [Finset.prod_mul_distrib]
  have P:(∏i,(r^q i)^(p i))=r^(∑i,q i*(p i:ℤ)):=by
    simp_rw [←zpow_natCast (r^(_ :ℤ)),←zpow_mul]
    exact zproduct _ _ nz
  rw [P,zpow_add₀ nz];ring
theorem torsion_norm (k j:ℕ):‖unitRoot k^j‖=1:=by
  rw [norm_pow,unitRoot,Complex.norm_exp];simp [Complex.div_natCast_re,Complex.mul_re]
theorem avg_charge (k:ℕ) [NeZero k] (Q:ℤ):avg k (fun r=>r^Q)=if (k:ℤ)∣Q then 1 else 0:=by
  unfold avg
  have E (j:ℕ):(unitRoot k^j)^Q=(unitRoot k^Q)^j:=by rw [←zpow_natCast,←zpow_natCast (unitRoot k^Q),←zpow_mul,←zpow_mul,Int.mul_comm]
  simp_rw [E];exact unit_filter k Q
def projected (k:ℕ) (f:ι→Bool) (x:ι→ℂ) (q:ι→ℤ) (Q:ℤ) (p:ι→ℕ):ℂ:=
  if (k:ℤ)∣charge q Q p then coefficient f x p else 0
theorem supertrace (k:ℕ) [NeZero k] (f:ι→Bool) (x:ι→ℂ) (q:ι→ℤ) (Q:ℤ) (h:∀i,f i=false→‖x i‖<1):
    HasSum (projected k f x q Q) (avg k (character f x q Q)):=by
  have S (j:ℕ):=mode_series f x q Q (unitRoot k^j) (torsion_norm k j) h
  have Z:HasSum (fun p:ι→ℕ=>∑j∈Finset.range k,coefficient f x p*(unitRoot k^j)^(charge q Q p))
      (∑j∈Finset.range k,character f x q Q (unitRoot k^j)):=hasSum_sum (fun j _=>S j)
  apply (Z.mul_left ((k:ℂ)⁻¹)).congr_fun;intro p;rw [←Finset.mul_sum,mul_left_comm]
  change _=coefficient f x p*avg k (fun r=>r^(charge q Q p))
  rw [avg_charge];split_ifs <;>simp_all [projected]
end AdS4CFT3.DiscreteFock
#print axioms AdS4CFT3.DiscreteFock.supertrace
