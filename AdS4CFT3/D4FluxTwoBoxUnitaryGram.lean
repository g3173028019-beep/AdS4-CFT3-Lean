import AdS4CFT3.D4FluxTwoBoxUnitaryWaves
import AdS4CFT3.D4FluxGaugeBlockFubini
import AdS4CFT3.D4FluxUnitaryMesonColorTrace

/-! # Two-contraction Gram matrix for the finite-rank unitary Haar trace

The two class functions (Tr U)² and Tr(U²) have orthogonal
compact Weyl norms 2N! for N≥2. At N=1 they coincide and all
four Gram entries are one. Applying this at both ABJM gauge nodes
gives the precise finite-rank change in the two-meson channel.
Integrals are over the actual residual product of compact Cartans,
including the signed orbital density at coincident eigenangles. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoBoxUnitaryGram
open MeasureTheory
open scoped ComplexConjugate
open D4FluxResidualWeylAlternant (Cartan Charge alt staircase powers wave orthogonality)
open D4FluxIndexHaarProjection (probability Holonomy)
open D4FluxAnyRankResidualWeylIntegral (Color density)
open D4FluxUnitaryBlockDenominator (block two_nodes modulus)
open D4FluxUnitaryFundamentalPieri (fundamental alt_integrable)
open D4FluxTwoBoxUnitaryWaves (winding symmetric exterior regular_symmetric regular_exterior unequal)
open D4FluxUnitaryMesonColorTrace (node)
def trace {n:ℕ} (b:Bool) (x:Cartan n):ℂ:=if b then winding 2 x else (fundamental x)^2
def weight (b j:Bool):ℂ:=if b && j then -1 else 1
def label (n:ℕ) (j:Bool):Charge (n+2):=if j then exterior n else symmetric n
theorem regular (n:ℕ) (j:Bool):StrictMono (label n j):=by cases j;exact regular_symmetric n;exact regular_exterior n
theorem basis (n:ℕ):Function.Injective (label n):=by
  intro i j h;cases i <;>cases j
  · rfl
  · exact False.elim (unequal n h)
  · exact False.elim (unequal n h.symm)
  · rfl
theorem decomposition (n:ℕ) (b:Bool) (x:Cartan (n+2)):
    trace b x*alt (staircase (n+2)) x=∑j:Bool,weight b j*alt (label n j) x := by
  cases b <;>simp [trace,weight,label,Fintype.sum_bool,D4FluxTwoBoxUnitaryWaves.identity,D4FluxTwoBoxUnitaryWaves.exchange] <;>ring
theorem packets {n:ℕ} {I J:Type*} [Fintype I] [Fintype J] (a:I→Charge n) (b:J→Charge n)
    (A:∀i,StrictMono (a i)) (B:∀j,StrictMono (b j)) (c:I→ℂ) (d:J→ℂ):
    (∫x,(∑i,c i*alt (a i) x)*conj (∑j,d j*alt (b j) x) ∂probability (Fin n))=
      ∑i,∑j,if a i=b j then c i*conj (d j)*(n.factorial:ℂ) else 0 := by
  classical
  have E (x:Cartan n):(∑i,c i*alt (a i) x)*conj (∑j,d j*alt (b j) x)=
      ∑i,∑j,(c i*conj (d j))*(alt (a i) x*conj (alt (b j) x)) := by
    simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  have K (i:I) (j:J):Integrable (fun x:Cartan n=>(c i*conj (d j))*(alt (a i) x*conj (alt (b j) x))) (probability (Fin n)):=(alt_integrable _ _).const_mul _
  simp_rw [E];rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>K i j))]
  apply Finset.sum_congr rfl;intro i _;rw [integral_finsetSum _ (fun j _=>K i j)]
  apply Finset.sum_congr rfl;intro j _;rw [integral_const_mul,orthogonality _ _ (A i) (B j)];split_ifs <;>simp
def norm (n:ℕ) (b c:Bool):ℂ:=if n=0 then 0 else if n=1 then 1 else if b=c then 2 else 0
theorem many (n:ℕ) (b c:Bool):
    (∫x:Cartan (n+2),block x*trace b x*conj (trace c x) ∂probability (Fin (n+2)))=((n+2).factorial:ℂ)*norm (n+2) b c := by
  have E (x:Cartan (n+2)):block x*trace b x*conj (trace c x)=
      (∑j:Bool,weight b j*alt (label n j) x)*conj (∑j:Bool,weight c j*alt (label n j) x):=by
    rw [←decomposition,←decomposition,D4FluxUnitaryBlockDenominator.fourier,map_mul];ring
  simp_rw [E];rw [packets _ _ (regular n) (regular n)]
  have T:n+2≠1:=by omega
  have Z:n+2≠0:=by omega
  cases b <;>cases c <;>simp [Fintype.sum_bool,weight,norm,T,Z,(basis n).eq_iff] <;>ring
theorem singleton (b:Bool) (x:Cartan 1):trace b x=wave (x 0)^2:=by
  cases b
  · simp [trace,fundamental,Fin.sum_univ_one]
  · simp only [trace,ite_true,winding,Fin.sum_univ_one];exact (powers 2 _).symm
theorem one (b c:Bool):(∫x:Cartan 1,block x*trace b x*conj (trace c x) ∂probability (Fin 1))=1 := by
  have E (x:Cartan 1):block x*trace b x*conj (trace c x)=1:=by
    simp [block,Fin.prod_univ_one,singleton,←mul_pow,modulus]
  simp [E]
theorem haar (n:ℕ) (b c:Bool):
    (∫x:Cartan n,block x*trace b x*conj (trace c x) ∂probability (Fin n))=(n.factorial:ℂ)*norm n b c := by
  cases n with
  | zero=>cases b <;>cases c <;>simp [trace,fundamental,winding,norm]
  | succ n=>cases n with
    | zero=>rw [one];simp [norm]
    | succ n=>exact many n b c
def forward {n:ℕ} (b:Bool) (x:Holonomy (Color n)):ℂ:=conj (trace b (node false x))*trace b (node true x)
theorem both (n:ℕ) (b c:Bool):
    (∫x:Holonomy (Color n),density x*forward b x*conj (forward c x) ∂probability (Color n))=
      (n.factorial:ℂ)^2*norm n b c^2 := by
  let F:=fun (i j:Bool) (x:Cartan n)=>block x*trace i x*conj (trace j x)
  have e (x:Holonomy (Color n)):density x*forward b x*conj (forward c x)=F c b (node false x)*F b c (node true x):=by
    have v:density x=block (node false x)*block (node true x):=two_nodes x
    rw [v];simp only [F,forward,map_mul,Complex.conj_conj];ring
  simp_rw [e]
  change (∫x:Holonomy (Color n),F c b (fun i=>x (false,i))*F b c (fun i=>x (true,i)) ∂probability (Color n))=_
  rw [D4FluxGaugeBlockFubini.nodes (F c b) (F b c)];simp only [F,haar]
  have same:norm n c b=norm n b c:=by simp [norm,eq_comm]
  rw [same];ring
end AdS4CFT3.D4FluxTwoBoxUnitaryGram
#print axioms AdS4CFT3.D4FluxTwoBoxUnitaryGram.both
