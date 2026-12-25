import AdS4CFT3.MellinOddRROddSevenPositiveColumns
/-!
# Independent nonlocal angular Barnes tower of the first odd R|R pole

After exact polynomial division the original double-pole
residue is a positive Gamma-square weight times a single
resolvent. The actual Barnes line is a=7/4 and its exchange
parameter is k+4. The positive Gauss columns evaluated in
the previous module and the original Barnes resolvent theorem
justify interchanging the two infinite sums. No CFT OPE
coefficient is used in computing this source.
-/
namespace AdS4CFT3.MellinOddRROddSevenBarnesTower
open Real Filter Finset MeasureTheory
open MellinOddRROddAnalyticInputs (BarnesInput GaussInput barnesKernel)
open MellinOddRROddSevenPositiveColumns (positiveWeight weight_pos column)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section

/-- Exact prior reciprocal Gamma-tail theorem (MellinOddGravityTower.simple).
The input is a general elementary analytic identity, not a loop coefficient. -/
def TailInput : Prop := ∀ x y:ℝ, 0<x → x+2≤y →
  HasSum (fun j:ℕ=>Gamma (x+j)/Gamma (y+j)) (Gamma x/Gamma (y-1)/(y-x-1))

def F (n j k:ℕ):ℝ:=positiveWeight k*
  (Gamma (7/2+(j:ℝ))^2*Gamma (7/2+(n:ℝ))^2/
    (Gamma (7+(n:ℝ)+j)*(poch ((k:ℚ)+4) (j+1):ℝ)))

def measured (n k:ℕ):ℂ:=(positiveWeight k:ℂ)*
    ((1/(2*π:ℂ))*(∫y:ℝ,barnesKernel n k y))

theorem nonnegative (n j k:ℕ):0≤F n j k:=by
  unfold F
  have P:0<poch ((k:ℚ)+4) (j+1):=positive (by positivity) _
  have G:0<Gamma (7+(n:ℝ)+j):=Gamma_pos_of_pos (by positivity)
  exact mul_nonneg (weight_pos k).le (div_nonneg (by positivity) (mul_nonneg G.le (by exact_mod_cast P.le)))

def normalization (n:ℕ):ℝ:=Gamma (7/2+n)^2*3/16
def value (n:ℕ):ℝ:=normalization n/Gamma (6+n)*(4/(4+(n:ℝ))+3/(5+(n:ℝ)))

theorem column_exact (G:GaussInput) (n j:ℕ):HasSum (F n j)
    (normalization n*(4*(j:ℝ)+7)*Gamma ((j:ℝ)+1)/Gamma (7+(n:ℝ)+j)):=by
  let V:=Gamma (7/2+(j:ℝ))^2*Gamma (7/2+(n:ℝ))^2/Gamma (7+(n:ℝ)+j)
  have H:=(MellinOddRROddSevenPositiveColumns.summed G j).mul_left V
  convert H using 1
  · funext k;unfold F column V;field_simp <;> ring
  · unfold V normalization
    have G:Gamma (7/2+(j:ℝ))≠0:=(Gamma_pos_of_pos (by positivity)).ne'
    field_simp [G] <;> ring

theorem outer (T:TailInput) (n:ℕ):
    HasSum (fun j:ℕ=>normalization n*(4*(j:ℝ)+7)*Gamma ((j:ℝ)+1)/Gamma (7+(n:ℝ)+j)) (value n):=by
  let Y:=7+(n:ℝ)
  have H1:=T 1 Y (by norm_num) (by unfold Y;linarith [Nat.cast_nonneg (α:=ℝ) n])
  have H2:=T 2 Y (by norm_num) (by unfold Y;linarith [Nat.cast_nonneg (α:=ℝ) n])
  have H:=((H2.mul_left 4).add (H1.mul_left 3)).mul_left (normalization n)
  convert H using 1
  · funext j
    rw [show 2+(j:ℝ)=(j+1)+1 by ring,Gamma_add_one (by positivity:(j:ℝ)+1≠0),
      show 1+(j:ℝ)=j+1 by ring]
    unfold Y;ring
  · unfold value Y
    norm_num only [Nat.cast_zero,add_zero,Gamma_one,Gamma_nat_eq_factorial,Nat.factorial,
      Nat.cast_one,mul_one]
    rw [show (7+(n:ℝ)-1)=6+n by ring,show 7+(n:ℝ)-2-1=4+n by ring,
      show 6+(n:ℝ)-1=5+n by ring]
    rw [show Gamma (2:ℝ)=1 by rw [show (2:ℝ)=1+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one];ring]
    ring

theorem integrated (B:BarnesInput) (G:GaussInput) (Q:TailInput) (n:ℕ):HasSum (measured n) (value n:ℂ):=by
  have C (j:ℕ):(∑'k,F n j k)=normalization n*(4*(j:ℝ)+7)*Gamma ((j:ℝ)+1)/Gamma (7+(n:ℝ)+j):=
    (column_exact G n j).tsum_eq
  have S:Summable (Function.uncurry (F n)):=by
    apply (summable_prod_of_nonneg (f:=Function.uncurry (F n)) (fun p=>nonnegative n p.1 p.2)).2
    exact ⟨fun j=>(column_exact G n j).summable,by simpa only [Function.uncurry_apply_pair,C] using (outer Q n).summable⟩
  have T:(∑'k,∑'j,F n j k)=value n:=by
    rw [S.tsum_comm];simp only [C];exact (outer Q n).tsum_eq
  have R:HasSum (fun k=>∑'j,F n j k) (value n):=T ▸ S.prod_symm.prod.hasSum
  have E (k:ℕ):measured n k=((∑'j,F n j k:ℝ):ℂ):=by
    unfold measured F
    rw [(B n k).2,tsum_mul_left,Complex.ofReal_mul]
  exact (Complex.ofRealCLM.hasSum R).congr_fun (fun k=>by simpa using E k)

#print axioms integrated
end
end AdS4CFT3.MellinOddRROddSevenBarnesTower
