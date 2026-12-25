import AdS4CFT3.MellinOddKKConsecutiveThresholdReadout
/-!
# Sharp high-charge collapse of the seven-consecutive-shell determinant

The nonzero seven-mode determinant goes as (b+1)⁻⁴² at fixed distinct
spins. The factor 42 is twice the Vandermonde order because the charge
rows are *adjacent* (they do not separate with b). Its coefficient is
known from finite primary data and the independently normalized angular
contour. This distinguishes full physical rank at every finite shell
from reliable numerical inversion at large external charge.
-/
namespace AdS4CFT3.MellinOddKKConsecutiveConditioning
open Finset Real Filter
open scoped Topology
open MellinOddKKConsecutiveThresholdReadout (data t col row flux vander)
open MellinOddKKConsecutiveThresholdBasis (B shift)
open MellinOddKKChargeSpinHankelMeasure (h pos)
open MellinOddKKPrimaryExactProfile (R)
open MellinOddKKCrossedContourThreshold (rising_pos)
noncomputable section
set_option maxRecDepth 18000

def size (b:ℕ):ℝ:=(b:ℝ)+1
def scaled (k:ℕ) (a:ℚ) (b:ℕ):ℝ:=(R k ((b:ℚ)+1+a):ℝ)/(size b)^k
def amp (b k:ℕ):ℝ:=(h (b+1+k):ℝ)/(h (b+1):ℝ)

theorem size_pos (b:ℕ):0<size b:=by unfold size;positivity
theorem large:Tendsto size atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))

theorem step (k:ℕ) (a:ℚ) (b:ℕ):scaled (k+1) a b=scaled k a b*(1+((a:ℝ)+k)/size b) :=by
  unfold scaled;rw [R,pow_succ];push_cast;unfold size
  field_simp (disch:=positivity) <;> ring

theorem rising_limit (k:ℕ) (a:ℚ):Tendsto (scaled k a) atTop (𝓝 1) :=by
  induction k with
  | zero=>
    have Z:scaled 0 a=(fun _:ℕ=>(1:ℝ)):=by funext b;norm_num [scaled,R]
    rw [Z];exact tendsto_const_nhds
  | succ k ih=>
    have e:Tendsto (fun b=>((a:ℝ)+k)/size b) atTop (𝓝 0):=tendsto_const_nhds.div_atTop large
    have S:=ih.mul (tendsto_const_nhds (x:=(1:ℝ)) |>.add e)
    rw [add_zero,mul_one] at S
    exact S.congr' (.of_forall fun b=>(step k a b).symm)

theorem ratio (b k:ℕ):amp b k=scaled k (1/2) b/scaled k 1 b :=by
  unfold amp scaled;rw [shift];push_cast
  have n:0<(h (b+1):ℝ):=by exact_mod_cast pos (b+1)
  have sz:=size_pos b
  field_simp (disch:=positivity) <;> ring

theorem amp_limit (k:ℕ):Tendsto (fun b=>amp b k) atTop (𝓝 1) :=by
  have T:=(rising_limit k (1/2)).div (rising_limit k 1) one_ne_zero
  rw [div_one] at T;exact T.congr' (.of_forall fun b=>(ratio b k).symm)

def item (b:ℕ) (l:Fin 7→ℕ) (i:Fin 7):ℝ:=((row b i*col b l i:ℚ):ℝ)/(size b)^6

theorem unpack (b:ℕ) (l:Fin 7→ℕ) (i:Fin 7):item b l i=
    (amp b i/amp b (2*l i))*(h (2*l i):ℝ)*scaled 6 ((2*l i:ℕ)+1) b :=by
  unfold item amp row col t scaled;push_cast
  have a:b+i.val+1=b+1+i.val:=by omega
  rw [a]
  have E:(b:ℚ)+1+(2*(l i:ℚ)+1)=((b:ℚ)+1+2*l i)+1:=by ring
  rw [E]
  have X:0<(h (b+1):ℝ):=by exact_mod_cast pos (b+1)
  have Y:0<(h (b+1+2*l i):ℝ):=by exact_mod_cast pos (b+1+2*l i)
  field_simp [X.ne',Y.ne',(size_pos b).ne'] <;> ring

theorem item_limit (l:Fin 7→ℕ) (i:Fin 7):Tendsto (fun b=>item b l i) atTop (𝓝 (h (2*l i):ℝ)) :=by
  have T:=(((amp_limit i).div (amp_limit (2*l i)) one_ne_zero).mul_const (h (2*l i):ℝ)).mul
    (rising_limit 6 ((2*l i:ℕ)+1))
  rw [div_one,one_mul,mul_one] at T;exact T.congr' (.of_forall fun b=>(unpack b l i).symm)

theorem product (b:ℕ) (l:Fin 7→ℕ):(∏i:Fin 7,item b l i)=(flux b l:ℝ)/size b^42 :=by
  unfold item flux;push_cast
  simp only [prod_div_distrib,prod_mul_distrib,prod_const,Finset.card_univ,Fintype.card_fin]
  rw [←pow_mul]

theorem density (l:Fin 7→ℕ):Tendsto (fun b=>(flux b l:ℝ)/size b^42) atTop (𝓝 (∏i:Fin 7,(h (2*l i):ℝ))) :=by
  have T:=tendsto_finsetProd univ (fun i _=>item_limit l i)
  exact T.congr' (.of_forall fun b=>product b l)

theorem exponent (l:Fin 7→ℕ) (allowed:∀j,l j≤6):
    Tendsto (fun b:ℕ=>size b^42*((data b l).det:ℝ)) atTop
      (𝓝 (((B.det*vander l:ℚ):ℝ)/(∏i:Fin 7,(h (2*l i):ℝ)))) :=by
  have P:0<∏i:Fin 7,(h (2*l i):ℝ):=prod_pos fun i _=>by exact_mod_cast pos (2*l i)
  have T:=(tendsto_const_nhds (x:=((B.det*vander l:ℚ):ℝ))).div (density l) P.ne'
  apply T.congr';refine .of_forall fun b=>?_
  change ((B.det*vander l:ℚ):ℝ)/((flux b l:ℝ)/size b^42)=size b^42*((data b l).det:ℝ)
  rw [MellinOddKKConsecutiveThresholdReadout.evaluated b l allowed];push_cast
  field_simp [(size_pos b).ne',show (flux b l:ℝ)≠0 by exact_mod_cast (MellinOddKKConsecutiveThresholdReadout.flux_pos b l).ne'] <;> ring

def canonical:Fin 7→ℕ:=Fin.val

theorem calibration:(B.det*vander canonical)/(∏i:Fin 7,h (2*canonical i))=
    5710868857793939050977998929920000/637893692579 :=by
  rw [MellinOddKKConsecutiveThresholdBasis.determinant]
  decide +kernel

theorem physical:Tendsto (fun b:ℕ=>size b^42*((data b canonical).det:ℝ)) atTop
    (𝓝 (5710868857793939050977998929920000/637893692579)) :=by
  have H:=exponent canonical (fun j=>by unfold canonical;have:=j.isLt;omega)
  have Z:((B.det*vander canonical:ℚ):ℝ)/(∏i:Fin 7,(h (2*canonical i):ℝ))=
      5710868857793939050977998929920000/637893692579:=by
    calc _ = (((B.det*vander canonical)/(∏i:Fin 7,h (2*canonical i)):ℚ):ℝ) :=by
           simp only [Rat.cast_div,Rat.cast_prod]
         _ = _ :=by rw [calibration];norm_num
  exact Z ▸ H

#print axioms exponent
#print axioms physical
end
end AdS4CFT3.MellinOddKKConsecutiveConditioning
