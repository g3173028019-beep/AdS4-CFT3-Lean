import AdS4CFT3.MellinOddRROddSevenBarnesTower
import AdS4CFT3.MellinOddRROddSevenCollinearInverse
/-!
# Two crossed angular resolvents at s=7 and their collinear parity

The independently evaluated positive Gamma-square tower supplies
one angular Taylor row. The other is its finite Pfaff reflection
on the actual Barnes contour before summing radial indices.
The exact historical Pfaff and integrability inputs are stated
explicitly because the historical Barnes/Pfaff OLean closure
is unavailable. They concern the contour and the universal
collinear inverse, never the value of this new loop OPE.
-/
namespace AdS4CFT3.MellinOddRROddSevenBarnesCrossing
open Real Filter MeasureTheory Finset
open MellinOddRROddAnalyticInputs (GaussInput BarnesInput barnesKernel)
open MellinOddRROddSevenBarnesTower (TailInput value measured)
open MellinOddRROddSevenPositiveColumns (positiveWeight)
open MellinOddRROddSevenCollinearInverse (combined)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClosedCollinearProjection (project)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section

def normFactor :ℝ:=3*Gamma (7/2)^2/(16*Gamma 6)

theorem gamma_shift (a:ℚ) (ha:0<a) (n:ℕ):
    Gamma ((a:ℝ)+n)=(poch a n:ℝ)*Gamma (a:ℝ):=by
  induction n with
  | zero=>simp [poch]
  | succ n ih=>
    have A:0<(a:ℝ):=by exact_mod_cast ha
    rw [Nat.cast_succ,←add_assoc,Gamma_add_one (by positivity),ih,poch]
    push_cast;ring

theorem row (n:ℕ):value n/(n.factorial:ℝ)=normFactor*(combined n:ℝ):=by
  unfold value MellinOddRROddSevenBarnesTower.normalization normFactor combined
    MellinOddRROddSevenCollinearInverse.raw
  rw [show (7/2:ℝ)=((7/2:ℚ):ℝ) by norm_num,
    show (6:ℝ)=((6:ℚ):ℝ) by norm_num,gamma_shift _ (by norm_num) n,
    gamma_shift _ (by norm_num) n]
  push_cast
  have P:0<poch 6 n:=positive (by norm_num) _
  have G:0<Gamma 6:=Gamma_pos_of_pos (by norm_num)
  have Q:0<(poch 6 n:ℝ):=by exact_mod_cast P
  field_simp (disch:=first | positivity | exact G.ne' | exact Q.ne') <;> ring

def w (n i:ℕ):ℚ:=(-1:ℚ)^i*poch (7/2+i) (n-i)/(n-i).factorial
def act (v:ℕ→ℚ) (n:ℕ):ℚ:=∑i∈range (n+1),w n i*v i

def ker (orient:Bool) (n k:ℕ) (y:ℝ):ℂ:=
  if orient then Complex.Gamma ((7/4:ℂ)+y*Complex.I)^2*
     Complex.Gamma ((7/4:ℂ)+n-y*Complex.I)*
     Complex.Gamma ((7/4:ℂ)-y*Complex.I)/
       ((k:ℂ)+4-((7/4:ℂ)+y*Complex.I))/(n.factorial:ℂ)
  else barnesKernel n k y/(n.factorial:ℂ)

/-- Precise specialized contour statements from the historical
MellinOddGravityJetCrossing.intk/fixed and .pw, with its original
Gamma kernel unfolded at a=7/4 and x=k+4. -/
def ContourInput : Prop :=
  (∀ n k:ℕ, Integrable (ker false n k)) ∧
  (∀ n k:ℕ, ker true n k=fun y=>∑i∈range (n+1),(w n i:ℂ)*ker false i k y)

/-- Historical MellinOddGravityCollinear.parity, at A=7/2, with
the original finite triangular inverse expressed as the current
dual/project on its actual supported indices. -/
def ParityInput : Prop := ∀ (v:ℕ→ℚ) J,
  project (7/2) (act v) J=(-1:ℚ)^J*project (7/2) v J

def ang (o:Bool) (n k:ℕ):ℂ:=(positiveWeight k:ℂ)*((1/(2*π:ℂ))*(∫y:ℝ,ker o n k y))

theorem one (B:BarnesInput) (G:GaussInput) (T:TailInput) (n:ℕ):
    HasSum (ang false n) ((normFactor*(combined n:ℝ)):ℂ):=by
  have H:HasSum (fun k=>measured n k/(n.factorial:ℂ)) ((value n:ℂ)/(n.factorial:ℂ)):=
    (MellinOddRROddSevenBarnesTower.integrated B G T n).div_const _
  have E:(value n:ℂ)/(n.factorial:ℂ)=((normFactor*(combined n:ℝ)):ℂ):=by
    exact_mod_cast row n
  rw [E] at H
  apply H.congr_fun
  intro k
  unfold ang ker measured
  simp only [Bool.false_eq_true,ite_false]
  rw [integral_div]
  ring

theorem other (B:BarnesInput) (G:GaussInput) (T:TailInput) (C:ContourInput) (n:ℕ):
    HasSum (ang true n) ((normFactor*(act combined n:ℝ)):ℂ):=by
  have R:HasSum (fun k=>∑i∈range (n+1),(w n i:ℂ)*ang false i k)
      (∑i∈range (n+1),(w n i:ℂ)*((normFactor*(combined i:ℝ)):ℂ)):=
    hasSum_sum (fun i hi=>(one B G T i).mul_left (w n i:ℂ))
  have E:(∑i∈range (n+1),(w n i:ℂ)*((normFactor*(combined i:ℝ)):ℂ))=
    ((normFactor*(act combined n:ℝ)):ℂ):=by
    unfold act;push_cast;rw [mul_sum]
    apply sum_congr rfl;intro i hi;ring
  rw [E] at R
  apply R.congr_fun
  intro k
  unfold ang
  rw [C.2 n k]
  dsimp only
  rw [integral_finsetSum _ (fun i _=>(C.1 i k).const_mul _)]
  simp_rw [integral_const_mul]
  rw [mul_sum,mul_sum]
  apply sum_congr rfl;intro i hi;ring

def angular (n:ℕ):ℚ:=combined n+act combined n

theorem actual (B:BarnesInput) (G:GaussInput) (T:TailInput) (C:ContourInput) (n:ℕ):
    HasSum (fun k=>ang false n k+ang true n k)
      ((normFactor*(angular n:ℝ)):ℂ):=by
  have H:HasSum (fun k=>ang false n k+ang true n k)
    (((normFactor*(combined n:ℝ)):ℂ)+((normFactor*(act combined n:ℝ)):ℂ)):=
      (one B G T n).add (other B G T C n)
  convert H using 1
  unfold angular;push_cast;ring

theorem duplication (x:ℚ) (J:ℕ):poch (2*x) (2*J)=4^J*poch x J*poch (x+1/2) J:=by
  induction J with
  | zero=>simp [poch]
  | succ J ih=>rw [show 2*(J+1)=2*J+1+1 by omega,poch,poch,ih,poch,poch,pow_succ];push_cast;ring

theorem projected (P:ParityInput) (J:ℕ) (E:Even J):
    project (7/2) angular J=
      48*poch (7/2) J/(4^J*poch 3 J*((J:ℚ)+1)*(J+3)*(J+5)):=by
  have H:=P combined J
  have S:(-1:ℚ)^J=1:=by obtain ⟨l,rfl⟩:=E;rw [←two_mul,pow_mul];norm_num
  rw [S,one_mul] at H
  have T:project (7/2) angular J=
      project (7/2) combined J+project (7/2) (act combined) J:=by
    unfold project angular
    simp only [mul_add,Finset.sum_add_distrib]
  rw [T,H,MellinOddRROddSevenCollinearInverse.projected,S,one_mul,
    show (6:ℚ)=2*3 by norm_num,duplication 3 J]
  norm_num only [show (3:ℚ)+1/2=7/2 by norm_num]
  have Q:poch (7/2) J≠0:=(positive (by norm_num) _).ne'
  field_simp (disch:=first | positivity | exact (positive (by positivity) _).ne') <;> ring

#print axioms actual
#print axioms projected
end
end AdS4CFT3.MellinOddRROddSevenBarnesCrossing
