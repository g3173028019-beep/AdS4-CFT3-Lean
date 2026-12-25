import AdS4CFT3.MellinR4SixActualHarmonics
import AdS4CFT3.MellinR4HarmonicMomentTransform
import AdS4CFT3.MellinR4LongLightconeInversion
/-!
# Six independently projected 22pp harmonic signals vs three supermultiplets

The spin-0,1,2,3,4 waves in these six representations arise from
only (B,+), (B,2), and the lowest scalar long multiplet. In particular,
the antisymmetric channels give independent signed tests, not norms.
At coincident external dimensions only the log term is compared; the
finite term there has extra derivative-of-block contributions.
-/
namespace AdS4CFT3.MellinR4SixSuperblockMatrix
open MellinR4SixActualHarmonics (Rep charge weight)
open MellinR4HarmonicMomentTransform (Spin eval coefficients degree den)
open MellinProtectedR4SemishortAmputation (head)
noncomputable section

def content : Rep→Spin→ℚ
  | .plus,.scalar=>1
  | .two,.scalar | .two,.tensor=>1
  | .mixed567,.vector=>-1
  | .symmetric,.tensor=>1
  | .adjoint,.vector | .adjoint,.three=>-3
  | .singlet,.scalar | .singlet,.four=>12
  | _,_=>0

def five (f:Spin→ℂ):ℂ:=f .scalar+f .vector+f .tensor+f .three+f .four

theorem original_weight (c:Rep) (y:ℂ):
    weight c y=five (fun j=>(content c j:ℂ)*eval (coefficients j) y):=by
  cases c <;> norm_num [weight,five,content,coefficients,eval] <;> ring

/-- CLPY coefficient before bosonic head factors. No entry has been
derived from the R⁴ polynomial. In particular 512/945 multiplies
g_{4,2} in A11(B,2), whereas 32/135 multiplies the higher-twist g_{4,0}. -/
def super (c:Rep) (j:Spin) (u t l:ℂ):ℂ:=
  match c,j with
  | .plus,.scalar=>u
  | .two,.scalar=>t
  | .two,.tensor=>(64/45)*t
  | .mixed567,.vector=>-(4/3)*u-(8/3)*t
  | .symmetric,.tensor=>(256/675)*u+(512/945)*t+(512/45)*l
  | .adjoint,.vector=>-(12/35)*t-(16/3)*l
  | .adjoint,.three=>-(2304/6125)*t-(1024/175)*l
  | .singlet,.scalar=>l
  | .singlet,.four=>(16384/11025)*l
  | _,_=>0

def u (p:ℂ):ℂ:=(4096/3)*p*(p^2-1)
def t (p:ℂ):ℂ:=(8192/3)*(p^2-1)*(p+3)
def long (p:ℂ):ℂ:=(65536/35)*(p^2-1)*(p+3)*(p+5)/(p-2)
def radius (p:ℂ):ℂ:=(64/3)*(p^2-1)*(p+3)*(p+5)/(p-2)

/-- Nine nonzero measured spin/polarization pairs, with the twenty-one
absences, compared including the d=3 block heads. The first two CFT
products have independent ABJM localization values. The long scalar
is extracted from the singlet, not from those two short inputs. -/
theorem mixed {p:ℝ} (hp:2<p) (c:Rep) (j:Spin):
    radius p*charge c p*(content c j:ℂ)/(den j:ℂ)=
      (head (degree j):ℂ)*super c j (u p) (t p) (long p):=by
  have X:(p:ℂ)-2≠0:=by exact_mod_cast (sub_pos.mpr hp).ne'
  have Y:(p:ℂ)+3≠0:=by exact_mod_cast (show p+3≠0 by linarith)
  have Z:(p:ℂ)+5≠0:=by exact_mod_cast (show p+5≠0 by linarith)
  cases c <;> cases j <;> norm_num [radius,charge,content,den,super,degree,head,u,t,long] <;>
    field_simp [X,Y,Z] <;> ring

/-- Second-order radial coefficient gives minus the coefficient of
U log U. The protected theory has no such anomalous dimensions;
the full six-channel signal is the single scalar long derivative,
including its spin-one, spin-two, spin-three, and spin-four daughters. -/
theorem stress_log (c:Rep) (j:Spin):
    -(1120:ℂ)*charge c 2*(content c j:ℂ)/(den j:ℂ)=
      (head (degree j):ℂ)*super c j 0 0 (-98304):=by
  cases c <;> cases j <;> norm_num [charge,content,den,head,degree,super]

theorem spin_four_long_only (p:ℝ) (hp:2<p):
    radius p*charge .singlet p*12/630=(head 4:ℂ)*(16384/11025)*long p:=by
  have H:=mixed hp Rep.singlet Spin.four
  simpa [content,den,degree,super,mul_assoc] using H

#print axioms mixed
#print axioms stress_log
end
end AdS4CFT3.MellinR4SixSuperblockMatrix
