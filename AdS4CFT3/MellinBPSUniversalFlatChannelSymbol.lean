import AdS4CFT3.MellinBPSFlatPolarLowering
import AdS4CFT3.MellinBPSFlatSpinMass
/-!
# Ward factorization of the entire spin-summed polarization numerator

The Casimir insertion fixes all three coefficients and their signs.
After the trace powers are lowered, the single-channel polynomial
is X(tu X+st Y+su Z) times the independent residual polarization
sum. The remaining crossing operation produces a second identical
linear factor. This isolates the tensor algebra from the separate
identification of the original Gamma levels and positive-energy
tower summability.
-/
namespace AdS4CFT3.MellinBPSUniversalFlatChannelSymbol
open Finset
open MellinBPSPublishedFlatPolar (trace reduced weight theta)
open MellinBPSFlatPolarLowering (downX downY downZ lowerX lowerY lowerZ add coeff)
open MellinAllBPSExchangeSupport (Weights)
open MellinAllBPSExchangeResidue (ks ku kt)
noncomputable section

def fact (n g:ℕ):ℂ:=1/((n.factorial:ℂ)*(n+g).factorial)
def mon (g h k:ℕ) (X Y Z:ℂ) (x y z:ℕ):ℂ:=
  fact x g*fact y h*fact z k*X^x*Y^y*Z^z

theorem step (n g:ℕ):(((n:ℂ)+1)*((n:ℂ)+1+g))*fact (n+1) g=fact n g:=by
  unfold fact
  rw [Nat.factorial_succ,show n+1+g=(n+g)+1 by omega,Nat.factorial_succ]
  push_cast
  have A:(n:ℂ)+1≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  have B:(n:ℂ)+g+1≠0:=by exact_mod_cast (show (n:ℝ)+g+1≠0 by positivity)
  rw [show (n:ℂ)+1+g=n+g+1 by ring]
  field_simp [A,B,show (n.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero n,
    show ((n+g).factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero (n+g)] <;> ring

theorem x (g h k:ℕ) (X Y Z:ℂ) (i j l:ℕ):
    ((i:ℂ)*(i+g))*mon g h k X Y Z i j l=X*downX (mon g h k X Y Z) i j l:=by
  cases i with
  | zero=>simp [downX]
  | succ n=>simp only [downX,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,mon,Nat.cast_succ,pow_succ]
            linear_combination (norm:=ring) (fact j h*fact l k*X^n*X*Y^j*Z^l)*step n g

theorem y (g h k:ℕ) (X Y Z:ℂ) (i j l:ℕ):
    ((j:ℂ)*(j+h))*mon g h k X Y Z i j l=Y*downY (mon g h k X Y Z) i j l:=by
  cases j with
  | zero=>simp [downY]
  | succ n=>simp only [downY,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,mon,Nat.cast_succ,pow_succ]
            linear_combination (norm:=ring) (fact i g*fact l k*X^i*Y^n*Y*Z^l)*step n h

theorem z (g h k:ℕ) (X Y Z:ℂ) (i j l:ℕ):
    ((l:ℂ)*(l+k))*mon g h k X Y Z i j l=Z*downZ (mon g h k X Y Z) i j l:=by
  cases l with
  | zero=>simp [downZ]
  | succ n=>simp only [downZ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,mon,Nat.cast_succ,pow_succ]
            linear_combination (norm:=ring) (fact i g*fact j h*X^i*Y^j*Z^n*Z)*step n k

def polynomial (g h k n:ℕ) (s t u X Y Z:ℂ):ℂ:=
  let f:=mon g h k X Y Z
  trace (n+1) (fun i j l=> -X*(t*u*((i:ℂ)*(i+g))*f i j l+
    s*t*((j:ℂ)*(j+h))*f i j l+s*u*((l:ℂ)*(l+k))*f i j l))

theorem factor (g h k n:ℕ) (s t u X Y Z:ℂ):
    polynomial g h k n s t u X Y Z= -X*(t*u*X+s*t*Y+s*u*Z)*trace n (mon g h k X Y Z):=by
  let f:=mon g h k X Y Z
  let a:=fun i j l=>t*u*X*downX f i j l
  let b:=fun i j l=>s*t*Y*downY f i j l
  let c:=fun i j l=>s*u*Z*downZ f i j l
  have A:trace (n+1) a=t*u*X*trace n f:=by
    exact (coeff (n+1) (t*u*X) (downX f)).trans (congrArg (fun q:ℂ=>t*u*X*q) (lowerX n f))
  have B:trace (n+1) b=s*t*Y*trace n f:=by
    exact (coeff (n+1) (s*t*Y) (downY f)).trans (congrArg (fun q:ℂ=>s*t*Y*q) (lowerY n f))
  have C:trace (n+1) c=s*u*Z*trace n f:=by
    exact (coeff (n+1) (s*u*Z) (downZ f)).trans (congrArg (fun q:ℂ=>s*u*Z*q) (lowerZ n f))
  let mix:=fun i j l=>a i j l+b i j l+c i j l
  have S:trace (n+1) mix=trace (n+1) a+trace (n+1) b+trace (n+1) c:=by
    exact (add (n+1) (fun i j l=>a i j l+b i j l) c).trans
      (congrArg (fun q:ℂ=>q+trace (n+1) c) (add (n+1) a b))
  have D:polynomial g h k n s t u X Y Z=trace (n+1) (fun i j l=> -X*mix i j l):=by
    unfold polynomial
    apply congrArg (trace (n+1));funext i j l
    dsimp only [mix,a,b,c,f]
    rw [show t*u*((i:ℂ)*(i+g))*mon g h k X Y Z i j l=t*u*(((i:ℂ)*(i+g))*mon g h k X Y Z i j l) by ring,
      show s*t*((j:ℂ)*(j+h))*mon g h k X Y Z i j l=s*t*(((j:ℂ)*(j+h))*mon g h k X Y Z i j l) by ring,
      show s*u*((l:ℂ)*(l+k))*mon g h k X Y Z i j l=s*u*(((l:ℂ)*(l+k))*mon g h k X Y Z i j l) by ring,
      x,y,z];ring
  rw [D,coeff (n+1) (-X) mix,S,A,B,C];ring

theorem printed (K:Weights) (n:ℕ) (X Y Z:ℂ):
    reduced K n X Y Z=(n.factorial:ℂ)*trace n (mon (ks K/2) (ku K/2) (kt K/2) X Y Z):=by
  unfold reduced;rw [←coeff];congr 1;funext i j l
  unfold weight mon fact;push_cast;simp only [div_eq_mul_inv,mul_inv_rev];ring

#print axioms factor
#print axioms printed
end
end AdS4CFT3.MellinBPSUniversalFlatChannelSymbol
