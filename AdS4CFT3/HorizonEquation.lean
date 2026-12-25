import AdS4CFT3.HorizonEinstein
import AdS4CFT3.HorizonEFInverse
/-! # The computed horizon row is the derivative of the finite-amplitude equation
Full nonlinear metric inverse, Ricci and Maxwell contractions in the regular chart. -/
noncomputable section
namespace AdS4CFT3.Planar.Hor
def formE(μ:ℂ)(da:Idx→Idx→ℂ)(e:ℂ)(i k:Idx):ℂ:=aff (twoForm μ da i k) e
def mixE(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ)(e:ℂ)(i k:Idx):ℂ:=
  S fun l=>formE μ da e i l*(exactFrame A e).gi l k
def matterE(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ)(e:ℂ):ℂ:=
  4*(S fun i=>formE μ da e 0 i*mixE A μ da e 0 i)+
  (exactFrame A e).g 0 0*(S fun i=>S fun k=>mixE A μ da e i k*mixE A μ da e k i)
def surfaceEinstein(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ)(e:ℂ):ℂ:=
  2*fourRic (exactFrame A e) 0 0+24*(exactFrame A e).g 0 0-matterE A μ da e
lemma nonlinearRep(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ):
    Rep (surfaceEinstein A μ da) (eightE A μ da):=by
  have g:=represents A
  have mix(i k:Idx):Rep (fun e=>mixE A μ da e i k) (raised A μ da i k):=
    RS (fun l=>Rmul (Raff (twoForm μ da i l)) (g.gi l k))
  exact Rsub (Radd (Rmul (Rconst 2) (g.ric 0 0)) (Rmul (Rconst 24) (g.g 0 0)))
    (Radd (Rmul (Rconst 4) (RS fun i=>Rmul (Raff (twoForm μ da 0 i)) (mix 0 i)))
      (Rmul (g.g 0 0) (RS fun i=>RS fun k=>Rmul (mix i k) (mix k i))))
theorem actual_constraint(A:Sound)(α μ:ℂ)(p:A.p=3-α)(b:A.b=4*α)(m:μ^2=4*α)(da:Idx→Idx→ℂ):
    HasDerivAt (surfaceEinstein A μ da)
      (4*row ((3-α)/2) A.s A.q A.h.v A.x.v A.t.v A.u.v) 0:=
  (nonlinearRep A μ da).2.congr_deriv (constraint A α μ p b m da)
end AdS4CFT3.Planar.Hor
