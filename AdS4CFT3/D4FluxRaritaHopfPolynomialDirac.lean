import AdS4CFT3.D4FluxRaritaHopfPolynomialCoordinates
import AdS4CFT3.D4FluxRaritaHopfNullClifford

/-! # Actual ambient Dirac in the all-level Hopf polynomial coordinates

For z_i=u_i·x the Cartesian chain rule gives
D_cart(substitution f)=substitution(Σ_i γ(u_i)∂_(z_i)f).
The gamma of each null direction is the exact occupation raising
or lowering map already constructed, now acting on independent
polynomial coefficients rather than just constants. -/

noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfPolynomialDirac
open D4FluxRaritaActualPolynomialOps (P F actual dp gp dp_apply gp_apply)
open D4FluxRaritaHopfPolynomialCoordinates
open D4FluxRaritaHopfBasisTransform
open D4FluxRaritaHopfNullClifford
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxEightCliffordChiralRealization (Ket roots phase flip)
open D4FluxRaritaWeylCliffordAlgebra (D D_apply)
open MvPolynomial

def nullGamma (i:Axis):F→ₗ[ℂ] F where
  toFun f c b:=C (coefficient c i b:ℂ)*f (!c) (flip i b)
  map_add' f h:=by funext c b;simp [mul_add]
  map_smul' r f:=by funext c b;simp [MvPolynomial.smul_eq_C_mul];ring
theorem null_apply (i:Axis) (f:F) (c:Bool) (b:Ket):
    nullGamma i f c b=C (coefficient c i b:ℂ)*f (!c) (flip i b):=rfl
theorem coefficient_columns (c:Bool) (i:Axis) (b:Ket):
    (coefficient c i b:ℂ)=roots (phase c (even i) b)+
      ((vectorWeight i:ℂ)*Complex.I)*roots (phase c (odd i) b):=by
  have E:=congrFun (cartesian c i (fun _=>1)) b
  simpa [K,D4FluxEightCliffordChiralRealization.G,smul_eq_mul] using E
theorem null_gamma_cart (i:Axis) (f:F):
    nullGamma i f=gp (even i) f+((vectorWeight i:ℂ)*Complex.I) • gp (odd i) f:=by
  funext c b
  simp only [null_apply,Pi.add_apply,Pi.smul_apply,gp_apply,coefficient_columns,
    map_add,map_mul,MvPolynomial.smul_eq_C_mul,(flips i b).1,(flips i b).2]
  ring
theorem null_gamma_sum (i:Axis) (f:F):
    nullGamma i f=∑a,U a i • gp a f:=by
  rw [null_gamma_cart]
  simp only [U,add_smul,Finset.sum_add_distrib]
  have a:(∑j:Axis,(realEntry j i:ℂ) • gp j f)=gp (even i) f:=by
    simp [realEntry,apply_ite Int.cast,ite_smul,Finset.sum_ite_eq']
  have b:(∑j:Axis,((imagEntry j i:ℂ)*Complex.I) • gp j f)=
      ((vectorWeight i:ℂ)*Complex.I) • gp (odd i) f:=by
    rw [Finset.sum_eq_single (odd i)]
    · simp [imagEntry]
    · intro j _ h;simp [imagEntry,h]
    · simp
  rw [a,b]

def liftSubst:F→ₗ[ℂ] F where
  toFun f c b:=substitute (f c b)
  map_add' f h:=by funext c b;simp [map_add]
  map_smul' r f:=by funext c b;simp [map_smul]
theorem lift_apply (f:F) (c:Bool) (b:Ket):liftSubst f c b=substitute (f c b):=rfl
theorem lift_injective:Function.Injective liftSubst:=by
  intro f g H
  funext c b
  exact injective (congrFun (congrFun H c) b)
theorem dp_chain (a:Axis) (f:F):
    dp a (liftSubst f)=∑i,U a i • liftSubst (dp i f):=by
  funext c b
  simp only [dp_apply,lift_apply,chain,Finset.sum_apply,Pi.smul_apply,MvPolynomial.smul_eq_C_mul]
theorem gp_commute (a:Axis) (f:F):
    gp a (liftSubst f)=liftSubst (gp a f):=by
  funext c b
  simp only [gp_apply,lift_apply,map_mul,substitute_C]
def nullD (f:F):F:=∑i,nullGamma i (dp i f)
theorem D_intertwiner (f:F):D actual (liftSubst f)=liftSubst (nullD f):=by
  calc
    _=∑a:Axis,∑i:Axis,U a i • liftSubst (gp a (dp i f)):=by
      simp only [D_apply,actual,dp_chain,map_sum,map_smul,gp_commute]
    _=∑i:Axis,∑a:Axis,U a i • liftSubst (gp a (dp i f)):=Finset.sum_comm
    _=_:=by simp only [nullD,map_sum,null_gamma_sum,map_smul]
end AdS4CFT3.D4FluxRaritaHopfPolynomialDirac
#print axioms AdS4CFT3.D4FluxRaritaHopfPolynomialDirac.D_intertwiner
