import AdS4CFT3.HorizonEFJet
/-! # The independent vv Einstein equation at the RN–AdS₄ horizon
An index contraction, including the general Maxwell two-form variation.
Neither a pole-skipping point nor the form of a master equation is an input. -/
noncomputable section
namespace AdS4CFT3.Planar.Hor
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
lemma div_calc(A:Sound):(divergence (tensor A) 0 0).snd=
  -(A.t.v+A.u.v)*A.s^2-A.h.v*A.b-A.h.v*A.q^2-2*A.h.d*A.p-
  A.p*A.x.v*A.q+2*A.x.v*A.q*A.s:=by
  norm_num [divergence,dgamma,lo,dlo,S,tensor,back,amp,iback,iamp,dR,ddR,dW,ddW,wave,zeroJ,jmul] <;> ring
lemma prod_calc(A:Sound):(product (tensor A) 0 0).snd=
  (A.t.v+A.u.v)*A.p*A.s-4*A.h.v*A.p+4*A.h.v*A.s+4*A.h.d*A.p:=by
  norm_num [product,gamma,lo,S,tensor,back,amp,iback,iamp,dR,dW,wave,zeroJ,jmul] <;> ring
def electric(μ:ℂ)(i k:Idx):ℂ:=if i=0 ∧ k=1 then -μ else if i=1 ∧ k=0 then μ else 0
def twoForm(μ:ℂ)(da:Idx→Idx→ℂ)(i k:Idx):D:=j (electric μ i k) (da i k-da k i)
def raised(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ)(i k:Idx):D:=S fun l=>twoForm μ da i l*(tensor A).gi l k
/-- −Tr((Fg⁻¹)²)=F_ab F^ab for an antisymmetric two-form. -/
def negNorm(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ):D:=S fun i=>S fun k=>raised A μ da i k*raised A μ da k i
lemma norm0(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ):(negNorm A μ da).fst=2*μ^2:=by
  norm_num [negNorm,raised,S,twoForm,electric,tensor,iback,zeroJ] <;> ring
def vvCharge(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ):D:=S fun i=>twoForm μ da 0 i*raised A μ da 0 i
lemma charge_variation(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ):(vvCharge A μ da).snd= -A.h.v*μ^2:=by
  norm_num [vvCharge,raised,S,twoForm,electric,tensor,iback,iamp,zeroJ,jmul] <;> ring
/-- Eight times the action-normalized Maxwell source, without the cosmological term. -/
def eightMatter(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ):D:=
  (j 4 0)*vvCharge A μ da+(tensor A).g 0 0*negNorm A μ da
lemma em_variation(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ):
    (eightMatter A μ da).snd= -2*A.h.v*μ^2:=by
  simp [eightMatter,jmul,charge_variation,norm0,tensor,back,amp] <;> ring
def row(κ s q H X T U:ℂ):ℂ:=
  (2*s-q^2)*H+(s-κ)*(2*q*X-s*(T+U))
/-- 8(R_vv+3g_vv−M_vv). All radial derivatives drop out only after the
connection products and the differentiated connection have been added. -/
def eightE(A:Sound)(μ:ℂ)(da:Idx→Idx→ℂ):D:=
  (j 2 0)*fourRic (tensor A) 0 0+(j 24 0)*(tensor A).g 0 0-eightMatter A μ da
theorem constraint (A:Sound)(α μ:ℂ)(p:A.p=3-α)(b:A.b=4*α)(m:μ^2=4*α)(da:Idx→Idx→ℂ):
    (eightE A μ da).snd=4*row ((3-α)/2) A.s A.q A.h.v A.x.v A.t.v A.u.v:=by
  simp only [eightE,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_add,jmul,jfst,jsnd,zero_mul,add_zero,fourRic,TrivSqZeroExt.snd_add,div_calc,prod_calc,em_variation]
  change _ + (24:ℂ)*A.h.v - _ = _
  rw [p,b,m];unfold row;ring
end AdS4CFT3.Planar.Hor
