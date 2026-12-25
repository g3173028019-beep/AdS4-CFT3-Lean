import AdS4CFT3.MellinAllBPSExchangeResidue
/-!
# The first completely unequal supergravity correlator, ⟨O₂O₃O₄O₅⟩

There are three different KK charges, three different R-polynomials,
and three different radial laws. This module reduces all eighteen
allowed monomials in the original AZ factorized residues. In particular
the changed signs in the s-channel are not found by treating the
residues as probabilities for a positive diagonal spectral measure.
-/
namespace AdS4CFT3.MellinBPS2345ChannelTensor
open Real Finset
open MellinAllBPSExchangeSupport (Chan Weights pair E four_distinct low gap)
open MellinAllBPSExchangeResidue (residue angular radial ends scale K kt ku ks total)
noncomputable section

def k (x:Chan):Weights:=pair four_distinct x
def p:Chan→ℕ | .s=>3 | .t=>5 | .u=>4

theorem selected (x:Chan) (v:ℕ):MellinAllBPSExchangeSupport.transmits (k x) v ↔ v=p x:=by
  have H:=MellinAllBPSExchangeSupport.distinct v 0
  cases x
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1

def sigmaLinear:Chan→ℝ | .s=> -3/2 | .t=> -5/3 | .u=> -4/3
def tauLinear:Chan→ℝ | .s=> -3 | .t=> -5/2 | .u=> -4
def basis (x:Chan):ℕ→ℕ→ℝ
  | 0,0=>1
  | 1,0=>sigmaLinear x
  | 0,1=>tauLinear x
  | _,_=>0

/-- An equality before dividing by the constant monomial, including
the three genuine zeros with total polarization degree two. -/
theorem source_basis (x:Chan) {i j:ℕ} (H:i+j≤2):
    (-1:ℝ)^(i+j)*angular (k x) (p x) i j/((i.factorial:ℝ)*j.factorial)=
      angular (k x) (p x) 0 0*basis x i j:=by
  have G (n:ℕ):Gamma ((n+1:ℕ):ℝ)=(n.factorial:ℝ):=by simpa using Gamma_nat_eq_factorial n
  have G₂:Gamma 2=1:=G 1
  have G₃:Gamma 3=2:=G 2
  have G₄:Gamma 4=6:=G 3
  have G₅:Gamma 5=24:=G 4
  have G₆:Gamma 6=120:=G 5
  have G₇:Gamma 7=720:=G 6
  have hi:i≤2:=by omega
  have hj:j≤2:=by omega
  cases x <;> interval_cases i <;> interval_cases j <;>
    norm_num [k,p,basis,tauLinear,sigmaLinear,angular,pair,E,four_distinct,kt,ku,ks,total,
      Nat.dist,Gamma_zero,Gamma_one,G₂,G₃,G₄,G₅,G₆,G₇] at *

def head (N:ℝ) (x:Chan) (m:ℕ):ℝ:=
  scale N (k x)*angular (k x) (p x) 0 0*(-1:ℝ)^((p x-low (k x))/2)/
    ends (k x) (p x)*radial (k x) (p x) m

theorem polarized (N:ℝ) (x:Chan) (m:ℕ) {i j:ℕ} (ij:i+j≤2) (t u:ℝ):
    residue N (k x) (p x) m i j t u=
      head N x m*basis x i j*K (k x) (p x) i j t u:=by
  have P:=source_basis x ij
  unfold head residue
  rw [pow_add]
  simp only [div_eq_mul_inv,mul_inv_rev] at P ⊢
  linear_combination (norm:=ring) (K (k x) (p x) i j t u*scale N (k x)*
    (-1:ℝ)^((p x-low (k x))/2)*(ends (k x) (p x))⁻¹*radial (k x) (p x) m)*P

def angularTensor (x:Chan) (t u X Y Z:ℝ):ℝ:=
  X^2*K (k x) (p x) 0 0 t u+X*Y*sigmaLinear x*K (k x) (p x) 1 0 t u+
    X*Z*tauLinear x*K (k x) (p x) 0 1 t u

def original (N:ℝ) (x:Chan) (m:ℕ) (t u X Y Z:ℝ):ℝ:=
  ∑i∈range 3,∑j∈range (3-i), X^(2-i-j)*Y^i*Z^j*residue N (k x) (p x) m i j t u

theorem exact_tensor (N:ℝ) (x:Chan) (m:ℕ) (t u X Y Z:ℝ):
    original N x m t u X Y Z=head N x m*angularTensor x t u X Y Z:=by
  unfold original
  norm_num only [sum_range_succ,sum_range_zero,Nat.reduceSub,Nat.reduceAdd]
  rw [polarized N x m (i:=0) (j:=0) (by decide),polarized N x m (i:=0) (j:=1) (by decide),
    polarized N x m (i:=0) (j:=2) (by decide),polarized N x m (i:=1) (j:=0) (by decide),
    polarized N x m (i:=1) (j:=1) (by decide),polarized N x m (i:=2) (j:=0) (by decide)]
  norm_num [basis,angularTensor];ring

def ratio:Chan→ℕ→ℝ
  | .s,m=>((m:ℝ)-1/2)*(m+1/2)/((m+1)*(m+3))
  | .t,m=>((m:ℝ)+1/2)^2/((m+1)*(m+4))
  | .u,m=>(m:ℝ)*(m+1/2)/((m+1)*(m+7/2))

theorem direct_step (x:Chan) (m:ℕ):radial (k x) (p x) (m+1)=
    radial (k x) (p x) m*ratio x m:=by
  rw [MellinAllBPSExchangeResidue.propagate]
  cases x <;> norm_num [ratio,k,p,gap,pair,four_distinct] <;> ring

def weight (x:Chan):ℕ→ℝ
  | 0=>1
  | m+1=>weight x m*ratio x m

theorem head_propagation (N:ℝ) (x:Chan) (m:ℕ):head N x m=head N x 0*weight x m:=by
  induction m with
  | zero=>simp [weight]
  | succ n ih=>
    unfold head at ih ⊢;rw [direct_step,weight]
    linear_combination (norm:=ring) ratio x n*ih

theorem polar_laws (m:ℕ):
    weight .s (m+1)<0 ∧ 0<weight .t m ∧ weight .u (m+1)=0:=by
  induction m with
  | zero=>norm_num [weight,ratio]
  | succ m ih=>
    refine ⟨?_,?_,?_⟩
    · rw [weight];apply mul_neg_of_neg_of_pos ih.1
      unfold ratio;push_cast;apply div_pos _ (by positivity)
      apply mul_pos _ (by positivity)
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    · rw [weight];exact mul_pos ih.2.1 (by unfold ratio;positivity)
    · rw [weight,ih.2.2,zero_mul]

/-- Affine Mellin kinematics are s+t+u=7. The t-channel labels used
here are (1,4,2,3), and the u-channel labels are (1,3,2,4).
No identical-charge interchange has been silently used. -/
def image (x:Chan) (s t u X Y Z:ℝ):ℝ×ℝ×ℝ×ℝ×ℝ×ℝ:=
  match x with
  | .s=>(s,t,u,X,Y,Z)
  | .t=>(t,u,s,Z,X,Y)
  | .u=>(u,t,s,Y,X,Z)

theorem channels (s t u X Y Z:ℝ):
    (image .t s t u X Y Z).1=t ∧ (image .u s t u X Y Z).1=u ∧
      image .t t u s Z X Y=(u,s,t,Y,Z,X) ∧ image .u u t s Y X Z=(s,t,u,X,Y,Z):=by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms source_basis
#print axioms exact_tensor
#print axioms polar_laws
end
end AdS4CFT3.MellinBPS2345ChannelTensor
