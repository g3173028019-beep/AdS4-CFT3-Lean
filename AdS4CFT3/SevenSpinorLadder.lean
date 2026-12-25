import AdS4CFT3.RoundSevenDirac
/-! The two Dirac ladders from honest ambient homogeneous monogenic
spinor jets, with opposite eigenvalues and the outward-normal convention.
Multiplication by the normal is differentiated rather than declared to
intertwine the Dirac operator. -/
noncomputable section
namespace AdS4CFT3.SevenSpinorLadder
open HopfClifford SphereSpinConnection SphereSpinDerivatives RoundSevenDirac

def cliffJet (n:Vec) (u:Spinor) (J:Jet):Jet:=fun i=>gamma i u+slash n (J i)

theorem slash_u (n:Vec) (v:Spinor):slash n v=∑ i:Axis,(n i:ℂ) • gamma i v:=by
  simp only [slash,LinearMap.sum_apply,LinearMap.smul_apply]
theorem euler_cliff (w n:Vec) (u:Spinor) (J:Jet):euler w (cliffJet n u J)=slash w u+slash n (euler w J):=by
  simp only [euler,cliffJet,smul_add,Finset.sum_add_distrib,slash_u w,map_sum,map_smul]

theorem gamma_slash (i:Axis) (n:Vec) (u:Spinor):gamma i (slash n u)=
    (2*(n i:ℂ)) • u-slash n (gamma i u):=by
  have h:=LinearMap.congr_fun (slash_anticommutator (axis i) n) u
  rw [slash_axis,(da i n).1] at h
  simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply] at h
  exact eq_sub_of_add_eq h

theorem ambient_cliff (n:Vec) (u:Spinor) (J:Jet):
    ambient (cliffJet n u J)=(8:ℂ) • u+(2:ℂ) • euler n J-slash n (ambient J):=by
  simp only [ambient,cliffJet,map_add,gamma_square,Finset.sum_add_distrib,gamma_slash,Finset.sum_sub_distrib,←map_sum]
  have c:(∑ _i:Axis,u)=(8:ℂ) • u:=by rw [Finset.sum_const,Finset.card_univ,show Fintype.card Axis=8 by decide];exact (Nat.cast_smul_eq_nsmul ℂ 8 u).symm
  rw [c];simp only [euler,Finset.smul_sum,smul_smul];abel

/-- Genuine directional differential along arbitrary real curves in
the ambient space, including every differentiable sphere chart curve. -/
def Represents (F:Vec→Spinor) (n:Vec) (J:Jet):Prop:=∀ (g:ℝ→Vec) (v:Vec) (t:ℝ),g t=n→
  HasDerivAt g v t→HasDerivAt (fun s=>F (g s)) (euler v J) t

theorem represents_normal {F:Vec→Spinor} {n:Vec} {J:Jet} (h:Represents F n J):
    Represents (fun x=>slash x (F x)) n (cliffJet n (F n) J):=by
  intro g v t eq hg
  have z:=slash_derivative hg (h g v t eq hg)
  rw [euler_cliff];simpa only [eq] using z

theorem euler_projected (R:ℝ) (n:Vec) (J:Jet) (i:Axis):euler (R⁻¹ • tang n i) J=(R:ℂ)⁻¹ • tangentJet n J i:=by
  simp only [euler,tang,tangentJet,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_add,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_neg,add_smul,Finset.sum_add_distrib]
  simp only [←smul_smul,←Finset.smul_sum,axis,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp [sub_eq_add_neg,smul_add,smul_smul,Finset.smul_sum,smul_neg,neg_smul,mul_comm,mul_left_comm,mul_assoc]

theorem projected_derivative {F:Vec→Spinor} {n:Vec} {J:Jet} (h:Represents F n J)
    (R:ℝ) (g:ℝ→Vec) (i:Axis) (t:ℝ) (eq:g t=n) (hg:HasDerivAt g (R⁻¹ • tang n i) t):
    HasDerivAt (fun s=>F (g s)) ((R:ℂ)⁻¹ • tangentJet n J i) t:=euler_projected R n J i ▸ h g _ t eq hg

theorem branches (d:ℕ) (R:ℝ) (hR:R≠0) (n:Vec) (hn:dot n n=1) (u:Spinor) (J:Jet)
    (hd:euler n J=(d:ℂ) • u) (hm:ambient J=0):
    angular R n u J=(-(d+7/2:ℂ)/R) • u ∧
      angular R n (slash n u) (cliffJet n u J)=((d+7/2:ℂ)/R) • slash n u:=by
  constructor
  · rw [polar R hR n hn,hm,hd,map_zero];simp only [zero_sub,div_eq_mul_inv];module
  · rw [polar R hR n hn,ambient_cliff,euler_cliff,hm,hd,map_zero,sub_zero]
    simp only [map_add,map_smul,div_eq_mul_inv];module

end AdS4CFT3.SevenSpinorLadder
#print axioms AdS4CFT3.SevenSpinorLadder.branches

