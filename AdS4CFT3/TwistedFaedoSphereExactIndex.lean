import AdS4CFT3.TwistedFaedoSphereJacobian
/-! # Fully summed genus-zero index fixture: two nonzero residues cancel
Faedo et al., arXiv:2612.24878v1, original Eq. (7) with N=2,k=1,
t=tilde t=0; Eqs. (43),(44) at physical y=i. Flux n is any integer,
the flux vector being (n,n,n,2−3n). All magnetic exponents and the
global prefactor are retained. An unordered vacuum is counted once.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere
open Complex

def matterPol (x X t T:ℂ) := (x-I*t)*(x-I*T)*(X-I*t)*(X-I*T)
def vand (x X:ℂ) := (1-x/X)*(1-X/x)

def originalSphereTerm (n:ℤ) (x X t T:ℂ) :=
  (I^(-4:ℤ))*((x*X)*(t*T))^2*vand x X*vand t T/
    (originalJacobian x X t T*(matterPol t T x X)^(2-2*n)*(matterPol x X t T)^(2*n))

theorem physical_matter_pol {x X t T:ℂ} (ux:x*X=1) (ut:t*T=1) :
    matterPol x X t T=4-(x+X)^2-(t+T)^2 := by
  simpa only [matterPol,neg_mul,←sub_eq_add_neg] using
    (pole_product (x:=x) (X:=X) (t:=t) (T:=T) ux ut (show (-I)^2= -1 by rw [neg_sq,I_sq]))

theorem physical_vand {x X:ℂ} (ux:x*X=1):vand x X=4-(x+X)^2:=by
  have nx:=mul_ne_zero_iff.mp (show x*X≠0 by rw [ux];norm_num)
  have E:(1-x/X)*(1-X/x)= -(x-X)^2/(x*X):=by field_simp [nx.1,nx.2];ring
  rw [vand,E,ux,div_one];linear_combination 4*ux

theorem compressed_index_term {n:ℤ} {x X t T:ℂ} (A:Raw x X t T):
    let p:=x+X;let q:=t+T;let H:=p^2+q^2-4
    originalSphereTerm n x X t T=(4-p^2)*(4-q^2)/((1+64/H)*H^2) := by
  let p:=x+X;let q:=t+T;let H:=p^2+q^2-4
  let a:=p+I
  obtain ⟨ux,ut,pp,qq,aa⟩:=raw_chambers A
  have s:=admissible_coordinates aa
  have nn:-H≠0:=by
    intro z;apply s.2.2;change 4-(a-I)^2-(a+I)^2=0
    rw [←pp,←qq];change -(p^2+q^2-4)=0 at z;linear_combination z
  have m:matterPol x X t T= -H:=by rw [physical_matter_pol ux ut];dsimp [H,p,q];ring
  have m':matterPol t T x X= -H:=by rw [physical_matter_pol ut ux];dsimp [H,p,q];ring
  have power:(-H)^(2-2*n)*(-H)^(2*n)=H^2:=by
    rw [←zpow_add₀ nn,sub_add_cancel];norm_num
  change originalSphereTerm n x X t T=_
  unfold originalSphereTerm;rw [ux,ut,physical_vand ux,physical_vand ut,m,m',physical_sphere_jacobian A]
  conv_lhs => arg 2;rw [mul_assoc,power]
  norm_num [Complex.I_sq,H,p,q]

theorem sphere_branch_value {s x X t T:ℂ} (hs:s^2=3) (A:Raw x X t T)
    (p:x+X= -2+s-I) (q:t+T= -2+s+I) (n:ℤ) :
    originalSphereTerm n x X t T= -s/24 := by
  let H:=8-8*s;let J:= -3-4*s
  have hn:H≠0:=by
    intro e;have eq:s=1:=by dsimp [H] at e;linear_combination -(1/8:ℂ)*e
    rw [eq] at hs;norm_num at hs
  have jn:J≠0:=by
    intro e;have eq:s= -3/4:=by dsimp [J] at e;linear_combination -(1/4:ℂ)*e
    rw [eq] at hs;norm_num at hs
  have en:(x+X)^2+(t+T)^2-4=H:=by
    rw [p,q];dsimp [H];linear_combination (norm:=(ring_nf <;>simp [I_sq] <;>ring)) 2*hs
  have d:1+64/H=J:=by
    field_simp [hn];dsimp [H,J];linear_combination -32*hs
  have w:(4-(x+X)^2)*(4-(t+T)^2)=80-32*s:=by
    rw [p,q];linear_combination (norm:=(ring_nf <;>simp [I_sq] <;>ring)) (s^2-8*s+21)*hs
  have E:=compressed_index_term (n:=n) A;dsimp only at E
  rw [E,en,d,w];field_simp [hn,jn];dsimp [H,J]
  linear_combination (-256*s^2+320*s-640)*hs

/-- The physically distinct Weyl orbits are labeled by the two roots of
a²+4a+1. Arbitrary regular representatives of the two orbits give
opposite nonzero terms; exchanging labels cannot alter the result. -/
theorem full_two_vacuum_cancellation (n:ℤ):
    ∃x X t T y Y u U:ℂ,Raw x X t T ∧ Raw y Y u U ∧ x+X≠y+Y ∧
      originalSphereTerm n x X t T= -(Real.sqrt 3:ℝ)/24 ∧
      originalSphereTerm n y Y u U=(Real.sqrt 3:ℝ)/24 ∧
      originalSphereTerm n x X t T+originalSphereTerm n y Y u U=0 ∧
      (∀a A b B:ℂ,Raw a A b B →
        (((a=x ∧ A=X) ∨ (a=X ∧ A=x)) ∧ ((b=t ∧ B=T) ∨ (b=T ∧ B=t))) ∨
        (((a=y ∧ A=Y) ∨ (a=Y ∧ A=y)) ∧ ((b=u ∧ B=U) ∨ (b=U ∧ B=u)))) := by
  let r:ℂ:=(Real.sqrt 3:ℝ)
  have sr:r^2=3:=by dsimp [r];exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have rn:r≠0:=by intro z;rw [z] at sr;norm_num at sr
  have hP:(-2+r)^2+4*(-2+r)+1=0:=by linear_combination sr
  have hM:(-2-r)^2+4*(-2-r)+1=0:=by linear_combination sr
  obtain ⟨x,X,t,T,P,px,pt⟩:=(rank_two_orbit_bijection (-2+r)).mpr hP
  obtain ⟨y,Y,u,U,M,qx,qt⟩:=(rank_two_orbit_bijection (-2-r)).mpr hM
  have plus:=sphere_branch_value sr P px pt n
  have minus:=sphere_branch_value (s:= -r) (by rw [neg_sq,sr]) M (by rw [qx];ring) (by rw [qt];ring) n
  rw [neg_neg] at minus
  have sp: x+X≠y+Y:=by rw [px,qx];intro e;exact rn (by linear_combination (1/2:ℂ)*e)
  refine ⟨x,X,t,T,y,Y,u,U,P,M,sp,?_,?_,?_,?_⟩
  · push_cast;exact plus
  · push_cast;exact minus
  · rw [plus,minus];ring
  · intro a A b B V
    obtain ⟨ua,ub,pa,pb,hh⟩:=raw_chambers V
    obtain ⟨xc,tc,_,_,_⟩:=raw_chambers P
    obtain ⟨yc,uc,_,_,_⟩:=raw_chambers M
    rcases branch_values hh with h|h
    · change a+A+I= -2+r at h
      exact Or.inl ⟨same_weyl_pair (by rw [px];linear_combination h) (ua.trans xc.symm),
        same_weyl_pair (by rw [pt];linear_combination pb+h) (ub.trans tc.symm)⟩
    · change a+A+I= -2-r at h
      exact Or.inr ⟨same_weyl_pair (by rw [qx];linear_combination h) (ua.trans yc.symm),
        same_weyl_pair (by rw [qt];linear_combination pb+h) (ub.trans uc.symm)⟩

#print axioms full_two_vacuum_cancellation
end AdS4CFT3.Twisted.FaedoSphere
