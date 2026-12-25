import AdS4CFT3.STUBallProfile
/-! # All radial supersymmetry equations on the one-real-source Euclidean STU ball
The chiral and independent antichiral scalars, their true derivatives, and the
Hamiltonian constraint are checked on the open ball. -/
noncomputable section
namespace AdS4CFT3.STU
open Real Filter Set
open scoped Topology
abbrev Triple := Fin 3→ℂ
def tri (v:Triple) := v 0*v 1*v 2
def cof (v:Triple) : Triple := ![v 1*v 2,v 2*v 0,v 0*v 1]
def C (u:ℝ) : Triple := ![Complex.I*u,Complex.I*u,(u:ℂ)^2]
def Ct (u:ℝ) : Triple := ![-Complex.I*(u:ℂ)^3,-Complex.I*(u:ℂ)^3,(u:ℂ)^2]
def scal (v:Triple) (t:ℝ) : Triple := fun i=>v i*t
def z (u r:ℝ) := scal (C u) (f (parm u) (r^2))
def zt (u r:ℝ) := scal (Ct u) (f (parm u) (r^2))
lemma triple_C(u:ℝ) : tri (C u)=(parm u:ℝ) ∧ tri (Ct u)= -((parm u:ℝ):ℂ)^2 := by
  unfold C Ct tri parm;simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two];push_cast
  constructor <;> ring_nf <;> simp [Complex.I_sq] <;> ring 
lemma C_rel(u:ℝ) (i:Fin 3) :
    C u i*Ct u i= -(parm u:ℝ) ∧ cof (Ct u) i=C u i*(parm u:ℝ) ∧ cof (C u) i= -Ct u i := by
  fin_cases i <;> norm_num [C,Ct,cof,parm,Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
lemma tri_scal(v:Triple) (s:ℝ) : tri (scal v s)=tri v*(s:ℂ)^3 := by unfold scal tri;ring
lemma cof_scal(v:Triple) (s:ℝ) (i:Fin 3) : cof (scal v s) i=cof v i*(s:ℂ)^2 := by fin_cases i <;> simp [cof,scal] <;> ring
lemma zz(u r:ℝ) (i:Fin 3) : 1-z u r i*zt u r i=(sig (parm u) (r^2):ℝ) := by
  unfold z zt scal sig;push_cast
  rw [show C u i*(f (parm u) (r^2):ℝ)*(Ct u i*(f (parm u) (r^2):ℝ))=(C u i*Ct u i)*(f (parm u) (r^2):ℝ)^2 by ring,(C_rel u i).1];ring

lemma equations {p y:ℝ} (hp:-1<p) (hn:p≤0) (hy:0≤y) (hy':y<1) :
    let F:=f p y;let J:=slope p y;let s:=sig p y; let D:= -2*y*(1+p)/(d p y)^2
    (1-p^2*F^3)*D=(1-J)*s*F*(1+p*F) ∧
    (1+p*F^3)*D=(-1-J)*s*F*(1-F) ∧
    -1= -J^2+y*warp p y*(1+p*F^3)*(1-p^2*F^3)/s^3 := by
  have ha:0<d p y:=d_pos hp hn hy'.le
  have hb:0<d p (y^2):=d_pos hp hn (pow_le_one₀ hy hy'.le)
  have ht:1-y≠0:=sub_ne_zero.mpr hy'.ne.symm
  have hs:0<sig p y:=sig_pos hp hn hy hy'.le
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [sig,slope,jcorr,f,d] at *;field_simp [ha.ne',hb.ne',ht] <;> ring
  · simp only [sig,slope,jcorr,f,d] at *;field_simp [ha.ne',hb.ne',ht] <;> ring
  · have E:(slope p y^2-1)*sig p y^3=y*warp p y*(1+p*f p y^3)*(1-p^2*f p y^3) := by
      have JS:slope p y=((1+y)*d p y*d p (y^2)-2*p*y*(1-y)^2)/((1-y)*d p y*d p (y^2)) := by
        unfold slope jcorr;field_simp [ht,ha.ne',hb.ne'] <;> ring
      have SS:sig p y=(1+p)*d p (y^2)/(d p y)^2 := by
        unfold sig f;field_simp [ha.ne'];unfold d;ring
      rw [JS,SS,warp_factor ha.ne',SS];unfold f
      field_simp [ht,ha.ne',hb.ne'];unfold d;ring
    rw [←E,mul_div_cancel_right₀ _ (pow_ne_zero 3 hs.ne')];ring

def radialBPS {u r J E:ℝ} (Z T Z' T':Triple) : Prop :=
  (∀i, (r:ℂ)*(1+tri T)*Z' i=(1-(J:ℂ))*(1-Z i*T i)*(Z i+cof T i)) ∧
  (∀i, (r:ℂ)*(1+tri Z)*T' i=(-1-(J:ℂ))*(1-Z i*T i)*(T i+cof Z i)) ∧
  (-1:ℂ)= -(J:ℂ)^2+(E:ℂ)*(1+tri Z)*(1+tri T)/(∏i:Fin 3,(1-Z i*T i))

theorem supersymmetric_ball {u r:ℝ} (hu:|u|<1) (hr:0<r) (hr':r<1) :
    let p:=parm u;let y:=r^2
    (∀i,HasDerivAt (fun t:ℝ=>z u t i) (C u i*(fp p r:ℝ)) r ∧
      HasDerivAt (fun t:ℝ=>zt u t i) (Ct u i*(fp p r:ℝ)) r) ∧
    @radialBPS u r (slope p y) (y*warp p y) (z u r) (zt u r) (scal (C u) (fp p r)) (scal (Ct u) (fp p r)) := by
  let p:=parm u;let y:=r^2;let F:=f p y;let J:=slope p y
  have hy:y<1:=pow_lt_one₀ hr.le hr' (by decide)
  have hp:=p_range hu;have hd:=d_pos hp.1 hp.2 hy.le
  have H:=equations hp.1 hp.2 (sq_nonneg r) hy
  have hd':r*fp p r= -2*y*(1+p)/(d p y)^2:=by unfold fp y;ring
  rw [←hd'] at H
  have E₁:((1-p^2*F^3)*(r*fp p r):ℝ)=(1-J)*sig p y*F*(1+p*F):=H.1
  have E₂:((1+p*F^3)*(r*fp p r):ℝ)=(-1-J)*sig p y*F*(1-F):=H.2.1
  dsimp only
  constructor
  · intro i
    have D:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (profile_has hd.ne')
    exact ⟨D.const_mul (C u i),D.const_mul (Ct u i)⟩
  · have tZ:tri (z u r)=(p:ℂ)*(F:ℂ)^3 := by rw [z,tri_scal,(triple_C u).1] <;> rfl
    have tT:tri (zt u r)= -(p:ℂ)^2*(F:ℂ)^3 := by rw [zt,tri_scal,(triple_C u).2] <;> rfl
    have Z':∀i,z u r i+cof (zt u r) i=C u i*((F:ℂ)*(1+(p:ℂ)*F)) := by
      intro i;rw [zt,cof_scal,(C_rel u i).2.1];unfold z scal;change _=C u i*((F:ℂ)*(1+(p:ℂ)*F));ring
    have T':∀i,zt u r i+cof (z u r) i=Ct u i*((F:ℂ)*(1-F)) := by
      intro i;rw [z,cof_scal,(C_rel u i).2.2];unfold zt scal;ring
    have he₁:=congrArg Complex.ofReal E₁;have he₂:=congrArg Complex.ofReal E₂
    push_cast at he₁ he₂
    refine ⟨fun i=>?_,fun i=>?_,?_⟩
    · rw [tT,zz,Z'];unfold scal;change _=(1-(J:ℂ))*(sig p y:ℝ)*(C u i*((F:ℂ)*(1+(p:ℂ)*F)))
      linear_combination (C u i)*he₁
    · rw [tZ,zz,T'];unfold scal;change _=(-1-(J:ℂ))*(sig p y:ℝ)*(Ct u i*((F:ℂ)*(1-F)))
      linear_combination (Ct u i)*he₂
    · simp only [tZ,tT,zz,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      have he:=H.2.2
      simp only [sub_eq_add_neg,neg_mul] at he ⊢
      exact_mod_cast he

end AdS4CFT3.STU
