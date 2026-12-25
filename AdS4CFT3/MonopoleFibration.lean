import AdS4CFT3.MonopoleHopf
/-! The associated spin weights live over the actual two-sphere:
q ↦ qKq* has exactly the Hopf U(1) fibers and is onto the unit
pure-imaginary quaternions. Its actual derivatives have double unit
length on horizontal axes and vanish on the fiber. -/
noncomputable section
namespace AdS4CFT3.MonopoleFibration
open OneLoop.Frame OneLoop.MatrixModes OneLoop.BPS MonopoleHopf
open scoped Quaternion
abbrev K:H:=axis 2
def hopf (q:H):H:=q*K*star q
abbrev Base:={n:H//n.re=0 ∧ ‖n‖=1}
theorem unit (q:S3):‖q.val‖=1:=by simpa [S3,Metric.mem_sphere] using q.property
theorem unit_star {q:H} (h:‖q‖=1):q*star q=1 ∧ star q*q=1:=by
  simp [Quaternion.self_mul_star,Quaternion.star_mul_self,Quaternion.normSq_eq_norm_mul_self,h]
theorem staraxis (i:Fin 3):star (axis i)= -axis i:=Quaternion.star_eq_neg.mpr (by fin_cases i <;> rfl)
theorem norm_axis (i:Fin 3):‖axis i‖=1:=by
  have e:Quaternion.normSq (axis i)=1:=by fin_cases i <;> norm_num [axis,Quaternion.normSq_def']
  rw [Quaternion.normSq_eq_norm_mul_self] at e;nlinarith [norm_nonneg (axis i)]
theorem K_norm :‖K‖=1:=by
  have e:Quaternion.normSq K=1:=by norm_num [K,axis,Quaternion.normSq_def']
  rw [Quaternion.normSq_eq_norm_mul_self] at e;nlinarith [norm_nonneg K]
def projection (q:S3):Base:=⟨hopf q.val,by
  constructor
  · apply Quaternion.star_eq_neg.mp;simp [hopf,staraxis,mul_assoc]
  · simp [hopf,norm_mul,K_norm,unit q]⟩
theorem commutes (g:Circle):fiber g*K=K*fiber g:=by
  ext <;> simp [fiber,K,axis,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
theorem invariant (q:H) (g:Circle):hopf (q*fiber g)=hopf q:=by
  have h:=(unit_star (norm_fiber g)).1
  calc
    _ = q*((fiber g*K)*star (fiber g))*star q:=by simp [hopf,mul_assoc]
    _ = _:=by rw [commutes,mul_assoc K,h,mul_one];rfl

theorem centralizer {v:H} (h:v*K=K*v):v.imI=0 ∧ v.imJ=0:=by
  have a:=congrArg (fun q:H=>q.imI) h;have b:=congrArg (fun q:H=>q.imJ) h
  simp [K,axis,Quaternion.imI_mul,Quaternion.imJ_mul] at a b
  constructor <;> linarith
private theorem central_circle {v:H} (hn:‖v‖=1) (hc:v*K=K*v):∃g:Circle,fiber g=v:=by
  obtain ⟨hi,hj⟩:=centralizer hc
  let z:ℂ:=⟨v.re,v.imK⟩
  have h:Complex.normSq z=1:=by
    have a:=Quaternion.normSq_eq_norm_mul_self v
    rw [hn,mul_one,Quaternion.normSq_def',hi,hj] at a;simpa [z,Complex.normSq_apply,pow_two] using a
  have zz:‖z‖=1:=by rw [Complex.normSq_eq_norm_sq] at h;nlinarith [norm_nonneg z]
  refine ⟨⟨z,by change dist z 0=1;simpa using zz⟩,?_⟩
  ext <;> simp [fiber,z,hi,hj]

theorem fibers (p q:S3):projection p=projection q ↔ ∃g:Circle,q=orbit g p:=by
  constructor
  · intro h;have eq:hopf p.val=hopf q.val:=congrArg Subtype.val h
    let v:=star p.val*q.val
    have vp:‖v‖=1:=by simp [v,norm_mul,unit q,unit p]
    have e (u:S3):hopf u.val*u.val=u.val*K:=by simp [hopf,mul_assoc,(unit_star (unit u)).2]
    have comm:v*K=K*v:=by
      calc
        _=star p.val*(q.val*K):=by simp [v,mul_assoc]
        _=star p.val*(hopf p.val*q.val):=by rw [eq,e]
        _=((star p.val*p.val)*K)*(star p.val*q.val):=by simp [hopf,mul_assoc]
        _=_:=by rw [(unit_star (unit p)).2,one_mul]
    obtain ⟨g,hg⟩:=central_circle vp comm
    refine ⟨g,Subtype.ext ?_⟩;change q.val=p.val*fiber g
    rw [hg];change q.val=p.val*(star p.val*q.val);rw [←mul_assoc,(unit_star (unit p)).1,one_mul]
  · rintro ⟨g,rfl⟩;apply Subtype.ext;exact (invariant p.val g).symm

private theorem squares {n:H} (h:n.re=0) (hn:‖n‖=1):n*n= -1:=by
  have e:=(unit_star hn).2;rw [Quaternion.star_eq_neg.mpr h,neg_mul] at e
  exact neg_eq_iff_eq_neg.mp e
theorem onto:Function.Surjective projection:=by
  intro n;let v:=1-n.val*K
  have nk:=squares n.property.1 n.property.2
  have kk:K*K= -1:=by ext <;> norm_num [K,axis,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  by_cases he:n.val= -K
  · let i:H:=axis 0
    have hn:‖i‖=1:=norm_axis 0
    refine ⟨⟨i,by change dist i 0=1;simpa using hn⟩,Subtype.ext ?_⟩
    change hopf i=n.val;rw [he];ext <;> norm_num [hopf,i,K,axis,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  · have nz:v≠0:=by
      intro z;have hz:n.val*K=1:=(sub_eq_zero.mp z).symm
      have y:=congrArg (fun a:H=>a*K) hz;change n.val*K*K=1*K at y
      rw [mul_assoc,kk,mul_neg_one,one_mul] at y;exact he (neg_eq_iff_eq_neg.mp y)
    have hv:v*K=n.val*v:=by
      dsimp [v];rw [sub_mul,mul_sub,one_mul,mul_one,mul_assoc,kk,mul_neg_one,←mul_assoc,nk,neg_one_mul];abel
    let u:=‖v‖⁻¹ • v
    have hn:‖u‖=1:=by simp [u,norm_smul,abs_of_pos (norm_pos_iff.mpr nz),nz]
    have hm:u*K=n.val*u:=by rw [show u=‖v‖⁻¹ • v from rfl,smul_mul_assoc,mul_smul_comm,hv]
    refine ⟨⟨u,by change dist u 0=1;simpa using hn⟩,Subtype.ext ?_⟩
    change u*K*star u=n.val;rw [hm,mul_assoc,(unit_star hn).1,mul_one]

local instance : StarModule ℝ H:=⟨fun r q=>by ext <;> simp <;> ring⟩
theorem actual_derivative (q:H) (i:Fin 3):HasDerivAt (fun t:ℝ=>hopf (q*rotor i t))
    (q*(axis i*K-K*axis i)*star q) 0:=by
  have e:HasDerivAt (fun t:ℝ=>q*rotor i t) (q*axis i) 0:=by simpa [rotor] using (rotor_deriv i 0).const_mul q
  have h:=(e.mul_const K).mul e.star
  convert h using 1 <;> first | rfl | (simp [rotor,staraxis,mul_assoc];noncomm_ring)
def hopf_i (q:H) (i:Fin 3):H:=q*axis i*star q
theorem tangent_images (q:H):q*(axis 0*K-K*axis 0)*star q=(-2:ℝ) • hopf_i q 1 ∧ q*(axis 1*K-K*axis 1)*star q=(2:ℝ) • hopf_i q 0 ∧ q*(K*K-K*K)*star q=0:=by
  have a:axis 0*K-K*axis 0=(-2:ℝ) • axis 1:=by ext <;> norm_num [K,axis,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  have b:axis 1*K-K*axis 1=(2:ℝ) • axis 0:=by ext <;> norm_num [K,axis,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  simp [a,b,hopf_i,mul_smul_comm,smul_mul_assoc]

end AdS4CFT3.MonopoleFibration
#print axioms AdS4CFT3.MonopoleFibration.fibers
#print axioms AdS4CFT3.MonopoleFibration.onto
