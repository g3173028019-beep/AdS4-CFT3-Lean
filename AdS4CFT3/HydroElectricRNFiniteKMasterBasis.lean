import AdS4CFT3.HydroElectricRNFiniteKPhysicalRigidity
/-!
# Both charged axial master eigenfields and the original mixed radial pair

For dimensionless electric charge n/h² and momentum k/h, put
m=nk/h³, so m²=4aK with K=k²/h². The invariant shear-momentum
field and Maxwell field have a symmetric potential matrix
  [[K−3(1+a)u+4a u², −m u], [−m u,K+4a u²]].
Its actual two normal eigenfields are c± Y + m A, with
c±²−3(1+a)c±−m²=0. We keep a signed m, so charge/momentum
orientation need not be fixed. Here the neutral m=0 case is not
divided out; it is the separate already diagonal system.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def mixY (a K u:ℝ):ℝ:=V a K (c0 a) u
def mixA (a K u:ℝ):ℝ:=V a K 0 u
def splitField (c m:ℝ) (Y A:ℝ→ℂ) (u:ℝ):ℂ:=(c:ℂ)*Y u+(m:ℂ)*A u
def delta (a K:ℝ):ℝ:=rootP a K-rootM a K

lemma root_sum (a K:ℝ):rootP a K+rootM a K=c0 a:=by unfold rootP rootM;ring
lemma root_product {a K:ℝ} (ha:0≤a) (hK:0≤K):rootP a K*rootM a K= -4*a*K:=by
  have p:0≤(c0 a)^2+16*a*K:=by positivity
  have q:=Real.sq_sqrt p
  unfold rootP rootM;nlinarith
lemma delta_pos {a K:ℝ} (ha:0≤a) (hK:0≤K):0<delta a K:=sub_pos.mpr (roots_order ha hK).2.2

structure MixedEF (a K m:ℝ) (s:ℂ) (Y DY A DA:ℝ→ℂ):Prop where
  fieldC : ContinuousOn Y (Icc 0 1)
  shearC : ContinuousOn DY (Icc 0 1)
  photonC : ContinuousOn A (Icc 0 1)
  electricC : ContinuousOn DA (Icc 0 1)
  equation : ∀u∈Ioo (0:ℝ) 1,∃Q R:ℂ,HasDerivAt Y (DY u) u ∧ HasDerivAt A (DA u) u ∧
    HasDerivAt DY Q u ∧ HasDerivAt DA R u ∧
    (f a u:ℂ)*Q+((fp a u:ℂ)-2*s)*DY u-(mixY a K u:ℂ)*Y u+(m*u:ℝ)*A u=0 ∧
    (f a u:ℂ)*R+((fp a u:ℂ)-2*s)*DA u-(mixA a K u:ℂ)*A u+(m*u:ℝ)*Y u=0

theorem decouple {a K m c:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (charge:m^2=4*a*K) (root:rootEq a K c) (M:MixedEF a K m s Y DY A DA):
    RegularEF a K c s (splitField c m Y A) (splitField c m DY DA):=by
  refine ⟨(continuousOn_const.mul M.fieldC).add (continuousOn_const.mul M.photonC),
    (continuousOn_const.mul M.shearC).add (continuousOn_const.mul M.electricC),?_⟩
  intro u U;obtain ⟨Q,R,dY,dA,dP,dE,h,j⟩:=M.equation u U
  refine ⟨(c:ℂ)*Q+(m:ℂ)*R,(dY.const_mul (c:ℂ)).fun_add (dA.const_mul (m:ℂ)),
    (dP.const_mul (c:ℂ)).fun_add (dE.const_mul (m:ℂ)),?_⟩
  have C:=congrArg (fun x:ℝ=>(x:ℂ)) charge
  have r:=congrArg (fun x:ℝ=>(x:ℂ)) root
  unfold splitField mixY mixA V at *
  push_cast at *
  simp only [zero_mul,sub_zero] at *
  linear_combination (norm:=ring) (c:ℂ)*h+(m:ℂ)*j+(u:ℂ)*Y u*r-(u:ℂ)*Y u*C

def recoverY (a K:ℝ) (P M:ℝ→ℂ) (u:ℝ):ℂ:=(P u-M u)/(delta a K:ℂ)
def recoverA (a K m:ℝ) (P M:ℝ→ℂ) (u:ℝ):ℂ:=
  ((rootP a K:ℂ)*M u-(rootM a K:ℂ)*P u)/((m*delta a K:ℝ):ℂ)

theorem inverse_basis {a K m:ℝ} (ha:0≤a) (hK:0≤K) (hm:m≠0) (Y A:ℝ→ℂ) (u:ℝ):
    recoverY a K (splitField (rootP a K) m Y A) (splitField (rootM a K) m Y A) u=Y u ∧
    recoverA a K m (splitField (rootP a K) m Y A) (splitField (rootM a K) m Y A) u=A u:=by
  have d:(delta a K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos ha hK).ne'
  have m0:(m:ℂ)≠0:=ofReal_ne_zero.mpr hm
  unfold recoverY recoverA splitField
  constructor <;> push_cast <;> field_simp [d,m0] <;> unfold delta <;> push_cast <;> ring

theorem basis_roundtrip {a K m:ℝ} (ha:0≤a) (hK:0≤K) (hm:m≠0) (P M:ℝ→ℂ) (u:ℝ):
    splitField (rootP a K) m (recoverY a K P M) (recoverA a K m P M) u=P u ∧
    splitField (rootM a K) m (recoverY a K P M) (recoverA a K m P M) u=M u:=by
  have d:(delta a K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos ha hK).ne'
  have m0:(m:ℂ)≠0:=ofReal_ne_zero.mpr hm
  unfold recoverY recoverA splitField
  constructor <;> push_cast <;> field_simp [d,m0] <;> unfold delta <;> push_cast <;> ring

/-- A genuine mixed mode with both physical invariant source values
zero is impossible throughout the closed causal half-plane. The
neutral exercise is not an m→0 limit of the algebraic inversion. -/
theorem no_mixed_dirichlet {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (charge:m^2=4*a*K) (causal:0≤s.re)
    (M:MixedEF a K m s Y DY A DA) (hY:Y 0=0) (hA:A 0=0):
    ∀u∈Ioo (0:ℝ) 1,Y u=0 ∧ A u=0:=by
  by_cases h:m=0
  · subst m
    have Yeq:RegularEF a K (c0 a) s Y DY:=by
      refine ⟨M.fieldC,M.shearC,?_⟩
      intro u U;obtain ⟨q,r,dY,dA,dP,dE,e,t⟩:=M.equation u U
      exact ⟨q,dY,dP,by simpa [mixY] using e⟩
    have Aeq:RegularEF a K 0 s A DA:=by
      refine ⟨M.photonC,M.electricC,?_⟩
      intro u U;obtain ⟨q,r,dY,dA,dP,dE,e,t⟩:=M.equation u U
      exact ⟨r,dA,dE,by simpa [mixA] using t⟩
    have rY:rootEq a K (c0 a):=by unfold rootEq;nlinarith
    have rA:rootEq a K 0:=by unfold rootEq;nlinarith
    exact fun u U=>⟨closed_retarded_no_master ha hot hK rY causal Yeq hY u U,
      closed_retarded_no_master ha hot hK rA causal Aeq hA u U⟩
  · obtain ⟨rp,rm⟩:=roots ha hK.le
    have P:=closed_retarded_no_master ha hot hK rp causal (decouple charge rp M)
      (by simp [splitField,hY,hA])
    have N:=closed_retarded_no_master ha hot hK rm causal (decouple charge rm M)
      (by simp [splitField,hY,hA])
    intro u U
    obtain ⟨e,t⟩:=inverse_basis ha hK.le h Y A u
    rw [recoverY,P u U,N u U,sub_self,zero_div] at e
    rw [recoverA,P u U,N u U,mul_zero,mul_zero,sub_self,zero_div] at t
    exact ⟨e.symm,t.symm⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability
