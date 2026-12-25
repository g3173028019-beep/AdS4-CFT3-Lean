import AdS4CFT3.ThermalHairReggeWheelerFlux

/-!
# Real-frequency transfer energy at the horizon in a regular chart

The individual static-time fields need not settle at the future
horizon. Their two-component transfer energy is nevertheless finite
and precisely 2R²ω² times the squared ingoing amplitude. The proof
separates the regular radial derivatives from the rapidly rotating
phase and uses their orthogonal invariance before taking limits.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qRWEFDataX (R ω : ℝ) (h k : ℝ→ℝ) (r : ℝ) :=
  qSchwF R r*(h r+r*deriv h r)-r*ω*k r
def qRWEFDataY (R ω : ℝ) (h k : ℝ→ℝ) (r : ℝ) :=
  qSchwF R r*(k r+r*deriv k r)+r*ω*h r

def qRWPairEnergy (R ω : ℝ) (u v : ℝ→ℝ) (r : ℝ) :=
  qRWTransferEnergy R ω u r+qRWTransferEnergy R ω v r

theorem qRWMomentum_ingoing_pair {R ω r : ℝ} {u v h k : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (U : R<r) (H : DifferentiableAt ℝ h r) (K : DifferentiableAt ℝ k r)
    (Z : ∀ x, R<x → u x=qEFStaticX R 0 ω h k x ∧ v x=qEFStaticY R 0 ω h k x) :
    qRWMomentum R u r=qEFRotX (qEFAngle R ω r) (qRWEFDataX R ω h k r) (qRWEFDataY R ω h k r) ∧
    qRWMomentum R v r=qEFRotY (qEFAngle R ω r) (qRWEFDataX R ω h k r) (qRWEFDataY R ω h k r) := by
  have X:=(qEFStaticX_jet (s:=0) (ω:=ω) P N U H K).congr_of_eventuallyEq (qSchwExterior_germ U (fun x p=>(Z x p).1))
  have Y:=(qEFStaticY_jet (s:=0) (ω:=ω) P N U H K).congr_of_eventuallyEq (qSchwExterior_germ U (fun x p=>(Z x p).2))
  rw [qRWMomentum_radial u (P.trans U).ne',qRWMomentum_radial v (P.trans U).ne',
    X.deriv,Y.deriv,(Z r U).1,(Z r U).2]
  unfold qEFStaticX qEFStaticY qSchwLaplaceFactor qRWEFDataX qRWEFDataY qEFRotX qEFRotY
  simp only [zero_mul,Real.exp_zero,one_mul,zero_add,add_zero]
  constructor <;> field_simp [(qSchwF_pos P N U).ne'] <;> ring

theorem qRWPairEnergy_exterior {R ω r : ℝ} {u v h k : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (U : R<r) (H : DifferentiableAt ℝ h r) (K : DifferentiableAt ℝ k r)
    (Z : ∀ x, R<x → u x=qEFStaticX R 0 ω h k x ∧ v x=qEFStaticY R 0 ω h k x) :
    qRWPairEnergy R ω u v r=(qRWEFDataX R ω h k r)^2+(qRWEFDataY R ω h k r)^2+
      ω^2*r^2*((h r)^2+(k r)^2) := by
  obtain ⟨x,y⟩:=qRWMomentum_ingoing_pair P N U H K Z
  unfold qRWPairEnergy qRWTransferEnergy qRWField
  rw [x,y,(Z r U).1,(Z r U).2]
  unfold qEFStaticX qEFStaticY qSchwLaplaceFactor
  simp only [zero_mul,Real.exp_zero,one_mul]
  linear_combination (norm:=ring_nf)
    qEFRot_norm (qEFAngle R ω r) (qRWEFDataX R ω h k r) (qRWEFDataY R ω h k r)+
      (ω^2*r^2)*qEFRot_norm (qEFAngle R ω r) (h r) (k r)

/-- Valid at vanishing tip amplitude, unlike division by a field's phase. -/
theorem qRWPairEnergy_tip {R ω a b : ℝ} {u v : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (I : QSchwIngoingPair R 0 ω u v a b) :
    Tendsto (qRWPairEnergy R ω u v) (𝓝[>]R) (𝓝 (2*R^2*ω^2*(a^2+b^2))) := by
  obtain ⟨h,k,H,K,A,B,Z⟩:=I
  obtain ⟨_,dh,_,J⟩:=H.tip
  obtain ⟨_,dk,_,V⟩:=K.tip
  have E : Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have F:=qSchwBlack_horizon P
  have X:= (F.mul (A.add (E.mul J))).sub ((E.mul_const ω).mul B)
  have Y:= (F.mul (B.add (E.mul V))).add ((E.mul_const ω).mul A)
  have J:=((X.pow 2).add (Y.pow 2)).add (((E.pow 2).const_mul (ω^2)).mul ((A.pow 2).add (B.pow 2)))
  rw [show (0*(a+R*dh)-R*ω*b)^2+(0*(b+R*dk)+R*ω*a)^2+ω^2*R^2*(a^2+b^2)=2*R^2*ω^2*(a^2+b^2) by ring] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with r p using (qRWPairEnergy_exterior P N p (H.diff r p) (K.diff r p) Z).symm

#print axioms qRWPairEnergy_tip
end
end AdS4CFT3.Scalar.Thermal
