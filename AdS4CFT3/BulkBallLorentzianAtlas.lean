import AdS4CFT3.BulkBallMeasuredFirstLaw
import AdS4CFT3.BulkBallBoostedFoliation
import AdS4CFT3.BulkBallRadialBianchi

/-!
# From disk first laws on a finite boosted atlas to the bulk Einstein tensor

We state the standard Gauss–Codazzi projection, covariance under the
six actual boosts, the conserved linearized residual and the two boundary
Ward falloffs explicitly. No field equation E=0 is included in these
inputs. Every disk identity is the measurable Brown–York/renormalized
HRT minus canonical matter balance, not an assumed normal contraction.
The conclusion concerns the smooth linearized Poincaré patch only.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS4CFT3.BulkBallGravity
open BulkBallTomography

structure SliceProfile (L G : ℝ) where
  A : Field
  B : Field
  C : Field
  energy : Field
  jetA : SmoothJets A
  jetB : SmoothJets B
  jetC : SmoothJets C
  conA : fieldContinuous A
  conB : fieldContinuous B
  conC : fieldContinuous C
  flux : ∀a b R,0<R→ContDiff ℝ 1 (metricCurrent a b R A B C)
  geomMeas : Measurable (geometricStress L G A B C)
  matterMeas : Measurable (measuredStress energy)
  geomInt : Integrable (geometricStress L G A B C) cartMeasure
  matterInt : Integrable (measuredStress energy) cartMeasure

def diskLaws {L G : ℝ} (s : SliceProfile L G) := ∀a b R,0<R→
  wardEnergy L G s.A s.C a b R-deriv (offcenterEntropy L G a b R s.A s.B s.C) 0=
    modularSignal L cartMeasure (measuredStress s.energy) a b R
def sliceResidual {L G : ℝ} (s : SliceProfile L G) (P : HalfSpace) :=
  fgScalar L s.A s.B s.C P.1 P.2.1 P.2.2/2-8*π*G*s.energy P.1 P.2.1 P.2.2
def slicePoint (v : ℝ×ℝ) (τ : ℝ) (P : HalfSpace) := boostEvent v ![τ,P.1,P.2.1,(P.2.2:ℝ)]

theorem slice_law_ae {L G : ℝ} (lp : 0<L) (gp : 0<G) (s : SliceProfile L G) :
    diskLaws s ↔ ∀ᵐ P ∂cartMeasure,sliceResidual s P=0 := by
  unfold diskLaws; rw [physical_balance_iff_local lp gp s.jetA s.jetB s.jetC s.energy
    s.conA s.conB s.conC s.flux s.geomMeas s.matterMeas s.geomInt s.matterInt]
  constructor <;> intro H <;> filter_upwards [H] with P h <;> unfold sliceResidual at * <;> linarith only [h]

theorem continuous_ae_to_interior {f : HalfSpace→ℝ} (C : Continuous f) (M : ∀ᵐ P ∂cartMeasure,f P=0)
    (P : HalfSpace) (Z : 0<(P.2.2:ℝ)) : f P=0 := by
  have S : MeasurableSet {P:HalfSpace | f P=0} := measurableSet_eq_fun C.measurable measurable_const
  rw [cartMeasure,ae_map_iff pack_cont.measurable.aemeasurable S] at M
  have E : (fun p:Three=>f (packPoint p))=ᵐ[volume.restrict openUpper] (fun _=>0) := M
  have U : IsOpen openUpper := isOpen_lt continuous_const (continuous_apply 2)
  have H:=Measure.eqOn_open_of_ae_eq E U (C.comp pack_cont).continuousOn continuousOn_const
  let q : Three := ![P.1,P.2.1,(P.2.2:ℝ)]
  have good : q∈openUpper := Z
  have Q : packPoint q=P := by rcases P with ⟨x,y,z⟩; simp [packPoint,q]
  simpa only [Q] using H good

theorem slice_reaches (v : ℝ×ℝ) (V : timelike v) (p : Four) (Z : 0<p 3) :
    ∃τ P,0<(P.2.2:ℝ) ∧ slicePoint v τ P=p := by
  let q:=boostEvent (negV v) p
  let P : HalfSpace := (q 1,q 2,Real.toNNReal (q 3))
  have U : 0<q 3 := Z
  have W : (P.2.2:ℝ)=q 3 := Real.coe_toNNReal _ U.le
  refine ⟨q 0,P,by rw [W]; exact U,?_⟩
  have I : (![q 0,P.1,P.2.1,(P.2.2:ℝ)] : Four)=q := by
    rw [W]; ext i; fin_cases i <;> rfl
  unfold slicePoint; rw [I]; exact apply_inverse_boost v V p

theorem boosted_disk_atlas_iff {L G : ℝ} (lp : 0<L) (gp : 0<G) (E : Residual)
    (A : Fin 6→ℝ→SliceProfile L G) (S : ∀p,symmetric (E p))
    (regular : radialRegular E) (bianchi : divergenceFree L E) (momentum : MomentumWardUV E) (trace : TraceWardUV E)
    (C : ∀k τ,Continuous (fun P=>spatialProbe L (P.2.2:ℝ) (E (slicePoint (velocity k) τ P)) k))
    (gaussCodazzi : ∀k τ (P : HalfSpace),0<(P.2.2:ℝ)→
      sliceResidual (A k τ) P=spatialProbe L (P.2.2:ℝ) (E (slicePoint (velocity k) τ P)) k) :
    (∀k τ,diskLaws (A k τ)) ↔ (∀p:Four,0<p 3→∀i j,E p i j=0) := by
  constructor
  · intro disks
    apply all_components_from_slices lp S regular bianchi momentum trace
    intro p Z k
    obtain ⟨τ,P,U,Y⟩:=slice_reaches (velocity k) (subluminal k) p Z
    have M : ∀ᵐ Q ∂cartMeasure,spatialProbe L (Q.2.2:ℝ) (E (slicePoint (velocity k) τ Q)) k=0 := by
      filter_upwards [(slice_law_ae lp gp (A k τ)).mp (disks k τ),support_depth] with Q H K
      rw [←gaussCodazzi k τ Q K]; exact H
    have H:=continuous_ae_to_interior (C k τ) M P U
    have depth : (P.2.2:ℝ)=p 3 := congrFun Y 3
    simpa [Y,depth] using H
  · intro E0 k τ
    apply (slice_law_ae lp gp (A k τ)).mpr
    filter_upwards [support_depth] with P Z
    rw [gaussCodazzi k τ P Z]
    have U : 0<slicePoint (velocity k) τ P 3 := Z
    simp [spatialProbe,covPair,E0 _ U]

#print axioms boosted_disk_atlas_iff
end AdS4CFT3.BulkBallGravity
