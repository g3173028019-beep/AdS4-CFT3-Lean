import AdS4CFT3.MellinOddKKAllOPE
import AdS4CFT3.MellinUnorbifoldedOptical
/-! # Spin purity without a spin cutoff and the bulk-to-cut endpoint

Use the usual [0040] 3D superblock expansion. Low Taylor order sees only
finitely many higher conformal spins (J≤n+2d at radial depth d); their
actual coefficients need not be specified away from the collinear diagonal.
Every available positive even spin is allowed and then forced to vanish.
The scalar rows obtained independently from the five bulk contact diagrams
can consequently replace the odd 22pp OPE input in the k=1 optical cut. -/
namespace AdS4CFT3.MellinOddKKBulkCut
open Real Finset Filter MellinOddKKR4 MellinOddKKSource MellinOddKKThreshold
open MellinOddKKDiagonal MellinOddKKChu MellinOddKKAllOPE MellinEvenKKR4Physical
open scoped Topology
noncomputable section
def J (j:ℕ):ℕ:=2*(j+1)
def diag (b m j:ℕ):ℝ:=let T:=t b m;let L:ℝ:=J j;let D:=2*(b+m)+3+4+J j;
  (MellinTwistFourOPE.hf (J j):ℝ)/(4^D*(J j).factorial)*
    (128*(T+1)*(T-1)*(T+2*L)*(T+2*L+2)/(3*(T+2)*T*(T+2*L+1)*(T+2*L+3)))
theorem diag_pos (b m j:ℕ):0<diag b m j:=by
  have h:1<t b m:=by unfold t;linarith [hp b,Nat.cast_nonneg (α:=ℝ) m]
  have v:0<t b m:=by linarith
  have y:0<(MellinTwistFourOPE.hf (J j):ℝ):=MellinProtectedTower.hf_pos _
  unfold diag;dsimp only;positivity
theorem angl (b m:ℕ):0<angular b (m+2) 0:=by
  have h:0<a b (m+2):=by unfold a o;positivity
  unfold angular;simp only [Nat.cast_zero,add_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
  exact div_pos (mul_pos (sq_pos_of_pos (Gamma_pos_of_pos h)) (sq_pos_of_pos (Gamma_pos_of_pos h)))
    (Gamma_pos_of_pos (by positivity))
structure Expansion (b:ℕ)(scalarPrim:ℕ→ℝ)(higher:ℕ→ℕ→ℝ) where
  block : ℕ→ℕ→ℕ→ℕ→ℝ
  /-- Nonzero physical collinear primary normalization at J=2(j+1). -/
  diagonal : ∀m j,block m j m (J j)=diag b m j
  /-- Standard radial/collinear [0040] expansion; no higher spin is set
  to zero. At Taylor index n and depth d only J≤n+2d can contribute. -/
  rows : ∀m n,measured b (m+2) n=((MellinOddKKInverse.K (B (o b)) (fun i=>scalar b i*scalarPrim i) m*
    angular b (m+2) n+∑i∈range (m+1),∑j∈range (n/2+(m-i)),higher i j*block i j m n:ℝ):ℂ)
theorem purity {b:ℕ}{f:ℕ→ℝ}{H:ℕ→ℕ→ℝ}(E:Expansion b f H):
    (∀m j,H m j=0) ∧ (∀r,f r=ope (b+r) b):=by
  let F:=MellinOddKKInverse.K (B (o b)) (fun i=>scalar b i*f i)
  have all (m:ℕ):raw b m=F m ∧ ∀j,H m j=0:=by
    induction m using Nat.strong_induction_on with
    | ind m ih=>
      have cut (n:ℕ):raw b m*angular b (m+2) n=F m*angular b (m+2) n+
          ∑j∈range (n/2),H m j*E.block m j m n:=by
        have e:=E.rows m n;rw [measured_all] at e
        have z:=Complex.ofReal_inj.mp e
        rw [sum_range_succ,show (∑i∈range m,∑j∈range (n/2+(m-i)),H i j*E.block i j m n)=0 by
          apply sum_eq_zero;intro i hi;apply sum_eq_zero;intro j hj;rw [(ih i (mem_range.mp hi)).2 j,zero_mul],
          zero_add,Nat.sub_self,Nat.add_zero] at z
        exact z
      have e:raw b m=F m:=by
        apply mul_right_cancel₀ (angl b m).ne'
        simpa using cut 0
      refine ⟨e,?_⟩;intro j
      induction j using Nat.strong_induction_on with
      | ind j inner=>
        have u:=cut (J j)
        rw [e,show J j / 2=j+1 by unfold J;omega,sum_range_succ,
          show (∑q∈range j,H m q*E.block m q m (J j))=0 by
            apply sum_eq_zero;intro q hq;rw [inner q (mem_range.mp hq),zero_mul],zero_add,E.diagonal] at u
        exact (mul_eq_zero.mp (by linarith: H m j*diag b m j=0)).resolve_right (diag_pos ..).ne'
  exact ⟨fun m=>(all m).2,fun r=>infer_all b f (fun i=>(all i).1) r⟩
def oddFrom (f:ℕ→ℕ→ℝ)(m:ℕ)(test:C(ℝ,ℝ)):ℝ:=(∑b∈range (m+1),
    2*f b (m-b)^2/freeΓ (o b) (o m)*test (MellinOddKKPhase.xO m b))/(freeΓ (ch 0) (ch m)*(o m)^23)
theorem cut_from_bulk {f:ℕ→ℕ→ℝ}{H:ℕ→ℕ→ℕ→ℝ}(E:∀b,Expansion b (f b) (H b))
    (L R z flux e:ℝ)(hL:0<L)(hR:0<R)(hz:z≠0)(he:0<e)
    (fr:FreundRubin.EinsteinBlocks L R z flux)(test:C(ℝ,ℝ)):
    Tendsto (fun m=>MellinUnorbifoldedOptical.even m test+oddFrom f m test) atTop
    (𝓝 (π^2/2*(-16*C₄ 1)^2*(MellinUnorbifoldedOptical.volume7 R*
      MellinKKPhaseLIPS.PS11 e test/(MellinKKPhaseLIPS.PS4 e*(L*e)^7)))):=by
  have src (m:ℕ):oddFrom f m test=MellinUnorbifoldedOptical.odd m test:=by
    unfold oddFrom MellinUnorbifoldedOptical.odd MellinUnorbifoldedOptical.oddDD
    congr 1;apply sum_congr rfl;intro b hb
    rw [(purity (E b)).2,show b+(m-b)=m by have :=mem_range.mp hb;omega]
  simp only [src];exact MellinUnorbifoldedOptical.optical L R z flux e hL hR hz he fr test
#print axioms purity
#print axioms cut_from_bulk
end
end AdS4CFT3.MellinOddKKBulkCut
