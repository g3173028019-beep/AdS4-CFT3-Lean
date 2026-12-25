import AdS4CFT3.TwistedABJMOddChainNormalIFT
import AdS4CFT3.TwistedABJMOddChainSeed
/-! # Analytic physical holonomies in the blow-up chart of an odd chain
The two link variables per upper color resolve the genuine a and b
divisors exactly. The lower roots are reconstructed by multiplying
the adjacent ratioA/ratioB, so all physical edge relations hold
identically; there is no independent overdetermined ansatz. The last
upper color is the detached spectator. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter
abbrev Chart (m:ℕ):=ℂ×Normals m
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

def aNormal (j:Fin m)(v:Normals m):ℂ:=D.leftBoundary j.val*Complex.exp (v (leftEdge j))-1
def bNormal (j:Fin m)(v:Normals m):ℂ:=1-D.rightBoundary (j.val+1)*Complex.exp (v (rightEdge j))
def aRatio (j:Fin m)(p:Chart m):ℂ:=resolvedA D.a p.1 (D.aNormal j p.2)
def bRatio (j:Fin m)(p:Chart m):ℂ:=resolvedB D.b p.1 (D.bNormal j p.2)
def chainStep (j:ℕ)(p:Chart m):ℂ:=if h:j<m then D.aRatio ⟨j,h⟩ p/D.bRatio ⟨j,h⟩ p else 1
def rootCoordinate (v:Normals m):ℂ:=D.c*Complex.exp (v (rootLabel m)/(k:ℂ))
def spectatorCoordinate (v:Normals m):ℂ:=D.z*Complex.exp (v (spectatorLabel m)/(k:ℂ))
def lowAt (i:ℕ)(p:Chart m):ℂ:=D.rootCoordinate p.2*∏j∈range i,D.chainStep j p
def actualLow (p:Chart m)(i:Fin (m+1)):ℂ:=D.lowAt i.val p
def actualHigh (p:Chart m)(j:Fin (m+1)):ℂ:=if h:j.val<m then D.aRatio ⟨j.val,h⟩ p*D.lowAt j.val p else D.spectatorCoordinate p.2

theorem aNormal_zero_ne (j:Fin m):D.aNormal j 0≠0:=by
  simp only [aNormal,Pi.zero_apply,Complex.exp_zero,mul_one]
  exact sub_ne_zero.mpr (D.left_boundary_not_one j.isLt)
theorem bNormal_zero_ne (j:Fin m):D.bNormal j 0≠0:=by
  simp only [bNormal,Pi.zero_apply,Complex.exp_zero,mul_one]
  exact sub_ne_zero.mpr ((D.right_boundary_not_one (by omega) j.isLt).symm)

@[simp] theorem aRatio_zero_slice(j:Fin m)(v:Normals m):D.aRatio j (0,v)=D.a:=by simp [aRatio,resolvedA]
@[simp] theorem bRatio_zero_slice(j:Fin m)(v:Normals m):D.bRatio j (0,v)=D.b:=by simp [bRatio,resolvedB]
theorem chainStep_zero_slice {j:ℕ}(h:j<m)(v:Normals m):D.chainStep j (0,v)=D.ratio:=by
  simp [chainStep,h,ratio]
theorem lowAt_zero_slice {i:ℕ}(I:i≤m)(v:Normals m):
    D.lowAt i (0,v)=D.seedLow i*Complex.exp (v (rootLabel m)/(k:ℂ)):=by
  unfold lowAt rootCoordinate seedLow
  have E:(∏j∈range i,D.chainStep j (0,v))=D.ratio^i:=by
    rw [show (∏j∈range i,D.chainStep j (0,v))=∏j∈range i,D.ratio from
      prod_congr rfl (fun j hj=>D.chainStep_zero_slice ((mem_range.mp hj).trans_le I) v),prod_const,card_range]
  rw [E];ring
theorem actualLow_zero (i:Fin (m+1)):D.actualLow (0,0) i=D.seedLow i.val:=by
  unfold actualLow
  rw [D.lowAt_zero_slice (by omega)]
  simp
theorem actualHigh_zero_chain (j:Fin m):D.actualHigh (0,0) j.castSucc=D.seedHigh j.val:=by
  have H:j.castSucc.val<m:=j.isLt
  simp only [actualHigh,dif_pos H,aRatio_zero_slice,Fin.val_castSucc]
  rw [D.lowAt_zero_slice j.isLt.le]
  simp [seedHigh]
theorem actualHigh_zero_spectator:D.actualHigh (0,0) (Fin.last m)=D.z:=by
  simp [actualHigh,spectatorCoordinate]
theorem rootCoordinate_nz (v:Normals m):D.rootCoordinate v≠0:=mul_ne_zero D.nc (Complex.exp_ne_zero _)
theorem spectatorCoordinate_nz (v:Normals m):D.spectatorCoordinate v≠0:=mul_ne_zero D.nz (Complex.exp_ne_zero _)

theorem lowAt_forward (p:Chart m)(j:Fin m):
    D.lowAt (j.val+1) p=D.lowAt j.val p*(D.aRatio j p/D.bRatio j p):=by
  unfold lowAt
  rw [prod_range_succ,chainStep,dif_pos j.isLt,mul_assoc]
theorem actual_A_edge (p:Chart m)(j:Fin m)(H:D.actualLow p j.castSucc≠0):
    D.actualHigh p j.castSucc/D.actualLow p j.castSucc=D.aRatio j p:=by
  unfold actualHigh actualLow
  simp only [Fin.val_castSucc]
  rw [dif_pos j.isLt]
  change D.lowAt j.val p≠0 at H
  exact mul_div_cancel_right₀ _ H
theorem actual_B_edge (p:Chart m)(j:Fin m)(low:D.lowAt j.val p≠0)
    (A:D.aRatio j p≠0)(B:D.bRatio j p≠0):
    D.actualHigh p j.castSucc/D.actualLow p j.succ=D.bRatio j p:=by
  unfold actualHigh actualLow
  simp only [Fin.val_castSucc,Fin.val_succ]
  rw [dif_pos j.isLt,D.lowAt_forward]
  field_simp [low,A,B] <;>ring

theorem analytic_prod_finset {E I:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {p:E}(S:Finset I)(f:I→E→ℂ)(H:∀i∈S,AnalyticAt ℂ (f i) p):
    AnalyticAt ℂ (fun x=>∏i∈S,f i x) p:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa only [prod_empty] using (analyticAt_const (v:=(1:ℂ)) (x:=p))
  | insert i S h ih=>
    simp only [prod_insert h]
    exact (H i (mem_insert_self _ _)).mul (ih (fun j hj=>H j (mem_insert_of_mem hj)))

theorem aNormal_analytic(j:Fin m):AnalyticAt ℂ (D.aNormal j) (0:Normals m):=by
  unfold aNormal
  exact (analyticAt_const.mul ((ContinuousLinearMap.proj (leftEdge j) :Normals m→L[ℂ]ℂ).analyticAt _ |>.cexp)).sub analyticAt_const
theorem bNormal_analytic(j:Fin m):AnalyticAt ℂ (D.bNormal j) (0:Normals m):=by
  unfold bNormal
  exact analyticAt_const.sub (analyticAt_const.mul ((ContinuousLinearMap.proj (rightEdge j) :Normals m→L[ℂ]ℂ).analyticAt _ |>.cexp))
set_option maxHeartbeats 500000 in
theorem aRatio_analytic(j:Fin m):AnalyticAt ℂ (D.aRatio j) (0,0):=by
  unfold aRatio resolvedA
  have N:AnalyticAt ℂ (fun p:Chart m=>D.aNormal j p.2) (0,0):=(D.aNormal_analytic j).comp_of_eq analyticAt_snd rfl
  have T:AnalyticAt ℂ (fun p:Chart m=>p.1) (0,0):=analyticAt_fst
  exact (analyticAt_const (v:=D.a)).mul ((analyticAt_const (v:=(1:ℂ))).add (T.div N (D.aNormal_zero_ne j)))
set_option maxHeartbeats 500000 in
theorem bRatio_analytic(j:Fin m):AnalyticAt ℂ (D.bRatio j) (0,0):=by
  unfold bRatio resolvedB
  have N:AnalyticAt ℂ (fun p:Chart m=>D.bNormal j p.2) (0,0):=(D.bNormal_analytic j).comp_of_eq analyticAt_snd rfl
  have T:AnalyticAt ℂ (fun p:Chart m=>p.1) (0,0):=analyticAt_fst
  exact (analyticAt_const (v:=D.b)).mul ((analyticAt_const (v:=(1:ℂ))).add (T.div N (D.bNormal_zero_ne j)))
theorem step_analytic(j:ℕ):AnalyticAt ℂ (D.chainStep j) (0,0):=by
  unfold chainStep
  by_cases h:j<m
  · simp only [dif_pos h]
    exact (D.aRatio_analytic ⟨j,h⟩).div (D.bRatio_analytic ⟨j,h⟩) (by rw [D.bRatio_zero_slice];exact D.nb)
  · simp only [dif_neg h];exact analyticAt_const
theorem rootCoordinate_analytic:AnalyticAt ℂ D.rootCoordinate 0:=by
  unfold rootCoordinate
  exact analyticAt_const.mul (((ContinuousLinearMap.proj (rootLabel m) :Normals m→L[ℂ]ℂ).analyticAt _).div
    analyticAt_const (by exact_mod_cast D.positiveLevel.ne')).cexp
theorem spectatorCoordinate_analytic:AnalyticAt ℂ D.spectatorCoordinate 0:=by
  unfold spectatorCoordinate
  exact analyticAt_const.mul (((ContinuousLinearMap.proj (spectatorLabel m) :Normals m→L[ℂ]ℂ).analyticAt _).div
    analyticAt_const (by exact_mod_cast D.positiveLevel.ne')).cexp
theorem lowAt_analytic(i:ℕ):AnalyticAt ℂ (D.lowAt i) (0,0):=by
  unfold lowAt
  have R:AnalyticAt ℂ (fun p:Chart m=>D.rootCoordinate p.2) (0,0):=D.rootCoordinate_analytic.comp_of_eq analyticAt_snd rfl
  exact R.mul (analytic_prod_finset (range i) D.chainStep (fun j _=>D.step_analytic j))
theorem actualLow_analytic(i:Fin (m+1)):AnalyticAt ℂ (fun p=>D.actualLow p i) (0,0):=D.lowAt_analytic i.val
theorem actualHigh_analytic(j:Fin (m+1)):AnalyticAt ℂ (fun p=>D.actualHigh p j) (0,0):=by
  unfold actualHigh
  by_cases h:j.val<m
  · simp only [dif_pos h];exact (D.aRatio_analytic ⟨j.val,h⟩).mul (D.lowAt_analytic j.val)
  · simp only [dif_neg h];exact D.spectatorCoordinate_analytic.comp_of_eq analyticAt_snd rfl

theorem actualLow_base_nz(i:Fin (m+1)):D.actualLow (0,0) i≠0:=by rw [D.actualLow_zero];exact D.seedLow_nz _
theorem actualHigh_base_nz(j:Fin (m+1)):D.actualHigh (0,0) j≠0:=by
  by_cases h:j.val<m
  · have E:j=(⟨j.val,h⟩:Fin m).castSucc:=Fin.ext rfl
    rw [E,D.actualHigh_zero_chain];exact D.seedHigh_nz _
  · have E:j=Fin.last m:=Fin.ext (by change j.val=m;have H:=j.isLt;omega)
    rw [E,D.actualHigh_zero_spectator];exact D.nz

#print axioms lowAt_analytic
#print axioms actual_A_edge
#print axioms actual_B_edge
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

