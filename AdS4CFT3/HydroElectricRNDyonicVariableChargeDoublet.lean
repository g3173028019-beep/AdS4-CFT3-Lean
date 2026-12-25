import AdS4CFT3.HydroElectricRNDyonicOddAnalyticDoublet
import AdS4CFT3.HydroElectricRNDyonicChargeNeighborhood
/-!
# A bounded radial inverse that also varies the total RN charge

The same compact seed Green operator works for a variable principal
radial lapse after the smooth ratio g₀/gₐ has been extracted. This
module treats the three actual parameter-dependent continuous profiles
A,B,D independently. Their roles are potential, odd root splitting
and drift; A(0)=D(0)=0, B(0)=−u. The inverse is solved on both sheets
simultaneously, without choosing a square-root branch as a parameter.
-/
noncomputable section
set_option synthInstance.maxSize 320
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
open ChargeVariation
namespace ChargeKernel

structure Coeffs where
  A : Parameters→X
  B : Parameters→X
  D : Parameters→X
  holA : AnalyticAt ℂ A 0
  holB : AnalyticAt ℂ B 0
  holD : AnalyticAt ℂ D 0
  a0 : A 0=0
  b0 : B 0= -coordinate
  d0 : D 0=0

/-- The Banach algebra products are operator compositions, and their
input profiles are multiplied pointwise on the physical compact interval. -/
def diag (H:EndX) (d:Coeffs) (p:Parameters):EndX:=
  H*(mult (d.A p)*primitive-mult (d.D p))
def off (H:EndX) (d:Coeffs) (p:Parameters):EndX:=H*(mult (d.B p)*primitive)
def colE: X→L[ℂ]Pair:=ContinuousLinearMap.inl ℂ X X
def colO: X→L[ℂ]Pair:=ContinuousLinearMap.inr ℂ X X
def embed (c:X→L[ℂ]Pair) (r:Pair→L[ℂ]X) (L:EndX):EPair:=c.comp (L.comp r)
def tower (H:EndX) (d:Coeffs) (p:Parameters):EPair:=
  embed colE fstX (diag H d p)+embed colO sndX (diag H d p)+
  p.2.1 • embed colE sndX (off H d p)+embed colO fstX (off H d p)

def forcing (H:EndX) (d:Coeffs) (p:Parameters):Pair:=(-H (d.A p),-H (d.B p))
def radialInverse (H:EndX) (d:Coeffs) (p:Parameters):EPair:=1-tower H d p
def solution (H:EndX) (d:Coeffs) (p:Parameters):Pair:=
  Ring.inverse (radialInverse H d p) (forcing H d p)

section Operators
variable {V W Z Q : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]
def precompose (r:V→L[ℂ]W):(W→L[ℂ]Z)→L[ℂ](V→L[ℂ]Z):=
  (ContinuousLinearMap.compL ℂ V W Z).flip r
def sandwich (c:Z→L[ℂ]Q) (r:V→L[ℂ]W):(W→L[ℂ]Z)→L[ℂ](V→L[ℂ]Q):=
  (ContinuousLinearMap.compL ℂ V Z Q c).comp (precompose r)
lemma applyAnalytic {x:V} {f:V→W} (h:AnalyticAt ℂ f x) (L:W→L[ℂ]Z):
    AnalyticAt ℂ (fun p=>L (f p)) x:=
  (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=W) (F:=Z) L (f x)).comp (f:=f) (x:=x) h
lemma scalarAnalytic {x:V} {f:V→ℂ} {g:V→W} (h:AnalyticAt ℂ f x) (k:AnalyticAt ℂ g x):
    AnalyticAt ℂ (fun p=>f p • g p) x:=h.fun_smul k
end Operators

def embedL (c:X→L[ℂ]Pair) (r:Pair→L[ℂ]X):EndX→L[ℂ]EPair:=sandwich c r
def timesMap:X→L[ℂ]EndX:=ContinuousLinearMap.mul ℂ X

lemma tower_hol (H:EndX) (d:Coeffs):AnalyticAt ℂ (tower H d) 0:=by
  have M {F:Parameters→X} (a:AnalyticAt ℂ F 0):AnalyticAt ℂ (fun p=>mult (F p)) 0:=by
    have h:AnalyticAt ℂ timesMap (F 0):=
      ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=X) (F:=EndX) timesMap _
    exact h.comp (f:=F) (x:=0) a
  let after:EndX→L[ℂ]EndX:=ContinuousLinearMap.compL ℂ X X X H
  let before:EndX→L[ℂ]EndX:=precompose primitive
  have aff {F:Parameters→EndX} (f:AnalyticAt ℂ F 0) (L:EndX→L[ℂ]EndX):
      AnalyticAt ℂ (fun p=>L (F p)) 0:=
    applyAnalytic (V:=Parameters) (W:=EndX) (Z:=EndX) f L
  have e:AnalyticAt ℂ (diag H d) 0:=aff ((aff (M d.holA) before).fun_sub (M d.holD)) after
  have o:AnalyticAt ℂ (off H d) 0:=aff (aff (M d.holB) before) after
  have emb {F:Parameters→EndX} (f:AnalyticAt ℂ F 0) (i:X→L[ℂ]Pair) (j:Pair→L[ℂ]X):
      AnalyticAt ℂ (fun p=>embed i j (F p)) 0:=
    applyAnalytic (V:=Parameters) (W:=EndX) (Z:=EPair) f (embedL i j)
  have η:AnalyticAt ℂ (fun p:Parameters=>p.2.1) 0:=analyticAt_fst.comp analyticAt_snd
  exact (((emb e colE fstX).fun_add (emb e colO sndX)).fun_add
    (scalarAnalytic (V:=Parameters) (W:=EPair) η (emb o colE sndX))).fun_add (emb o colO fstX)

lemma system_hol (H:EndX) (d:Coeffs):AnalyticAt ℂ (radialInverse H d) 0:=
  analyticAt_const.fun_sub (tower_hol H d)

lemma forcing_hol (H:EndX) (d:Coeffs):AnalyticAt ℂ (forcing H d) 0:=
  (((H.analyticAt _).comp d.holA).neg).prod (((H.analyticAt _).comp d.holB).neg)

lemma centre (d:InverseData) (c:Coeffs):radialInverse d.H c 0=d.system 0:=by
  rw [d.system_zero]
  change 1-tower d.H c 0=1-d.T0
  congr 1
  have E:diag d.H c 0=0:=by
    unfold diag;rw [c.a0,c.d0];change d.H*((ContinuousLinearMap.mul ℂ X) 0*primitive-
      (ContinuousLinearMap.mul ℂ X) 0)=0
    rw [map_zero];simp
  have O:off d.H c 0=d.B:=by
    unfold off InverseData.B;rw [c.b0];apply ContinuousLinearMap.ext;intro v
    change d.H ((-coordinate)*primitive v)= -d.H (coordinate*primitive v)
    have a:(-coordinate)*primitive v= -(coordinate*primitive v):=by
      apply ContinuousMap.ext; intro u;change -(coordinate u)*primitive v u= -(coordinate u*primitive v u);ring
    rw [a,map_neg]
  apply ContinuousLinearMap.ext;intro v
  unfold tower;rw [E,O];apply Prod.ext <;> apply ContinuousMap.ext <;> intro u
  · change (0:ℂ)+0+0*(d.B v.2 u)+0=0;ring
  · change (0:ℂ)+0+0*0+d.B v.1 u=d.B v.1 u;ring

theorem resolved (d:InverseData) (c:Coeffs):
    AnalyticAt ℂ (solution d.H c) 0 ∧
      ∀ᶠp in 𝓝 (0:Parameters),∀P:Pair,radialInverse d.H c p P=forcing d.H c p ↔
        P=solution d.H c p:=by
  have unit:IsUnit (radialInverse d.H c 0):=by rw [centre];exact d.centralUnit
  have ih:AnalyticAt ℂ Ring.inverse (radialInverse d.H c 0):=analyticAt_inverse (𝕜:=ℂ) (A:=EPair) unit.unit
  have a:=ih.comp (system_hol d.H c)
  have app:AnalyticAt ℂ (fun z:EPair × Pair=>z.1 z.2)
      (Ring.inverse (radialInverse d.H c 0),forcing d.H c 0):=
    ContinuousLinearMap.analyticAt_bilinear (𝕜:=ℂ) (E:=EPair) (F:=Pair) (G:=Pair)
      (ContinuousLinearMap.id ℂ EPair) _
  refine ⟨app.comp (f:=fun p=>(Ring.inverse (radialInverse d.H c p),forcing d.H c p)) (x:=0)
    (a.prod (forcing_hol d.H c)),?_⟩
  have op:IsOpen {F:EPair|IsUnit F}:=Units.isOpen (R:=EPair)
  filter_upwards [(system_hol d.H c).continuousAt.tendsto.eventually (op.mem_nhds unit)] with p nz
  change IsUnit (radialInverse d.H c p) at nz
  intro P;constructor
  · intro eq;unfold solution;rw [←eq]
    change P=(Ring.inverse (radialInverse d.H c p)*radialInverse d.H c p) P
    rw [Ring.inverse_mul_cancel _ nz];rfl
  · intro peq; rw [peq];change (radialInverse d.H c p*Ring.inverse (radialInverse d.H c p)) (forcing d.H c p)=forcing d.H c p
    rw [Ring.mul_inverse_cancel _ nz];rfl

end ChargeKernel
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
