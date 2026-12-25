import AdS4CFT3.TwistedFlavorCellCoordinates
/-! # Actual integrals of the physical-coordinate saddle
Half-open gluing identifies the old endpoint quadratures with ordinary
Lebesgue integrals, even when the outer cells have zero length. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Charges Set MeasureTheory
abbrev Test:=ℝ→ℝ→ℝ→ℝ
def ltest (D:Charges)(μ:ℝ)(F:Test)(u:ℝ):ℝ:=let c:=leftCell D μ u;F c.1 c.2.1 c.2.2.1
def mtest (D:Charges)(μ:ℝ)(F:Test)(u:ℝ):ℝ:=let c:=midCell D μ u;F c.1 c.2.1 c.2.2
def rtest (D:Charges)(μ:ℝ)(F:Test)(u:ℝ):ℝ:=let c:=rightCell D μ u;F c.1 c.2.1 c.2.2.1
def evalSite (D:Charges)(μ:ℝ)(F:Test)(t:ℝ):ℝ:=F t (rho D μ t) (flow D μ t)
theorem evalSite_pieces {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(hμ:0<μ){F:Test}(z:∀t,F t 0 0=0):
    evalSite D μ F=(fun t=>affPiece (tA D μ) (tB D μ) (ltest D μ F) t+
       affPiece (tB D μ) (tC D μ) (mtest D μ F) t+
       affPiece (tC D μ) (tD D μ) (rtest D μ F) t):=by
  obtain ⟨ab,bc,cd⟩:=chamber_order H ho hμ
  funext t
  by_cases A:t<tA D μ
  · have B:=A.trans_le ab;have C:=B.trans bc
    simp [evalSite,rho,flow,site,A,affPiece,Set.indicator,Set.mem_Ico,not_le.mpr A,not_le.mpr B,not_le.mpr C,z]
  by_cases B:t<tB D μ
  · have C:=B.trans bc
    simp [evalSite,rho,flow,site,A,B,affPiece,Set.indicator,Set.mem_Ico,le_of_not_gt A,not_le.mpr B,not_le.mpr C,ltest,leftCell,siteL,mix_pull (le_of_not_gt A) B]
  by_cases C:t<tC D μ
  · simp [evalSite,rho,flow,site,A,B,C,affPiece,Set.indicator,Set.mem_Ico,le_of_not_gt B,not_le.mpr C,mtest,midCell,siteM,mix_pull (le_of_not_gt B) C]
  by_cases T:t<tD D μ
  · simp [evalSite,rho,flow,site,A,B,C,T,affPiece,Set.indicator,Set.mem_Ico,le_of_not_gt C,rtest,rightCell,siteR,mix_pull (le_of_not_gt C) T]
  · simp [evalSite,rho,flow,site,A,B,C,T,affPiece,Set.indicator,Set.mem_Ico,z]
def continuousTest (F:Test):Prop:=Continuous (fun p:ℝ×ℝ×ℝ=>F p.1 p.2.1 p.2.2)
theorem cell_test_cont (D:Charges)(μ:ℝ){F:Test}(c:continuousTest F):
    Continuous (ltest D μ F) ∧ Continuous (mtest D μ F) ∧ Continuous (rtest D μ F):=by
  let f:=fun p:ℝ×ℝ×ℝ=>F p.1 p.2.1 p.2.2
  have hc:Continuous f:=c
  refine ⟨hc.comp (f:=fun u=>((leftCell D μ u).1,(leftCell D μ u).2.1,(leftCell D μ u).2.2.1)) ?_,
    hc.comp (f:=midCell D μ) ?_,hc.comp (f:=fun u=>((rightCell D μ u).1,(rightCell D μ u).2.1,(rightCell D μ u).2.2.1)) ?_⟩
  · unfold leftCell mix;fun_prop
  · unfold midCell mix;fun_prop
  · unfold rightCell mix;fun_prop
theorem evalSite_integrable {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(hμ:0<μ){F:Test}(z:∀t,F t 0 0=0)(c:continuousTest F):
    Integrable (evalSite D μ F):=by
  obtain ⟨L,M,R⟩:=cell_test_cont D μ c;rw [evalSite_pieces H ho hμ z]
  exact ((affPiece_integrable _ _ L).add (affPiece_integrable _ _ M)).add (affPiece_integrable _ _ R)
theorem evalSite_integral {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(hμ:0<μ){F:Test}(z:∀t,F t 0 0=0)(c:continuousTest F):
    (∫t:ℝ,evalSite D μ F t)=(tB D μ-tA D μ)*(∫u in (0:ℝ)..1,ltest D μ F u)+
    (tC D μ-tB D μ)*(∫u in (0:ℝ)..1,mtest D μ F u)+
    (tD D μ-tC D μ)*(∫u in (0:ℝ)..1,rtest D μ F u):=by
  obtain ⟨ab,bc,cd⟩:=chamber_order H ho hμ
  obtain ⟨L,M,R⟩:=cell_test_cont D μ c
  let A:=affPiece (tA D μ) (tB D μ) (ltest D μ F)
  let B:=affPiece (tB D μ) (tC D μ) (mtest D μ F)
  let C:=affPiece (tC D μ) (tD D μ) (rtest D μ F)
  have a:Integrable A:=affPiece_integrable _ _ L
  have b:Integrable B:=affPiece_integrable _ _ M
  have c:Integrable C:=affPiece_integrable _ _ R
  rw [evalSite_pieces H ho hμ z]
  change (∫t:ℝ,A t+B t+C t)=_
  calc
    _=(∫t:ℝ,A t+B t)+∫t:ℝ,C t:=integral_add (f:=fun t=>A t+B t) (g:=C) (a.add b) c
    _=(∫t:ℝ,A t)+(∫t:ℝ,B t)+∫t:ℝ,C t:=by rw [integral_add (f:=A) (g:=B) a b]
    _=_:=by dsimp only [A,B,C];rw [affPiece_int ab,affPiece_int bc.le,affPiece_int cd]
theorem rho_integrable {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(hμ:0<μ):Integrable (rho D μ):=
  evalSite_integrable (F:=fun _ r _=>r) H ho hμ (by simp) (by unfold continuousTest;fun_prop)
theorem rho_mass {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(hμ:0<μ):(∫t:ℝ,rho D μ t)=cellMass D μ:=
  evalSite_integral (F:=fun _ r _=>r) H ho hμ (by simp) (by unfold continuousTest;fun_prop)
theorem tflow_integrable {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(hμ:0<μ):Integrable (fun t=>t*flow D μ t):=
  evalSite_integrable (F:=fun t _ w=>t*w) H ho hμ (by simp) (by unfold continuousTest;fun_prop)
def tNodes (D:Charges)(μ:ℝ):Nodes:=⟨tA D μ,tB D μ,tC D μ,tD D μ⟩
theorem tflow_moment {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(hμ:0<μ):(∫t:ℝ,t*flow D μ t)=moment D μ (tNodes D μ) (wNodes D μ):=
  evalSite_integral (F:=fun t _ w=>t*w) H ho hμ (by simp) (by unfold continuousTest;fun_prop)
theorem tflow_virial {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(hμ:0<μ):
    (∫t:ℝ,t*flow D μ t)=μ/3*(∫t:ℝ,rho D μ t):=by
  rw [tflow_moment H ho hμ,rho_mass H ho hμ,mass_exact H]
  rcases H with ⟨a,b,c,d⟩
  simp only [moment,tNodes,wNodes,seg_exact,tA,tB,tC,tD,L,R,Charges.prod]
  field_simp [a.ne',b.ne',c.ne',d.ne',(add_pos a c).ne',(add_pos b c).ne',(add_pos a d).ne'] <;>ring
#print axioms rho_mass
#print axioms tflow_virial
end AdS4CFT3.Twisted.FlavorCertificate
