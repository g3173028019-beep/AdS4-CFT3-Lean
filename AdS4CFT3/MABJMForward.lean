import AdS4CFT3.MABJMHyperPos
/-! Forward invariance of the open physical RG chamber for regular
BPS trajectories. No boundary can be the first finite exit:
the hypermultiplet stays positive by its exact integrating factor;
the vector scalar is increasing until exit; the nullcline is
strictly inward pointing. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

theorem cannot_hit_zero_from_positive {g:ℝ→ℝ}{r d:ℝ}
    (hr:0<r)(g0:g r=0)(gd:HasDerivAt g d r)(hp:0<d)
    (before:∀s∈Ioo 0 r,0<g s):False:=by
  have inner:HasDerivAt (fun z:ℝ=>r-z) (-1) 0:=by
    simpa using (hasDerivAt_id' (0:ℝ)).const_sub r
  have gd':HasDerivAt g d (r-(0:ℝ)):=by simpa using gd
  have dd:HasDerivAt (fun z=> -g (r-z)) d 0:=by
    convert (gd'.comp 0 inner).neg using 1 <;> first | rfl | ring
  have e:=positive_right_of_deriv (f:=fun z=> -g (r-z)) (by simp [g0]) dd hp
  have zsmall:∀ᶠ z in 𝓝[>] (0:ℝ),z<r:=nhdsWithin_le_nhds (Iio_mem_nhds hr)
  obtain ⟨z,⟨hz,hz0⟩,hzr⟩:=(e.and (self_mem_nhdsWithin (a:=0) (s:=Ioi 0))).and zsmall |>.exists
  have h:=before (r-z) ⟨by linarith,by linarith [show 0<z from hz0]⟩
  linarith

def openChamber (t X:ℝ):Prop:=t∈Ioo warner 0 ∧ X∈Ioo 0 (nullcline t)

theorem forward_chamber {T X:ℝ→ℝ}
    (ht:∀r,|T r|<1)
    (dt:∀r,HasDerivAt T (flowT (T r) (X r)) r)
    (dx:∀r,HasDerivAt X (flowX (T r) (X r)) r)
    (h0:openChamber (T 0) (X 0)):
    ∀r≥0,openChamber (T r) (X r):=by
  have tc:Continuous T:=continuous_iff_continuousAt.mpr (fun r=>(dt r).continuousAt)
  have xc:Continuous X:=continuous_iff_continuousAt.mpr (fun r=>(dx r).continuousAt)
  let gap:=fun r=>nullcline (T r)-X r
  have gc:Continuous gap:=continuous_iff_continuousAt.mpr (fun r=>
    ((nullcline_deriv (by have:=abs_lt.mp (ht r);linarith)).continuousAt.comp (tc.continuousAt (x:=r))).sub xc.continuousAt)
  have xp:=hyper_stays_positive ht tc dx h0.2.1
  let good: Set ℝ:={r|openChamber (T r) (X r)}
  have go: IsOpen good:=by
    have e:good=(T ⁻¹' Ioo warner 0) ∩ (X ⁻¹' Ioi 0) ∩ (gap ⁻¹' Ioi 0):=by
      ext r
      simp only [good,openChamber,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_Ioo,mem_Ioi,gap,sub_pos]
      tauto
    rw [e]
    exact ((isOpen_Ioo.preimage tc).inter (isOpen_Ioi.preimage xc)).inter (isOpen_Ioi.preimage gc)
  intro R hR
  by_contra hbad
  let bad: Set ℝ:=Icc 0 R ∩ goodᶜ
  have bk:IsCompact bad:=isCompact_Icc.inter_right go.isClosed_compl
  have bR:R∈bad:=⟨⟨hR,le_rfl⟩,hbad⟩
  obtain ⟨r,hr,hmin⟩:=bk.exists_isMinOn ⟨R,bR⟩ continuous_id.continuousOn
  have hr0:0<r:=lt_of_le_of_ne hr.1.1 (fun e=>hr.2 (by simpa [e.symm,good] using h0))
  have before:∀s∈Ico 0 r,openChamber (T s) (X s):=by
    intro s hs
    by_contra hbs
    have mem:s∈bad:=⟨⟨hs.1,hs.2.le.trans hr.1.2⟩,hbs⟩
    exact (not_le_of_gt hs.2) (hmin mem)
  have closed: IsClosed {s:ℝ|chamber (T s) (X s)}:=by
    have e:{s:ℝ|chamber (T s) (X s)} =
      (T ⁻¹' Icc warner 0) ∩ (X ⁻¹' Ici 0) ∩ (gap ⁻¹' Ici 0):=by
      ext s
      simp only [chamber,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_Icc,mem_Ici,gap,sub_nonneg]
      tauto
    rw [e]
    exact ((isClosed_Icc.preimage tc).inter (isClosed_Ici.preimage xc)).inter (isClosed_Ici.preimage gc)
  have sub:Ioo 0 r⊆{s:ℝ|chamber (T s) (X s)}:=by
    intro s hs
    exact ⟨Ioo_subset_Icc_self (before s ⟨hs.1.le,hs.2⟩).1,Ioo_subset_Icc_self (before s ⟨hs.1.le,hs.2⟩).2⟩
  have hh:chamber (T r) (X r):=closure_minimal sub closed (by rw [closure_Ioo hr0.ne];exact ⟨hr0.le,le_rfl⟩)
  have mono:MonotoneOn T (Icc 0 r):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) tc.continuousOn
      (fun s _=>(dt s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    rw [(dt s).deriv]
    exact (chamber_flow (before s ⟨hs.1.le,hs.2⟩).1 (before s ⟨hs.1.le,hs.2⟩).2).1.le
  have tr:warner<T r:=h0.1.1.trans_le (mono ⟨le_rfl,hr0.le⟩ ⟨hr0.le,le_rfl⟩ hr0.le)
  have tr':T r<0:=by
    apply lt_of_le_of_ne hh.1.2
    intro eq
    have xx:=hh.2.2
    rw [eq] at xx
    simp [nullcline] at xx
    linarith [xp r]
  have eq:X r=nullcline (T r):=by
    by_contra e
    exact hr.2 ⟨⟨tr,tr'⟩,⟨xp r,lt_of_le_of_ne hh.2.2 e⟩⟩
  have gd:HasDerivAt gap
    ((-2*(1+T r)/(1-T r)^3)*flowT (T r) (X r)-flowX (T r) (X r)) r:=by
    exact (((nullcline_deriv (show T r≠1 by linarith)).comp r (dt r)).fun_sub (dx r))
  have hp:0<(-2*(1+T r)/(1-T r)^3)*flowT (T r) (X r)-flowX (T r) (X r):=by
    rw [eq];exact (nullcline_inward ⟨tr,tr'⟩).2
  exact cannot_hit_zero_from_positive hr0 (by simp [gap,eq]) gd hp (fun s hs=>sub_pos.mpr (before s ⟨hs.1.le,hs.2⟩).2.2)

#print axioms forward_chamber
end AdS4CFT3.MABJM
