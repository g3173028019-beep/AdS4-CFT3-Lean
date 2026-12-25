import AdS4CFT3.MellinEvenKKFromBulk
/-! # One bulk quartic source gives the two compactification optical cuts

Both the odd OPE rows and the even weighted anomalous dimensions now
come from the same finite-radius D̄ Witten diagram and their distinct
monodromies. No table of intermediate R⁴ OPE rows enters these theorems.
The GFFT norm, standard block expansions, five-term bulk interaction,
and the channel cutting prescription remain explicit physical inputs. -/
namespace AdS4CFT3.MellinKKBothBulkOptical
open Filter Real Finset MellinEvenKKR4Physical MellinOddKKAllOPE
open scoped Topology
noncomputable section
def evenFrom (f:ℕ→ℕ→ℝ)(m:ℕ)(test:C(ℝ,ℝ)):ℝ:=(∑b∈range (m+1),
    4*π^2*(f b (m-b)^2/(8*freeΓ (ch b) (ch m)))*test (MellinKKPhaseFold.q m b))/
    (freeΓ (ch 0) (ch m)*(ch m)^23)
theorem replace {k:ℝ}{f:ℕ→ℕ→ℝ}{H:ℕ→ℕ→ℕ→ℝ}
    (E:∀b,MellinEvenKKFromBulk.Expansion k b (f b) (H b))(m:ℕ)(test:C(ℝ,ℝ)):
    evenFrom f m test=π^2/2*MellinKKPhaseAbsolute.differential m k test:=by
  unfold evenFrom MellinKKPhaseAbsolute.differential
  rw [show π^2/2*((∑b∈range (m+1),treeΓ b (ch b) (ch m) k^2/freeΓ (ch b) (ch m)*test (MellinKKPhaseFold.q m b))/
      (freeΓ (ch 0) (ch m)*ch m^23))=(π^2/2*(∑b∈range (m+1),treeΓ b (ch b) (ch m) k^2/freeΓ (ch b) (ch m)*test (MellinKKPhaseFold.q m b)))/
      (freeΓ (ch 0) (ch m)*ch m^23) by ring,mul_sum]
  congr 1;apply sum_congr rfl;intro b hb
  rw [(MellinEvenKKFromBulk.purity (E b)).2,show b+(m-b)=m by have :=mem_range.mp hb;omega];ring
theorem regular {f:ℕ→ℕ→ℝ}{H:ℕ→ℕ→ℕ→ℝ}
    (E:∀b,MellinEvenKKFromBulk.Expansion 1 b (f b) (H b))(m:ℕ)(test:C(ℝ,ℝ)):
    evenFrom f m test=MellinUnorbifoldedOptical.even m test:=by
  unfold evenFrom MellinUnorbifoldedOptical.even MellinUnorbifoldedOptical.evenDD
  congr 1;apply sum_congr rfl;intro b hb
  rw [(MellinEvenKKFromBulk.purity (E b)).2,show b+(m-b)=m by have :=mem_range.mp hb;omega]
theorem orbifold {f:ℕ→ℕ→ℝ}{H:ℕ→ℕ→ℕ→ℝ}(E:∀b,MellinEvenKKFromBulk.Expansion 2 b (f b) (H b))
    (L R z flux e:ℝ)(hL:0<L)(hR:0<R)(hz:z≠0)(he:0<e)
    (fr:FreundRubin.EinsteinBlocks L R z flux)(test:C(ℝ,ℝ)):
    Tendsto (fun m=>evenFrom f m test) atTop
    (𝓝 (π^2/2*(-16*C₄ 2)^2*(MellinKKPhaseLIPS.vol7 R*
      MellinKKPhaseLIPS.PS11 e test/(MellinKKPhaseLIPS.PS4 e*(L*e)^7)))):=by
  simp only [replace E]
  have u:=(tendsto_const_nhds (x:=π^2/2)).mul (MellinKKPhaseLIPS.optical L R z flux e hL hR hz he fr test)
  simpa only [mul_assoc] using u
theorem round {f o:ℕ→ℕ→ℝ}{H J:ℕ→ℕ→ℕ→ℝ}
    (E:∀b,MellinEvenKKFromBulk.Expansion 1 b (f b) (H b))(O:∀b,MellinOddKKBulkCut.Expansion b (o b) (J b))
    (L R z flux e:ℝ)(hL:0<L)(hR:0<R)(hz:z≠0)(he:0<e)
    (fr:FreundRubin.EinsteinBlocks L R z flux)(test:C(ℝ,ℝ)):
    Tendsto (fun m=>evenFrom f m test+MellinOddKKBulkCut.oddFrom o m test) atTop
    (𝓝 (π^2/2*(-16*C₄ 1)^2*(MellinUnorbifoldedOptical.volume7 R*
      MellinKKPhaseLIPS.PS11 e test/(MellinKKPhaseLIPS.PS4 e*(L*e)^7)))):=by
  simp only [regular E];exact MellinOddKKBulkCut.cut_from_bulk O L R z flux e hL hR hz he fr test
theorem wilson:C₄ 1=dy (2/3)*C₄ 2:=by
  unfold C₄ dy;rw [Real.one_rpow];field_simp [show (2:ℝ)^(2/3:ℝ)≠0 by positivity] <;>ring
theorem ratio:dy (7/3)=2*(dy (2/3))^2:=by
  rw [show (7/3:ℝ)=1+(2/3+2/3) by ring,MellinOddKKAllOPE.add,MellinOddKKAllOPE.add,
    show dy 1=2 by norm_num [dy]];ring
/-- Explicit two-to-one compactification comparison (one common cT
convention); valid against any continuous projected angular observable. -/
theorem difference {f g o:ℕ→ℕ→ℝ}{H I J:ℕ→ℕ→ℕ→ℝ}
    (E:∀b,MellinEvenKKFromBulk.Expansion 1 b (f b) (H b))(G:∀b,MellinEvenKKFromBulk.Expansion 2 b (g b) (I b))
    (O:∀b,MellinOddKKBulkCut.Expansion b (o b) (J b))(test:C(ℝ,ℝ)):
    Tendsto (fun m=>evenFrom f m test+MellinOddKKBulkCut.oddFrom o m test-dy (7/3)*evenFrom g m test) atTop (𝓝 0):=by
  have h (m:ℕ):MellinOddKKBulkCut.oddFrom o m test=MellinUnorbifoldedOptical.odd m test:=by
    unfold MellinOddKKBulkCut.oddFrom MellinUnorbifoldedOptical.odd MellinUnorbifoldedOptical.oddDD
    congr 1;apply sum_congr rfl;intro b hb
    rw [(MellinOddKKBulkCut.purity (O b)).2,show b+(m-b)=m by have :=mem_range.mp hb;omega]
  simp only [regular E,replace G,h]
  have a:=((MellinUnorbifoldedOptical.even_limit test).add (MellinUnorbifoldedOptical.odd_limit test)).sub
    ((tendsto_const_nhds (x:=dy (7/3))).mul ((tendsto_const_nhds (x:=π^2/2)).mul (MellinKKPhaseAbsolute.angular test)))
  change Tendsto _ _ (𝓝 (MellinUnorbifoldedOptical.halfcut test+MellinUnorbifoldedOptical.halfcut test-
    dy (7/3)*(π^2/2*(π*(C₄ 2)^2/144*MellinKKPhaseDictionary.sphere test)))) at a
  unfold MellinUnorbifoldedOptical.halfcut at a;rw [wilson,ratio] at a
  rw [ratio];convert a using 2 <;>ring
#print axioms orbifold
#print axioms round
#print axioms difference
end
end AdS4CFT3.MellinKKBothBulkOptical
