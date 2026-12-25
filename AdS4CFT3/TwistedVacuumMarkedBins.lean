import AdS4CFT3.TwistedVacuumProbeDensity
/-! # Removing a sparse marked population from the microscopic Gram reference
At a fixed mesh, deleting particles of empirical mass β changes the
squared-density reference by O(β). The double sum keeps all partners:
the marked particle is the first endpoint only. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Filter
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
def markMass {N:ℕ}(U:Finset (Fin N)):ℝ:=(U.card:ℝ)/(N:ℝ)
def eraseTags {N M:ℕ}(U:Finset (Fin N))(q:Fin N→Option (Fin M))(i:Fin N):Option (Fin M):=if i∈U then none else q i
theorem erased_cell {N M:ℕ}(U:Finset (Fin N))(q:Fin N→Option (Fin M))(k:Fin M):binFiber (eraseTags U q) (some k)=binFiber q (some k) \ U:=by
  ext i;by_cases h:i∈U <;>simp [eraseTags,binFiber,h]
theorem erased_square {N M:ℕ}(np:0<N)(U:Finset (Fin N))(q:Fin N→Option (Fin M))(g:Fin M→ℝ)(gb:∀k,g k∈Set.Icc 0 1){δ:ℝ}(dp:0<δ):
    squareSample q g δ-squareSample (eraseTags U q) g δ≤((M:ℝ)*2/δ)*markMass U:=by
  have np':0<(N:ℝ):=by exact_mod_cast np
  have one(k:Fin M):g k*(binMass q k^2/δ)-g k*(binMass (eraseTags U q) k^2/δ)≤(2/δ)*markMass U:=by
    let a:=binMass q k;let b:=binMass (eraseTags U q) k
    have a0:=bin_mass_unit np q k;have b0:=bin_mass_unit np (eraseTags U q) k
    have ba:b≤a:=by unfold b a binMass;rw [erased_cell];exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s:=binFiber q (some k)) (t:=U))) np'.le
    have loss:a-b≤markMass U:=by
      unfold a b binMass markMass;rw [erased_cell,←sub_div];apply div_le_div_of_nonneg_right _ np'.le
      have H:(binFiber q (some k)).card≤((binFiber q (some k)) \ U).card+U.card:=Finset.card_le_card_sdiff_add_card
      have E:((binFiber q (some k)).card:ℝ)≤(((binFiber q (some k)) \ U).card:ℝ)+(U.card:ℝ):=by exact_mod_cast H
      linarith
    have hc:(a-b)*(a+b)≤(a-b)*2:=mul_le_mul_of_nonneg_left (by change binMass q k+binMass (eraseTags U q) k≤2;linarith [a0.2,b0.2]) (sub_nonneg.mpr ba)
    have z:0≤a^2-b^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr ba) (add_nonneg a0.1 b0.1)]
    have hh:=mul_le_mul_of_nonneg_right (gb k).2 z
    change g k*(a^2/δ)-g k*(b^2/δ)≤2/δ*markMass U
    rw [show g k*(a^2/δ)-g k*(b^2/δ)=(g k*(a^2-b^2))/δ by ring,show 2/δ*markMass U=(2*markMass U)/δ by ring]
    apply div_le_div_of_nonneg_right _ dp.le;nlinarith only [hc,loss,hh]
  unfold squareSample;rw [←sum_sub_distrib]
  have T:=sum_le_sum (s:=univ) (fun (k:Fin M) _=>one k)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at T;exact T.trans_eq (by ring)
theorem erased_pair_lower {N M:ℕ}(np:0<N)(w:Point N)(mp:0<M)(U:Finset (Fin N))(g:Fin M→ℝ)(gp:∀k,0≤g k){R:ℝ}(rp:0<R):
    let q:=eraseTags U (sampleTag mp w)
    squareSample q g (binWidth M+R/Real.sqrt N)*probeMoment R≤pairSample w q g R:=by
  let q:=eraseTags U (sampleTag mp w);let δ:=binWidth M;let u:=Real.sqrt (N:ℝ)
  have dp:0<δ:=width_pos mp;have np':0<(N:ℝ):=by exact_mod_cast np
  have up:0<u:=Real.sqrt_pos.mpr np';have u2:u^2=(N:ℝ):=Real.sq_sqrt np'.le
  have dd:0<δ+R/u:=by positivity
  have wp:0<u*δ+R:=by positivity
  have cell(k)(i:Fin N)(hi:i∈binFiber q (some k)):rpart w i∈Set.Icc (u*binBase k) (u*binBase k+u*δ):=by
    change i∈binFiber (eraseTags U (sampleTag mp w)) _ at hi;rw [erased_cell] at hi
    have hmem:i∈binFiber (sampleTag mp w) (some k):=(mem_sdiff.mp hi).1
    have hq:sampleTag mp w i=some k:=by simpa [binFiber] using hmem
    obtain ⟨lo,hi⟩:=chart_inside mp (x:=radialX w i) hq
    change binBase k≤rpart w i/u at lo;change rpart w i/u≤binBase k+δ at hi
    constructor <;> linarith [(le_div_iff₀ up).mp lo,(div_le_iff₀ up).mp hi]
  have H:=raw_probe_ref (rpart w) q (fun k=>u*binBase k) g (mul_nonneg up.le dp.le) rp le_rfl gp cell
  have h:=div_le_div_of_nonneg_right H (mul_nonneg np'.le up.le)
  refine le_trans (le_of_eq ?_) h
  unfold squareSample probeRef;rw [Finset.sum_div,Finset.sum_mul];apply sum_congr rfl;intro k _
  change g k*(binMass q k^2/(δ+R/u))*probeMoment R=g k*(cellRef (binFiber q (some k)) (u*δ) R*probeMoment R)/((N:ℝ)*u)
  unfold cellRef binMass;rw [←u2];field_simp [up.ne',wp.ne',dd.ne'] <;>ring
theorem marked_tag_eventually {M:ℕ}(mp:0<M)(w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(U:(N:ℕ)→Finset (Fin N))(van:Tendsto (fun N=>markMass (U N)) atTop (𝓝 0))
    (g:Fin M→ℝ){R η ε:ℝ}(rp:0<R)(ep:0<η)(eb:η≤Real.pi/2)(gb:∀k,g k∈Set.Icc 0 1)(com:∀k,0<g k→|b (binBase k)|≤Real.pi/4-η)(ee:0<ε):
    ∀ᶠ N:ℕ in atTop,let q:=sampleTag mp (w N)
      pairSample (w N) q g R-pairSample (w N) (eraseTags (U N) q) g R≤meshPenalty R η*binWidth M+ε:=by
  let δ:=binWidth M;let mR:=probeMoment R
  have dp:0<δ:=width_pos mp;have m0:0≤mR:=by dsimp [mR,probeMoment];positivity
  have hs:Tendsto (fun N:ℕ=>R/Real.sqrt N) atTop (𝓝 0):=by simpa [scaleN,div_eq_mul_inv] using (tendsto_nhdsWithin_iff.1 scaleN_limit).1.const_mul R
  have lim:Tendsto (fun N:ℕ=>(((M:ℝ)*2/δ)*markMass (U N)+(M:ℝ)*(R/Real.sqrt N)/δ^2)*mR) atTop (𝓝 0):=by
    simpa using ((van.const_mul ((M:ℝ)*2/δ)).add ((hs.const_mul (M:ℝ)).div_const (δ^2))).mul_const mR
  filter_upwards [eventually_gt_atTop (0:ℕ),lim.eventually_lt_const (half_pos ee),probe_mesh_eventually mp g rp ep eb gb com (half_pos ee)] with N np small est
  let q:=sampleTag mp (w N);let d:=eraseTags (U N) q
  have a:=erased_square np (U N) q g gb dp
  have z:=square_shift np d g gb dp (show 0≤R/Real.sqrt N by positivity)
  have e:=erased_pair_lower np (w N) mp (U N) g (fun k=>(gb k).1) rp
  have h:=(abs_le.mp (est (w N) (S N))).2
  change _≤meshPenalty R η*δ+ε/2 at h
  change squareSample d g (δ+R/Real.sqrt N)*mR≤pairSample (w N) d g R at e
  have cost:=mul_le_mul_of_nonneg_right (add_le_add a z.2) m0
  change (((M:ℝ)*2/δ)*markMass (U N)+(M:ℝ)*(R/Real.sqrt N)/δ^2)*mR<ε/2 at small
  change pairSample (w N) q g R-pairSample (w N) d g R≤meshPenalty R η*δ+ε
  change pairSample (w N) q g R-squareSample q g δ*mR≤_ at h
  change ((squareSample q g δ-squareSample d g δ)+(squareSample d g δ-squareSample d g (δ+R/Real.sqrt N)))*mR≤_ at cost
  linarith only [h,e,cost.trans small.le]
#print axioms marked_tag_eventually
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

