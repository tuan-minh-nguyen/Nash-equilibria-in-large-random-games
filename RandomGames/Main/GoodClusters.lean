module

public import RandomGames.Cluster.Discovery
public import RandomGames.Process.Annealed

/-! # The clusters that are discovered are good: Lemma 3.3

* `Atypical m q o`: one of the properties of the oriented hypercube that are used in the proof fails;
  `expSmall_atypical`: the probability of this event is exponentially small.
* `Discovers`: the first `k` clusters are discovered and the condition `Q` holds at their discovery times.
* `expSmall_not_discovers`: Lemma 3.3.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Classical

namespace RandomGames

variable {N : ℕ} {β : ℝ}

/-- The oriented hypercubes for which one of the following properties fails, for some choice `des` of the designated
vertices or for the number `q` of clusters: all absorbing sets have at most `m` elements; each ball of radius `4 m ^ 2`
contains at most `m` designated vertices; there are more than `q m` PNEs; `0 ∉ Π_N`; and each vertex has at most `m`
neighbours with at most `2 m` outgoing edges. -/
def Atypical (m q : ℕ) (o : Orientation N) : Prop :=
  (∃ U, IsAbs o U ∧ m < #U) ∨
  (∃ des : Finset (Profile N) → Profile N, (∀ U, U.Nonempty → des U ∈ U) ∧ ¬Sparse m (designated m des o)) ∨
  #(pneSet o) ≤ q * m ∨
  (∃ des : Finset (Profile N) → Profile N, (∀ U, U.Nonempty → des U ∈ U) ∧
    Profile.zero ∈ nearSet m (designated m des o)) ∨
  ¬Uncrowded m o

/-- The oriented hypercube is typical with a probability that is exponentially close to one. -/
theorem expSmall_atypical (h0 : 0 < β) (h1 : β < 1 / 2) {q : ℕ → ℕ} (hq : SubExp fun N ↦ (q N : ℝ)) :
    ExpSmall fun N ↦ (signLaw β h0.le h1.le).pr fun o : Orientation N ↦ Atypical (mBeta β) (q N) o := by
  have e3 : ExpSmall fun N ↦ (signLaw β h0.le h1.le).pr
      fun o : Orientation N ↦ #(pneSet o) ≤ q N * mBeta β := by
    refine (expSmall_card_pneSet_le h0 h1 (ε := 1 / 2) (by norm_num)).of_le ?_
    have h2 : SubExp fun N ↦ (2 * mBeta β : ℝ) * q N := (subExp_const _).mul hq fun N ↦ by positivity
    filter_upwards [h2 (2 * (1 - β)) (by linarith)] with N hN
    refine ProbVec.pr_mono _ fun o ho ↦ ?_
    have h3 : (#(pneSet o) : ℝ) ≤ q N * mBeta β := by exact_mod_cast ho
    linarith
  refine ((expSmall_isAbs_large h0 h1).add ((expSmall_not_sparse h0 h1).add (e3.add
    ((expSmall_zero_mem_nearSet h0 h1 (mBeta β)).add (expSmall_not_uncrowded h0 h1))))).of_le
    (Eventually.of_forall fun N ↦ ?_)
  refine (ProbVec.pr_or_le _ _ _).trans (add_le_add le_rfl ?_)
  refine (ProbVec.pr_or_le _ _ _).trans (add_le_add le_rfl ?_)
  refine (ProbVec.pr_or_le _ _ _).trans (add_le_add le_rfl ?_)
  exact ProbVec.pr_or_le _ _ _

variable {p : Orientation N → Profile N → Profile N → ℝ} {c : ℝ} {m : ℕ}
  {des : Finset (Profile N) → Profile N}

/-- The first `k` clusters are discovered by the extended process, and the condition `Q` holds at their discovery
times. -/
def Discovers (m : ℕ) (D : Finset (Profile N)) (x : ℕ → Profile N) (Q : ℕ → Prop) (k : ℕ) : Prop :=
  ∃ t W, Disc m D x Q k t W

/-- For a typical oriented hypercube the first `q` clusters are discovered and they are good, with quenched
probability one. -/
theorem ae_discovers (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : IsTransition p c) (hc : 0 < c)
    (hdes : ∀ U, U.Nonempty → des U ∈ U) {q : ℕ} {o : Orientation N} (ho : ¬Atypical m q o) :
    ∀ᵐ χ ∂clocksLaw N, ∀ k ≤ q, Discovers m (designated m des o) (walk p o (designated m des o) χ)
      (fun r ↦ walk p o (designated m des o) χ r ∈ nearSet m (designated m des o) ∧
        IsGood m (designated m des o) (walk p o (designated m des o) χ r)) k := by
  simp only [Atypical, not_or, not_exists, not_and, not_lt, not_not, not_le] at ho
  obtain ⟨h1, h2, h3, -, -⟩ := ho
  filter_upwards [ae_walk_visits hN hp hc hdes h1] with χ hχ
  refine exists_disc hm hχ (fun u hu ↦ isGood_of_sparse hm (h2 des hdes) hu) (h3.trans_le ?_)
  exact card_le_card fun v hv ↦ (mem_pneSet.1 hv).mem_designated hdes hm

/-- **Lemma 3.3.** With a probability that is exponentially close to one, `S_k < ∞` and the cluster of `X̃_{S_k}` is
good for `1 ≤ k ≤ q_N`. The bound does not depend on the transition probabilities of the process. -/
theorem expSmall_not_discovers (h0 : 0 < β) (h1 : β < 1 / 2) {q : ℕ → ℕ} (hq : SubExp fun N ↦ (q N : ℝ)) :
    ∃ f : ℕ → ℝ, ExpSmall f ∧ ∀ N, 1 ≤ N → ∀ (p : Orientation N → Profile N → Profile N → ℝ) (c : ℝ),
      IsTransition p c → 0 < c → ∀ des : Finset (Profile N) → Profile N, (∀ U, U.Nonempty → des U ∈ U) →
      (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦
        ¬∀ k ≤ q N, Discovers (mBeta β) (designated (mBeta β) des o) (walk p o (designated (mBeta β) des o) χ)
          (fun r ↦ IsGood (mBeta β) (designated (mBeta β) des o)
            (walk p o (designated (mBeta β) des o) χ r)) k) ≤ f N := by
  refine ⟨_, expSmall_atypical h0 h1 hq, fun N hN p c hp hc des hdes ↦ ?_⟩
  rw [← ProbVec.annealed_env (N := N)]
  refine ProbVec.annealed_mono_ae _ fun o ↦ ?_
  by_cases ho : Atypical (mBeta β) (q N) o
  · exact Eventually.of_forall fun _ _ ↦ ho
  · filter_upwards [ae_discovers hN (one_le_mBeta h0 h1.le) hp hc hdes ho] with χ hχ hcon
    refine absurd (fun k hk ↦ ?_) hcon
    obtain ⟨t, W, h⟩ := hχ k hk
    exact ⟨t, W, h.imp fun r _ hr ↦ hr.2⟩

end RandomGames
