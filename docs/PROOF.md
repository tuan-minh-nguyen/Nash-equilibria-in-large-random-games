# The proof of the manuscript in Lean

The Lean proofs follow the arguments of [paper/main.tex](../paper/main.tex#L718). The tables below list, for the steps of these arguments, the Lean declarations that contain them. The numbers (2.1)–(3.22) are the equation numbers in [paper/main.pdf](../paper/main.pdf). The names are relative to the namespace `RandomGames`, except for `SatisfiesConditionalAssumption.le_inv`, which belongs to `StatementCheck`. The section [Differences from the manuscript](#differences-from-the-manuscript) describes the places where a Lean proof differs from the text: [corrections](#corrections) that are needed in Section 3, the proofs of the [results that the manuscript cites](#results-that-the-manuscript-cites), and some [details](#details).

`scripts/check_declarations.py` checks that each declaration exists in the linked file, and `scripts/statement_check.lean` checks that the Lean proof of Theorem 1.3 uses the Lean versions of Lemmas 2.3–2.5 and 3.3–3.6. That a declaration corresponds to the step in the first column is a reading of the two texts, not a machine check.

## Conventions

| Manuscript | Lean |
| --- | --- |
| $\mathcal V_N=\lbrace0,1\rbrace^N$, $u^{(i)}$, $u\sim v$, $\mathbf 0$ | [`Profile`](../RandomGames/Cube/Basic.lean), [`Profile.flip`](../RandomGames/Cube/Basic.lean), [`Adj`](../RandomGames/Cube/Basic.lean), [`Profile.zero`](../RandomGames/Cube/Basic.lean) |
| The edge between $u$ and $u^{(i)}$ | [`edge`](../RandomGames/Cube/Basic.lean). An element of [`Edge`](../RandomGames/Cube/Basic.lean) consists of $i$ and of the endpoint whose coordinate $i$ is $0$. |
| $d(u,v)$ and the ball of radius $r$ around $v$ | `hammingDist` of Mathlib and [`ball`](../RandomGames/Cube/Basic.lean) |
| An outcome $\overrightarrow H$ of the oriented hypercube | [`Orientation`](../RandomGames/Orientation/Basic.lean): each edge has one of the values $1$, $-1$ (the two orientations) and $0$ (no orientation) |
| $(u,v)\in\overrightarrow H$, "accessible", PNEs, traps, $\mathsf A\mathsf b\mathsf s\mathsf o_N$ | [`Arc`](../RandomGames/Orientation/Basic.lean), [`Acc`](../RandomGames/Orientation/Basic.lean), [`IsPNE`](../RandomGames/Orientation/Basic.lean), [`IsTrap`](../RandomGames/Orientation/Basic.lean), [`IsAbs`](../RandomGames/Orientation/Basic.lean) |
| The probabilities of events that depend on the orientations, for fixed $N$ | [`ProbVec.pr`](../RandomGames/Probability/FiniteProduct.lean) for the product of the laws [`signLaw`](../RandomGames/Orientation/Basic.lean) of the edges |
| "There is $\theta\in(0,1)$ such that $a_N\le\theta^N$ for large $N$" | [`ExpSmall`](../RandomGames/Analysis/ExpSmall.lean) |
| The clocks $\chi$ and their law | [`Clocks`](../RandomGames/Process/Chain.lean), [`clocksLaw`](../RandomGames/Process/Chain.lean) |
| The transition probabilities $p_{\overrightarrow H}(x,y)$ in Assumption 1.2 | [`IsTransition`](../RandomGames/Process/Walk.lean) |
| The processes $\mathbf X$ and $\widetilde{\mathbf X}$ | [`origWalk`](../RandomGames/Process/Walk.lean), [`walk`](../RandomGames/Process/Walk.lean) |
| The probabilities of events that depend on the orientations and on the clocks | [`ProbVec.annealed`](../RandomGames/Process/Annealed.lean) |
| $m_\beta$ and $q_N$ | [`mBeta`](../RandomGames/Percolation/Giant.lean), [`clusterNumber`](../RandomGames/Analysis/ClusterNumber.lean) |

## Section 1.4 · The oriented hypercube of a random game

| Manuscript | Lean |
| --- | --- |
| $(u,u^{(i)})\in\overrightarrow{\mathcal E_N}$ if and only if $g_i(u)\lt g_i(u^{(i)})$ | [`out_ofPayoff_iff`](../RandomGames/Game/Payoff.lean) |
| The vertices without outgoing edges are the PNEs of [Definition 1.1](../paper/main.tex#L365) | [`isPNE_ofPayoff_iff`](../RandomGames/Game/Payoff.lean) |
| Each edge is determined by its own pair of payoffs, and each of its two orientations has probability $\beta=(1-\alpha)/2$ | [`disjoint_payoffPair`](../RandomGames/Game/Payoff.lean), [`measureReal_sign_eq`](../RandomGames/Game/Payoff.lean) |
| The orientations of the edges are independent | [`measureReal_ofPayoff`](../RandomGames/Game/Payoff.lean) |

## Section 2 · Randomly oriented hypercube and bond percolation

### The coupling

| Manuscript | Lean |
| --- | --- |
| [Definition 2.1](../paper/main.tex#L727) | [`bernoulli`](../RandomGames/Percolation/Basic.lean) |
| The sets $\mathcal Q_k$ and the percolations $\mathcal B_k$ | [`explore`](../RandomGames/Percolation/Coupling.lean), [`coupled`](../RandomGames/Percolation/Coupling.lean) |
| Each $\mathcal B_k$ is a bond percolation with parameter $\beta$ | [`pr_coupled_eq`](../RandomGames/Percolation/Coupling.lean), [`pr_coupledPercolation`](../RandomGames/Percolation/Coupling.lean) |
| $\mathcal Q_{2^N}$ is the set of the vertices from which $\mathbf 0$ is accessible | [`mem_explore_last`](../RandomGames/Percolation/Coupling.lean) |
| [(2.1)](../paper/main.tex#L751), the component of $\mathbf 0$ in $\mathcal B_N^\beta$ is the set of the vertices from which $\mathbf 0$ is accessible | [`cluster_coupledPercolation`](../RandomGames/Percolation/Coupling.lean) |
| The sets of the vertices that are accessible from $\mathbf 0$, and from which $\mathbf 0$ is accessible, have the same distribution | [`pr_fromZero`](../RandomGames/Percolation/Coupling.lean) |

### Lemmas 2.2 to 2.5

| Manuscript | Lean |
| --- | --- |
| **[Lemma 2.2](../paper/main.tex#L758)** | [`expSmall_largestCluster_ne`](../RandomGames/Orientation/Fragment.lean); for the proof see [below](#results-that-the-manuscript-cites) |
| Theorem 2(a) of McDiarmid, Scott and Withers | [`expSmall_ball_sdiff_largestCluster`](../RandomGames/Percolation/Giant.lean) |
| **[Lemma 2.3](../paper/main.tex#L806)**: (2.6) by the union bound with Lemma 2.2, and (2.7) by the equality of the distributions | [`expSmall_ball_sdiff`](../RandomGames/Orientation/Fragment.lean) |
| (2.9): if an absorbing set meets the set of the vertices from which $\mathbf 0$ is accessible, then the set of the vertices that are accessible from $\mathbf 0$ is absorbing | [`isAbs_fromZero`](../RandomGames/Orientation/Fragment.lean) |
| (2.11), the number of the PNEs | [`expSmall_card_pneSet_le`](../RandomGames/Orientation/Count.lean) |
| The good PNEs and (2.12) | [`IsGoodPNE`](../RandomGames/Orientation/Count.lean), [`pr_isPNE_not_good_le`](../RandomGames/Orientation/Count.lean) |
| The even and the odd vertices, and (2.13) | [`parityClass`](../RandomGames/Orientation/Count.lean), [`pairwiseDisjoint_parityClass`](../RandomGames/Orientation/Count.lean), [`pr_no_good_le`](../RandomGames/Orientation/Count.lean), [`expSmall_no_good_pne`](../RandomGames/Orientation/Count.lean) |
| (2.14): the neighbours $v_i$ of a good PNE are not accessible from $\mathbf 0$ | [`lt_card_of_isGoodPNE`](../RandomGames/Orientation/Fragment.lean) |
| **[Lemma 2.4](../paper/main.tex#L842)**, by (2.9)–(2.14) | [`expSmall_isAbs_inter_toZero`](../RandomGames/Orientation/Fragment.lean) |
| An absorbing set with more than $m_\beta$ elements has more than $m_\beta$ elements in a ball of radius $\delta N$ | [`IsAbs.le_card_ball_inter`](../RandomGames/Orientation/Fragment.lean) |
| **[Lemma 2.5](../paper/main.tex#L894)**, by Lemmas 2.3 and 2.4 | [`expSmall_isAbs_large`](../RandomGames/Orientation/Fragment.lean) |

## Section 3.1 · Strong construction of the process

See the [first correction](#corrections) for the indices of the clocks.

| Manuscript | Lean |
| --- | --- |
| The next state $v_\ast=\arg\min_v\chi_v/p_{\overrightarrow H}(u,v)$, with $a/0=\infty$ | [`clockChoice`](../RandomGames/Process/Clock.lean) |
| The state $v$ is chosen with probability $p_{\overrightarrow H}(u,v)$, and ties have probability zero | [`clockLaw_clockChoice`](../RandomGames/Process/Clock.lean), [`clockLaw_strict`](../RandomGames/Process/Clock.lean) |
| Given $\overrightarrow H$, the process is a Markov chain with the transition probabilities $p_{\overrightarrow H}(x,y)$ | [`clocksLaw_step`](../RandomGames/Process/Chain.lean), [`clocksLaw_cylinder_succ`](../RandomGames/Game/Transfer.lean) |
| "Without loss of generality, we use the following strong construction" | [`IsQuenchedChain.cond_cylinder`](../RandomGames/Game/Transfer.lean), [`IsQuenchedChain.measureReal_not_hitsPNEFirst`](../RandomGames/Game/Transfer.lean) |

## Section 3.2 · Absorbing sets clustering together

### Definitions

| Manuscript | Lean |
| --- | --- |
| The lexicographic order, $\mathrm{des}(\mathcal U)$ and $\mathcal D$ | [`LexLt`](../RandomGames/Cluster/Basic.lean), [`minClock`](../RandomGames/Cluster/Designated.lean), [`designated`](../RandomGames/Cluster/Designated.lean) |
| $\Pi_N$, $V(u)$ and the order $\ll_u$ | [`nearSet`](../RandomGames/Cluster/Basic.lean), [`comp`](../RandomGames/Cluster/Basic.lean), [`Closer`](../RandomGames/Cluster/Basic.lean) |
| [(3.1)](../paper/main.tex#L952) and [(3.2)](../paper/main.tex#L953), $\mathcal D^{(u)}$ and $\mathcal C(u)$ | [`designatedOf`](../RandomGames/Cluster/Basic.lean), [`clusterOf`](../RandomGames/Cluster/Basic.lean) |
| [Definition 3.1](../paper/main.tex#L992): $\widetilde X_t=X_t$ for $t\le\sigma$, and $\widetilde{\mathbf X}$ moves like the simple random walk after $\sigma$ | [`origWalk_eq_walk`](../RandomGames/Process/Walk.lean), [`row`](../RandomGames/Process/Walk.lean) |
| The times $S_k$, with the union of the clusters of $\widetilde X_{S_1},\dots,\widetilde X_{S_k}$ | [`IsNext`](../RandomGames/Cluster/Discovery.lean), [`Disc`](../RandomGames/Cluster/Discovery.lean), [`Arrives`](../RandomGames/Cluster/Discovery.lean) |
| [Definition 3.2](../paper/main.tex#L1015), and a good cluster is a connected component of $\Pi_N$ with at most $m_\beta$ designated vertices | [`IsGood`](../RandomGames/Cluster/Basic.lean), [`IsGood.clusterOf_eq`](../RandomGames/Cluster/Basic.lean), [`IsGood.inter_clusterOf`](../RandomGames/Cluster/Basic.lean), [`card_designatedOf_le`](../RandomGames/Cluster/Basic.lean) |

### Lemma 3.3

| Manuscript | Lean |
| --- | --- |
| If all absorbing sets belong to $\mathsf{Abso}^\ast_N$, then $\widetilde{\mathbf X}$ is not absorbed. It visits each vertex infinitely often. | [`exists_transGen_posStep`](../RandomGames/Process/Walk.lean), [`ae_walk_visits`](../RandomGames/Process/Walk.lean) |
| (3.4): $k$ good clusters contain at most $km_\beta$ designated vertices, and there are more PNEs | [`Disc.card_inter_le`](../RandomGames/Cluster/Discovery.lean), [`exists_disc`](../RandomGames/Cluster/Discovery.lean) |
| (3.5): if a cluster is not good, then a ball of radius $4m_\beta^2$ contains more than $m_\beta$ designated vertices | [`isGood_of_card_le`](../RandomGames/Cluster/Basic.lean), [`isGood_of_sparse`](../RandomGames/Cluster/Basic.lean), [`expSmall_not_sparse`](../RandomGames/Cluster/Designated.lean) |
| **[Lemma 3.3](../paper/main.tex#L1028)** | [`expSmall_atypical`](../RandomGames/Main/GoodClusters.lean), [`ae_discovers`](../RandomGames/Main/GoodClusters.lean), [`expSmall_not_discovers`](../RandomGames/Main/GoodClusters.lean) |

### Lemma 3.4

The lemma is proved in a corrected form; see the [second correction](#corrections).

| Manuscript | Lean |
| --- | --- |
| (3.6), the lower bound for the probability that a vertex of $\mathfrak d^\ast$ is a PNE | [`le_pr_resampleCond`](../RandomGames/Cluster/Switching.lean) |
| (3.8), the upper bound for the probability that a set with at least four vertices is a trap | [`pr_forall_not_out_le`](../RandomGames/Cluster/Switching.lean) |
| The comparison of the two bounds: a trap is less likely than a PNE by a factor $\mathrm{Const}\cdot\big(\frac{1+\alpha}2\big)^{3N}$ | [`pr_isTrap_le`](../RandomGames/Cluster/Switching.lean) |
| The number of the sets that can be traps, and the union bound in (3.7) | [`trapSets`](../RandomGames/Cluster/Comparison.lean), [`card_trapSets_le`](../RandomGames/Cluster/Comparison.lean), and the proof of [`pr_not_isPNE_le`](../RandomGames/Cluster/Comparison.lean) |
| The factor $\mathrm{Const}\cdot N^{m_\beta^2}\big(\frac{1+\alpha}2\big)^{3N}$ | [`comparisonConst`](../RandomGames/Cluster/Comparison.lean), [`expSmall_comparisonConst`](../RandomGames/Cluster/Comparison.lean) |
| **[Lemma 3.4](../paper/main.tex#L1061)**, corrected | [`pr_not_isPNE_le`](../RandomGames/Cluster/Comparison.lean) |

### Lemma 3.5

| Manuscript | Lean |
| --- | --- |
| The event $\mathscr R_k(\mathfrak d^\ast)\cap\lbrace W(\mathfrak d^\ast)\cap\mathcal D=\mathfrak d^\ast\rbrace$ in (3.14), for a given value of $S_k$, together with the events that the previous clusters are good and that $\mathbf 0\notin\Pi_N$ | [`ArrivesWith`](../RandomGames/Main/OnlyEquilibria.lean) |
| The cluster is not visited before the time $S_k$ | [`Arrives.notMem_comp`](../RandomGames/Cluster/Discovery.lean) |
| The path up to the time $t$ depends only on the edges at the vertices that are visited before $t$ | [`walk_congr_env`](../RandomGames/Process/Walk.lean) |
| (3.15): the event does not depend on the orientations of the edges at the traps in the cluster | [`ArrivesWith.congr`](../RandomGames/Main/OnlyEquilibria.lean) |
| (3.12), by Lemma 3.4 and the sum over $\mathfrak d^\ast$ | [`annealed_not_isPNE_le`](../RandomGames/Main/OnlyEquilibria.lean) |
| **[Lemma 3.5](../paper/main.tex#L1212)**, by Lemma 3.3 and the union bound over $k\le q_N$ | [`exists_arrivesWith`](../RandomGames/Main/OnlyEquilibria.lean), [`expSmall_not_only_equilibria`](../RandomGames/Main/OnlyEquilibria.lean) |

### Lemma 3.6

| Manuscript | Lean |
| --- | --- |
| The event $H$ for given values of $S_k$, $x_1$ and $\mathcal D$ | [`ArrivesGood`](../RandomGames/Main/HitEquilibrium.lean), [`ArrivesAt`](../RandomGames/Main/HitEquilibrium.lean) |
| $d(x_1,\mathfrak d^\ast)=m_\beta-1$, and the shortest path $x_1,\dots,x_{m_\beta}$ | [`Arrives.le_hammingDist`](../RandomGames/Cluster/Discovery.lean), [`IsGeodesic`](../RandomGames/Cluster/Reorient.lean), [`ArrivesAt.exists_isGeodesic`](../RandomGames/Main/HitEquilibrium.lean) |
| $Y$ is replaced by $s_\ast=(1,\dots,1)$ | [`geodesicEdges`](../RandomGames/Cluster/Reorient.lean), [`toward`](../RandomGames/Cluster/Reorient.lean), [`reorient`](../RandomGames/Cluster/Reorient.lean) |
| (3.19), first item: the trajectory before $S_k$ does not change | [`IsGeodesic.mem_comp_of_edge_mem`](../RandomGames/Cluster/Reorient.lean), [`walk_congr_env`](../RandomGames/Process/Walk.lean) |
| Second and fourth item: the vertices of $\mathfrak d^\ast$ remain PNEs, and $\mathscr B_k$ still holds | [`IsGeodesic.isPNE_reorient`](../RandomGames/Cluster/Reorient.lean), [`isPNE_reorient_iff`](../RandomGames/Cluster/Reorient.lean) |
| Third and fifth item: the set $\mathcal D$ does not change, and $\mathscr J_k$ still holds | [`ne_of_mem_designated`](../RandomGames/Cluster/Reorient.lean), [`designated_reorient`](../RandomGames/Cluster/Reorient.lean) |
| Last item: the events $\mathscr A_i^c$ for $i\lt k$ | [`GoodMissBefore`](../RandomGames/Main/HitEquilibrium.lean), [`Arrives.goodMiss`](../RandomGames/Main/HitEquilibrium.lean) |
| (3.19), $H_s\subseteq H_{s_\ast}$ | [`arrivesGood_reorient`](../RandomGames/Main/HitEquilibrium.lean) |
| Lemma 3.7(ii) for the variable $Y$ | [`ProbVec.pr_mul_pr_le`](../RandomGames/Process/Annealed.lean) |
| (3.20), the edges of the path are oriented towards $\mathfrak d^\ast$ with a conditional probability of at least $\beta^{m_\beta-1}$ | [`pow_le_pr_toward`](../RandomGames/Main/HitEquilibrium.lean), [`mul_annealed_arrivesAt_le`](../RandomGames/Main/HitEquilibrium.lean) |
| The process follows the path, by the strong Markov property and Assumption 1.2 | [`clocksLaw_follow`](../RandomGames/Process/Chain.lean), [`le_row_of_arc`](../RandomGames/Main/HitEquilibrium.lean), [`mul_annealed_arrivesAt_le'`](../RandomGames/Main/HitEquilibrium.lean) |
| **[Lemma 3.6](../paper/main.tex#L1358)**, by the law of total probability | [`mul_annealed_arrivesGood_le`](../RandomGames/Main/HitEquilibrium.lean), [`le_hitProb`](../RandomGames/Analysis/ClusterNumber.lean) |

## Proof of Theorem 1.3

| Manuscript | Lean |
| --- | --- |
| (3.22), by Lemma 3.6 for $k=1,\dots,q_N$ | [`annealed_goodMiss_succ_le`](../RandomGames/Main/HitEquilibrium.lean), [`annealed_goodMiss_le`](../RandomGames/Main/HitEquilibrium.lean) |
| $(1-K_1N^{-K_2})^{q_N}$ is small | [`eventually_le_mul_clusterNumber`](../RandomGames/Analysis/ClusterNumber.lean), [`expSmall_one_sub_pow_clusterNumber`](../RandomGames/Analysis/ClusterNumber.lean) |
| If the events $\mathscr B_k\cap\mathscr J_k$ occur for $k\le q_N$, then one of the events $\mathscr A_k$ occurs, or $\mathscr G_{q_N}$ occurs | [`exists_hits`](../RandomGames/Main/Canonical.lean) |
| The vertices of $\Pi_N$ that are visited before the time $S_k+m_\beta-1$ belong to the first $k$ clusters | [`exists_mem_clusterOf`](../RandomGames/Main/Canonical.lean) |
| Let $\mathbf 0\notin\Pi_N$ and $\mathsf A\mathsf b\mathsf s\mathsf o_N=\mathsf{Abso}^\ast_N$. On the event $\mathscr A_k\cap\bigcap_{i\le k}(\mathscr B_i\cap\mathscr J_i)$ the first designated vertex that is visited is a PNE, and no trap is hit before it, so that $\tau\lt\xi$ | [`hitsPNEFirst_of_hits`](../RandomGames/Main/Canonical.lean) |
| $\tau\lt\xi$ with high probability, for the construction with the clocks | [`expSmall_not_hitsPNEFirst`](../RandomGames/Main/Canonical.lean) |
| The same for each process that satisfies Assumption 1.2 | [`exists_expSmall_not_hitsPNEFirst`](../RandomGames/Main/Theorem.lean) |
| **[Theorem 1.3](../paper/main.tex#L678)**, and the first Borel–Cantelli lemma | [`summable_not_hitsPNEFirst`](../RandomGames/Main/Theorem.lean), [`ae_eventually_hitsPNEFirst`](../RandomGames/Main/Theorem.lean) |

## Appendix · Lemma 3.7

| Manuscript | Lean |
| --- | --- |
| The event $H_s$ | [`slice`](../RandomGames/Probability/Monotone.lean) |
| There is $A_s\in\mathcal G$ with $H\cap\lbrace Y=s\rbrace=A_s\cap\lbrace Y=s\rbrace$, and $A_s=H_s$ almost surely | [`exists_trace`](../RandomGames/Probability/Monotone.lean), [`slice_ae_eq`](../RandomGames/Probability/Monotone.lean) |
| **[Lemma 3.7](../paper/main.tex#L1462)**(i) and (ii) | [`slice_inter_ae_eq`](../RandomGames/Probability/Monotone.lean), [`le_cond_of_slice_le`](../RandomGames/Probability/Monotone.lean) |

## Differences from the manuscript

### Corrections

Theorem 1.3 is proved as it is stated. In Section 3 of the manuscript the following three steps need a correction, and the Lean proof contains the corrected versions.

**1. The clocks** ([Section 3.1](../paper/main.tex#L918) and [Definition 3.1](../paper/main.tex#L992)). The manuscript compares the numbers $\chi_k^{(u,v)}/p_{\overrightarrow H}(u,v)$, where $k$ is the number of the previous crossings from $u$ to $v$. When the process leaves $u$, only the clock of the edge that it uses is replaced. The other clocks at $u$ are kept, and their quotients are known to be larger than the one that was used. Hence the next step from $u$ depends on the previous ones, and the process is not a Markov chain. For example, let $u$ have exactly two neighbours $v$ and $w$ with the transition probabilities $1/2$. The first two exits from $u$ lead to $v$ if and only if $\chi_0^{(u,w)}$ is the largest one of the independent clocks $\chi_0^{(u,v)}$, $\chi_1^{(u,v)}$ and $\chi_0^{(u,w)}$. Therefore, if the first exit leads to $v$, then the second exit leads to $v$ again with probability $\frac{1/3}{1/2}=\frac23$ and not with probability $\frac12$.

In Lean there is a clock $\chi_t^{(u,v)}$ for each time $t$, and the step at the time $t$ uses the clocks with this index. Then the Markov property holds ([`clocksLaw_step`](../RandomGames/Process/Chain.lean)). Two other possibilities are to let $k$ be the number of the previous exits from $u$, or to replace $\chi_k^{(u,v)}$ by the sum $\chi_0^{(u,v)}+\dots+\chi_k^{(u,v)}$, as in Rubin's construction for reinforced random walks. The other arguments in Section 3 use only the Markov property, that the clocks are independent of the orientations, and that the path is determined by the clocks and by the orientations at the visited vertices. Hence they are not affected.

**2. Lemma 3.4 and the claim (3.15)** ([Lemma 3.4](../paper/main.tex#L1061), [proof of Lemma 3.5](../paper/main.tex#L1220)). If $m_\beta\lt4$, then $\mathcal D$ is the set of the PNEs and there is nothing to prove. Let $m_\beta\ge4$. The $\sigma$-algebra $\mathcal P(\mathfrak d^\ast)$ is generated by the clocks and by the orientations of a family of edges that is itself random: the edges that are not incident to the absorbing sets whose designated vertices lie in $W(\mathfrak d^\ast)$.

* *Lemma 3.4.* The knowledge of this family determines the absorbing sets that it avoids. Let $\mathfrak d^\ast=\lbrace d\rbrace$, let $R$ be the set of the vertices of a cycle of length four that contains $d$, and let $A$ be the event that the edges outside of the family are exactly the edges that are incident to $R$. On the event $A\cap\lbrace W(\mathfrak d^\ast)\cap\mathcal D=\mathfrak d^\ast\rbrace$ the vertex $d$ is the designated vertex of the trap $R$. Hence the conditional probability in the lemma is $0$. The step that fails is the independence of $A$ and of the orientations of the edges at $\mathfrak d^\ast$ before (3.6). If the $\sigma$-algebra does not contain the information which edges belong to the family, and the missing orientations are only replaced by "not oriented", then let $A$ be the event that all edges at $R$ appear as not oriented. The conditional probability is again $0$. If $d$ were a PNE, then only the orientations at $d$ would be missing, so that no edge at the vertex $r\in R$ opposite to $d$ would be oriented. Then $r$ would be a PNE with $d(r,d)=2\le m_\beta-1$, which contradicts $W(\mathfrak d^\ast)\cap\mathcal D=\mathfrak d^\ast$.
* *The claim (3.15).* The event $\mathscr R_k(\mathfrak d^\ast)$ contains the condition that $W(\mathfrak d^\ast)$ is a good cluster. This condition can depend on the edges that are not in the family. Let $\ell=\lfloor m_\beta/2\rfloor$, and let $R$ and $T$ be cycles of length $2\ell$ in the hypercube in which opposite vertices have the distance $\ell$. The edges of each cycle are oriented cyclically. Let $d$ and $r$ be opposite vertices of $R$, let $v\in T$ be a neighbour of $r$, and let $t$ be the vertex of $T$ opposite to $v$, with $d(d,t)=2\ell+1$. Suppose that $d$ and $t$ have the smallest clocks in $R$ and in $T$, that no other edge is oriented out of $R$ or out of $T$ except possibly the edge between $v$ and $r$, and that every vertex outside of $R\cup T$ has an outgoing edge that leads closer to $R\cup T$. If the edge between $v$ and $r$ is oriented from $v$ to $r$, then $R$ is the only absorbing set, and $W(\lbrace d\rbrace)$ is a good cluster. If this edge is not oriented, then $T$ is a trap as well. Its designated vertex $t$ lies in the same component of $\Pi_N$ as $d$, since $m_\beta\le2\ell+1\le2m_\beta-1$, and $W(\lbrace d\rbrace)$ is not a good cluster. The edge does not belong to the family, because it is incident to $R$. All other orientations, the clocks and the set $W(\lbrace d\rbrace)\cap\mathcal D=\lbrace d\rbrace$ are the same in the two cases.
* *Deterministic families.* The claim (3.15) also fails if one leaves out all edges with both endpoints in $W(\mathfrak d^\ast)$, by the same example. If one leaves out all edges that are incident to $W(\mathfrak d^\ast)$, then the path before the time $S_k$ is not determined, because it depends on the orientations of the edges between $W(\mathfrak d^\ast)$ and the visited neighbours of this set.

In the corrected lemma ([`pr_not_isPNE_le`](../RandomGames/Cluster/Comparison.lean)) the $\sigma$-algebra is replaced by a condition on the event. Let $\mathscr F$ be an event on which the elements of $\mathfrak d^\ast$ are designated vertices, and suppose that $\mathscr F$ is preserved if the orientations of the edges that are incident to a trap with at most $m_\beta$ vertices, whose designated vertex belongs to $\mathfrak d^\ast$, are changed in such a way that *the set $\mathcal D$ stays the same*. Then the conditional probability, given $\mathscr F$, that $\mathfrak d^\ast$ is not a subset of $\mathsf P\mathsf N\mathsf E_N$ is exponentially small, up to an event that does not depend on $\mathscr F$ and that has an exponentially small probability.

The proof compares the same probabilities as (3.6) and (3.8). Let $T$ be a set with at least four and at most $m_\beta$ vertices, and let $d$ be the vertex of $T$ with the smallest clock. We consider the orientations for which $\mathscr F$ occurs and $T$ is a trap. We keep the orientations of the edges that are not incident to $T$, and we draw the others again. Then $T$ is a trap with a probability of at most $\big(\frac{1+\alpha}2\big)^{4(N-m_\beta)}$ ([`pr_forall_not_out_le`](../RandomGames/Cluster/Switching.lean)). On the other hand, with a probability of at least $\mathrm{Const}\cdot\big(\frac{1+\alpha}2\big)^N$ the vertex $d$ is a PNE and the set $\mathcal D$ is the same as before ([`le_pr_resampleCond`](../RandomGames/Cluster/Switching.lean), [`designated_piecewise`](../RandomGames/Cluster/Switching.lean)). For this it is sufficient that no edge is oriented away from $d$ and that certain edges, at most $2m_\beta^2$ in number, have the same orientations as before ([`keptEdges`](../RandomGames/Cluster/Switching.lean)):

* the oriented edges inside of $T$ that do not start at $d$. Then $d$ is still accessible from each vertex of $T$, so that $\lbrace d\rbrace$ is the only absorbing set that contains a vertex of $T$;
* the edges between $T$ and the neighbours of $T$ with at most $2m_\beta$ outgoing edges. The other neighbours of $T$ have more than $m_\beta$ outgoing edges that are not incident to $T$, so that they do not belong to an absorbing set with at most $m_\beta$ vertices, neither before nor after the change.

The bound for the number of the neighbours with few outgoing edges holds up to an event with an exponentially small probability ([`expSmall_not_uncrowded`](../RandomGames/Cluster/Designated.lean)). The estimate (3.9) is not needed, since the set $\mathcal D$ is kept.

For the event in Lemma 3.5 the condition is satisfied: if the $k$-th cluster is good and contains the designated vertex of the trap $T$, then the process does not visit a vertex of $T$ or a neighbour of $T$ before the time $S_k$, if $\mathbf 0\notin\Pi_N$. Hence the path up to the time $S_k$, the times $S_1,\dots,S_k$ and the clusters do not change if the orientations at $T$ are changed and $\mathcal D$ stays the same ([`ArrivesWith.congr`](../RandomGames/Main/OnlyEquilibria.lean)).

**3. The starting point in Lemma 3.6** ([Lemma 3.6](../paper/main.tex#L1358)). The proof uses that $d(x_1,\mathfrak d^\ast)=m_\beta-1$, and that the process has not visited the cluster before the time $S_k$. Both can fail if $\mathbf 0\in\Pi_N$, because $S_1\ge1$ by definition. For example, if $d(\mathbf 0,\mathfrak d^\ast)=m_\beta-1$ and the first step leads to a vertex $x_1$ with $d(x_1,\mathfrak d^\ast)=m_\beta-2$, then $S_1=1$. If $\mathfrak d^\ast$ consists of one vertex, then the event $\mathscr A_1$ is impossible, because after $m_\beta-1$ further steps the distance of the process from $\mathfrak d^\ast$ is odd.

It is sufficient to add the event $\lbrace\mathbf 0\notin\Pi_N\rbrace$ to the condition, whose complement has an exponentially small probability ([`expSmall_zero_mem_nearSet`](../RandomGames/Cluster/Designated.lean)). This is the statement in Lean ([`mul_annealed_arrivesGood_le`](../RandomGames/Main/HitEquilibrium.lean)). For $k=1$ and large $N$ the inequality in the manuscript follows from it, with another constant $K_1$. For $k$ close to $q_N$ this argument is not available: the probability of $\mathscr G_{k-1}\cap\lbrace\mathbf 0\notin\Pi_N\rbrace$ is then smaller than $\theta^N$ for every $\theta\in(0,1)$ and all large $N$, so that the exponential bound for the probability of $\lbrace\mathbf 0\in\Pi_N\rbrace$ is not sufficient to neglect this event. We do not claim that the inequality in the manuscript is false. In the proof of Theorem 1.3 the event $\lbrace\mathbf 0\in\Pi_N\rbrace$ is excluded once, before Lemma 3.6 is applied for $k=1,\dots,q_N$.

### Remarks on the text

These places do not affect the results.

* [Section 1.3](../paper/main.tex#L401). In the definition of a connected subset $W\subseteq\mathcal V_N$ the vertices of the path have to belong to $W$.
* [Example 1.1](../paper/main.tex#L634). Assumption 1.2 requires that the process stays at a PNE. Hence the simple random walk has to be stopped when it hits a PNE.
* [Proof of Lemma 2.2](../paper/main.tex#L765), the case $\beta=1/2$. The inclusion $\mathcal L_N^{\beta'}\subseteq\mathcal L_N^\beta$ for $\beta'\lt\beta$ can fail, since a new open edge can join two smaller components to a component that is larger than the largest one. The inequality that is deduced from it holds nevertheless, because the size of the largest component is monotone and, by symmetry, the probability that $\mathbf 0$ belongs to it is the expectation of its size divided by $2^N$. (If there are several components of the largest size, then one of them is chosen uniformly at random.) The Lean proof does not distinguish the case $\beta=1/2$.
* [Proof of Lemma 2.5](../paper/main.tex#L901). The ball contains more than $m_\beta$ vertices *from which $\mathbf 0$ is not accessible*.
* [Figure 4](../paper/main.tex#L985). Two designated vertices belong to the same component of $\Pi_N$ if their distance is at most $2m_\beta-1$, and not only if it is at most $2m_\beta-2$ ([`nearConn_of_lt`](../RandomGames/Cluster/Basic.lean)).
* [Proof of Lemma 3.3](../paper/main.tex#L1033). A trap does not have to absorb the process, since the process can move against the orientations. The argument is correct in this form: if $\mathsf A\mathsf b\mathsf s\mathsf o_N=\mathsf{Abso}^\ast_N$, then $\widetilde{\mathbf X}$ visits each vertex infinitely often, almost surely ([`ae_walk_visits`](../RandomGames/Process/Walk.lean)).
* [Lemma 3.4](../paper/main.tex#L1061). The proof of Lemma 3.5 uses that $\theta$ and the bound for $N$ do not depend on $\mathfrak d^\ast$ and $A$. This is a part of the statement in Lean.
* [Proof of Lemma 3.6](../paper/main.tex#L1362), last display. The process $\widetilde{\mathbf X}$ can have visited $\mathcal D$ before the time $S_k$. Then it moves like the simple random walk, and Assumption 1.2 does not apply. The lower bound is correct, since $1/N\ge\kappa_1N^{-\kappa_2}$: with a positive probability all $N$ edges at $\mathbf 0$ are oriented away from $\mathbf 0$, and then the assumption implies $N\kappa_1N^{-\kappa_2}\le1$ ([`SatisfiesConditionalAssumption.le_inv`](../StatementCheck/Conditional.lean)). The Lean proof uses the minimum of the two numbers.

### Results that the manuscript cites

No result from the literature is assumed. The results that the manuscript cites are treated as follows.

* **Theorem 2(a) of McDiarmid, Scott and Withers** ([proof of Lemma 2.3](../paper/main.tex#L818)) is proved in the form that is used, and **Theorem 3 and inequality (2)** of this paper ([proof of Lemma 2.2](../paper/main.tex#L765)) are not needed. The proof in Lean is by the number of the open edges at the vertices. Let $\delta\gt0$ be small. Since $2(1-\beta)^{m_\beta+1}\lt1$ ([`two_mul_pow_mBeta_lt`](../RandomGames/Percolation/Giant.lean)), the probability that a ball of radius $\delta N$ contains more than $m_\beta$ vertices with at most $\delta N$ open edges is exponentially small ([`pr_exists_ball_le`](../RandomGames/Cube/LowDegree.lean), [`exists_expSmall_ball`](../RandomGames/Cube/LowDegree.lean)). Two adjacent vertices with more than $\delta N$ open edges each are connected, up to an exponentially small probability, since there are many disjoint paths of length three between the endpoints of these edges ([`pr_not_connected_le`](../RandomGames/Percolation/Basic.lean)). Hence all vertices with more than $\delta N$ open edges lie in one component ([`connected_of_high`](../RandomGames/Percolation/Basic.lean)), which contains $\mathbf 0$ ([`expSmall_ball_sdiff_cluster`](../RandomGames/Percolation/Giant.lean)). It contains more than half of the vertices, and therefore it is the only largest component ([`two_mul_card_lt`](../RandomGames/Percolation/Giant.lean), [`eq_cluster_of_isLargest`](../RandomGames/Percolation/Giant.lean)). This gives (2.2), and hence Lemma 2.2, for all $\beta\in(0,1/2]$ without (2.3)–(2.5). It also gives Theorem 2(a) in the form that is used in the proof of Lemma 2.3 ([`expSmall_ball_sdiff_largestCluster`](../RandomGames/Percolation/Giant.lean)).
* **Theorem 2 of Amiet, Collevecchio, Scarsini and Zhong** is proved in the form (2.11) ([proof of Lemma 2.4](../paper/main.tex#L848), [proof of Lemma 3.3](../paper/main.tex#L1033)). The expected number of the PNEs is $(1+\alpha)^N$ ([`ex_card_pneSet`](../RandomGames/Orientation/Count.lean)), and the estimate follows from a bound for the second moment ([`ex_card_pneSet_sq_le`](../RandomGames/Orientation/Count.lean)).
* **Lemma 9 of McDiarmid, Scott and Withers**, the bound for the number of the trees ([proof of Lemma 3.4](../paper/main.tex#L1084)). It is replaced by a simpler one: a trap with at most $m_\beta$ vertices that contains $d$ is a subset of the ball of radius $m_\beta$ around $d$, and the number of such subsets is at most $(N+1)^{(m_\beta+1)m_\beta}$ ([`card_trapSets_le`](../RandomGames/Cluster/Comparison.lean)).
* The first Borel–Cantelli lemma is contained in Mathlib.

### Details

* **[Lemma 3.7](../paper/main.tex#L1462)** is proved for general $\sigma$-algebras. In the proof of Lemma 3.6 it is used in the form [`ProbVec.pr_mul_pr_le`](../RandomGames/Process/Annealed.lean) for the product space of the orientations, for fixed values of the clocks. The argument is the same: if the event $H$ still occurs when the orientations of the edges $e_1,\dots,e_{m_\beta-1}$ are replaced by $s_\ast$, then $\mathbb P(Y=s_\ast)\mathbb P(H)\le\mathbb P(H\cap\lbrace Y=s_\ast\rbrace)$.
* **Conditional probabilities.** A lower bound $\mathbb P(A\mid H)\ge\kappa$ is written as $\kappa\mathbb P(H)\le\mathbb P(A\cap H)$ in the library. In the proof of Lemma 3.6 the event $H$ fixes the values of $S_k$, of $\widetilde X_{S_k}$ and of the whole set $\mathcal D$. In the proof of Lemma 3.5 the values of $S_k$ and of $\mathfrak d^\ast$ are fixed.
* **The clocks $\eta^v$.** The estimates in the library hold for every rule that chooses a designated vertex in each absorbing set, with bounds that do not depend on the rule. For the random clocks one integrates over their values ([`ProbVec.measureReal_eq_integral_pr`](../RandomGames/Game/Law.lean), [`IsExtendedChain.measureReal_eq_integral`](../RandomGames/Game/Extension.lean)).
* **The event in the corrected Lemma 3.4** that each vertex has at most $m_\beta$ neighbours with at most $2m_\beta$ outgoing edges cannot be omitted. Let $m_\beta\ge4$, let $R$ be a cycle of length four, and let $d\in R$. Let $A$ be the event that $d$ has the smallest clock in $R$ and that the edges that are not incident to $R$ have given orientations, such that no neighbour of $R$ has an outgoing edge to a vertex outside of $R$, and every other vertex outside of $R$ has an outgoing edge that leads closer to $R$. Given $A$ and $W(\lbrace d\rbrace)\cap\mathcal D=\lbrace d\rbrace$, all edges between $R$ and its neighbours are oriented towards $R$, and the probability that $d$ is a PNE is $\frac{4-5\beta}{4-3\beta}$ for every $N$.
* **The rate.** The probability of $\lbrace\tau^{(N)}\ge\xi^{(N)}\rbrace$ is at most $\theta^N$ for large $N$, where $\theta\in(0,1)$ depends only on the law of the payoffs, $\kappa_1$ and $\kappa_2$ ([`exists_expSmall_not_hitsPNEFirst`](../RandomGames/Main/Theorem.lean)). The proof in the manuscript gives the same rate, since $q_NN^{-K_2}$ in (3.22) grows faster than $N$.
