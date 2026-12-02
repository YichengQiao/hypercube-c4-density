# Local restrictions and edge density in square-free hypercubes

**yicheng qiao**  
Research preprint · 3 December 2026 · Based on the phase-55 computational record

## Abstract

How many edges of a hypercube can one retain without completing a square? Two versions of the question have different answers known to date. In growing dimension, this paper refines the bound of Zhou, Ma, Yang, Ren, Yang and Li. Using their flag inequalities and seven-dimensional covering theorem, it obtains a limiting edge density at most $0.590882363799161605$, rounded up. The geometric step is a compatibility bound on six-dimensional faces. In every square-free eight-cube, at most 68 of its 112 six-faces can occur as facets of ten specified seven-dimensional graphs. A second result relates density directly to the frequency with which two parallel three-edge squares at transverse distance two have perpendicular missing edges. In dimension eight the extremal number remains either 682 or 683. For 894 specified 682-edge graphs, an exhaustive search proves that none can be increased by freeing the 512 edges in any of 364 specified regions together with any one exterior edge. The paper gives the proof reductions, the exact coverage of the computations, and the dependencies of each result.

## 1. The two extremal questions

Write $Q_n$ for the graph on $\{0,1\}^n$ in which two strings are adjacent if they differ in one coordinate. Let $e_n=\operatorname{ex}(Q_n,C_4)$ and $p(G)=|E(G)|/(n2^{n-1})$ for $G\subseteq Q_n$. Every simple four-cycle is a coordinate square. Indeed, the sequence of coordinate flips along a closed walk uses each coordinate an even number of times. A simple four-cycle cannot use just one coordinate or repeat a coordinate in two consecutive steps, including the last and first steps. It must alternate between two coordinates. Thus $Q_n$ has $\binom n2 2^{n-2}$ squares, and square-freeness is exactly the condition that every such square retains at most three edges.

A uniform $k$-face of $Q_n$ contains the same fraction of edges in expectation as the whole graph. Consequently $e_n/(n2^{n-1})$ is nonincreasing, and its limit $\pi$ exists. The lower bound $\pi\ge 1/2$ has a short proof. Retain each edge whose endpoint of smaller Hamming weight has even weight. For $n\ge2$, exactly half the edges in each direction are retained. The lower endpoints of the four edges of any square have weights $w,w,w+1,w+1$. Exactly two edges survive.

Zhou et al. prove $e_7=304$, $682\le e_8\le683$ and $\pi<0.59088405$. The present paper uses their asymptotic certificate as a mathematical input. Minamoto gives an explicit 682-edge witness and proves that 682 is optimal among graphs meeting every square in one or three edges. Minamoto also traces the corresponding odd-square optimum to earlier work on the fully frustrated hypercube. [Zhou et al., v2](https://arxiv.org/abs/2611.27284v2) · [Minamoto, v5](https://arxiv.org/abs/2603.29127v5)

**Theorem 1.** For the unrestricted asymptotic problem,
$$
                 \tfrac12\le \pi\le U<0.590882363799161605 ,
$$
where $U$ is the exact rational number in §3. The inequality on the right is strict because the displayed decimal rounds $U$ upwards.

**Theorem 2.** Choose a coordinate square uniformly and flip two uniformly chosen distinct coordinates outside its plane. Let $b_2(G)$ be the probability that the resulting pair of parallel squares each has three edges and the two missing edges run in different coordinate directions. If $G_n\subseteq Q_n$ is square-free for every $n$, then
$$
      \limsup_{n\to\infty}\bigl(p(G_n)-\lambda b_2(G_n)\bigr)\le c ,
$$
where $c=0.59087831531649216436\ldots$ and $\lambda=0.00107587196723846777\ldots$. In particular, $\liminf p(G_n)\ge0.59088$ forces $\liminf b_2(G_n)\ge0.0015658773154577634$. Section 4 gives exact fractions and a finite-dimensional consequence.

**Theorem 3.** Fix one of the 894 archived square-free 682-edge seeds in $Q_8$. Partition the coordinates into blocks of sizes $3+5$ or $4+4$ and prescribe the parity of the bits in each block. Let $R$ be the set of edges incident with the resulting 64 vertices. For each $e\notin R$, the maximum among square-free graphs agreeing with the seed off $R\cup\{e\}$ is exactly 682. This covers 166,612,992 labelled choices of seed, region and exterior edge.

Theorem 1 leaves a gap of more than $0.09$ above the half-density construction. Theorem 3 concerns only specified neighbourhoods of known graphs. Whether $Q_8$ contains a square-free graph with 683 edges remains open.

## 2. Which six-faces can occur together?

Two edge sets on a cube have the same **type** if a permutation of the coordinates followed by coordinate flips maps one to the other. Within the Zhou et al. seven-face catalogue, fix the ten special types used for rooted pricing. They are the ten catalogue rows whose raw score excess is at least $99/100$ of their positive author penalty. Call these seven-types *high*. A six-face is *eligible* when its edge set has the type of a facet of one of these ten. There are 192 catalogue rows above the author's raw cutoff. The ten high types form a proper subset of these rows.

**Lemma 4 (thirteen facets).** If at least thirteen of the fourteen facets of a square-free seven-cube are eligible, its type is high.

Choose the possibly exceptional facet as the top. The bottom and twelve lateral facets are eligible. For each admissible bottom, the complete list of eligible extensions at a side prescribes both its vertical edges and its upper five-face. Keep choices that agree on every shared physical edge. The twelve sides determine the entire upper graph and all vertical edges. Over the 116 bottom representatives in the trace tables, this join produced 355 distinct pairs consisting of a bottom and a completion. For every bottom, its set of completed words equals its set of high extensions. A second enumeration used two pairs of opposite side facets with distinct normals to fix the word, followed by a check of all the other sides. It reproduced the same sets. Completeness here uses the earlier physical extension list for the ten given types.

**Corollary 5.** Every square-free eight-cube contains at most 68 eligible six-faces. If none of its seven-facets is high, it contains at most 64.

To see how the enumeration implies this, take a seven-facet with the least number $d$ of ineligible six-facets. Its opposite contributes at least $d$ more. Of the 112 six-faces, the remaining 84 are transverse to this pair. With $U_d$ a certified upper bound for the number of eligible transverse faces on the chosen bottom, at least $2d+84-U_d$ faces are ineligible. The table gives lower bounds obtained by testing the bottom types individually.

| Least $d$ | Seven-dimensional bottom types | Lower bound on all ineligible six-faces |
|---|---:|---:|
| 0 | 10 | 44 |
| 1 | 0 | impossible |
| 2 | 1 | 51 |
| 3 | 1 | 48 |
| 4 | 7 | 50 |
| 5 | 29 | 48 |
| at least 6 | no catalogue needed | 48 |

For $2\le d\le5$, put an eligible facet at the bottom and allow four of the twelve lateral facets to be unspecified. If $d=5$, some opposite pair has exactly one ineligible member since five is odd. Put that member at the top. At least eight lateral sides are specified in every case. Every upper edge belongs to five lateral facets, so these sides still fix the entire completion. After checking all 672 squares and identifying words by an explicit cube isometry, there are respectively $1,1,7,29$ seven-dimensional types for the bottom of the eight-cube. In each extension to dimension eight, eligible assignments must agree on the vertical edges they share. A clique bound on these assignments bounds their simultaneous number. For six weak rows the test also imposed common upper-edge assignments. When $d\ge6$, each of the sixteen seven-facets has at least six ineligible six-facets, and each six-face is counted twice. This gives $16\cdot6/2=48$. The cases $d=0,1$ use the previously computed high-root maxima and Lemma 4, respectively. This proves the corollary subject to the stated finite enumerations.

## 3. From the local counts to a density bound

The proof uses two inputs of different kinds. From Zhou et al. it uses the completeness of the seven-face score frontier, nonnegativity of the limiting flag expressions, and the author's normalization. From the cumulative project certificate it uses the exact prices assigned to lower-dimensional faces, the compatibility tables for distinguished six- and seven-types, and the inherited rational transfer. The following calculation describes how the six-face improvement enters that transfer. The archive paths in §6 identify the computational statements used. [Author proof and certificate release](https://github.com/zhelizhou/hypercube-c4/releases/tag/q8-asymptotic-artifacts-v0.1)

Let $C=80\,000\,000\,000\,000$ be the cap on the integer four-face prices. Define $P_5$ to be their sum on the ten four-facets of a five-cube, and $P_6$ to be the sum of $P_5$ on the twelve facets of a six-cube. Equivalently, $P_6$ is twice the sum of the prices of the 60 four-faces. Put $M=583\,326\,475\,086\,960$. Exhaustive generation through $P_6=M-2$ gives exactly eleven isometry types and 81,472 labelled graphs. The new type beyond the earlier $7C$ cutoff has 96 edges, price $570\,476\,683\,578\,162$, and 40 edges on each five-facet. The six types of price less than $5C$ have five-facet edge counts in $\{5,41,42,52,56\}$. Accordingly the new type and any of these six types cannot share a five-face. In a seven-cube it cannot occur alongside two of them, since a facet has only one opposite.

Here is why the search covers the price interval. Call a five-facet low if $P_5<C$. Since $M<8C$, a six-cube of price below $M$ must have at least five low facets. The three branches enumerate at least two opposite low pairs, exactly one opposite low pair, or none. In the first branch four facets in two opposite pairs fix all edges. In the second, compatible bottom and top graphs are fixed and the remaining vertical edges are completed under the square constraints. In the third, five or six single low sides are fixed, leaving respectively 11 or 6 free edges to test. Each completion is priced and checked on physical squares. A second computation checked the two critical branches with exactly five low sides and the prices of all eleven representatives.

For the final witness use
$$
 A=473\,300\,000\,000\,000,\quad b=2\,906\,000\,000\,000\,000,\quad
 G_0=\frac{3\,454\,593\,750\,000\,004}{7}.
$$
Give each eligible six-face price $g=A$, and each other six-face $g=P_6$. Write $F(H)=\sum_{U\subset H,\ \dim U=6}g(U)$ for a seven-face and $Y=\sum_{H\subset X,\ \dim H=7}F(H)$ for an eight-face. Then $Y=2\sum_{U\subset X,\ \dim U=6}g(U)$. A second family of three exceptional 288-edge seven-types is called *near*. Each has eight facets in three specified *expensive* six-types. Let $k$ count near seven-facets of $X$, let $T$ count pairs of near seven-facets meeting at an expensive six-face, and let $V$ count expensive six-faces of $X$.

The finite price certificate assigns a nonnegative $h(H)$ to each of the ten high types and zero to the others. It proves on each square-free eight-face that
$$
 Y+b(k-T-V/64)\ \ge\ 224G_0+14\sum_{H\subset X,\ \dim H=7}h(H).       \tag{1}
$$
For an eight-face without a high facet, sum the ordinary seven-facet price floors for a fixed total number of expensive facets. Near facets contribute their separate floor. The expensive-facet counts across the sixteen facets sum to $2V$ and $V\ge8k-T$. Taking the larger of this lower bound and the inherited bound with the discount adjusted gives 460 rows. The least left side, $224G_0$, occurs for $(k,T,V)=(0,0,32)$. For the small-defect rows of §2 the code directly computes the prices of all fourteen six-facets. The sum of the $d$ least prices is a lower bound on the sum at the ineligible positions. With a high facet present, its 84 transverse six-faces obey the high-root frontiers. For each possible arrangement reserve $224(G_0-A)$ from the certified excess over $224A$ and divide the rest equally among its high facets. Taking the minimum available per-type share defines the ten entries $h$. This proves (1) without assigning the same excess to two different high facets. The numerical tables and exact row checks are among the certificate inputs in §6.

For $n\ge8$, condition on a uniform six-face. Write $I$ for its expensive indicator and $f$ for the proportion of its $n-6$ extending seven-faces that are near. Counting incidences gives $\mathbb E[If]=\mathbb E[k]/28$ and $\mathbb E[V]=112\mathbb E[I]$. Two distinct extension axes give
$$
 \mathbb E[T]=112\,\mathbb E\!\left[I\left(f^2-\frac{f(1-f)}{n-7}\right)\right].
$$
Expanding $(f-1/8)^2$ yields $\mathbb E[T-k+V/64]\ge-28/(n-7)$. By (1),
$$
 \mathbb E g\ \ge\ G_0+\mathbb E h-\frac{b}{8(n-7)}.                 \tag{2}
$$
The term on the right tends to $G_0+\mathbb E h$ along any sequence on which the face statistics converge.

For clarity, the last operation is a rational comparison with a previously certified flag bound. In that bound the contribution of the mean six-face price enters the intercept with coefficient $K2^{40}/600$, where $K=35/295147905179352825856$. Insert (2) in this term and keep $A$ in the conditional four-face terms. There are $2^{14}$ possible markings for each high type. The independent checker reconstructs 878 distinct physical four-face words, screens all 163,840 type–marking pairs, evaluates the 268 compatible ones, and compares the remaining 182 author rows. All denominators are positive. The maximizing ratio and final inequality $p\le U$ are exact. Concatenating the digit groups in each entry gives the exact numerator and denominator of $U$.

~~~text
Numerator
289459905759165645489327062992548299462915841299
533604547035399698441657763421407107642765052437
5462806998499082474760
Denominator
489877382526772846479752554836499301717325788456
355870249413951133849853796974352444673599887592
5999895163510288173799
~~~

This certificate improves the preceding project's exact upper endpoint by approximately $1.27822\cdot10^{-14}$. The proof of Theorem 1 uses the geometric and flag computations just described. The short construction in §1 gives its lower bound.

## 4. Two parallel three-edge squares

The graph of a three-edge square specifies its single missing side. Here the label records only the **direction** of that side. Thus two squares missing opposite parallel sides contribute zero to $b_2$. The event requires both squares to have exactly three edges. The exact constants in Theorem 2 are
$$
 c=\frac{40257983373720371800834462929651832}{68132443398531197284059054040970985},
 \qquad
 \lambda=\frac{35603724585800067781467150745600}{33092901079286581537971540534185907}.
$$

**Proof.** Use the raw integer score $\Gamma(H)$ of a square-free seven-cube, with cutoff $B_0=69853532380292814$ and scale $D=1680\cdot2^{46}$. The seven-face covering theorem of Zhou et al. lists all 192 types with $\Gamma>B_0$. A seven-cube has $3360=\binom72\,2^5\binom52/2$ unordered placements of a parallel square pair at transverse distance two. Let $K(H)$ count placements with different missing directions. Every one of the 192 listed types has $66\le K(H)\le816$. Direct enumeration gives
$$
 \max_{\Gamma(H)>B_0}\frac{3360(\Gamma(H)-B_0)}{K(H)}
    =L,\qquad \frac{L}{D}=\frac{1930081777225}{1794402976530432}.
$$
The maximizing type has 248 three-edge squares, 102 qualifying pairs, and score excess $3\,860\,163\,554\,450$. Below the cutoff the score already satisfies $\Gamma\le B_0$. Consequently $\Gamma(H)\le B_0+LK(H)/3360$ on **all** seven-faces. The two physical counting programs respectively grouped squares by address and tested four explicit two-edge masks per placement. Uniform restriction to a seven-face preserves the event probability. [Seven-face counts](../jsp-000102/phase55/labels/seven.json) · [Independent check and fractions](../jsp-000102/phase55/labels/checked.json)

Along a convergent subsequence of the face statistics the inherited flag inequality reads $D(p+v\cdot u)\le\mathbb E\Gamma$. Here $v\cdot u$ is the specified weighted excess of three lower-dimensional flag scores. The verified three-face support is $v\cdot u\ge w(a+12sp)/N$ with $w=262033/262144$. In these units $a+se$ is a lower supporting line for each three-face edge count $e$, and $\mathbb Ee=12p$. Substitution gives
$$
 (D+12Dws/N)p\le B_0-Dwa/N+L b_2 .
$$
The coefficient of $p$ is positive. Dividing gives precisely $c$ and $\lambda$ above. Taking subsequences proves the limsup statement. In particular, if $b_2(G_n)\to0$, the upper limiting density is at most $c$. [Proof and dependencies](../jsp-000102/phase55/labels/README.md)

There is also a finite version. With the raw seven-face price and the four explicit without-replacement corrections for the rooted flag samplings, every $n\ge7$ satisfies
$$
 p(G)\le B_0/D+(L/D)b_2(G)+E(n),\qquad
 E(n)=\frac{F}{n-3}+
 \frac{V_0(4n-6)+A_0(3n-5)}{(n-2)(n-3)}+\frac{T_0}{n-4}.
$$
Here $F,V_0,A_0,T_0$ are the four nonnegative rational collision constants in the finite receipt. Different constants are used for vertex-rooted, square-rooted and higher rooted terms because collisions have different probabilities. For $n\ge39\,252$ and $p(G)\ge0.591$ this inequality implies $b_2(G)>0$. For $n\ge509\,509$ and $p(G)\ge0.5909$ it gives $b_2(G)>0.01$. The cutoffs follow by integer comparison on both sides of the crossing. This finite calculation uses the raw cutoff and the finite errors instead of assuming a convergence rate for the three-face support. [Thresholds](../jsp-000102/phase55/labels/finite.json)

Below $c$ the sharpened event still presents an open question. A weaker event is known to occur throughout the positive-excess regime. If $p\ge1/2+\delta$, $0<\delta\le1/4$, and $n\ge\lceil9/\delta^2\rceil$, then with probability at least $\delta^4/9$ there is either a $b_2$ event or exactly one of the two squares has three edges. Replacing this disjunction by the $b_2$ event alone for every fixed positive $\delta$ would extend Theorem 2 substantially. The earlier proof is in the cumulative archive at `phase54/mixing/README.md`.

## 5. The 683-edge decision in dimension eight

There are 256 vertices, 1,024 possible edges, and 1,792 squares in $Q_8$. With one Boolean variable $x_e$ per edge, the decision asks whether $\sum_e x_e=683$ and $\sum_{e\in F}x_e\le3$ for every square $F$. These constraints have exactly the asserted physical meaning by §1. A graph with more edges could be reduced to 683 by deleting edges, so the same decision answers the “at least 683” question.

**The known interval.** The pinned Minamoto edge list has 682 distinct edges, each joining vertices with single-bit difference. Counting squares with $j=0,1,2,3,4$ occupied sides gives $(0,301,0,1491,0)$. A second count uses $\frac12\sum_{\{u,v\}}\binom{|N(u)\cap N(v)|}{2}$, since each four-cycle has two pairs of opposite vertices. Both counts give zero. Adding the missing edge $\{0,8\}$ creates five squares, including $0,1,9,8,0$, and is rejected. The SHA-256 of the unmodified certificate is `edb710f7fb007d703cf6154966ffd2b615907097433945ebfa8701fa1239e70d`. [Minamoto's pinned certificate](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json)

The upper bound 683 is the theorem of Zhou et al. excluding 684 or more edges. After release of their two additional archives, the local replay rebuilt all 27 six-dimensional formulas, checked 4,578,141 reverse-unit-propagation additions, and examined 13,150,453 legal marked four-face completions. The mathematical reduction to the sampling distributions and signed inequalities comes from Zhou et al. The replay gives additional verification of their computational proof. Their upper certificate leaves the 683 decision undecided. [Author eight-dimensional proof](https://github.com/zhelizhou/hypercube-c4/tree/47fa353234ddb9adeab83dd91abbae16e649a52b/q8). The cumulative replay is recorded in `phase9/upper/README.md`.

**Necessary conditions beyond the odd-square class.** Earlier finite certificates in the cumulative study show that a hypothetical 683-edge graph has at least 53 squares of even occupancy. For a square-free graph these have either zero or two retained edges. Among the 13,440 pairs of parallel squares whose addresses differ in two coordinates, at least 1,505 pairs would each have three edges and different missing sides. If exactly 53 squares have even occupancy, this lower bound rises to 4,720. This count distinguishes all four missing sides; it can include parallel missing edges. Theorem 2 counts perpendicular missing edges only. The finite inequalities are documented in the cumulative archive at `phase51/structure/prices.json` and in the phase-51 report. These are screening conditions for a candidate, and no satisfying 683-edge edge list is known from these computations.

**Proof of Theorem 3.** Choose a split into blocks of sizes $3+5$ or $4+4$. The two parity conditions leave $2^{8-2}=64$ vertices on a common bipartition shore. Their incident stars are edge-disjoint, so exactly 512 edges are free. There are $\binom83+\binom84/2=91$ splits, four parity choices and 512 possible exterior edges per region. Multiplying by 894 yields 325,416 base regions and 166,612,992 labelled perturbation problems.

For a base region, a square has zero, one or two free corners on the chosen shore. With one free corner, selection of both incident directions is forbidden if the two opposite edges are already fixed present. With two free corners, simultaneous selection of the same direction pair at both corners is forbidden. These rules cover every square. Maximize the allowed star size separately at each free corner to obtain an upper bound. If every maximizing choice forces a conflicting pair of stars, at least one incident star must lose an edge. A matching of conflicts gives an additive loss. When this fails to certify the target, branch on which end omits the offending pair. Both branches cover all legal completions.

For an additional free exterior edge it suffices to test the unchanged value and its flip. A forced addition completing a square at two frozen corners is rejected immediately. A forced deletion must yield a gain of two internal edges to reach 683. If at most one internal restriction is relaxed, restore the exterior edge and, if necessary, remove one internal edge to break the single restored square. Any initial 683-edge solution would then contradict the base bound. The remaining cases are handled by the full branching test. All cases completed within the declared node limit. The unchanged seed attains 682 in each region, proving equality.

The primary implementation covers all exterior choices. A separately written implementation rechecked every base region and 12,352 nontrivial exterior flips. One genuine positive control increased from 673 to 679 to 682 edges and passed the full square check. A hypothetical 683-edge graph must differ from each seed at two or more exterior edge positions in every region tested. Graphs outside the seed library and simultaneous changes at multiple exterior positions remain candidates. A bounded run on the full Boolean instance returned UNKNOWN. [Region proof, algorithms and checks](../jsp-000102/phase55/build/README.md). The earlier full-instance pilot is archived at `phase51/pilot.json`.

## 6. Reproducibility and attribution

This release fixes a single computational state. The stage-55 supplement has 77 entries and 127,245 bytes, with SHA-256 `0b5046244a2231276a2e1dbdefbc81ee9d83ab10d06a95c65b80472440cbd549`. It is an incremental archive and requires the parent data named in its manifest. The repository documentation distinguishes deposited material from third-party inputs that must be retrieved separately. [Repository and release instructions](../README.md) · [Third-party material](../THIRD_PARTY.md)

| Result | Evidence used in this paper | Scope of verification |
|---|---|---|
| The 682-edge lower bound | Minamoto's fixed edge list | Independent square and common-neighbour counts; the published witness is credited to its source |
| The 683-edge upper bound | Zhou et al.'s mathematics and release | Local replay of their 27 refutations, score reconstruction and four-face pricing |
| Theorems 1 and 2 | Author score frontier, project geometry and flag certificates | New local counts and exact rational terminals independently recomputed; completeness of the 192-type author frontier is an upstream theorem |
| Six-dimensional price window | Three exhaustive low-face branches | Independent audit of the critical five-low-side branches and all eleven representatives |
| Theorem 3 | 894 seed graphs and exact local optimization | Entire 166,612,992-case domain in the primary computation; a second implementation checks the base family and the specified exterior sample |
| Formal checks | Lean 4.19.0 | Includes the physical 682-edge witness and square geometry from the earlier project; the stage-55 kernel run checks the 96-edge six-cube, all 240 squares, and its twelve five-facets. The full asymptotic flag argument uses mathematics and exact executable checks. |

The isolated stage-55 replay ran 16 commands. Its receipt reports 169.19 CPU seconds and 216.07 seconds elapsed, with peak child memory 266,000 KiB. CPU accounting covers WSL processes; the Windows Lean step contributes wall time only. The earlier replay of the 27 author refutations used 496.82 child CPU seconds separately. These figures measure completed, bounded verifications. They do not estimate the cost of a global SAT proof in $Q_8$. The release instructions give commands and identify the inputs needed for the archived run. The lightweight public entry points and retained receipts are described in the repository README. [Archived command-by-command replay](../evidence/archival-replay.json) · [Independent endpoint reconstruction](../jsp-000102/phase55/bound-audit/README.md) · [Bound proof and pricing tables](../jsp-000102/phase55/bound/PROOF.md)

### Sources and open questions

The asymptotic argument uses the 29 November 2026 v2 manuscript of Zheli Zhou, Haitong Ma, Ruofeng Yang, Tianzhi Ren, Kuan Yang and Shuai Li, and their repository commit `47fa353234ddb9adeab83dd91abbae16e649a52b`. The software release also provides a portable check of the 682-edge edge list. The 682-edge certificate uses Minamo Minamoto's 28 August 2026 v5 manuscript and the witness at commit `918025df85b509c4311675e0d1ba65f26f23d98d`. The MathRSI v6 archive serves as a historical source for the eight-dimensional decision. Its tag points to commit `6171bf703c008e99ca4cb6e9f856a44fde6c3214`. [Zhou et al., versioned preprint](https://arxiv.org/abs/2611.27284v2) · [Minamoto, versioned preprint](https://arxiv.org/abs/2603.29127v5) · [MathRSI v6 archive](https://github.com/lisresearchgroup/math-rsi/tree/6171bf703c008e99ca4cb6e9f856a44fde6c3214/plugins/hypercube-extremal/archive/q8-683)

The construction and the upper-bound calculations leave two precise questions. Does a square-free 683-edge graph exist in $Q_8$? Does every fixed positive excess over $1/2$ in growing dimension force a local configuration with a sufficiently large density cost to prove $\pi=1/2$? The certificates above restrict both searches while leaving those conclusions open.

