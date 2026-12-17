# Clocks and the Transfer of Records

*Conditional histories, delayed delivery and recognition*

**Serdar Yaman** · [ORCID 0009-0005-8060-5126](https://orcid.org/0009-0005-8060-5126)

The Mathematics of Relational Organisation · Volume VI · Review edition · December 2026

© 2026 Serdar Yaman. All rights reserved.

Manuscript DOI [10.5281/zenodo.25312606](https://doi.org/10.5281/zenodo.25312606)

## Abstract

Can a participant recognise when a record arrives and when it should pass the record on? We compare a conditional history inside one state with a sequence of actual registrations. Delayed perfect delivery at a sharp variance bound fixes a receiving curve. In a four-site relay all site probabilities can agree at two extents with opposite onward currents. A joint reading recovers the trajectory for a specified continuation. A finite contact network then separates recognising a handover from querying a probability at chosen instants.

## Question and prerequisites

Let a participant have access to a specified algebra. The participant may condition on an event already there, use a ready register to write another event, or attempt to infer a future reading. We distinguish these operations even when the displayed bit is the same.

Volume I [1] supplies the reversible contacts and Volume II [2] the comparisons on the support of a clock. We use the global flow of Volume III [3], in particular [3, Theorem 2.1] and [3, Theorem 2.2]. Volume IV [4] gives the ordering rules in [4, Definition 2.1] and [4, Proposition 2.2], the conditional branches in [4, Proposition 1.3] and the native writers in [4, Proposition 4.2] and [4, Proposition 4.3].

Each stage is finite. Extent labels a chosen act. A clock requires a specified family of events and a way to compare them with a signal. See [5, 6] for earlier accounts of conditional time and modular time.

## 1. Ordering and conditioning a history

A contact order tells us what can arrive before a reply. A conditional history instead compares events in an already specified joint state. We begin by identifying the extra information each description requires.

### 1.1 From transmission to synchronisation

A three-factor construction distinguishes carriage of a distinction from its registration. Correlation cost is a property of a specified joint state and cut; emission and reception refer here to transfer acts and their receiving records. A correlation need not be an ongoing emission, and a transfer need not leave a persistent correlation. Identifying a transfer construction with physical radiation requires its propagation and energy correspondence to be established. Prepare source $S$ in $|\psi\rangle=\alpha|0\rangle+\beta|1\rangle$, courier $C$ and receiver $R$ in $|0\rangle$. A swap on $SC$, followed by a swap on $CR$, gives

$$
|\psi\rangle_S|0\rangle_C|0\rangle_R
\longmapsto |0\rangle_S|\psi\rangle_C|0\rangle_R
\longmapsto |0\rangle_S|0\rangle_C|\psi\rangle_R.
$$

The distinction is held in the courier after the first transaction and in the receiver after the second. The first act is outside $R$'s backward cone until the second connects them. Both acts are unitary, so full own cost is preserved. A coherent source is transferred without being converted into a classical value.

For an emission with an enduring source record, replace the first swap by a controlled flip:

$$
(\alpha|0\rangle+\beta|1\rangle)_S|0\rangle_C
\longmapsto
\alpha|00\rangle+\beta|11\rangle.
$$

After courier delivery, source and receiver share the correlation described in [4, Proposition 1.4]. Each marginal has entropy $H_{\mathrm{bin}}(|\alpha|^2)$, and their correlation cost is $2H_{\mathrm{bin}}(|\alpha|^2)$. The sum of the local costs drops by the same amount. A supplied $Z$ test reads the source label perfectly even at equal weights, where the receiver density alone cannot resolve it. The relative phase requires a joint test.

Thus an unregistered emission can already have a precise intermediate state and an exact cost account. Its eventual receiving record need not exist at the emission event. A carrier is a role played by the factors and acts in this protocol; deriving a particular free-propagation law or spatial trajectory is a further problem.

A round trip can establish an order and a count without fixing a one-way duration. Suppose an emitter has ordered counter events
$e_0<e_1<\cdots<e_n$, with $n\ge2$, and a receiver turnaround $r$ obeys only
$e_0<r<e_n$, remaining incomparable with every interior emitter event. A linear extension assigns a strict relative position to $r$; the partial order itself does not define simultaneity.

**Proposition 1.1 (Synchronisation underdetermination).** The stated partial order has $n$ linear extensions, one for each insertion of $r$ between consecutive emitter events. It therefore does not determine that relative position. For a separate synchronisation-coordinate comparison, fix $t(e_j)=j$ and write $t(r)=n\theta$. Every $\theta\in(0,1)$ respects the recorded strict inequalities. These data do not select a fractional assignment; if exchanging the outward and return leg allocations is required to leave the assignment fixed, the unique choice is $\theta=1/2$.

*Proof.* The emitter chain has one fixed order. Inserting $r$ in any of its $n$ interior slots gives a different linear extension, and every extension has this form. The coordinate assignment respects $e_0<r<e_n$ exactly when $0<\theta<1$; incomparability imposes no further coordinate constraint. In particular, $r$ shares a coordinate with $e_j$ when $\theta=j/n$, but no such equality is required. Exchanging the two leg allocations sends $\theta$ to $1-\theta$, whose sole fixed point is $1/2$. $\square$

Additional correlations or intermediate records can constrain the one-way allocation.

For two finite counters with commuting projections $q_l,r_k$, put $p_{lk}=\omega(q_lr_k)$ and $Q=\sum_l q_l$ with $\omega(Q)>0$. Perfect synchronisation from source to report means that for each $l$ with $\omega(q_l)>0$ some listed $f(l)$ satisfies $p_{l,f(l)}=\omega(q_l)$. This requires full coverage $\sum_k p_{lk}=\omega(q_l)$ in every row.

Under coverage, $p_{lk}/\omega(Q)$ is the joint law conditional on $Q$. The conditional entropy of the report given the source is a weighted mean of nonnegative row entropies. It vanishes exactly when each occupied row has a single positive entry, giving the required function $f$. The reverse test requires $\sum_l p_{lk}=\omega(r_k)$ in every column. Conditioning on both lists at once can conceal failures of coverage (§1.4).

### 1.2 Conditional histories and access to the clock

We vary the clock event in one fixed joint state. Unless mixed states are specified, the following histories and counters use a pure state on $M_d(\mathbb C)$. For a family $S$, let $K_S=\log_+\rho_S$ be the logarithm of its own density extended by zero on the kernel. Write $\mathcal R_S$ for the elements of $\mathcal A_S$ commuting with $\rho_S$ and $\mathcal B_S$ for their centre. The receiving side $T$ of $C$ has algebra $\mathcal A_T=\mathcal A_C'$. Schmidt duality equates the nonzero own weights and gives
$K_C\psi=K_T\psi$.
The joint state thus supplies the common conditional evolution.

For $B\in(\mathcal A_C)_+$ with $\omega(B)>0$, define

$$
\omega_B(A)=\frac{\omega(AB)}{\omega(B)},\qquad
B_t=e^{itK_C}Be^{-itK_C},\qquad A\in\mathcal A_T.
$$

Commutation makes $\omega_B$ a positive normalised functional on the receiving side.

<!-- keep 5 lines -->

**Theorem 1.2 (Conditional evolution and invariant records).** In a pure finite stage,

$$
\omega_{B_t}(A)
=\omega_B(e^{itK_T}Ae^{-itK_T}).
$$

The receiving density of the conditional state evolves with the opposite conjugation,
$\sigma_{B_t}=e^{-itK_T}\sigma_Be^{itK_T}$.
Every $A\in\mathcal R_T$, hence every $A\in\mathcal B_T$, has a constant expectation along each such history. A nonconstant history exists precisely when some block of $C$ has two distinct positive own weights.

*Justification.* In [2, Theorem 6.15], $K_C\psi=K_T\psi$ transfers the clock action to the receiver. Trace duality reverses the conjugation for densities. $\square$

An intrinsically moving conditional state can therefore be invisible to its density boundary. For
$$
|\psi\rangle=\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle,
\qquad0<p<1,\quad p\ne\tfrac12,
$$
conditioning the first cell on $B_\pm=|\pm\rangle\langle\pm|$ gives

$$
\sigma_\pm=
\begin{pmatrix}
p&\pm\sqrt{p(1-p)}\\
\pm\sqrt{p(1-p)}&1-p
\end{pmatrix}.
$$

Both events have probability $1/2$, and both render to $I/2$ on the conditioning density boundary. Both receiving states have the same diagonal boundary weights. Yet the $X$ expectations are $\pm2\sqrt{p(1-p)}$. A full-cell test separates them. By contrast, conditioning on the spectral events $|0\rangle\langle0|$ and $|1\rangle\langle1|$ gives receiving states perfectly separated by one fixed $Z$-boundary test. Those two histories are stationary because each conditioning projection commutes with the conditioning density, so its intrinsic orbit is constant.

A clock may therefore distinguish alternatives even when neither conditional state changes. Following a moving event through a single interface imposes a further condition.

For a structured conditioning interface $\mathcal I_C$, define its invariant core

$$
\mathcal I_C^\infty
=\bigcap_{t\in\mathbb R}\operatorname{Ad}_{e^{itK_C}}(\mathcal I_C).
$$

**Proposition 1.3 (History access).** There is a nonconstant conditional history initially accessible through $\mathcal I_C$ exactly when
$p_C\mathcal I_Cp_C\not\subseteq\mathcal R_C$.
There is such a history whose entire conditioning orbit stays in the same interface exactly when
$p_C\mathcal I_C^\infty p_C\not\subseteq\mathcal R_C$.

*Justification.* Apply [2, Theorem 6.17] first to the given interface and then to its largest invariant subalgebra $\mathcal I_C^\infty$. The compression by $p_C$ removes changes that the joint state cannot detect. $\square$

In the biased two-cell example, $\mathcal I_C=\operatorname{span}\{I,X\}$ allows an initial nonconstant history, but rotation about $Z$ carries $X$ into a combination involving $Y$. Its invariant core is the scalars. Initial access does not supply continuous access through that same interface.

### 1.3 The present record and its preparation

By the present record we mean the currently accessible assignments and conditional readings. The definition requires no spatial identification of distant events.

Theorem 1.2 shows that conditional history can change a receiving state while leaving its density-record algebra, including its fixed density boundary, unchanged. A varying parameter becomes readable only through a receiving test that detects the corresponding conditional difference. Even complete access to the present state may leave the preparation unresolved.

**Proposition 1.4 (Present-state history ambiguity).** A non-scalar present finite density on a full matrix stage does not determine its earlier density when the reversible preparation map is unspecified. If that map is specified and unitary, the earlier density is recovered uniquely. Even complete loss of a subsystem's dependence on its input need not destroy the information in a larger represented system.

*Proof.* Given a present $\rho$, each unitary $V$ gives the preparation pair $(V^*\rho V,V)$, with final density $\rho$. These earlier densities differ whenever $V$ fails to commute with a non-scalar $\rho$. If $V$ is known, the inverse is fixed. For the final assertion, place a same-size environment in $\beta$ and swap the two factors:
$$
\rho\otimes\beta\longmapsto\beta\otimes\rho.
$$
The subsystem output is independent of $\rho$, while the environment stores it exactly. $\square$

The scalar present state also admits different preparation mechanisms; its invariance under conjugation does not make its origin unique. More generally [4, Theorem 1.2] identifies a formation quantity only when it is constant on all compatible present-record histories. No theorem says that every formation parameter is such a quantity, or that none is.

### 1.4 Cyclic counters and perfect registration

**Definition 1.5 (Finite intrinsic counter).** An $N$-value counter, $N\ge2$, is a family of nonzero orthogonal projections $q_0,\ldots,q_{N-1}\in p_C\mathcal A_Cp_C$ with
$$
e^{i\tau K_C}q_le^{-i\tau K_C}=q_{l+1\bmod N}
$$
for a tick $\tau>0$.

**Theorem 1.6 (Counter and registration criteria).** Every such counter has
$$
N\le r_C,\qquad
\omega(q_l)=\omega(q_0)\le1/N,
\qquad
\operatorname{Ad}_{e^{iN\tau K_C}}q_l=q_l.
$$
For fixed $N\ge2$ and tick $\tau>0$, such a counter exists precisely when some own matrix block has $N$ positive weights satisfying
$$
\tau\log\lambda_{(j)}
\equiv\tau\log\lambda_{(0)}-\frac{2\pi j}{N}\pmod{2\pi},
\qquad j=0,\ldots,N-1.
$$
For a counter supported in one own block $\alpha$, with occupied support $p_{C,\alpha}$, suppose each $q_l=|\theta_l\rangle\langle\theta_l|$ has rank one in that block. For a pure complete state on a full matrix stage with access to the full commutant, the receiving side registers the listed values without error conditional on their occurrence precisely when
$$
\langle\theta_l,\rho_C\theta_{l'}\rangle=0\quad(l\ne l').
$$
Such a perfectly registered rank-one counter cannot exhaust $p_{C,\alpha}$.

*Proof.* The cyclic and spectral assertions are [2, Theorem 6.20]. To apply [2, Proposition 6.22] inside block $\alpha$, write its Schmidt component as $\sum_i\sqrt{\lambda_i}a_i\otimes b_i$. The unnormalised vector for label $l$ is
$$
\chi_l=\sum_i\sqrt{\lambda_i}\langle\theta_l,a_i\rangle b_i.
$$
Normalising the block multiplies every vector by the same positive factor. Their orthogonality gives the displayed condition. If the list exhausted this block's support, the density would be diagonal in the counter basis and its action would fix every $q_l$, contradicting the cycle. $\square$

**Direction of a report.** In this section, perfect registration of the listed values means mutually orthogonal projections $r_i$ in the receiving commutant with
$$
 \omega(q_jr_i)=\delta_{ij}\omega(q_j).
$$
For arbitrary ranks and several blocks, [2, Corollary 6.24] gives the necessary condition $q_i\rho_Cq_j=0$ for $i\ne j$. In a pure state with the full commutant available it also suffices. The receiving projections can then cycle in reverse order. The implication from a listed value to a report still leaves a question about the reverse implication.

**Given the report, how likely is the listed event?** For the following bound the complete state may be mixed. The listed projections may have arbitrary ranks and may occupy several blocks. Keep the registration equations above. Put $Q=\sum_i q_i$, $R=\sum_i r_i$, $d=2\pi/(N\tau)$ and $B=N\sinh d/\sinh(Nd)<1$. The first estimate in [2, Proposition 6.25] gives the reverse conditional bound $\omega(q_i)\le B\omega(r_i)$. Summing gives
$$
 \omega((I-Q)R)=\omega(R)-\omega(Q)
 \ge (1-B)\omega(R)>0.
$$
The equality follows by summing the defining joint probabilities. In particular, a cyclic counter can give exact conditional reports on its list only at the price of some reports outside that list. One cannot infer the listed event with certainty by observing the report alone.

Even with perfect reports on the list, the second estimate in [2, Proposition 6.25] limits coverage to
$$
 \omega(Q)<\frac{N}{\sum_{j=0}^{N-1}e^{jd}}.
$$
The right side is a supremum over finite stages. The reverse conditional bound can be attained simultaneously for all labels.

An exhaustive Fourier counter is therefore an exact mathematical counter whose values are not perfectly copied in the receiving side. A nonexhaustive example achieves both cycling and registration. Take weights
$(\lambda_0,\lambda_1,\lambda_2)=(4,2,1)/7$, let
$$
x=\frac{a_0}{\sqrt3}+\sqrt{\frac23}\,a_2,\qquad
\theta_\pm=\frac{x\pm a_1}{\sqrt2},\qquad
\tau=\frac{\pi}{\log2}.
$$
The phases of $a_0,a_2$ agree at $\tau$, while the phase of $a_1$ is opposite. Hence the two projections exchange. Moreover
$$
\langle x,\rho_Cx\rangle=\frac27=\lambda_1,\qquad
\langle\theta_+,\rho_C\theta_-\rangle=0.
$$
Each listed value has probability $2/7$, giving $\omega(Q)=4/7$. The receiving vectors are orthogonal and their projections form the reverse two-cycle. Each report has probability $\langle\theta_\pm,\rho_C^2\theta_\pm\rangle/(2/7)=5/14$. Thus $\omega(R)=5/7$, and $1/7$ of the total probability consists of reports outside the list. The listed table is diagonal. Each column falls short by $5/14-2/7=1/14$, so the matching source value given a report has probability $(2/7)/(5/14)=4/5$, attaining the bound for $d=\log2$.

Exact cycling depends on the spectrum. If the $N-1$ log differences from the first of $N$ positive weights in one block are rationally independent, [2, Proposition 6.21] gives arbitrarily large ticks with phases within $\varepsilon$ of the root pattern up to a common phase. The Fourier projections stay orthogonal. Their one-step error in operator norm is at most $2\varepsilon$, hence at most $2N\varepsilon$ over a cycle by telescoping.

### 1.5 How legible is a long clock?

How much of a longer counter can the receiver read in one trial? Use the dyadic construction of [2, Proposition 8.4]. Fix $\delta>0$. For each $k$, take $k$ independent pure pairs whose biases obey
$$
\log\frac{p_j}{1-p_j}=\frac{\delta}{2^{j-1}},\qquad1\le j\le k.
$$
The family of first cells has $2^k$ geometric own weights with log-step $\delta/2^{k-1}$. Its Fourier counter has the same tick $\pi/\delta$ at every $k$, and first return after $2^k$ ticks. The next finite stage refines each counter projection into two orthogonal projections:
$$
q_l^{(k+1)}+q_{l+2^k}^{(k+1)}
=q_l^{(k)}\otimes I.
$$

This refinement uses compatible phases. We list weights in increasing order below. Replacing $n$ by $2^k-1-n$ in [2, Proposition 8.4] reverses the Fourier sign up to a common phase and leaves the relabelled projections unchanged.

**The tick alone does not imply refinement.** Keep the first counter fixed and multiply the last of the four eigenvectors at $k=2$ by $-1$. The new zeroth Fourier vector is $(1,1,1,-1)/2$. Its first cell has density $I/2$, so each coarse projection has probability $1/2$. Neither contains the refined projection, although the weights and tick are unchanged.

A counter orders tests. A readable archive also needs a writer and a place to keep the record. See [4, Proposition 4.1] for the obstruction to acquiring an exactly invariant reading under a single finite linear flow.

**Legibility of the longer counter.** For the exhaustive Fourier counter just constructed let $N=2^k$ and write the normalised weights as $\lambda_j\propto e^{2\delta j/N}$, $0\le j<N$. With the full receiving side and one sample, the optimal probability of guessing the entire label is
$$
 P_{\mathrm{guess}}=\frac{(\sum_j\sqrt{\lambda_j})^2}{N}
 =\frac{\tanh(\delta/2)}{N\tanh(\delta/(2N))}
 \longrightarrow \frac{2\tanh(\delta/2)}{\delta}<1 .
$$
Indeed the equiprobable receiving vectors have components $\sqrt{\lambda_j}e^{2\pi ijl/N}$ up to convention. Measuring in the corresponding Fourier basis attains the first expression. For the converse put $S=\sum_j\sqrt{\lambda_j}$. The matrix $(S/N)\operatorname{diag}(\sqrt{\lambda_j})$ dominates every prior-weighted vector projector by weighted Cauchy–Schwarz. Pair with the respective decoding effects and sum. Their sum is identity, giving the trace $S^2/N$ as an upper bound. Two geometric sums give the formula. Increasing the period at fixed tick therefore leaves a strictly positive limiting error in this task.

Capacity alone need not lengthen a clock. Tensor powers of one fixed nonblank qubit with logarithmic gap $\theta$ return after $2\pi/|\theta|$ at every stage.

**Registration error.** For any rank-one counter as in Theorem 1.6, the vectors $\chi_l$ have common squared norm $a=\omega(q_l)>0$. Conditional on the list, all labels are equiprobable. Put $u_l=\chi_l/\sqrt a$ and $G_{ll'}=\langle u_l,u_{l'}\rangle$. This Gram matrix has unit diagonal and equals $\langle\theta_l,\rho_C\theta_{l'}\rangle/a$ up to transposition.

**Theorem 1.7 (Finite counter error).** If
$\delta=\|G-I_N\|_{\rm op}<1$, a fixed receiving measurement can register the counter with mean error
$$
p_{\rm err}\le
\frac{\|G-I_N\|_{\rm HS}^2}
{N(1+\sqrt{1-\delta})^2}
\le\frac{\delta^2}{(1+\sqrt{1-\delta})^2}.
$$

*Proof.* Let $U:\mathbb C^N\to\mathcal H_T$ have columns $u_l$. The vectors $v_l=UG^{-1/2}e_l$ are orthonormal. Measure their projections, with the orthogonal complement as an extra outcome. Since
$\langle v_l,u_{l'}\rangle=(G^{1/2})_{ll'}$, and $G_{ll}=1$,
$$
p_{\rm err}
=\frac1N\sum_{l\ne l'}|(G^{1/2})_{ll'}|^2
\le\frac1N\|G^{1/2}-I_N\|_{\rm HS}^2.
$$
Every eigenvalue $\lambda$ of $G$ is at least $1-\delta$, and
$$
|\sqrt\lambda-1|
=\frac{|\lambda-1|}{1+\sqrt\lambda}
\le\frac{|\lambda-1|}{1+\sqrt{1-\delta}}.
$$
Sum squares and use $\|G-I_N\|_{\rm HS}^2\le N\delta^2$. $\square$

The measurement uses the full receiving algebra. Its projections need not lie in the density boundary, whose invariant readings cannot distinguish positions along a conditional history.

The shortest positive exchange tick determines the optimal error for the binary state
$$
|\psi\rangle=
\sqrt{\frac{1+b}{2}}|00\rangle
+\sqrt{\frac{1-b}{2}}|11\rangle,\qquad0<b<1.
$$
The two source $X$-projections form an exhaustive counter. They exchange exactly when the relative phase is $-1$. The logarithmic gap is $2\operatorname{atanh}b$, so the positive ticks are $(2k+1)\tau_0$ with $k=0,1,\ldots$ and $\tau_0=\pi/(2\operatorname{atanh}b)$. The normalised receiving vectors have overlap $b$. The spectral projections of their density difference $\sqrt{1-b^2}X$ give the optimal test. Hence
$$
p_{\rm err}^{\rm opt}
=\frac{1-\sqrt{1-b^2}}2
=\frac{1-\operatorname{sech}(\pi/(2\tau_0))}2.
$$
An exchange time alone leaves $k$ undetermined. For example, $\pi/\log 3$ is the first exchange for $b=1/2$ and three times the shortest tick for $b=13/14$. The two errors differ. The error is positive for finite $\tau_0$ and vanishes as $b\to0$, when $\tau_0$ diverges. At $b=0$ the family is flow-inactive.

Cycling error is separate. If $\|\operatorname{Ad}_{v_\tau}(q_l)-q_{l+1}\|\le\epsilon$ for each $l$ modulo $N$, unitary telescoping gives $\|\operatorname{Ad}_{v_{k\tau}}(q_l)-q_{l+k}\|\le k\epsilon$. This also bounds the error in each corresponding probability.

## 2. What a clock can predict

A clock event can be informative even if the next event remains uncertain. We first compare every continuation preserving the old labels. A narrower interaction class can then relate probabilities at distinct readings.

### 2.1 Predictions constrained by retained records

Theorem 1.2 varies a conditioning event within one fixed joint state. A different question concerns continuations of that joint state which retain already written labels. Retaining a label need not retain its correlations with a later reader.

**Theorem 2.1 (Sharp conditional ranges with retained records).** Let $\{P_h\}_{h\in H}$ be a finite partition of identity into nonzero orthogonal projections on a full matrix stage, and let $\Omega$ be any density. Put
$$
\mathcal B=\{P_h:h\in H\}'=\bigoplus_hM_{d_h},\qquad
\bar\Omega=\sum_hP_h\Omega P_h,
$$
$$
p_h=\operatorname{Tr}(\Omega P_h),\qquad
\rho_h=P_h\Omega P_h/p_h\quad(p_h>0).
$$
Compare all finite native words whose family algebras lie in $\mathcal B$, with slopes recomputed from their actual current states. They preserve every operator in the retained label algebra $\operatorname{span}\{P_h\}$. The pinched endpoint densities are exactly
$$
\left\{\bigoplus_{h:p_h>0}p_hU_h\rho_hU_h^*:
U_h\in U(d_h)\right\},
\tag{2.1}
$$
with zero blocks retained. Thus the masses and conditional spectra are complete invariants of these pinched endpoints.

For each positive block fix an effect $0\le Q_h\le P_h$, with decreasing eigenvalues $a_{h,1},\ldots,a_{h,d_h}$, and write the decreasing eigenvalues of $\rho_h$ as $\lambda_{h,i}$. Define
$$
\ell_h=\sum_i\lambda_{h,i}a_{h,d_h+1-i},\qquad
u_h=\sum_i\lambda_{h,i}a_{h,i}.
$$
The attainable vectors of conditional probabilities are exactly
$$
\prod_{h:p_h>0}[\ell_h,u_h].
$$
Equivalently, for the fixed binary test in each record block, the complete joint laws are exactly
$$
\Pr(h,1)=p_hq_h,\qquad
\Pr(h,0)=p_h(1-q_h),\qquad q_h\in[\ell_h,u_h].
$$
Rows with $p_h=0$ have zero joint weight and no normalised conditional law. If $\Omega$ is pure, each positive $\rho_h$ is pure; every nontrivial projective $Q_h$ then has interval $[0,1]$.

*Proof.* Let $E_{\mathcal B}(X)=\sum_hP_hXP_h$. For every family $S\subseteq\mathcal B$ and $A\in\mathcal A_S$,
$$
\operatorname{Tr}(\Omega A)
=\operatorname{Tr}(E_{\mathcal B}(\Omega)A).
$$
The family's own trace is intrinsic to its algebra, so its own density and supported logarithm are identical in these two states. Moreover its native unitary lies in $\mathcal B$, and
$$
E_{\mathcal B}(U\Omega U^*)
=U E_{\mathcal B}(\Omega)U^*.
$$
Induction therefore identifies the pinching of the actual word with the native word evaluated on the direct-sum density $\bar\Omega$. No conditional branch replaces the actual state when its slope is computed.

The own trace of $\mathcal B$ is $\sum_h\operatorname{Tr}_{d_h}$, equal here to the restricted parent trace. The direct-sum extension in [3, Theorem 5.2] gives exactly (2.1), independently in every block, with at most $2\sum_h(d_h-1)$ binary acts. It uses the unnormalised blocks $p_h\rho_h$: the probability of a reflecting projection $R\le P_h$ is $\operatorname{Tr}(\Omega R)=p_h\operatorname{Tr}(\rho_hR)$, not the normalised conditional probability alone. All reflecting families commute with the retained labels. [3, Theorem 5.4] supplies each interval, and independent block reachability gives their Cartesian product. A nonzero compression of a pure projector has rank one, proving the last clause. $\square$

The global spectrum, $H(\bar\Omega)=H(p)+\sum_hp_hH(\rho_h)$, and the rendering loss $D(\Omega\Vert\bar\Omega)=H(\bar\Omega)-H(\Omega)$ remain invariant. Nevertheless a conditional reading is independent of these continuations precisely when its displayed interval is a singleton: by [3, Theorem 5.3], either the conditional density is scalar or the effect is scalar in that block. Thus unchanged record weights and these unchanged cost quantities need not determine a later record law.

Even preserving the full quantum clock marginal can leave a sharp ambiguity. Start on two cells $C,S$ with
$$
|\Psi\rangle=\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle,
\qquad0<p<1,\quad p\ne\tfrac12.
$$
Restrict further to source-only native words. They preserve every clock observable. For every $q\in[0,1]$, [3, Theorem 5.2] moves the nondegenerate source marginal to one whose eigenvectors are
$$
u_0=\sqrt q\,|0\rangle+\sqrt{1-q}\,|1\rangle,\qquad
u_1=-\sqrt{1-q}\,|0\rangle+\sqrt q\,|1\rangle.
$$
Distinct eigenvalues force the implementing unitary to send the original eigenvectors to these lines. Hence the fixed source event $|0\rangle\langle0|$, conditioned on the fixed clock labels, has probabilities $q$ and $1-q$. Both marginal spectra and the entire clock–source cut ledger remain unchanged. At $p=1/2$, every source-only native family on this qubit has scalar slope, so that specific source-only argument is unavailable.

These are compatible endpoint laws with unrestricted finite word length and accumulated extent. The theorem neither identifies a clock tick nor asserts that a record-preserving family acts next. Nor does (2.1) characterise the full coherent endpoint: inter-record coherences also transform, and their independent reachability is not claimed.

### 2.2 Which receiving laws can a native writer realise?

A next-reading range does not by itself give a complete recorded history. The following result supplies that history, including its actual receiving interactions. We compare chronological native continuations with specified completion points for successive binary records of one fixed source event. Every act commutes with the old label projections and with each new bit's projections after its write. The acting families may use retained labels as coherent controls. Faithfulness is the exact value-agreement condition below. This is a native possibility class for the stated recording question, not a claim that all its words occur.

Let $A$ be a finite full matrix system with a pure initial density $|\psi\rangle\langle\psi|$, nonzero mutually orthogonal retained projections $\{P_h\}_{h\in H}$ summing to identity, and a fixed projection $E$ commuting with them. Put
$$
\mathcal H_h=P_h\mathcal H_A,\qquad E_h=P_hE,\qquad
p_h=\langle\psi,P_h\psi\rangle.
$$
Append $N\ge1$ independently ready binary memories $R_1,\ldots,R_N$ and one independently ready binary flag $F$, all in $|0\rangle$. These are represented factors of the same complete initial stage. Let $Q_j=|1\rangle\langle1|_{R_j}$ and let $\Omega_j$ be the complete state immediately after write $j$. With identity factors understood, faithful value recording means
$$
\operatorname{Tr}\!\left[\Omega_j\bigl(E(I-Q_j)+(I-E)Q_j\bigr)\right]=0,
\qquad j=1,\ldots,N.
$$
The expression in parentheses is the source–record mismatch projection. This condition concerns completed records and does not prohibit earlier operations on a future memory. The realisations below satisfy the stronger copying-isometry property of [4, Proposition 4.3] on its independent ready-memory domain; their earlier acts are identities on future memory factors. Define
$$
\mathcal Z_h=
\begin{cases}
\{0^N\},&E_h=0,\\
\{1^N\},&E_h=P_h,\\
\{0,1\}^N,&E_h\ne0,P_h.
\end{cases}
$$

**Theorem 2.2 (Complete native receiving-law range).** Over the stated faithful-recording continuations, the joint laws of the old label and the $N$ new bits are exactly the nonnegative tables
$$
\sum_z\nu(h,z)=p_h,\qquad
\nu(h,z)=0\quad\text{for }z\notin\mathcal Z_h.
\tag{2.2}
$$
Every such law has a chronological realisation using exactly $4N$ native acts. Each act has the same own weights, cost and positive extent
$$
w_\pm=\frac{1\pm1/\sqrt2}{2},\qquad
c_*=\log2-H_{\mathrm{bin}}(w_+),\qquad
\tau=\frac{\pi}{\log(3+2\sqrt2)}.
$$
In these realisations, all slopes are evaluated in the unread complete state. Each act preserves every previously completed record projection and acts identically on future memory factors throughout its native extent. The flag returns to its initial pure state after each completed write. An additional ready counter of dimension $N+1$ can register the completed stage $j$ without changing the act count or these common data.

*Proof.* For a target table define its prefix masses
$$
w(h,x)=\sum_{y\in\{0,1\}^{N-|x|}}\nu(h,xy).
$$
They satisfy $w(h,\varnothing)=p_h$ and
$w(h,x0)+w(h,x1)=w(h,x)$. At a positive prefix put
$q(h,x)=w(h,x1)/w(h,x)$. A zero prefix has zero-weight children and is never normalised.

Inductively, before write $j$, the current pure vector on $A$ and the completed memories has the form
$$
|\Psi_{j-1}\rangle
=\sum_{\substack{h,\ |x|=j-1\\w(h,x)>0}}
\sqrt{w(h,x)}\,|\chi_{h,x}\rangle_A\otimes|x\rangle_{R_{<j}},
\tag{2.3}
$$
with unit vectors $\chi_{h,x}\in\mathcal H_h$. Their phases are included in the vectors. The flag and future memories are still independent and ready; the optional counter is $|j-1\rangle$. Initially use $P_h\psi/\sqrt{p_h}$ on positive blocks.

In each nontrivial event block choose orthogonal unit vectors $e_{h,0}\in\ker(E_h|_{\mathcal H_h})$ and $e_{h,1}\in\operatorname{ran}E_h$. For every positive prefix choose a unitary on $\mathcal H_h$ sending $\chi_{h,x}$ to
$$
v_{h,x}=\sqrt{1-q(h,x)}\,e_{h,0}
                  +\sqrt{q(h,x)}\,e_{h,1}.
$$
Extend the two vectors to orthonormal bases to obtain that unitary. In a zero prefix or a trivial event block choose the identity; a trivial block already has the forced source label. These choices assemble into a block-diagonal unitary $W_j=\bigoplus_{h,x}W_{h,x}$, commuting with the old labels and all completed bits. This is the block freedom characterised by Theorem 2.1. It acts on the represented source and old memories, not on normalised subensembles substituted for the complete state.

To implement $W_j$ with common native data, use [4, Proposition 4.3] with
$$
U\xi=\xi\otimes|0\rangle_F,\qquad
V\xi=W_j\xi\otimes|1\rangle_F.
$$
Its two native acts realise the specified unitary on the other factors and toggle the flag. The compression identities in [4, Proposition 4.3] give the actual current expectation $1/\sqrt2$ for both distinctions, including the recomputed second one. Both therefore have the displayed $w_\pm,c_*,\tau$, independently of all branch probabilities.

Next use the two acts of [4, Proposition 4.3] to copy $E$ into $R_j$ and return the flag to zero. With the optional counter, the isometries are
$$
\begin{aligned}
U_j\xi&=\xi\otimes|0\rangle_{R_j}\otimes|j-1\rangle_C
                       \otimes|1\rangle_F,\\
V_j\xi&=\bigl((I-E)\xi\otimes|0\rangle_{R_j}
                  +E\xi\otimes|1\rangle_{R_j}\bigr)
                       \otimes|j\rangle_C\otimes|0\rangle_F.
\end{aligned}
$$
Omit the counter factors when no counter is used. Orthogonal flag orientations make their ranges orthogonal, so the same two-act result applies, including certain events and certain misses.

Intermediate label preservation also follows from these isometries. For each retained label $L$, its domain and ambient representatives obey
$$
L_{\mathcal K}U=UL_{\mathcal H},\qquad
L_{\mathcal K}V=VL_{\mathcal H}.
$$
Taking adjoints shows commutation with the range projections and cross maps $UU^*,VV^*,VU^*,UV^*$. Hence both distinctions in [4, Proposition 4.3], and every native segment, commute with the retained labels. All constructions are identities on future memories.

For a nontrivial block, the completed write replaces each term in (2.3) by
$$
\sqrt{w(h,x)}
\left(\sqrt{1-q(h,x)}\,e_{h,0}\otimes|x0\rangle
      +\sqrt{q(h,x)}\,e_{h,1}\otimes|x1\rangle\right).
$$
The child weights are exactly $w(h,x0),w(h,x1)$. Trivial blocks append their forced bit. This proves the induction and the final law, with no normalisation of zero branches and no omission of the recorded value zero. The flag and counter have their asserted independent endpoint states. There are four native acts per write.

Conversely, retaining the old labels preserves every $p_h$. The mismatch projection commutes with each $P_h$, so its zero expectation implies zero expectation after restriction to any old block. Immediately after write $j$, faithfulness therefore gives
$$
\begin{cases}
\operatorname{Tr}(\Omega_jP_hQ_j)=0,&E_h=0,\\
\operatorname{Tr}(\Omega_jP_h(I-Q_j))=0,&E_h=P_h.
\end{cases}
$$
Later acts preserve both $P_h$ and the completed $Q_j$, hence these wrong-bit probabilities remain zero. On the final commuting record algebra, the probability of any wrong bit is bounded by the sum of the $N$ zero probabilities. Each trivial row therefore has its forced complete word. These are exactly the restrictions in (2.2), and the construction attains every permitted table. $\square$

The matched quantities have the resource meaning fixed in [3, Theorem 5.7]. The initial factors and preparations are the same across these realisations, while the selected controls encode the target law. To see the size of those data, fix a positive old block with a nontrivial event and a conditional law positive on all $2^N$ words. That row lies in a simplex of dimension $2^N-1$. Equivalently, it is specified by one independent conditional probability $q(h,x)\in(0,1)$ at each prefix of length less than $N$: there are
$$
\sum_{j=0}^{N-1}2^j=2^N-1
$$
such prefixes. Products of the corresponding $q$'s and $1-q$'s recover the row, and its positive prefix ratios recover the $q$'s. The block-controlled $W_j$'s in the proof carry these choices. Thus $4N$ counts native acts on the full represented stage, including operations controlled by all completed bits; it is not a bound on description length, local-gate count or autonomous-controller complexity. The theorem admits exact real coefficients and assigns no finite bit encoding to them. Its target law indexes an explicit existence construction; it is not predicted from the common preparation and matched quantities.

For any fixed real payoff $f(h,z)$, its exact expectation range is
$$
\left[\sum_hp_h\min_{z\in\mathcal Z_h}f(h,z),\quad
      \sum_hp_h\max_{z\in\mathcal Z_h}f(h,z)\right].
$$
Independent row choices attain the endpoints, and every intermediate value follows from (2.2). This independence is justified by the complete controlled construction; it is not an unsupported pasting of different candidates. The complete-law set has total-variation diameter
$$
\sum_{h:\ E_h\ne0,P_h}p_h.
$$
Distinct deterministic future words in each nontrivial row attain the bound. The complete law is unique precisely when all occupied rows have trivial source events. This uniqueness clause concerns faithful value records of the specified event; arbitrary direct writing of a receiving bit is a different procedure.

When every occupied source event is nontrivial, the entire conditional future-word simplex is attainable. A nontrivial future-only event has probability range $[0,1]$, and two complete laws can have total variation one despite the common initial state, prepared factors, costs, extents and counter values. First detection at any one of the $N$ stages, or no detection at all, can likewise have any joint law compatible with the old row masses. No-detection remains an explicit recorded alternative.

**A sector with two conserved charges.** On three binary factors let $N_i$ project onto the value $1$ at site $i$. Set $Q=N_1+N_2$ and $L=N_1+N_3$. The joint eigenspace at $(Q,L)=(1,1)$ is exactly
$$
\mathcal S=\operatorname{span}\{|100\rangle,|011\rangle\}.
$$
Use one retained row with the source prepared in $\mathcal S$ and copy the event $E=|100\rangle\langle100|$. Both outcomes are available there. Extend each controlled source rotation by the identity on $\mathcal S^\perp$. The rotations and $E$ commute with both charges, so the two isometries above intertwine each charge, extended by identity on the ancillary factors. Every compiled act therefore preserves the sector, while the full simplex of future words remains attainable. A separate pure core can be left untouched throughout.

The $N$ ready memories carry initial cost $N\log2$, the flag $\log2$, and an optional counter $\log(N+1)$. They are not blank states. The complete state stays pure, with constant total cost, and all actual marginal and correlation changes obey [3, Theorem 1.23]. On the joint abelian record boundary the entropy changes from $H(p)$ to $H(\nu)$, so its own cost decreases by $H(\nu)-H(p)$. The full quantum memory density may retain coherences between words; its entropy must not be replaced by $H(\nu)$. Flag and counter correlations also remain in the ledger during their intermediate acts.

In fact the entire counter marginal trajectory is common to all these realisations. During the source-rotation pair it is $|j-1\rangle\langle j-1|$. During either recording act, at local extent $0\le s\le\tau$, put $\theta=s\log(3+2\sqrt2)/2$. Then
$$
\rho_C(s)=(1-a(s))|j-1\rangle\langle j-1|+a(s)|j\rangle\langle j|,
\qquad
a(s)=
\begin{cases}
\tfrac12\sin^2\theta,&\text{first recording act},\\
1-\tfrac12\cos^2\theta,&\text{second recording act}.
\end{cases}
$$
Indeed [4, Proposition 4.3] gives $G_1U=(U+V)/\sqrt2$ and $G_2(U+V)/\sqrt2=V$; expanding their binary exponentials yields the displayed weights. The input and output ranges have opposite flag orientations, so tracing the flag removes every counter off-diagonal term. Thus even this complete counter marginal, compared at corresponding native extents, leaves the receiving-law range unchanged. No physical time calibration follows from that comparison.

The chosen table is a target in an existence proof, not an added input to an actual occurrence law. The controlled families, their order and their execution have not been selected by the present state. A counter records completed writes without selecting their source rotations or calibrating a physical time. Additional constraints on available interactions would require their own derivation; keeping old labels does not itself prohibit using them as controls. For mixed inputs, Theorem 2.1’s conditional spectral bounds remain relevant, and the present pure-state simplex claim must not be applied without its preparation and resource hypotheses.

**Testing a proposed law.** Before examining a target, fix a class of preparations and procedures, the target effect, the controls allowed to vary, the calibration records and their errors. Let $\mathcal C$ be the candidates left by that calibration, $p_c$ their predicted target laws and $\eta_c$ the allowed discrepancy from each. For a measured law with uncertainty region $U$, the compatibility question is whether
$$
U\ \cap\ \bigcup_{c\in\mathcal C}\{p:d_{\rm TV}(p,p_c)\le\eta_c\}
\ne\varnothing .
$$
An empty calibration class already fails before the target is used. An empty intersection challenges the specified application at the joint error level. If uncertainty regions are statistical, their coverage must include selection, shared data and any repeated looks. When the prediction set fills the simplex, the target has no power to exclude the class. This is a real possibility in Theorem 2.2. Fixing an unreported control after seeing the target would convert the proposed forecast into a fit.

### 2.3 Repeated encounters and the first recorded bit

Retaining every quantum observable of an old memory is stronger than retaining its classical labels. It excludes the old-memory controls used in Theorem 2.2, but still does not generally determine a future receiving law.

**Full-memory isolation.** On $\mathcal H_M\otimes\mathcal H_A$, where the factor dimensions are $m,d$ and the full old-memory algebra is $M_m\otimes I_A$,
$$
(M_m\otimes I_A)'=I_M\otimes M_d.
$$
Thus a unitary preserves every old-memory observable pointwise exactly when it is $I_M\otimes V$ for a unitary $V$ on the complementary factors. To prove this, write an operator as $\sum_{a,b}|a\rangle\langle b|\otimes W_{ab}$. Commutation with diagonal memory matrix units kills all off-diagonal blocks; commutation with the remaining matrix units makes every diagonal block equal. Unitarity then gives the assertion for $V$. Acting families in this commutant have their supported logarithms there, so their entire native acts are identities on the old memory factor. This needs no independence of the current memory and source states. Preserving only one memory marginal, or only its classical record algebra, is a weaker condition.

**Theorem 2.3 (Isolation and repetition do not select a receiving law).** Fix a finite horizon $N\ge1$, one source qubit $S$, and $N$ binary memory/flag pairs $(R_j,F_j)$, all initially independently in $|0\rangle$. Put
$$
E=\frac{I+X}{2},\qquad
g_\phi=\frac{Z+\cos\phi\,X+\sin\phi\,Y}{\sqrt2},
\qquad 0\le\phi<2\pi,
$$
and use $\tau=\pi/\log(3+2\sqrt2)$. For each candidate, hold $\phi$ fixed and repeat this three-act word: the native act of $\operatorname{alg}(I,g_\phi)$ on $S$ for extent $\tau$, followed by the two acts of [4, Proposition 4.3] recording $E$ into the next ready memory/flag pair, each for extent $\tau$. Recompute every slope in the actual unread complete state.

Each act is the identity on the full algebras of all earlier memories and flags. The local factor pattern, $3N$ act count, extents, initial resources and receiving event are common to all phases. All three first-round acts have own weights $w_\pm=(1\pm1/\sqrt2)/2$ and own cost $c_*$ from Theorem 2.2. Nevertheless,
$$
\Pr_\phi(z_1=1)=\frac{1+\cos\phi}{2}.
$$
The exact next-record range is therefore $[0,1]$, and the phases $0$ and $\pi$ give complete record laws at total-variation distance one. For every $N\ge2$, the set of complete laws of this fixed-phase family is nonconvex.

*Proof.* The source distinction squares to identity. Initially $\langle0|g_\phi|0\rangle=1/\sqrt2$, so [3, Lemma 1.26] makes its native act at $\tau$ a scalar phase times $g_\phi$. The source output is
$$
g_\phi|0\rangle
=\frac{|0\rangle+e^{i\phi}|1\rangle}{\sqrt2}.
$$
The writer of [4, Proposition 4.3] copies its $E$-value exactly and gives the stated first-record probability. Its two distinctions and extents are independent of $\phi$ and of the source input; their own weights are the displayed $w_\pm$, including when earlier memories are correlated with the source. Each word acts only on the source and current ready pair, proving full old-memory isolation. The endpoint phases force opposite first bits. Later acts retain those bits, so the complete laws have disjoint supports.

For two rounds, write the law as $P_\phi^{(2)}$ in the outcome order $(00,01,10,11)$. At $\phi=0$, the first source output is $|+\rangle$, its next $g_0$-expectation is again $1/\sqrt2$, and $g_0|+\rangle=|0\rangle$. At $\phi=\pi$, the corresponding identities use $|-\rangle$ and $g_\pi|-\rangle=|0\rangle$. Hence
$$
P_0^{(2)}=(0,0,1/2,1/2),\qquad
P_\pi^{(2)}=(1/2,1/2,0,0).
$$
Their midpoint is the uniform four-word law. Any phase giving this midpoint would have a fair first bit, forcing $\cos\phi=0$. After its first write the unread source is then $I/2$. Its next native source act is scalar, and the second faithful record repeats the first, giving instead
$$
P_\phi^{(2)}=(1/2,0,0,1/2).
$$
Thus the midpoint is unattainable. For any larger horizon, the first two records have these same laws because subsequent acts preserve them. A convex full-law set would have a convex two-record marginal set, proving the remaining claim. $\square$

The complete initial stage has cost $(1+2N)\log2$, preserved by every act; all ready resources are counted. The recording acts retain common own weights in every round, but later source-family weights and costs can depend on the phase through the unread source marginal. The full future-word simplex of Theorem 2.2 required more freedom in the controls. For this fixed-phase family, the next-record interval is already complete, while its higher-record law set need not be a polytope. Convexifying that set would permit mixtures of complete candidates that the fixed-phase procedure does not itself supply.

The repeated word specifies which factors interact and which acts recur. A fixed factor pattern alone does not determine the acting distinction. Supplying the complete word determines a law conditional on that procedure; it does not derive why the procedure occurs. The theorem also does not identify repetition with execution under one time-independent generator on the complete finite stage. Such an autonomous implementation would require its own represented controller and proof.

Fresh identical partners do not make the records independent: the fair-first-bit case above has identical first and second bits. Nor do they generally make the visible process first-order Markov. For example, let a three-level source cycle through $0,1,2$, record $b(x)=1$ only at $x=2$, and start uniformly over the three source values. [4, Proposition 4.3] realises every round with the same two native acts using the orthogonal isometries
$$
U|x\rangle=|x,0_R,0_F\rangle,
\qquad
V|x\rangle=|x+1\bmod3,b(x)_R,1_F\rangle.
$$
The source permutation makes $V$ an isometry, and the opposite flag values separate the two ranges. Old records are untouched. The three-record law is uniform on $001,010,100$, so
$$
\Pr(z_3=1\mid z_2=0)=\tfrac12,
\qquad
\Pr(z_3=1\mid z_1=1,z_2=0)=0.
$$
Both conditioning events have positive weight. If a pure complete preparation is wanted, an isolated three-level factor can purify the uniform source; the bystander clause in [4, Proposition 4.3] gives the same record law and preserves that factor's full algebra. The source retains information that its single latest emitted bit does not resolve.

**Prediction from the first probability.** The first-bit freedom in Theorem 2.3 need not recur at each round. A calibration of that bit on equivalent preparations determines a stringent test of the subsequent dynamics.

**Theorem 2.4 (Continuation from the first probability).** Within the fixed-phase family of Theorem 2.3, put $p=\Pr(z_1=1)$ and $c=2p-1$. Define
$$
x_1=c,\quad
f_c(x)=\left(1-\frac{c^2}{2}\right)
\sin^2\!\left(\frac{\tau}{2}\log
\frac{1+cx/\sqrt2}{1-cx/\sqrt2}\right),\qquad
x_{j+1}=x_j[1-2f_c(x_j)].
$$
For every positive-probability prefix of length $j<N$ the probability that the next bit differs from the last is $f_c(x_j)$. Thus the first probability determines the complete word law even when two acting distinctions remain possible.

*Proof.* By Theorem 2.3, $\cos\phi=c$. After write $j$ the unread source has density $(I+x_jX)/2$, where $x_j$ is the mean of $2z_j-1$. Conditional on any recorded prefix ending in sign $a$ the source is in the rank-one $X$ projection of sign $a$. This follows by compressing the faithful writing isometry on that label, including any earlier memories. The next native generator is evaluated once on the unread density, giving $g_\phi$ expectation $cx_j/\sqrt2$. By [3, Lemma 1.26] its unitary up to phase is $\cos w\,I+i\sin w\,g_\phi$, with $w$ the argument of the sine in $f_c(x_j)$. Between opposite $X$ eigenvectors the squared matrix element of $g_\phi$ is $1-c^2/2$, since its diagonal entry is $ac/\sqrt2$ and $g_\phi^2=I$. The same flip probability holds for either sign. Averaging gives the recursion. The product rule now fixes every prefix weight, including zero weights by inheritance. $\square$

For instance, if independent calibration puts $|p-1/2|\le\epsilon\le1/2$, then
$$
\Pr(z_2\ne z_1)\le
\left[\frac{\tau}{2}\log
\frac{1+2\sqrt2\,\epsilon^2}{1-2\sqrt2\,\epsilon^2}\right]^2
$$
by $\sin^2 w\le w^2$. At $\epsilon=0.05$ this upper bound is below $0.00016$. The calibration concerns a probability over preparations. A single first bit cannot fix it. Keep the first write, its unread continuation and the phase fixed across runs. A mixture of phases $0,\pi$ with equal weights per run has a fair first bit and flip probability $1/2$. This is a concrete way for the fixed-phase hypothesis to fail even when the calibration agrees.

### 2.4 Agreement and ambiguity with a common clock

The following results allow mixed states. They compare complete admitted continuations and then include the actual clock readout. A clock event and a clock instrument are different data: for a projection $C$, the specified projective instrument followed by a receiver effect $E$ has joint effect $N=CEC$, whereas a general instrument with the same clock effect can have a different conditional output. When $[C,E]=0$, $N=CE$ is the ordinary joint event.

**Proposition 2.5 (Conditional commonality).** Let $\rho_\alpha$ be the complete output states of the admitted continuations, $C$ a clock projection, and $0\le E\le I$. Put
$$
q_\alpha=\operatorname{Tr}(\rho_\alpha C),\qquad
n_\alpha=\operatorname{Tr}(\rho_\alpha CEC).
$$
Then $0\le n_\alpha\le q_\alpha$. For a common denominator the comparison simplifies as in [2, Proposition 6.27]. If all clock weights equal one positive number $q$, the conditional receiver probabilities are common exactly when all numerators are common, and their pairwise difference is $(n_\alpha-n_\beta)/q$. A zero clock weight has zero numerator and is assigned no normalised conditional law.

*Proof.* The effect inequalities $0\le CEC\le C$ give the bounds by positivity. Division by the same positive $q$ gives the equivalence and difference formula. $\square$

For the calibrated commuting local logarithms of [3, Proposition 6.8], [3, Construction 6.9] and [3, Theorem 6.10], define
$$
\mathcal Q=\bigcap_{i<m}\{A:[A,K_i-K_m]=0\}.
$$
If $C,CEC\in\mathcal Q$, their Heisenberg pullbacks agree across every normalised coefficient history, and Proposition 2.5 gives a common conditional law. With the calibrated $K_i$ held fixed, $C\ne0$ and $C\in\mathcal Q$, the condition $CEC\in\mathcal Q$ is also necessary for operator-level conditional agreement for every input, every extent and every normalised coefficient choice. Indeed equality for all faithful inputs, with their common denominators, forces equality of the numerator operators. Differentiating over constant coefficients gives $[CEC,K_i-K_m]=0$. This operator comparison does not assert that the same logarithms remain native after changing the actual preparation. Scalar agreement in one preparation can be weaker and need not be closed under products.

**Two continuations with an included clock.** Use the faithful two-qubit preparation and actual local-native continuations of [3, Construction 6.9],
$$
\rho_0=\frac14\left[I+\frac15(ZI+IZ+XX+ZX)\right],\qquad
\Delta=\log(3/2),\qquad 0<c<1.
$$
Here $ZI=Z\otimes I$, and similarly for the other Pauli products. Both local marginals are $(I+Z/5)/2$; their native logarithms $K_A,K_B$ remain constant along the solution
$$
\rho_c(t)=e^{it[(1-c)K_A+cK_B]}\rho_0e^{-it[(1-c)K_A+cK_B]}.
$$
The present spectral cuts and their nonzero even and odd coherence blocks determine
$$
F_e=|\Phi_+\rangle\langle\Phi_+|,\quad
R=|\Psi_+\rangle\langle\Psi_+|,\quad C=I-F_e,
$$
where $\Phi_+=(|00\rangle+|11\rangle)/\sqrt2$ and $\Psi_+=(|01\rangle+|10\rangle)/\sqrt2$. More explicitly, if $P_{ab}$ are the joint local spectral projections and
$T_e=P_{00}\rho_0P_{11}+P_{11}\rho_0P_{00}$, then
$F_e=(P_{00}+P_{11}+T_e/\|T_e\|)/2$; the odd pair gives $R$ by the same formula. Thus these operators transform covariantly with the present state and cut. Access to them remains a specified coupling requirement. They satisfy $R\le C$.

**Theorem 2.6 (Matched native clock records with different conditional laws).** For this class,
$$
q(t)=\operatorname{Tr}(\rho_c(t)C)=\frac34-\frac1{20}\cos(\Delta t),\qquad
n_c(t)=\operatorname{Tr}(\rho_c(t)R)=\frac14+\frac1{20}\cos((1-2c)\Delta t).
$$
Two included native record qubits can write these commuting queries with a common calibration and with identical complete clock marginals throughout the clock-writing act and afterward. Their conditional receiver law is
$$
f_c(t)=\frac{n_c(t)}{q(t)}.
$$
Figure VI.1 compares the two experiments. At $t=\pi/\Delta$, the choices $c=1/6$ and $c=1/2$ give the same clock probability $4/5$, but conditional receiver probabilities $9/32$ and $3/8$, respectively. They have the equal source-flow speed and scalar accounts specified in [3, Construction 6.9]. After the first clock writer, the two original local source marginals both become $I/2$; their recomputed native logarithms are scalar, so those original local flows stop.

![Two flows agree on clock probability four fifths. Their conditional receiver probabilities are nine thirty-seconds and three eighths.](figures/clock.png)

*Figure VI.1. A common clock reading leaves a difference of $3/32$ in the conditional receiver probability. Both panels use the same probability scale. See Theorem 2.6.*

*Proof.* Put $X(\theta)=\cos\theta X-\sin\theta Y$. The exact source state is
$$
\rho_c(t)=\frac14\left[I+\frac15(ZI+IZ)
+\frac15X((1-c)\Delta t)\otimes X(c\Delta t)
+\frac15Z\otimes X(c\Delta t)\right].
$$
Its even coherence acquires phase $\Delta t$, and its odd coherence acquires phase $(1-2c)\Delta t$. Taking the two Bell expectations gives the displayed weights. In particular $7/10\le q(t)\le4/5$; conditioning is uniformly away from a zero-probability branch.

For each task $P=C,R$, prepare a separate fresh qubit in $|+\rangle_X$, set $D_P=2P-I$, and use the involution
$$
G_P=\frac{I\otimes X+D_P\otimes Z}{\sqrt2}.
$$
Its actual unread mean is $1/\sqrt2$ for every source input, including correlations with the other record. The two own weights are
$r_\pm=(1\pm1/\sqrt2)/2$, and the native extent
$\tau_W=\pi/\log(r_+/r_-)$ gives $G_P$ up to a scalar phase. The ready-input isometry is
$$
J_P\psi=P\psi\otimes|0\rangle+(I-P)\psi\otimes|1\rangle,
$$
which also follows from [4, Theorem 4.4]. The complete output is $J_RJ_C\rho_c(t)J_C^*J_R^*$, retaining the coherences between source sectors. Tracing the source gives the joint pointer density
$$
\operatorname{diag}\bigl(n_c(t),\ q(t)-n_c(t),\ 0,\ 1-q(t)\bigr)
$$
in the order accepted/positive, accepted/negative, rejected/positive, rejected/negative. Its clock marginal is $\operatorname{diag}(q,1-q)$, so the entire clock record agrees across $c$.

This agreement holds during the clock writer as well. Up to scalar phase its unitary is $\cos s\,I+i\sin s\,G_C$, with $s=v\log(r_+/r_-)/2$ at writer extent $v$. Applied to a ready input, its two components in the $X$ basis are $a\psi$ and $bD_C\psi$, where
$$
a=\cos s+i\sin s/\sqrt2,\qquad b=i\sin s/\sqrt2.
$$
The reduced clock matrix has diagonal $(|a|^2,|b|^2)$ and off-diagonal entry $ab^*(2q-1)$. It depends only on the common $q$. The receiver writer acts on the clock's complement and leaves this marginal unchanged.

Tracing the clock after its write gives the source reduction
$$
\bar\rho=C\rho C+F_e\rho F_e=\tfrac12(\rho+D_C\rho D_C).
$$
The identity $D_C=(Y\otimes Y)\operatorname{SWAP}$ yields
$$
\bar\rho_A=\tfrac12(\rho_A+Y\rho_BY),\qquad
\bar\rho_B=\tfrac12(\rho_B+Y\rho_AY).
$$
Since both input marginals equal $(I+Z/5)/2$, both outputs equal $I/2$. Their full-local own logarithms are $-\log2\,I$, also scalar when embedded in the complete source–clock stage. Substituting the stated $c,t$ into the weights proves the exact conditional values. $\square$

The backaction statement holds at every terminal extent and for normalised time-varying coefficients, because the original local marginals remain fixed before the readout. It stops those two specified local families, not every joint or clock-local family. Continuing the old source formula after this readout would use incorrect native generators. A repeated monitor requires an additional recovery or clock construction.

On $0\le t\le\pi/\Delta$, the common ensemble clock weight is injective, so one can eliminate the native coordinate entirely:
$$
\Delta t=\arccos(15-20q),\qquad
f_c(q)=\frac{\frac14+\frac1{20}\cos[(1-2c)\arccos(15-20q)]}{q}.
$$
For $7/10<q\le4/5$, the exact range is
$$
\{f_c(q):0<c<1\}=\left(\frac{1-q}{q},\frac{3}{10q}\right].
$$
The lower endpoint is excluded by strict positivity of both coefficients; the upper endpoint occurs at $c=1/2$. At $q=7/10$ the range is the singleton $3/7$. The entire curve still identifies $c$ only up to $c\leftrightarrow1-c$. At the interior calibration $q=3/4$, the two displayed candidates already give $11/30$ and $2/5$. Hence the ambiguity is not an artifact of the zero clock slope at the terminal endpoint. One binary event does not reveal the ensemble probability $q$, an exact timestamp, or an automatic stopping rule.

The common conditional queries can also be characterised exactly. In the $C$-corner basis $(\Phi_-,|01\rangle,|10\rangle)$, write a Hermitian numerator as
$$
N=\begin{pmatrix}x&z&w\\\bar z&y&v\\\bar w&\bar v&u\end{pmatrix}.
$$
Its expectation in this fixed preparation is independent of $c$ at any fixed $t>0$ exactly when
$$
v=0,\qquad w=-\bar z.
$$
Indeed substitution in the displayed source state leaves two distinct variable Fourier frequencies, from the odd coherence and the $ZX$ coherence. Their coefficients vanish exactly when $N_{10,01}=0$ and $N_{01,00}=N_{11,10}$, which are the stated conditions. The real dimension is five. Requiring operator agreement for all inputs instead gives the three-dimensional Hermitian part of $C\mathcal Q C$, diagonal in this basis. The larger scalar space is not an algebra: for
$$
M=\begin{pmatrix}0&1&-1\\1&0&0\\-1&0&0\end{pmatrix},\qquad A=I_C/2+M/4,
$$
$A$ is an effect with common expectation, but $(A^2)_{01,10}=-1/16$, so $A^2$ is not common. Individual common answers therefore do not establish common sequential instruments or product queries.

The source endpoint can be implemented by two commuting local native acts of extents $(1-c)t$ and $ct$, followed by the two writers. This four-act word has common total extent $t+2\tau_W$. That accounting does not transfer the simultaneous source-flow speed equality to the ordered word's path length. The construction refutes uniqueness from the stated clock and source data; it does not refute every possible relational clock or derive physical time.

### 2.5 Conditional error on the admitted support

**Proposition 2.7 (Sharp conditional comparison).** Work in a matrix representation with one copy of each simple block, so that $\operatorname{Tr}$ is the own trace. In an ambient representation the same state gives the same ratio by [3, Definition 1.2]. Let $H\ne0$ be a common positive pulled-back event, and let $0\le A,B\le H$ be two pulled-back receiver numerators. Put $D=A-B$. Then
$$
\sup_{\rho:\operatorname{Tr}(\rho H)>0}
\frac{|\operatorname{Tr}(\rho D)|}{\operatorname{Tr}(\rho H)}
=\|H^{-1/2}DH^{-1/2}\|_{\rm op},
$$
where the supremum is over these density matrices and the inverse is taken on $\operatorname{supp}H$. For $\epsilon\ge0$, a uniform conditional error at most $\epsilon$ holds exactly when
$-\epsilon H\le D\le\epsilon H$. For a projection $H$, the optimum is simply $\|D\|_{\rm op}$.

*Proof.* The zero-mass argument in [3, Lemma 1.4] confines both numerators to $\operatorname{supp}H$. Apply [2, Proposition 6.28] to $H,A,B$ divided by $\|H\|_{\rm op}$. This gives an effect as required there and leaves both the conditional ratio and the relative operator unchanged. For a projection the inverse square root on the support is the identity. $\square$

This fixed-operator certificate requires no lower bound on an individual input's clock probability. If instead two state predictions have different denominators $q,q'\ge q_{\min}>0$, with $0\le n\le q$ and $0\le n'\le q'$, direct subtraction gives
$$
\left|\frac nq-\frac{n'}{q'}\right|
\le\frac{|n-n'|+|q-q'|}{q_{\min}}.
$$
The two error statements address different information. Neither holds the actual native generator unchanged while varying its preparation without justification.

## 3. Recording, recovery and renewal

A forecast can be identifiable from correlations even when the full joint state is unknown. We use this fact to specify a decoder before charging for storing its results and restoring its work space.

### 3.1 When do present correlations determine a prediction?

Consider clock and receiver factors of the same finite dimension $n$, with matched rank-one lines $|i\rangle_C,|i\rangle_R$ and positive common marginal weights $p_i$. Nondegenerate marginal spectra can identify these lines and their matching; otherwise the lines must be supplied separately. A present matching event
$$
M=\sum_i|ii\rangle\langle ii|,\qquad \operatorname{tr}(\Omega M)=1
$$
forces $\Omega=M\Omega M$ by [3, Lemma 1.4]. Thus
$$
\Omega=\sum_{i,j}A_{ij}|ii\rangle\langle jj|,
\qquad A\ge0,\quad A_{ii}=p_i.
$$
On the edges of a supplied graph of present correlations, suppose
$A_{ij}=\sqrt{p_ip_j}\,\zeta_{ij}$, with $|\zeta_{ij}|=1$ and $\zeta_{ji}=\overline{\zeta_{ij}}$. Each edge saturates the positive-matrix bound; its phase is part of the measured joint relation, not a consequence of the marginals.

**Theorem 3.1 (Positive completion and common conditional queries).** Such data have a positive completion exactly when the product of oriented edge phases around every cycle is one. Choose phases $v_i$ satisfying $\zeta_{ij}=v_i\overline v_j$ on every edge, and let $\mathcal I_\alpha$ be the connected components. Put
$$
\chi_\alpha=\sum_{i\in\mathcal I_\alpha}\sqrt{p_i}v_i|ii\rangle,
\quad w_\alpha=\|\chi_\alpha\|^2,
\quad Te_\alpha=\chi_\alpha.
$$
The complete compatible fibre and its maximal support are
$$
\Omega=TCT^*,\quad C\ge0,\quad C_{\alpha\alpha}=1,
\qquad q=\sum_\alpha\frac{|\chi_\alpha\rangle\langle\chi_\alpha|}{w_\alpha}.
$$
For a specified clock effect $B$, receiver effect $E$, and native orbit
$$
B_t=e^{it\log\rho_C}Be^{-it\log\rho_C},\quad
b=\operatorname{tr}(\rho_CB)>0,\quad G_t=B_t\otimes E,
$$
the whole conditional profile $\operatorname{tr}(\Omega G_t)/b$ is common to the fibre exactly when $T^*G_tT$ is diagonal for every $t$. Its common value is then
$$
f(t)=b^{-1}\sum_\alpha\langle\chi_\alpha,G_t\chi_\alpha\rangle.
$$

*Proof.* Normalise $A$ by its positive diagonal to obtain a positive matrix with unit diagonal, hence a Gram matrix of unit vectors. Saturation on an edge forces the two Gram vectors to be collinear. Propagating this relation around a cycle gives the phase condition; propagating along spanning trees gives the phases $v_i$. After removing those phases, each component has one common Gram vector, and their remaining Gram matrix is precisely the arbitrary positive unit-diagonal $C$. This proves both directions of the completion formula. The component vectors have disjoint nonzero supports, so $T$ is injective. Taking $C=I$ gives a density faithful on $q$, proving maximality of that support.

The numerator is $\operatorname{tr}(C T^*G_tT)$, and the denominator is the fixed marginal weight $b$, since $\rho_C$ commutes with its logarithm. Write $m$ for the number of components. Then $C/m$ ranges over exactly the trace-one matrices with fixed diagonal $1/m$, a fibre containing $I/m$. Its constrained span consists of the diagonal Hermitian matrices. Apply the supported variation test of [3, Theorem 3.1] to $T^*G_tT$ at each $t$. This gives precisely the diagonal condition. Evaluating at $C=I$ gives the displayed profile. $\square$

In this comparison the joint state stays fixed. The event moves along the orbit used in [2, Theorem 6.15] and Theorem 1.2. On the occupied space write $U=e^{it\log\rho_C}$. In the waiting experiment of Construction 3.3 the state evolves by $U$ and the test stays fixed. Indeed
$$
 \operatorname{tr}((U\rho U^*)B)=\operatorname{tr}(\rho U^*BU)=\operatorname{tr}(\rho B_{-t}).
$$
Here $\rho$ denotes the state being tested and identities on spectator factors are suppressed. The reversal of the parameter matters when the test detects the phase.

A connected graph determines a pure complete state as a conclusion of positivity; a disconnected graph leaves genuine positive-matrix freedom. The latter can still determine a whole specified query profile. The support also has a direct positive certificate. With one oriented copy of each edge, define
$$
h_{ij}=\frac{v_i}{\sqrt{p_i}}|ii\rangle-
\frac{v_j}{\sqrt{p_j}}|jj\rangle,
\qquad H=I-M+\sum_{(i,j)}|h_{ij}\rangle\langle h_{ij}|.
$$
Its kernel is exactly $q$: matching removes the exterior coordinates and the edge equations make the remaining normalised amplitudes constant on each component. The saturated data give $\operatorname{tr}(\Omega H)=0$. If instead this positive reading is at most $\varepsilon$ and $H\ge\gamma(I-q)$ for $\gamma>0$, then the weight outside $q$ is at most $\varepsilon/\gamma$. Exact component weights remain separate constraints; a support certificate alone need not fix a conditional prediction.

Neither marginal spectra nor matching correlations alone select a moving local clock seed. The opposite phase rotations $U_C=\sum_i e^{i\theta_i}P_i^C$, $U_R=\sum_i e^{-i\theta_i}P_i^R$ fix every matched vector and every operator supported on that code. A local clock effect selected covariantly from those invariant data must commute with all $U_C$, hence with $\rho_C$. Its orbit is constant. A transverse receiving relation is additional present input.

### 3.2 An interface determined by the receiver

For a supplied complete receiver POVM $\{E_j\}$, its present clock conditions are
$$
T_j=\operatorname{Tr}_R[\Omega(I\otimes E_j)]\ge0,
\qquad \sum_jT_j=\rho_C.
$$
Positivity follows by moving the two factors of $\sqrt{E_j}$ around the receiver partial trace. Hence the smallest unital algebra $\mathcal D_C=\operatorname{alg}^*(I,T_1,\ldots,T_m)$ contains $\rho_C$, its supported logarithm and the complete orbit of each of its elements. Completeness of the test is essential; a sub-POVM must retain its remainder. This construction identifies an invariant conditional interface, not physical access to every element in it. Its intrinsic density also need not equal the ambient $\rho_C$ without checking trace multiplicities.

**Construction 3.2 (Common receiver conditions with an unresolved source).** Take two qutrits, with
$$
\Lambda=\operatorname{diag}(4,2,1)/7,\quad
v=(\sqrt2|00\rangle+|11\rangle)/\sqrt3,\quad w=|22\rangle,
$$
and present matching and the saturated positive coherence $A_{01}=2\sqrt2/7$, as in Theorem 3.1. Their entire state fibre is
$$
\Omega_z=\tfrac67|v\rangle\langle v|+\tfrac17|w\rangle\langle w|
+z|v\rangle\langle w|+\overline z|w\rangle\langle v|,
\qquad |z|\le\sqrt6/7.
$$
Supply $E_+=|+_{01}\rangle\langle+_{01}|_R$, where $|\pm_{01}\rangle=(|0\rangle\pm|1\rangle)/\sqrt2$, and $E_-=I-E_+$. Then
$$
T_+=\frac17\begin{pmatrix}2&\sqrt2&0\\\sqrt2&1&0\\0&0&0\end{pmatrix},
\qquad T_-=\Lambda-T_+,
\qquad \mathcal D_C=M_2(01)\oplus\mathbb C P_2.
$$
All these quantities are independent of $z$. The nonzero $P_0T_+P_1$, divided by its norm, fixes $S=|0\rangle\langle1|$; thus the receiver-aligned clock projections are
$$
B_\pm=(P_0+P_1\pm(S+S^*))/2.
$$
Their native orbit exchanges them at $\pi/\log2$. Conditioning on the moving event $B_\pm(t)$ gives a receiver state independent of $z$,
$$
\sigma_\pm(t)=|\psi_\pm(t)\rangle\langle\psi_\pm(t)|,
\qquad \psi_\pm(t)=\frac{\sqrt2|0\rangle\pm e^{it\log2}|1\rangle}{\sqrt3}.
$$
The clock weights are $3/7,3/7,1/7$ for $B_+(t),B_-(t),P_2$; the last condition gives receiver state $|2\rangle\langle2|$. In particular
$$
\Pr(E_+\mid B_\pm(t))=\frac12\pm\frac{\sqrt2}{3}\cos(t\log2),
\qquad \Pr(E_+\mid P_2)=0.
$$

*Proof.* Theorem 3.1 with components $\{0,1\},\{2\}$ gives exactly the displayed positive $2\times2$ density disk. Partial traces give $\Lambda,T_+,T_-$. Their generated algebra contains the three spectral lines of $\Lambda$ and both $0$--$1$ matrix units, and no entries joining them to level 2, proving the formula for $\mathcal D_C$. Its representation is multiplicity one, so its own trace equals the ambient trace and its own density is $\Lambda$. Conjugation by $e^{it\log\Lambda}$ sends $S$ to $e^{it\log2}S$, giving the exchange. Direct conditioning of the fixed $0$--$1$ block gives the displayed receiver vectors and weights; the $z$ terms vanish because those clock effects have no level-2 entries. $\square$

**What changes with the clock event?** Let $\theta=t\log2$. The three-level Fourier event $F$ projects onto $(1,e^{-i\theta},e^{-2i\theta})/\sqrt3$. Its compression to levels 0 and 1 is $\tfrac23 B_+(t)$. Since $E_+$ annihilates level 2 and the joint state is matched, the numerator of the conditional probability is also multiplied by $2/3$. The denominator changes from $3/7$ to $1/3$. Thus
$$
 \Pr(E_+\mid F)=\tfrac67\Pr(E_+\mid B_+(t))
 =\tfrac37+\tfrac{2\sqrt2}{7}\cos\theta .
$$
This equality compares one test. The full conditional state for $F$ can still depend on $z$, since $F$ connects level 2 to the other two levels.

Every candidate has the same restriction $\Omega_0$ to $\mathcal A=\mathcal D_C\otimes B(H_R)$. For the same selected family inside $\mathcal A$, the own density and logarithm therefore agree across all candidates; its unitary belongs to $\mathcal A$, so the successor restrictions again agree. Induction gives common predictions for every same specified finite native protocol in this interface, including identical ready extensions. Different protocols need not agree. A larger family connecting the two clock sectors may recover sensitivity to $z$.

Recording this clock has back-action. Apply [4, Theorem 4.4] to its commuting events and to the receiver event with independent ready memories. The complete joint law is retained, but tracing out those memories pinches the clock marginal to
$\rho_C'=(3/7)(P_0+P_1)+(1/7)P_2$.
The recomputed logarithm is scalar on the counter's two-dimensional sector; this counter stops under that family. The conditional snapshots alone did not establish a repeated clock process.

### 3.3 Recording and recovery with a retained history

Recovery can restore the required operational state while retaining every old pointer. It must include a carrier for the recorded information and use the actual unread-state native slope.

**Construction 3.3 (Funded wait, record and recovery cycle).** For the work fibre of Construction 3.2, include a sector qubit $F$ and two archive qubits per round for a finite horizon $N$. Prepare all $2N+1$ qubits independently in $|+\rangle_X$ at the outset. There is a specified native word of $1+4N$ acts which restores the work marginal to $\Omega_0$ after every round, retains all earlier archive pointers throughout subsequent acts, and has $4^N+1$ positive complete history labels. The same work system serves every round.

Figure VI.2 follows the active branch for one round. The third clock level is distinguished once by the sector flag. Each subsequent round needs two more ready qubits.

![One sector write precedes a repeatable round of waiting, two separate pointer writes and recovery controlled by the recorded signs.](figures/recovery.png)

*Figure VI.2. The work marginal returns to $\Omega_0$ after each round. The flag $F$ stays fixed, while the two new pointers join the archive. Arrows show the order of the acts. The return arrow starts a new round with another ready pair.*

*Proof.* **Separate the sectors.** Write $P=(P_0+P_1)_C\otimes I_R$ into $F$ by [4, Theorem 4.4], sending $v$ to $v|0\rangle_F$ and $w$ to $w|1\rangle_F$. This one act leaves the work marginal $\Omega_0$ while preserving $z$ in joint work--flag coherence. The active sector means $F=|0\rangle$; this convention is distinct from its computational bit value.

**Wait and record.** In each round choose a phase advance $\theta>0$. The actual clock family $\mathcal D_C$, with density $\Lambda$, acts at extent $\theta/\log2$. Up to a common phase it sends
$$
v\longmapsto v_\theta=
\frac{\sqrt2e^{2i\theta}|00\rangle+e^{i\theta}|11\rangle}{\sqrt3},
\qquad w\longmapsto w.
$$
Here the state moves and the recording projections stay fixed. At the fixed plus event the active receiver vector has relative phase $e^{-i\theta}$. The cosine reading is unchanged by this reversal. The reading of $Y_{01}=i(|1\rangle\langle0|-|0\rangle\langle1|)$ changes from $(2\sqrt2/3)\sin\theta$ in Construction 3.2 to its negative here.

Use two writers from [4, Theorem 4.4] to record $2B_+-I_C$ and $2E_+-I_R$. Their controls commute, and their actual means are each $1/\sqrt2$ because their memories are still independently ready. On the active branch this gives
$$
v_\theta\longmapsto\sum_{b,e=\pm1}\alpha_{be}(\theta)s_{be}|b,e\rangle,
\quad s_{be}=|b_{01}\rangle_C|e_{01}\rangle_R,
\quad \alpha_{be}(\theta)=\frac{\sqrt2e^{2i\theta}+be\,e^{i\theta}}{2\sqrt3}.
$$
Here the pointer signs denote their $Z$ eigenvalues. The outside branch writes $(-,-)$. The active pair probabilities are
$$
p_{be}(\theta)=\tfrac14+\tfrac{\sqrt2}{6}be\cos\theta>0.
$$
**Recover the work state.** For each pair define $a_{be}=\langle s_{be},v\rangle=(\sqrt2+be)/(2\sqrt3)\in(0,1)$ and
$$
H_{be}=I-\frac{|s_{be}-v\rangle\langle s_{be}-v|}{1-a_{be}}.
$$
Since $\|s_{be}-v\|^2=2(1-a_{be})$, this is a Hermitian involution with $H_{be}s_{be}=v$. It fixes $w$ and commutes with $P$. If $\Pi_{be}$ are the latest pointer projections, the single controlled involution
$$
G=|1\rangle\langle1|_F\otimes I+
|0\rangle\langle0|_F\otimes\sum_{b,e}\Pi_{be}\otimes H_{be}
$$
therefore sends the active branch to $v\otimes\chi_\theta$, where
$\chi_\theta=\sum_{b,e}\alpha_{be}(\theta)|b,e\rangle$, and leaves the outside branch fixed. Its mean on the actual full unread state is
$$
\mu_\theta=\frac17+\frac67\sum_{b,e}p_{be}(\theta)a_{be}
=\frac{1+3s+2s\cos\theta}{7},\qquad s=\sqrt{2/3}.
$$
In particular $0<(1+s)/7\le\mu_\theta\le(1+5s)/7<1$. [3, Lemma 1.26] implements this one recovery act at
$\tau_G(\theta)=\pi/\log[(1+\mu_\theta)/(1-\mu_\theta)]$.
The $z$ terms do not enter the mean because the control is diagonal in $F$. No separately normalised branch supplies its generator.

**Retain the history.** For equal selected $\theta$ in all rounds, set
$$
A_N=|0\rangle_F\chi_\theta^{\otimes N},\qquad
O_N=|1\rangle_F|-,-\rangle^{\otimes N}.
$$
Linearity on the four logical matrix units and induction give the complete endpoint
$$
\Xi_N(z)=\tfrac67|v,A_N\rangle\langle v,A_N|
+\tfrac17|w,O_N\rangle\langle w,O_N|
+z|v,A_N\rangle\langle w,O_N|
+\overline z|w,O_N\rangle\langle v,A_N|.
$$
The orthogonal flags make its work marginal exactly $\Omega_0$, restoring $\Lambda$ and the next native clock slope. For an active history $h=(h_1,\ldots,h_N)$,
$$
\Pr(F=0,h)=\frac67\prod_{j=1}^Np_{h_j}(\theta),\qquad
\Pr(F=1,(-,-),\ldots,(-,-))=\frac17.
$$
All four active probabilities are positive, giving $4^N+1$ labels. One flag write and four acts per round give $1+4N$ acts. Both $G$ and its native logarithm commute with $P$ and every completed pointer. The other acts leave earlier memories untouched, so retention holds throughout. $\square$

The flag and each archive qubit use the writer of Theorem 2.6, with extent $\tau_W=\pi/\log(3+2\sqrt2)$. The standard tick $\theta=\pi$ gives $p_{be}=(3-2\sqrt2\,be)/12$ and total extent
$$
\tau_W+N\left[\frac\pi{\log2}+2\tau_W+\tau_G(\pi)\right].
$$
The sector correlates successive pairs, which are independent given that sector. Decoding all histories from the archive alone requires at least $4^N+1$ dimensions, hence $2N+1$ qubits for $N\ge1$. A decoder that reads $P$ and the $N$ pairs can ignore $F$.

**What does the flag restore?** To omit $F$ altogether, skip its write and use $G'=\sum_{b,e}\Pi_{be}\otimes H_{be}$. Each $H_{be}$ fixes $w$ and preserves the sectors, so the recovery mean is still $\mu_\theta$. The two archive vectors now have overlap $\langle-,-|\chi_\theta\rangle^N=\alpha_{--}(\theta)^N$. Tracing out the pairs gives $\Omega_{z\alpha_{--}(\theta)^N}$. Since $p_{--}>0$, this equals $\Omega_0$ at finite $N$ only for $z=0$. The clock density $\Lambda$ and the restriction to $\mathcal A$ of §3.2 still agree for every $z$.

With the flag, the original coherence survives in $\Xi_N(z)$. Reversing the word restores $\Omega_z$ while undoing the archive. The full spectrum and quantum entropy stay fixed. The pointer history has Shannon entropy $H_{\mathrm{bin}}(6/7)+(6/7)N H(p)$. The construction assumes the couplings, schedule and ready memories for a finite horizon. It gives no rule for choosing the schedule or renewing those memories indefinitely.

### 3.4 Decoding capacity and renewal of ready records

A retained history is an operational task: its past label must remain decodable from a stated accessible carrier. Let that complete carrier algebra be
$\mathcal A=\bigoplus_jM_{d_j}(\mathbb C)$, with own capacity $D=\operatorname{tr}_{\mathcal A}I=\sum_jd_j$. If work, a controller or correlations with another register assist the decoder, their joint accessible algebra belongs in this account. Inaccessible ambient multiplicities do not supply extra readable capacity.

**Theorem 3.4 (Finite history capacity).** For history priors $p_h$, conditional own densities $\sigma_h$ and any decoding POVM $\{E_h\}$ on $\mathcal A$, [2, Proposition 6.29] gives
$$
P_{\rm guess}=\sum_hp_h\operatorname{tr}_{\mathcal A}(\sigma_hE_h)
\le\sum_{j=1}^{\min(D,|H|)}p_{(j)}\le Dp_{\max},
$$
where $p_{(j)}$ are the priors in decreasing order. Perfect decoding requires at most $D$ positive-prior labels. If an actual $N$-symbol history law has every next-symbol probability, conditional on every positive prefix, at most $0<q<1$, decoding it with average error at most $0\le\delta<1$ requires
$$
D\ge(1-\delta)q^{-N}.
$$

*Justification.* The sharp capacity bound and the perfect-decoding condition are proved in [2, Proposition 6.29]. The chain rule gives $p_{\max}\le q^N$ even for dependent symbols, so $1-\delta\le Dq^N$. $\square$

Reproducing a marginal probability table is a different task. For example $E_h=p_hI$ samples that table on a trivial carrier but recovers an independently specified past label with success only $\sum_hp_h^2$. A positive history entropy alone is also insufficient for the exponential approximate-decoding bound: a decoder may ignore a sufficiently rare complicated component.

For the cycle of Construction 3.3, the $4^N$ active histories and one outside history require a stand-alone exact carrier of capacity at least $4^N+1$. Conditional on activity, the largest pair probability is $(3+2\sqrt2\,|\cos\theta|)/12$. Its uniform upper bound $q_*=(3+2\sqrt2)/12<1$ is attained at the standard tick. With active weight $6/7$, every complete decoder therefore obeys
$$
P_{\rm guess}\le\frac17+\frac67Dq_*^N.
$$
The outside success is bounded by one and the active effects use at most capacity $D$, proving this estimate even without a separate sector decoder. Total error $\delta<6/7$ consequently requires $D\ge(1-7\delta/6)q_*^{-N}$. A perfect separately retained sector flag reserves an additional outside block of capacity at least one. Work-assisted decoding must count work as part of $D$, and need not obey a bound that counts only a stand-alone archive.

**Proposition 3.5 (Pure reset and the complete rest register).** Suppose a unitary on full tensor factors $M,R$ sends an actual input $\rho_{MR}$ to a state whose $M$ marginal is a fixed pure ready state. Then
$$
U\rho_{MR}U^*=|0\rangle\langle0|_M\otimes\rho_R',\qquad
\operatorname{rank}\rho_R'=\operatorname{rank}\rho_{MR},\qquad
H(\rho_R')=H(\rho_{MR}).
$$
For independent input of ranks $m$ and $r_0$, this requires $\dim\mathcal H_R\ge mr_0$. In general the entropy change of the rest is exactly
$\Delta H(R)=H(M\mid R)_{\rm in}$.

*Proof.* The positive output has zero weight on $(I-|0\rangle\langle0|)\otimes I$; positivity removes that support and its cross blocks. The remaining block is the displayed product. Unitary invariance of rank and entropy gives the identities, and input ranks multiply in the independent case. Subtracting the initial rest entropy gives the conditional entropy formula. $\square$

The rest includes all retained records, controller, environment and catalysts. Independent mixed work cannot be reset to pure while a finite full-rank rest absorbs its rank without additional room. Correlations change the entropy charge: an entangled pure pair can be uncomputed to a pure product, reducing the rest entropy. No universal positive entropy or physical energy cost follows here. A common unitary also cannot reset every unknown input while returning the complete rest unchanged, since that would violate injectivity. These restrictions allow finite reuse, forgetting past symbols, export to a larger carrier and retention of a coarser statistic. They exclude indefinitely branching, decodable histories in one fixed finite complete carrier under the stated task.

### 3.5 An internal controller and its retention windows

**Proposition 3.6 (No new exact plateau under one finite native family).** In a finite complete stage, include every controller and record and let one fixed native family act uninterruptedly. A fixed observable cannot change its reading and then retain its new value on a nonempty open extent interval.

*Proof.* The acting family's own density is preserved by its native flow, so its actual supported logarithm $K$ remains fixed under recomputation. Write $K=\sum_a\lambda_aP_a$. Every fixed observable reading is a finite exponential sum
$$
f_E(t)=\sum_{a,b}e^{it(\lambda_a-\lambda_b)}
\operatorname{Tr}(P_a\rho_0P_bE).
$$
If $f_E$ is constant on an open interval, combine equal frequencies in $f_E-f_E(t_0)$ and differentiate at an interior point. The Vandermonde matrix for the distinct frequencies is invertible, so every coefficient vanishes. Thus the reading has that value at every extent, including the initial one. $\square$

This extends the fixed-generator obstruction of [4, Proposition 4.1] to a complete included finite controller. It does not cover changing families, moving conditioning effects or open-system limits. A constant marginal alone need not rule out information acquired in correlations; the tested fixed observable must actually distinguish the claimed writing. In Construction 3.3 the permanent flag gives such a witness: its zero-pointer probability changes from $1/2$ to $6/7$, and the switched continuation preserves the latter. One uninterrupted finite native family cannot reproduce that exact post-write plateau.

**Construction 3.7 (Native execution of a supplied finite programme).** Let $P_0=I,P_1,\ldots,P_{L-1}$ be supplied unitary prefixes on an $r$-dimensional data register, $L\ge2$. Choose an integer $b\ge2$. There is a fixed commutative native family acting jointly on data and controller, with controller dimension
$$
K_{\rm ctl}=\sum_{j=0}^{L-1}b^j=\frac{b^L-1}{b-1}.
$$
The sharp samples execute these prefixes for every input density. The complete dimension is $rK_{\rm ctl}$. A family acting on the controller alone would leave the unread data marginal unchanged by [4, Theorem 5.3]. At controller coordinate $s=t/\tau$, $\tau=2\pi/(L\log b)$, the joint family gives the reduced data state
$$
\rho_{\rm data}(s)=\sum_{k=0}^{L-1}q_k(s)P_k\rho P_k^*,\qquad
q_k(s)=\left|\frac1L\sum_{j=0}^{L-1}e^{2\pi ij(k-s)/L}\right|^2.
$$
If every good prefix has the same data output $\rho_*$, the trace distance to $\rho_*$ is at most the total bad-label mass. If the $B$ bad labels all have cyclic distance at least $a>1$ from $s$, this error is at most
$$
\min\left\{1,\frac{B}{4a^2},\frac1{2(a-1)}\right\}.
$$

*Construction and proof.* Embed the data isometrically in $L$ orthogonal controller positions by $U_k$, and put
$$
F_j=\frac1{\sqrt L}\sum_ke^{2\pi ijk/L}U_kP_k.
$$
These are orthogonal isometries. Add $b^j-1$ disjoint $r$-dimensional padding copies to each range and Fourier mix these $b^j$ copies, obtaining isometries $E_{ja}$ with $F_j=b^{-j/2}\sum_aE_{ja}$. The projections $E_{ja}E_{ja}^*$ form the minimal rooms of the acting commutative family; each has ambient rank $r$ and own trace one. On input $U_0\rho U_0^*$, every room in group $j$ has actual probability $1/(Lb^j)$, since $E_{ja}^*U_0=I/\sqrt{Lb^j}$. Its actual native logarithm is therefore
$$
-\log L\,I-\log b\sum_jj\Pi_j,
$$
where $\Pi_j=\sum_aE_{ja}E_{ja}^*$. These probabilities remain fixed along the native trajectory. Fourier inversion gives, up to a common phase, the complete isometry
$$
V(s)=\sum_ka_k(s)U_kP_k,\qquad
a_k(s)=\frac1L\sum_je^{2\pi ij(k-s)/L}.
$$
At integer $s=m$, $a_k(m)=\delta_{k,m\bmod L}$. Tracing the controller removes cross-position terms and proves the mixture formula, while the complete state $V(s)\rho V(s)^*$ retains all coherences.

Subtract $\rho_*$ from the mixture. Good terms vanish and each bad density differs from $\rho_*$ in trace norm by at most two, giving the trace-distance bound. The geometric sum yields
$$
q_k(s)=\frac{\sin^2(\pi s)}{L^2\sin^2[\pi(k-s)/L]},
$$
with the integer values supplied by continuity. At cyclic distance $d_k\in(0,L/2]$, $\sin(\pi d_k/L)\ge2d_k/L$, so $q_k\le1/(4d_k^2)$. Summing over the $B$ bad positions gives $B/(4a^2)$. Each radial interval $[a+j,a+j+1)$ contains at most two cyclic integer labels, and
$\sum_{j\ge0}(a+j)^{-2}\le\int_{a-1}^{\infty}x^{-2}dx$, giving the other bound. $\square$

For example, repeat one completed prefix at labels $5,\ldots,99$ of a length-100 programme. Throughout $40\le s\le60$, the five bad labels have distance at least 36, so the entire data state stays within $5/5184<10^{-3}$ of its completed output, with zero error at integer samples. With $b=2$ this particular controller has dimension $2^{100}-1$, and the complete stage has dimension $r(2^{100}-1)$. This is a finite existence and error construction, not an efficient elementary implementation. All padding is counted; omitting it makes the unrefined Fourier probabilities equal and the logarithm scalar.

The programme, its order, ready controller and coupling algebra remain supplied. Sharp endpoint execution does not reproduce the original switched trajectories between endpoints, and the interval estimate concerns unread one-time states rather than a continuously interacting monitor. At $s=L$ the whole construction returns to its initial state, undoing the archive. Thus execution, approximate finite retention, selection of the programme and indefinite renewal are separate claims.

Two separate finite obstructions constrain records. A reading under one finite fixed native family is analytic in extent: if constant on an open interval, it is constant everywhere. Adding a finite controller cannot make a newly changed fixed reading exactly permanent under that same family. Approximate windows over a declared finite horizon remain possible. Independently, a complete accessible algebra of own capacity $D$ can decode a label with probability at most the sum of the $D$ largest priors, hence at most $D p_{\max}$. Indefinitely branching, accurately retained histories require growing capacity under the stated probability bound. Neither result forbids finite recurrence, deliberate forgetting or transfer into a counted exterior memory.

## 4. Delayed delivery and the return law

Consider an initially unoccupied receiver. We ask when the absence of a direct link and the first perfect delivery force the entire receiving curve. The spectral argument comes first. Its realisation by the native equation requires checking the actual slopes.

### 4.1 A common receiving law for delayed delivery

**The delivery problem.** A bit must pass through at least one intermediate site. The receiver cannot inspect the route. We first ask what can be inferred from the shortest possible delivery extent alone. We then restore the local links and finally replace the shortest-extent condition by a requirement on intermediate records.

| Given | What follows | Where to check |
|---|---|---|
| An initial delay and equality in the extent bound | A common curve of receiving probabilities | Theorem 4.1 |
| A graph of local transfers | Its native realisation and the strengths forced at equality | Proposition 4.2 and Theorem 4.3 |
| Perfect active receipt and restrictions on intermediate occupation | A test using the growth of records, with no presumed optimum | Theorem 4.4 |

Consider a receiver that cannot be reached directly from the prepared state. Even if the internal routes are unknown, an exact constraint on the extent of delivery fixes a complete probability curve. We first give the argument for a fixed Hermitian generator. Proposition 4.2 constructs a class of simultaneous flows of the form in [3, Theorem 2.1] for which that hypothesis follows by recomputing every participating density.

**Theorem 4.1 (Delayed receipt and return).** Let $\psi$ be a unit vector on a finite stage in full matrix coordinates, $P$ an orthogonal receiving projection, and $H$ a fixed Hermitian generator with its expectation in $\psi$ subtracted. Write $U_t=\exp(itH)$, $\sigma=\|H\psi\|$ and $p(t)=\|PU_t\psi\|^2$. Suppose
$$
 P\psi=PH\psi=0,\qquad p(T)=1,\qquad T>0 .
$$
Then $\sigma T\ge\pi/\sqrt2$. At equality, for every real $t$,
$$
 p(t)=\sin^4\!\left(\frac{\pi t}{2T}\right),\qquad U_{2T}\psi=\psi .
$$
The delay condition is equivalent to $p(t)=o(t^2)$ at launch by expansion of the amplitude. At fixed $T$ the launch variance satisfies $\sigma^2\ge\pi^2/(2T^2)$. The displayed curve follows at equality. The optimisations in [3, Theorem 5.6] and [3, Theorem 5.7] concern native directions and word geometry.

*Proof.* Take the spectral probability of $z=TH$ in $\psi$. The delivered vector is orthogonal to both $\psi$ and $H\psi$. Taking the real part of the first inner product and imaginary part of the second gives
$$
  \mathbb E\cos z=0,\qquad \mathbb E(z\sin z)=0.
$$
For all real $z$,
$$
 z^2+2z\sin z\ \ge\ \frac{\pi^2}{2}(1-\cos z)
$$
with equality precisely at $0,\pm\pi$. On $(0,2\pi)$ the derivative of the ratio of the left side to $1-\cos z$ is
$$
 -\frac{\sin z\,[z^2-2(1-\cos z)]}{(1-\cos z)^2}.
$$
The bracket is strictly positive by the strict sine bound at $z/2$. The minimum occurs at $\pi$. For $z\ge2\pi$, $z^2-2z>\pi^2$ suffices. Use evenness and check zero directly. Taking expectations gives the bound.

Equality restricts the spectrum seen by $\psi$ to these three points. The cosine condition gives mass $1/2$ at zero, and centring gives mass $1/4$ at each of the other two. Consequently $H^3\psi=2\sigma^2H\psi$. The first four moments make
$$
 \psi,\qquad \phi=H\psi/\sigma,\qquad \chi=H^2\psi/\sigma^2-\psi
$$
orthonormal. On their span $H$ connects consecutive vectors with coefficient $\sigma$. Solving this three-dimensional equation, with $\theta=\pi t/(2T)$, gives
$$
 U_t\psi=\cos^2\theta\,\psi+i\sqrt2\sin\theta\cos\theta\,\phi-\sin^2\theta\,\chi .
$$
Perfect receipt forces $P\chi=\chi$, and $P$ annihilates the first two vectors. This proves both assertions. Restoring a scalar generator shift changes only the common phase. $\square$

For miss probability $\epsilon=1-p(T)$, the two spectral expectations used above have absolute values at most $\sqrt\epsilon$ and $\sigma T\sqrt\epsilon$, by projecting onto the missed space. Thus
$$
 (\sigma T)^2+2\sigma T\sqrt\epsilon\ge\tfrac{\pi^2}{2}(1-\sqrt\epsilon).
$$
There is also stability of the curve. Along any sequence with the same delay condition, $\epsilon\to0$ and $\sigma T\to\pi/\sqrt2$, the laws of $z$ are tight by their bounded second moments. Their first moments are uniformly integrable, so every weak limit satisfies centring and the two vanishing expectations. Lower semicontinuity of the second moment and the scalar bound force equality. The unique limit is the three-point law just obtained.

Indeed put $f(s)=\mathbb E e^{isz}$. Projection onto the delivered vector, allowing its missed part, and off the two launch directions gives
$$
 (|f(1-s)|-\sqrt\epsilon)_+^2\le p(sT)
 \le 1-|f(s)|^2-|f'(s)|^2/(\sigma T)^2 .
$$
The moment bounds give equicontinuity of $f,f'$ and uniform convergence on compact intervals to the limiting function $\cos^2(\pi s/2)$ and its derivative. Both bounds tend to $\sin^4(\pi s/2)$. This comparison allows the dimension and internal routes to vary.

### 4.2 Building the links from local interactions

Give a site a vacant state $V$, an active state $A_b$ and a held state $H_b$ for each bit $b=0,1$. The five symbols are orthogonal. A directed link $e$ has a real symmetric partial flip $D_e$ exchanging
$$
       |A_b,V\rangle\ \longleftrightarrow\ |H_b,A_b\rangle
$$
and vanishing on the other pairs. Spectators carry the identity. A handed-on bit remains readable at the sender, whose ability to initiate the same forward move has changed. The inverse removes one record. With one active site and the rest vacant every reachable assignment has one active site. This is a copying rule on orthogonal labels. Its linear extension preserves superpositions on the whole stage.

**Proposition 4.2 (Recomputed local realisation).** On a finite simple directed graph fix positive weights $w_e$. Three binary families per link in [3, Theorem 2.1] give the exact data motion
$$
  U_t=\exp(itG),\qquad G=\sum_e a_e D_e,\qquad a_e=w_e\log(2)/3
$$
from any diagonal data preparation, including an unread mixture. More generally this holds for data densities real within each occupation parity and purely imaginary between parities. The auxiliary preparation is a product of tracial three-level factors independent of the data. Each link uses one such factor at an endpoint. Incident links may share it.

*Proof.* Write $D=D_e$, $Q=D^2$ and $J_\pm=D\pm(I-Q)$. Since $D^3=D$, these are Hermitian involutions. On the three auxiliary sectors take the block diagonal operator with entries $(J_+,J_-,I)$ and its two cyclic shifts, each with weight $w_e/3$. Each is a nontrivial signed distinction. In every sector their sum is $I+2D$.

Let $B$ supply the sign $(-1)^{\text{number of occupied sites}}$. The stated density condition is $B\bar\rho B=\rho$. Since $BGB=-G$ and $G$ is real, the proposed evolution preserves this condition. Each $D_e$ has zero mean, as its only nonzero entries join opposite parities and are real. In product with the unchanged auxiliary factors each binary mean is therefore $1/3$. By [3, Lemma 1.26] the nonscalar part of a binary slope is the signed distinction times $\tfrac12\log((1+m)/(1-m))$ at mean $m$. The recomputed weighted sum gives $G$ up to a scalar in every sector. This verifies [3, Theorem 2.1] throughout the proposed motion, and the binary densities are faithful, giving uniqueness. $\square$

The product condition can matter even at fixed marginals. On one link start with equal probabilities of an enabled input and an idle basis input. In the uniform $3\times2$ table add $(\delta,0,-\delta)$ to the enabled column and subtract it from the idle column, with $0<\delta<1/6$. The idle input gives $(1,-1,1)$ on $(J_+,J_-,I)$ and the enabled input gives $(0,0,1)$. The three cyclic means are therefore $1/3-\delta$, $1/3-\delta$ and $1/3+2\delta$ in some order. On the enabled two-state block the slope multiplying $D$ in a sector uses the sum of the two logarithmic coefficients assigned to $J_\pm$ there. There are thus two distinct sector rates. Equal marginals alone do not justify the calibrated motion.

There is limited freedom even at minimum size. Consider equal-weight cyclic lists of signed reflections that are functions of $D$, requiring a sector sum $kI+hD$ with $k,h>0$. The sign sums at eigenvalues $1,0,-1$ are $k+h,k,k-h$, integers of the same parity. Thus $h\ge2$ and at least three terms are needed. At three the counts of minus signs are $0,1,2$. According to which row carries the idle minus sign the unordered list is
$$
          (I,J_+,J_-)\quad\text{or}\quad (2Q-I,J_+,J_+).
$$
Both give the same data motion. The minimum concerns this representation class.

On the specified endpoint factors, the least unital algebras needed to contain the partial flip in their tensor product can also be read off. Slicing by matrix entries on the opposite end extracts the sending units $|H_b\rangle\langle A_b|$ and the receiving units $|A_b\rangle\langle V|$, together with their adjoints. Their generated algebras have types $M_2\oplus M_2\oplus\mathbb C$ and $M_3\oplus\mathbb C$, respectively. At a site with both roles the units connect all five symbols and generate $M_5$. This is a statement about containing the operator. [3, Theorem 1.17] asks the different question of preserving state readings on a given pair.

### 4.3 Which links carry the fastest transfer?

**Theorem 4.3 (Which links act at the bound).** Start with one active bit at $S$ and all other sites vacant. Test whether a distinct receiver $R$ is active. Impose the delay condition of Theorem 4.1. Write $I_S$ for the nonempty set of outgoing neighbours of $S$, $a_i$ for their link strengths and $A^2=\sum_{i\in I_S}a_i^2$. Perfect delivery at $AT=\pi/\sqrt2$ holds exactly under the following conditions.

1. Each $i\in I_S$ sends to $R$ with strength $A$. Its only other possible outgoing neighbour is $S$.
2. For each $i\in I_S$, every outgoing neighbour of $R$ lies in $\{S,i\}$.

Other links are unrestricted where they never act on this orbit. With $W=\sum_e a_e$, every delayed perfect delivery satisfies $WT\ge\sqrt2\,\pi$. Equality holds exactly at the first perfect receipt on a graph of two equal links through one intermediate, up to names and isolated sites.

*Proof.* Call the initial vector $o$ and the first-transfer vectors $u_i$. Then $Go=\sum_i a_i u_i$, so $\sigma=A$ and delay excludes $S\to R$. In $G^2o-A^2o$ every outward two-step path $S,i,j$ to a new site has positive coefficient $a_i b_{ij}$, with $b_{ij}$ the second strength. At equality Theorem 4.1 puts that entire vector in the receiving space, so $j=R$. In $G^3o=2A^2Go$ the coefficient at $u_i$ gives
$$
                    A^2a_i+a_i b_{iR}^2=2A^2a_i ,
$$
with a missing link counted as zero. Forward motion from $R$ to a new vacant site would give a further positive coefficient where the right hand side vanishes. This proves necessity. Conversely let $v_i$ denote the final assignment through $i$. The three vectors $o,\sum_i a_i u_i/A,\sum_i a_i v_i/A$ form an invariant chain with equal strengths $A$. The solution of Theorem 4.1 gives perfect receipt.

At launch the outgoing strength at $S$ is at least $A$. At delivery every configuration has its unique active site at $R$. Only incident links can act there, so their total strength is at least $\|GU_To\|=A$ by conservation and the unit operator norms. The two sets of links are disjoint by delay. Hence $W\ge2A$. Equality in the product bound requires the sum of first strengths to equal their Euclidean norm, forcing one first neighbour. Its onward strength already exhausts the remaining budget. $\square$

For $\theta=At/\sqrt2$, let $p_S,p_R$ denote the two active probabilities. At equality in the launch bound,
$$
 \sqrt{p_S}+\sqrt{p_R}=1,\qquad
 p_i(\mathrm{held})=\frac{a_i^2}{A^2}p_R,\qquad
 p_i(\mathrm{occupied})=\frac{a_i^2}{A^2}(1-p_S).
$$
The location of the intermediate record may vary while the receiver law agrees. With one intermediate its occupation begins as $A^2t^2+O(t^4)$, while $p_R=A^4t^4/4+O(t^6)$. The second interaction acts as the first record forms. No completion pulse is used. The receiver recovers the bit at $T$, is vacant at $2T$ and receives the same bit at $3T$. Near $T$, $1-p_R\le A^2(t-T)^2$, by the sine bound. These are ensemble probabilities in intrinsic extent. The availability of another independent bit requires further data.

### 4.4 What intermediate records select

The next test uses occupation readings up to the delivery. It gives a way to recognise the same class independently of a variational principle.

**Theorem 4.4 (Accumulation of intermediate records).** Keep the graph, preparation, delay and perfect active receipt of Theorem 4.3, with no bound imposed on $T$. Count every site other than $S,R$ as an intermediate. Assume that every distinct pair of intermediates has joint occupation probability $o(t^6)$ at launch and that each intermediate has nondecreasing occupation probability on $[0,T]$. Then the two link conditions of Theorem 4.3 hold and $AT=\pi/\sqrt2$.

*Proof.* A simple outward path $S,i,j$ with two intermediates gives an amplitude of order two with both occupied. A simple path $S,i,R,j$ to a new intermediate $j$ gives one of order three. On that path $i$ still holds its record when $j$ becomes active. At the first nonzero order for a given assignment all contributions have positive coefficients and a common phase. The pair test excludes both paths. It still allows arbitrarily many alternative first neighbours. From $u_i$ the only remaining forward move is to $R$. From $v_i$ neither $S$ nor $i$ is vacant, and every forward move to a fresh site was just excluded. Reversing an operative edge only retraces one of these moves. Thus the only accessible configurations are $o,u_i,v_i$ of Theorem 4.3. Each first neighbour must send to $R$, since otherwise it would be occupied early and empty at perfect delivery.

Write the respective amplitudes as $x,iy_i,-z_i$, with $b_i>0$ the onward strengths and $x(0)=1$. All other initial amplitudes vanish. Then
$$
 x'=-\sum_i a_i y_i,\qquad y_i'=a_i x-b_i z_i,\qquad z_i'=b_i y_i .
$$
Site $i$ has occupation $y_i^2+z_i^2$ with derivative $2a_i x y_i$. These occupations sum to $1-x^2$, so $x^2$ is nonincreasing and ends at zero. Analyticity excludes an earlier zero followed by an interval of zeros. Hence $x>0$ before $T$, $y_i\ge0$ and $x'\le0$. Furthermore $y_i''=a_i x'-b_i^2y_i\le0$. With $y_i'(0)=a_i>0$ and $y_i(T)=0$, concavity gives strict positivity in the interior, hence $x'<0$ there.

For one intermediate put $u=y_i/a_i,\ v=z_i/a_i,\ b=b_i$. For $0<L\le T$ define
$$
 F_b(t;L)=u(t)\cos b(L-t)-v(t)\sin b(L-t).
$$
Direct differentiation gives
$$
 F_b'=x\cos b(L-t),\qquad [bF_b+x\sin b(L-t)]'=x'\sin b(L-t).
$$
If $bT\ge\pi$, use $L=\pi/b$. The bracket starts at zero and decreases strictly to $b u(L)\ge0$, a contradiction. Now take $L=T$. For $b>c$ the difference $F_b-F_c$ has strictly negative derivative in the interior since both cosine arguments lie in $(0,\pi)$. But the difference vanishes at both ends. All onward strengths therefore equal one value $B$. The generator norm on the evolving vector equals $A$ at launch and $B$ at receipt. Thus $A=B$. The first zero of $x$ in the solution of Theorem 4.1 occurs at $AT=\pi/\sqrt2$. $\square$

**Why a successful endpoint alone is insufficient.** Consider two intermediates and write $C=aa^\mathsf T+\operatorname{diag}(b_i^2)$, so $y''=-Cy,\ y'(0)=a$. In an orthogonal frame take $C=\operatorname{diag}(1,4)$, $a=(1/\sqrt2,1)^\mathsf T$. To obtain physical site coordinates diagonalise $C-aa^\mathsf T$. Its eigenvalues are $(7\pm\sqrt{33})/4>0$, and neither eigenvector is orthogonal to $a$. Choose signs so both transformed first strengths are positive. The resulting two routes give
$$
 x(t)=1-\tfrac12(1-\cos t)-\tfrac14(1-\cos 2t).
$$
At $T=\pi$ both $x$ and $y$ vanish. At $T/2$ one has $x=0,\ \|y\|^2=1/2$, so receipt has probability $1/2$ instead of $1/4$. This graph passes the joint occupation test. At least one individual occupation must decrease somewhere.

**Disturbance and calibration.** For one intermediate with strengths $a,b$, integration of $y''=-(a^2+b^2)y$ gives
$$
 p_R(t)=\left(\frac{2ab}{a^2+b^2}\right)^2
          \sin^4\!\left(\tfrac12 t\sqrt{a^2+b^2}\right).
$$
The best miss probability is $((a^2-b^2)/(a^2+b^2))^2$. Even with equal links, an intermediate observation can spoil renewal. At one instant let an apparatus mark occupation, with real overlap $g$ between its two normalised output states, leaving the two projected data components otherwise unchanged. Let their probabilities be $p,1-p$. Leave the apparatus untouched thereafter. On the reduced data the real dephasing preserves the parity condition in Proposition 4.2, so the same unitary propagates the two components after the mark. At $2T$ their amplitudes along the original vector are $p,1-p$ by unitarity. The data return probability is therefore
$$
                p^2+(1-p)^2+2g p(1-p).
$$
For a sharp mark of middle occupation at $T/2$, $p=3/4$ and this probability is $5/8$. Retaining evidence and leaving the subsequent motion intact are different requirements.

## 5. Where will a received distinction go next?

The receiving curve concerns the occupied event. The next question concerns motion after receipt. We need a test that can distinguish the two directions even when every local record agrees.

### 5.1 Exact receipt and the direction of motion

In Construction 3.7 the controller carries a prescribed list of prefixes. We now leave a fixed list of adjacent interactions continuously available. A record made by one interaction opens the next. There are two distinct questions at perfect receipt. Does the whole process return? Can information continue moving onwards even while the receiver already has a perfect reading?

**Proposition 5.1 (Reflection at a complete real state).** Write $J\rho=\bar\rho$ in a common orthonormal basis, as in [3, Theorem 1.3] and [2, Proposition 6.16]. Suppose conjugation preserves the weighted list of acting families in [3, Theorem 2.1], allowing permutations that preserve the weights. If $J\rho(T)=\rho(T)$, then
$$
                 \rho(T+s)=J\rho(T-s)
$$
on the common interval of existence. If the initial state is also real then $\rho(2T)=\rho(0)$ whenever defined.

*Proof.* Conjugation transports the restricted state and own trace density to those of the conjugate family. Real spectral calculus transports the logarithm, including its specified value on the kernel. The weighted generator therefore transforms by conjugation. Since $J$ reverses the sign of $i$, the reflected curve satisfies the same differential equation with the same complete state at $T$. Apply uniqueness in [3, Theorem 2.1]. $\square$

The condition concerns every factor, including any apparatus. For a fixed real generator and trace distance $d$, unitary invariance gives the more precise identity
$$
 d(\rho(T+s),J\rho(T-s))=d(\rho(T),J\rho(T)).
$$
The equality uses fixed unitary propagation. The reflection conclusion applies also to the state-dependent equation above.

**Construction 5.2 (A perfect local record with opposite onward currents).** Use Proposition 4.2 on the line $S\to M\to R\to F$ with positive effective strengths $a,b,c$. Prepare one active bit at $S$. Count either active or held status at $R$ as receipt. Theorem 4.3 instead asks whether the unique active site is $R$. The distinction matters as soon as an onward transfer is possible.

Suppress the fixed bit label. The reachable configurations in order are
$$
 (A,V,V,V),\quad (H,A,V,V),\quad (H,H,A,V),\quad (H,H,H,A).
$$

Figure VI.3 shows why a test confined to $R$ can certify receipt without determining how far the transfer has progressed.

![Four successive relay configurations. The third has an active bit at the receiver. The fourth has the same bit held there while the last site is active.](figures/relay.png)

*Figure VI.3. Each arrow represents the reversible transfer on one link of the relay. An active symbol $A$ moves to a vacant site $V$ and leaves a held copy $H$. Both right-hand configurations count as receipt at $R$. Only the last counts as occupation at $F$.*

The two directions of the pair rule show directly that no other configuration couples to this span. Write the amplitudes as $(x,iy,-z,-iw)$, with real coordinates. Then
$$
 x'=-ay,\qquad y'=ax-bz,\qquad z'=by-cw,\qquad w'=cz .
$$
Take $a^2=35/3,\ b^2=256/21,\ c^2=15/7$. With $u=\cos t$, $v=\sin t$ the solution is
$$
 \begin{aligned}
 x&=u(8u^2-5)^2/9,\\
 ay&=v(320u^4-240u^2+25)/9,\\
 abz&=160(-16u^5+20u^3-4u)/27,\\
 abcw&=640v(1-u^2)(1+4u^2)/63 .
 \end{aligned}
$$
Substitution gives all four equations and the initial vector $(1,0,0,0)$. At $T=\arccos\sqrt{5/8}$,
$$
 x=y=0,\qquad z^2=25/32,\qquad w^2=7/32,\qquad (w^2)'=2czw=5\sqrt{15}/16 .
$$
In Figure VI.4, at $\pi-T$ the same probabilities occur with the opposite derivative. The two supported assignments differ at both $R$ and $F$. Hence every single-site density and even the joint distribution of all the form labels agree at the two extents. At $2T$ the original assignment has probability $81/256$, and the complete density returns at $\pi$. The pair retains the sign of the current at perfect local receipt.

![The curve for the last site passes through the same probability on an increasing and a decreasing segment.](figures/current.png)

*Figure VI.4. At $T$ and $\pi-T$ the last site has probability $7/32$. The tangent changes sign. The two peaks at $\pi/3$ and $2\pi/3$ have height $4/7$. The curve follows the exact solution in Construction 5.2.*

The first hit is about $1.34\%$ above the lower bound in Theorem 4.1 at the same launch variance. In fact one can approach that bound while keeping positive onward current. For integer $n\ge4$ take a root of
$$
 n\tan(nT)=\tan T,\qquad \pi/n<T<1.4\pi/n .
$$
The two sides cross by continuity at these endpoints. Set
$$
 p=\frac{-\cos(nT)}{\cos T-\cos(nT)},\quad
 a^2=p+(1-p)n^2,\quad c^2=n^2/a^2,\quad b^2=1+n^2-a^2-c^2 .
$$
Here $0<p<1$ and $a^2b^2=(a^2-1)(n^2-a^2)>0$. The characteristic polynomial of the line generator is $(s^2-1)(s^2-n^2)$. Parity gives equal launch masses at opposite eigenvalues. The second moment $a^2$ fixes $x(t)=p\cos t+(1-p)\cos(nt)$. Thus $x(T)=x'(T)=0$ and
$$
 abz(T)=x''(T)=p(n^2-1)\cos T,\qquad
 abcw(T)=-x'''(T)=p(n^2-1)\sin T .
$$
Both are positive. As $n$ increases, $nT\to\pi$, $p\to1/2$ and $aT\to\pi/\sqrt2$. Also $w(T)/z(T)=\tan T/c\to0$. The limit supplies no fixed positive lower bound on the onward transfer.

### 5.2 What an internal reading determines after receipt

What extra information distinguishes the two continuations in Construction 5.2? Let $P_F$ test occupation of the last site and $D_{RF}$ be its incident partial flip. Write $q$ for the probability of $P_F$ and $j$ for its derivative with respect to intrinsic extent. [3, Theorem 2.1] and Proposition 4.2 give the joint current observable $ic[P_F,D_{RF}]$, since the other links commute with $P_F$. The partial flip belongs to the algebra of the acting tests by the sector sum in Proposition 4.2. Access to the joint algebra is an explicit reading condition.

**Theorem 5.3 (Information sufficient for every later occupation probability).** Fix the three strengths, the bit and the calibrated continuation of Construction 5.2. At a slice with certain receipt at $R$, allow any data density supported on the last two configurations of that line and satisfying the parity condition of Proposition 4.2. Let $O$ be a reading of the admitted preparations. A decoder of the entire subsequent unmonitored occupation probability curve of $F$, including the present, exists on the represented values of $O$ if and only if $O$ determines both $q$ and $j$.

*Proof.* In the ordered last two configurations the input density, occupation and normalised current are
$$
 \rho_*=\begin{pmatrix}1-q&-ih\\ ih&q\end{pmatrix},
 \quad P_*=\begin{pmatrix}0&0\\0&1\end{pmatrix},
 \quad Y=i[P_*,D_*]=\begin{pmatrix}0&-i\\i&0\end{pmatrix},
$$
where $D_*$ exchanges the two configurations and $h^2\le q(1-q)$. Thus $j=2ch$. The signed distinction $Y$ has positive outcome probability $1/2+h$. One may extend it as the identity off the pair subspace. The data required are probabilities of two fixed tests, which need not commute.

Use the full four-state propagator $U_s$. Its last row on the last two input columns has entries $i v_s,u_s$, real $v_s,u_s$ by parity. The two-dimensional input sector can leak back into earlier configurations, so these entries need not form a unit vector. The pulled-back occupation gives
$$
             q(s)=v_s^2(1-q)+u_s^2q+2u_sv_s h .
$$
Here $u_0=1,\ v_0=0,\ v'_0=c>0$. The pair $(q,h)$ therefore suffices. Conversely equality of curves gives equality at zero and of the right derivatives there. Equivalently use any positive $s$ with $u_sv_s\ne0$ after identifying $q$. Thus two admitted histories give the same curve precisely when both readings $q$ and $j=2ch$ agree. Applying the fibre criterion for equal reports ([1, Theorem 2.3]) gives the claimed equivalence. $\square$

**An earlier occupation can replace the joint reading.** At a known lag $d>0$ on the same uninterrupted motion, $u_{-d}=u_d$ and $v_{-d}=-v_d$. Consequently
$$
 \begin{aligned}
 q(d)&=2\{v_d^2(1-q)+u_d^2q\}-q(-d),\\
 h&=\frac{v_d^2(1-q)+u_d^2q-q(-d)}{2u_dv_d}\qquad (u_dv_d\ne0).
 \end{aligned}
$$
Arbitrarily short positive lags work in exact arithmetic. At a zero of the product the second reading loses all dependence on $h$. If the earlier probability alone has absolute error at most $\eta$, the resulting error in $h$ is at most $\eta/(2|u_dv_d|)$. Short lags can be poorly conditioned.

These are probabilities from equally prepared trials. They do not authorise treating a sequence of measurements on one specimen as unmonitored evolution. A stored mark may change that evolution as in the example following Theorem 4.4. Likewise, even at perfect receipt, $q$ and $j$ alone do not specify a changed coupling. Starting in the penultimate configuration gives $q=j=0$ but $q(s)=c^2s^2+O(s^4)$, which separates different last strengths.

At the two comparison extents of Construction 5.2 the pair vectors, up to phase, are $z|A,V\rangle\pm iw|H,A\rangle$ with $z,w>0$. Their overlap magnitude is $9/16$, so the trace distance is $5\sqrt7/16$. The sign is statistically distinguishable on the pair, with no perfect single-trial determination. The bit itself is certain at $R$ on the fixed projection merging its two statuses. Whether a reference density alone supplies that bit projection on the boundary of [3, Definition 1.13] is a separate test.

**A return test can replace the known strengths.** The calibration in Theorem 5.3 admits an operational form. Prepare the terminal configuration alone in a separate trial, with the same continuation, and write $B(s)$ for its probability of return. This is an entire reference curve. One can leave the internal strengths undetermined.

The argument works for any finite real symmetric generator $G$ coupling only opposite parts of a bipartition. Use a single terminal basis vector $f$ with just one neighbour $r$, so $Gf=cr$, $c>0$. Read $|f\rangle\langle f|$ and admit the same input block on $r,f$ as in Theorem 5.3. Write the terminal row in these columns as $iv_s,u_s$. The exponential series gives the same parities as before. Differentiation in the terminal column gives
$$
 u'_s=-cv_s,\qquad B(s)=u_s^2,\qquad
 \kappa=-B''(0)/2=c^2,
$$
since $u_0=1,\ v_0=0,\ v'_0=c$. Thus the single reference determines the other squared amplitude,
$$
 A(s)=v_s^2=
 \begin{cases}
 B'(s)^2/(4\kappa B(s)),& B(s)>0,\\
 B''(s)/(2\kappa),& B(s)=0 .
 \end{cases}
$$
The second line follows by differentiating the square twice at a zero of $u_s$. Set $M(s)=(1-q)A(s)+qB(s)$. As $B'(s)=-2cu_sv_s$, the occupation is $M(s)-hB'(s)/c$. Hence for any $d>0$ with $B'(d)\ne0$,
$$
 q(s)=M(s)+\frac{B'(s)}{B'(d)}\{M(d)-q(-d)\}.
$$
All such continuations sharing $B,q,q(-d)$ predict the same curve. A common rescaling of the extent unit cancels from the formula. Matched extents and the ability to prepare the reference remain necessary inputs to this test. Estimating derivatives from noisy data is a further problem.

**A finite comparison.** For a prediction just at $d$, prepare $r$ and $f$ separately and read the terminal probabilities $A(d)$ and $B(d)$. Then $q(d)=2M(d)-q(-d)$ requires neither derivatives nor a nonzero slope. This identity uses only the row parities and still holds with several neighbours. If all four input probabilities are estimated within $\eta$ by values in $[0,1]$, the forecast error is at most $5\eta$. Indeed, varying the two references changes their convex combination by at most $\eta$, varying its weight by at most another $\eta$, and the earlier observation contributes at most $\eta$.

**Why the single neighbour matters.** Give $f$ two neighbours $r,z$ with strengths $k,\sqrt{1-k^2}$, and no further edges. Only the unit combination $kr+\sqrt{1-k^2}z$ couples to $f$. Thus $B(s)=\cos^2s$ for every $k$, while $v_s=k\sin s$ on column $r$. With $q=1/2$ and $d=\pi/4$, take
$$
 (k,h)=(1/2,0)\quad\text{or}\quad(3/4,5/48).
$$
Both give $q(-d)=5/16$, but $q(d)$ is $5/16$ and $15/32$, respectively. Even the whole terminal return curve can then miss a distinction needed for prediction.

**From pair readings to clock reports.** In Theorem 5.3 the pair supplies a population and a coherence. To use them for a later prediction one also needs an extent. Suppose the only label available is a clock report shared by trials of different lengths. Which part of the response can still be recovered?

| Available data | Test to perform | Result |
|---|---|---|
| A stationary label and two signal preparations | Eliminate the unknown writing angle using the same response on both trials | Theorem 5.4 |
| Several reports with overlapping phase ranges | Check whether a target reading is determined by the observed ones | Theorem 5.5 |
| Two measured moments | Test whether the phase variable is sharp enough for the proposed forecast | Theorem 5.6 |
| A pointer at a supplied observation opportunity | Distinguish a completed write from one still in progress | Proposition 5.7 |

Proposition 6.1 will ask how a participant recognises a handover from a sequence of discrete changes.

### 5.3 Calibration by a stationary label

The comparison in Theorem 5.3 uses matched extents. We can ask a different question when participants have only clock reports. Can the response associated with one report be predicted from responses associated with others? A report can cover a distribution of extents and interaction orders. We first derive a calibration for this problem. The next clock example then distinguishes predicting an untested report from forecasting a later reading.

Use the input configurations $r,f$ of Theorem 5.3. On this pair take the signal preparation
$$
 \rho(q,h)=\begin{pmatrix}1-q&-ih\\ih&q\end{pmatrix},
 \qquad 0\le q\le1,\qquad h^2\le q(1-q).
$$
For each clock report $j$, let $C_j$ and $N_j$ be the effects pulled back to the input pair for the report alone and for the report together with terminal success, respectively. Thus $0\le N_j\le C_j$. Use the actual instrument as in Proposition 2.5. Hidden alternatives may be averaged in these two unnormalised effects.

**The common action required.** Assume the same linear response on the input sector for signal and calibration trials, including its extension by the identity on an idle label. This holds for a common fixed propagator with fixed readings. It also holds for the contacts of Proposition 4.2 here. The signal has the specified parity, the calibration has diagonal data marginal, and an idle label does not enter the means. After each contact parity is preserved. Recomputing every slope therefore gives the same data unitary on both preparations, also when the data are correlated with the label. An arbitrary word of these acts is allowed. The distribution of words and observation procedures must agree between the two trial classes. General native actions on unread mixtures need not satisfy this common action hypothesis.

A terminal preparation alone can lose information about a word. Number four consecutive configurations from 1 to 4 and take $r=3,f=4$. Let $X$ turn the $2,3$ link through $\pi/4$, and $W,Y$ turn the $1,2$ and $3,4$ links through $\pi/2$. In chronological order compare
$$
                  X,W,X,Y \qquad\text{and}\qquad X,X,W,Y .
$$
Both take $f$ to $ir$. From $r$ the amplitude remaining at $r$ just before $Y$ is $1/2$ or zero, respectively. Thus the terminal probabilities are $1/4$ and zero. Transposition reverses the word. The symmetry of each individual link does not imply symmetry of the product.

**Theorem 5.4 (Calibration without a measured writing angle).** Prepare a two-level label $L$ in addition to the data. In the calibration trials use the density $\rho(p,g)$ on $|r,0\rangle,|f,1\rangle$, with $0<p<1$ and a common nonzero $g$. Leave $L$ idle during the continuation. For each effect $E=C_j,N_j$ obtain the numbers
$$
 a_E=\frac{\Pr(E,L=0)}{1-p},\qquad
 b_E=\frac{\Pr(E,L=1)}{p},\qquad
 d_E=\Pr(E,X_L=+1)-\Pr(E,X_L=-1),
$$
where $X_L$ exchanges the two label states and $p=\Pr(L=1)$. These are ensemble readings in the calibration trials. Put
$$
 W_E(q,z)=a_E+(b_E-a_E)q+d_Ez .
$$
All signal weights equal $W_E(q,z)$ for the same $q,z$. Each observed conditional signal probability $y_j$ at positive clock weight supplies the linear equation
$$
 \begin{split}
 \big[(b_{N_j}-a_{N_j})-y_j(b_{C_j}-a_{C_j})\big]q
  +(d_{N_j}-y_jd_{C_j})z
   =y_ja_{C_j}-a_{N_j}.
 \end{split}
$$
Two independent equations determine the conditional probability at every calibrated report $k$ of positive signal weight as $W_{N_k}/W_{C_k}$. No signal reading at the test report is used to form that forecast.

*Proof.* Write an effect on the input pair as
$$
 E=\begin{pmatrix}a&x-ik/2\\x+ik/2&b\end{pmatrix}.
$$
Its signal expectation is $(1-q)a+qb+hk$. On the two labelled inputs the compression of $E\otimes P$ has entries $E_{ij}P_{ij}$. Testing the two label levels gives $(1-p)a,pb$. Testing $X_L$ gives $gk$. Thus $a_E=a,\ b_E=b,\ d_E=gk$, and $z=h/g$ works simultaneously. Cross multiplication gives the displayed equations. Invert the two by their nonzero determinant and divide only at a positive clock weight. This is factorisation on the represented data in the sense of the recovery criterion. The physical values of $g$ and $h$ need not be individually identified. $\square$

**Preparing and reading the label.** In the relay the last two configurations differ only at the last pair. Couple the partial flip there to a flip of the label, exchanging $|r,0\rangle$ and $|f,1\rangle$. The Proposition 4.2 construction from the first input gives $\cos\theta\,|r,0\rangle+i\sin\theta\,|f,1\rangle$. Thus $p=\sin^2\theta,\ g=\sin\theta\cos\theta$. The angle can be unknown. A mixture of preparation angles independent of the continuation gives the averaged $p,g$. Cancellation of $g$ to zero destroys the contrast. A nonzero determinant in Theorem 5.4 certifies nonzero contrast under the stated model.

The two label tests are incompatible. Supply a selector and access to the following commutative algebra on selector and label. In one sector of an independent uniform three-level factor read the two label levels. In the other two sectors read the two signs of $X_L$. Report the sector group and result, then normalise by the known group weights. The four joint projections are orthogonal. An auxiliary from Proposition 4.2 can serve as selector if it remains in product at the end of the motion.

Access to both bases requires the stated coupling. At $p=1/2$ the selector and label alone have density $I_6/6$, whose spectral algebra cannot resolve the four projections. Reading label populations alone loses $d_E$. The reader also needs the clock and terminal records. For noncommuting source queries the projections read the output registers of the instrument.

**A test of the calibration.** If $q$ is already known and the clock is independent of the input, normalise the terminal effect within each report. Put $M_j=(1-q)a_j+qb_j$. Then
$$
              d_i(y_j-M_j)=d_j(y_i-M_i).
$$
Only the ratio of the two contrasts enters. For $d_i\ne0$ this predicts an untested report even at unequal or unresolved extents. Near zero contrast or a small determinant, exact identifiability can coexist with poor numerical conditioning. A change of calibration from one report to another can violate the identity.

### 5.4 Testing the phase resolution of a clock

Use the equal-link three-site relay of Theorem 4.3 as a clock, and let its two strengths be $\sqrt2\,\omega$, with $\omega>0$. Read the position of its active symbol. This is a fixed three-outcome test in the commutative occupation algebra. By Theorem 4.1 the probabilities at extent $t$ are
$$
 x=\omega t,\qquad u=\sin^2x,\qquad
 S=(1-u)^2,\quad M=2u(1-u),\quad R=u^2 .
$$
These are also the probabilities for zero, one and two advances of two independent equal one-link relays. A single click does not specify $x$.

**Theorem 5.5 (Prediction from overlapping clock reports).** Run the clock and a one-link signal simultaneously on disjoint factors in product, using Proposition 4.2. Write $\nu>0$ for the signal strength. Pool an arbitrary finite distribution of common observation extents containing at least two distinct values, with
$$
             0<\omega t<\pi/2,\qquad
             2\nu(t_{\max}-t_{\min})<\pi .
$$
Use this same sampling law for the stationary-label trials of Theorem 5.4. Any two of the three active-position reports give independent equations in Theorem 5.4. Consequently the two conditional signal probabilities determine the third, given the calibration readings. Neither the extents nor their probabilities nor the two strengths enter the decoder.

*Proof.* For phase $\phi=2\nu t$ the one-link terminal row is $i\sin(\phi/2),\cos(\phi/2)$. The terminal signal is
$$
 y(t)=\tfrac12+(q-\tfrac12)\cos\phi+h\sin\phi .
$$
At fixed $t$ conditioning on the clock leaves this law unchanged. After pooling, each report weights it differently. For report $U$ put $a_i=\mu_i U(t_i)$, where $\mu_i>0$ is the sampling probability. Its two coefficients in Theorem 5.4, after division by the clock weight, are the normalised sums of $\cos\phi_i$ and $g\sin\phi_i$ with weights $a_i$.

Take $U,V$ in the order $S,M,R$, and $b_i=\mu_i V(t_i)$. For $t_i<t_j$ one has $a_i b_j>a_j b_i$, since the ratios $M/S=2u/(1-u)$ and $R/M=u/[2(1-u)]$ increase strictly. Before the positive normalisations and the common nonzero factor $g$, the determinant equals
$$
 \sum_{t_i<t_j}(a_i b_j-a_j b_i)\sin(\phi_j-\phi_i)>0 .
$$
This follows by expanding the two products and pairing opposite terms. The width condition makes every displayed sine positive. $\square$

For example let $\nu=\omega$ and let $u=1/10,1/2,9/10$ have equal probabilities on the first sweep. All three reports are possible at every sampled phase. With $g=3/10$ the calibrated conditional terminal coefficients and two signal readings are

| Report | $a$ | $b$ | $d$ | Signal reading used |
|---|---|---|---|---|
| $S$ | $43/214$ | $171/214$ | $(3/10)(371/535)$ | $1121/2140$ |
| $M$ | $1/2$ | $1/2$ | $(3/10)(179/215)$ | $609/860$ |
| $R$ | $171/214$ | $43/214$ | $(3/10)(371/535)$ | Withheld |

The first two give $q=1/4,\ z=5/6$. The predicted conditional reading at $R$ is $1761/2140$. This predicts a class of records. The three classes overlap in extent. They cannot be treated as three successive instants on one specimen.

**Theorem 5.6 (A sharp phase test and a later forecast).** For a distribution of extents on the closed first sweep let $s,m,r$ be the three observed clock probabilities. Then
$$
 \bar u=m/2+r,\qquad
 r-\bar u^2=sr-m^2/4=\operatorname{Var}(u).
$$
Thus the clock certifies a common phase in the ensemble exactly when $4sr=m^2$. In this case $x=\arcsin\sqrt{\bar u}$. Three outcomes suffice. Two cannot certify sharpness at all phases using only the outcome probabilities of a fixed continuous clock reading.

Consider equivalent uninterrupted signal preparations at sharp clock phases spaced by a common increment. For a one-link signal put $Y_n=2y_n-1$. If $Y_1\ne0$, the next probability is determined by
$$
           Y_3=\frac{(Y_0+Y_2)Y_2}{Y_1}-Y_1,\qquad
           y_3=(1+Y_3)/2 .
$$
More generally, for any fixed finite Hermitian signal generator with at most $D$ distinct eigenvalues, the first $2[D(D-1)+1]$ probabilities of a fixed test determine every later probability on that grid within the certified sweep. The comparison need not supply the generator entries or the ratio of signal and clock rates.

*Proof.* The first two moments follow by averaging $M/2+R=u$ and $R=u^2$. Zero variance forces common $u$ almost surely, and $u$ is injective on the stated interval. A nonconstant continuous binary probability takes a value strictly between two others. A nontrivial mixture of the two reproduces that value. A constant probability cannot certify sharpness either.

Equal increments in $x$ give equal increments $d$ in the signal phase $\phi$. The addition formulas give $Y_{n+2}+Y_n=2\cos d\,Y_{n+1}$. Eliminate $\cos d$ between two successive equations. The identity before division remains valid at a zero, but the three-sample formula then need not determine the next reading.

For the general case, spectral expansion on the grid gives $y_n=\sum_{j=1}^k c_j z_j^n$ with $k\le K=D(D-1)+1$. There is one constant and at most one frequency per ordered pair of distinct eigenvalues. Two proposed sequences differ by at most $2K$ terms. A sum of $l$ terms vanishing at the first $l$ indices vanishes thereafter. Indeed subtract $z_1$ times the sum from its forward shift. This removes one term and leaves $l-1$ initial zeros. Induction and the original initial zero give the result. Coincident phases and zero coefficients are harmless.

For a decoder solve $y_{n+K}=\sum_{j=0}^{K-1}b_jy_{n+j}$ at $n=0,\ldots,K-1$. A solution exists by using a monic polynomial of degree $K$ vanishing on the frequencies. For any solution the residual is itself a sum of at most $K$ such terms with $K$ zeros. Thus every solution gives the same continuation. $\square$

In Construction 5.2 the frequencies of the generator are $\pm1,\pm5$. The positive gaps are $2,4,6,10$, so 18 probabilities suffice even with an unknown common conversion to clock phase. Prediction is confined to the grid. Fitting frequencies between samples, extrapolation with noisy probabilities and the physical supply of repeated preparations are separate questions.

The first sweep is a genuine restriction. The same clock readings occur at $x$ and $\pi-x$, while for $\nu=\omega$ a signal with $q=1/2,\ h\ne0$ has opposite deviations from $1/2$ there. The variance test certifies sharpness of $u$ even beyond the sweep, but cannot count turns or select a direction. It can check the phase of an observation once made. It does not initiate sampling at a desired phase.

### 5.5 Registration without a prescribed writing duration

A sharp clock phase in Theorem 5.6 refers to probabilities. To acquire the underlying outcomes one must still couple a record. We can remove the need to stop that coupling at one precisely calibrated duration.

**Proposition 5.7 (A readable completion flag).** At a supplied observation opportunity let $P_j$ be a fixed finite projective partition of the available record algebra. For the preceding tests this can include the clock position, the selected label reading and the terminal event. Prepare a pointer at level $0$ (blank) with a distinct level for each outcome $j$. Give the reader access to the commutative algebra generated by these level projections. There is a simultaneous triple of binary native families such that, at effective writing angle $\theta$,
$$
 \Pr(\text{blank})=\cos^2\theta,\qquad
 \Pr(\text{record }j)=\sin^2\theta\,\operatorname{tr}(\rho P_j).
$$
Thus conditional on a nonblank pointer the exact law is obtained at any angle with nonzero success. This remains true for random durations independent of the measured data with positive mean success. The unread data become
$$
         (1-\sigma)\rho+\sigma\sum_jP_j\rho P_j,
         \qquad \sigma=\sin^2\theta .
$$

*Proof.* During the write let only the recording interaction act on these data. Set
$$
 D=\sum_j P_j\otimes(|0\rangle\langle j|+|j\rangle\langle0|).
$$
In the blank and filled slots $D$ sends $(x,(y_j))$ to $(\sum_jP_jy_j,(P_jx))$. Its square sends them to $(x,(P_jy_j))$, so $D^3=D$. Apply the cyclic completions of Proposition 4.2 on a fresh independent tracial three-level factor. The initial mean of $D$ is zero by blank support. It remains zero under the proposed exponential of $D$, so the recomputed binary means remain $1/3$. Their sector sum gives that exponential up to a scalar phase, with the same rate as in Proposition 4.2. On the blank input it gives
$$
 \cos\theta\,x\otimes|0\rangle+
 i\sin\theta\sum_j P_jx\otimes|j\rangle .
$$
Taking pointer probabilities and tracing out the pointer prove the formulas by linearity. Division by the common success weight preserves the normalised conditional laws. $\square$

**Which pointer reading is available?** The level projections are supplied by the choice of reader. On the full pointer factor the spectral algebra $\operatorname{alg}(I,\rho_{\rm pointer})$ of [3, Definition 1.13] can give less information. At $\theta=\pi/2$ two equally likely outcomes give pointer density $\operatorname{diag}(0,1/2,1/2)$. Its spectral levels distinguish blank from filled but merge the two reports. At $\theta=\pi/4$ a certain outcome $j$ gives the pure pointer state $(|0\rangle+i|j\rangle)/\sqrt2$. Even the blank projection then fails to commute with the pointer density.

Leaving the writer active can erase a successful record. Retention requires separation or protection. Selection by nonblank outcomes can bias a comparison if the writing duration depends on the record.

This is an intervention at a specified opportunity. The writer does not supply the switch into record acquisition. Recording only a disjoint reference need not disturb the unread signal under its separate flow. Applying the instrument to the signal itself can change its continuation. For instance start at $q=h=1/2$, mark the two populations, then resume the one-link motion through angle $\pi/4$. The off-diagonal entry has been multiplied by $1-\sigma$, and the terminal probability is $1-\sigma/2$ instead of one. This is why the later forecast in Theorem 5.6 uses distinct trials.

## 6. Recognising and testing a handover

In a sequence of contacts the participant may have no counter. Recognition must then be a function of the signals available in the sequence. We compare this requirement with the freedom to choose instants at which a probability will be queried.

### 6.1 Recognising a handover without counting contacts

A and D now have to recognise a handover from their own changing forms. Compare the precise information supplied to these observers with Theorem 6.2. There a reader chooses when to query a probability. Here a participant must recognise when to act without being told a contact count. The example separates recognition, the transferred bit and execution of the transfer.

Use six ternary forms $(e,a,b,c,d,h)$, initially $(0,1,0,0,2,1)$. A contact with donor $i$ and target $j$ replaces $x_j$ by $-x_i-x_j$ modulo three. In block $n$, starting at zero, choose either donor word
$$
     W_0=\mathtt{eadece},\qquad W_1=\mathtt{eadcec}
$$
to write six times on $h$. Number these taps 1 through 6. Then use the adjacent pair at positions $n\bmod7$ and $n\bmod7+1$ in $\mathtt{eabcdbae}$, numbered from zero. Choices are arbitrary and unreported. A handover is due immediately before tap $5+w$ of word $W_w$ in blocks $n\equiv10\pmod{28}$. This defines the scoring question. The observers receive no block, tap or word label.

**Proposition 6.1 (Two independent local decisions).** Give observers A and D the respective current views $(e,a,h)$ and $(c,d,h)$, shared access to $h$ and a memory updated on each change of their own view. An unchanged view gives no input. The exact minimum numbers of retained memory states for deterministic pre-contact decisions are four for A and three for D, with the current view available separately.

*Proof.* Initialise both memories to zero. The guard for A is $e\ne0,\ a=0$, and the guard for D is $c=-d\ne0$. Each signals exactly when its own guard holds, $h=0$ and its own memory is 1. Except for the following changes the memory stays fixed.

When A's guard holds before a change, the pair $(eh,eh')$, using the old $e$ twice, acts on its memory by the following permutations in cycle notation.
$$
 \begin{array}{c|cccc}
 (eh,eh')&(0,1)&(0,2)&(1,0)&(1,2)\\ \hline
 \text{permutation}&(0\ 1)&(0\ 1\ 2\ 3)&(0\ 2\ 3)&(1\ 2).
 \end{array}
$$
On leaving D's guard exchange 0 and 2. While that guard persists, exchange 0 and 1 on a departure of $h$ from zero.

For reproducibility, the joint memories at block entrance, in A,D order, are as follows. All indices are modulo 28.
$$
 \begin{array}{c|ccccc}
 n&9&11,13&12&14&15,\ldots,23\\ \hline
 (m_A,m_D)&(1,0)&(0,2)&(3,2)&(2,2)&(0,2)
 \end{array}
$$
All omitted entries are $(0,0)$. To check the finite induction, start from the displayed seed. For each $n=0,\ldots,55$, take two copies of the entrance forms and memory pair. For each word, evaluate the guard, zero and memory tests before each substitution, then update using the old and new views. Include the seventh contact. Both copies give the next table entry and the same exit forms. The tests agree throughout, giving exactly the indicated handovers. On each handover the contact is $ch$, the new $h$ equals $e=d\ne0$, and both memories clear. After 56 blocks the forms return to the seed. Agreement at the common entrances proves sufficiency for every sequence of choices.

For necessity use $W_0$ in blocks 9 and 10. Starting before tap 4 of block 9, A sees the view $(2,0,0)$ four times after silent repetitions are deleted. The same excursion through $(2,0,1)$ occurs between each pair of visits. Only the fourth visit signals. Equal memories at two visits would repeat their answers under the same remaining excursions up to the fourth, a contradiction. At D the excursion from $(1,2,0)$ through $(1,2,1)$ and back begins before tap 3 of block 10 and before tap 2 of block 19. The two starts are silent, but only the former ends in a signal. The two silent states must differ, and a third state must signal. $\square$

**A word distinct from the decision.** Start with a holder at either end and one working bit initially 1 at each end. Only the holder writes. At A, toggle the bit when $e=0,\ a\ne0,\ h=0,\ h'=-a$. At D, toggle it when $b\ne0,\ c=d\ne0,\ h=0,\ h'=-d$, granting access to the additional $b$ for this writing task. Transfer the working bit to an empty tagged archive at the other end when due, restore the outgoing working bit to 1 and change the holder. In the same two-word enumeration the A toggles occur once in each of blocks 1 and 2 and twice in block 5, in addition to the following common toggles. Both rules toggle at tap 3 of block 3 and once more at tap 6 precisely for $W_1$, with indices again modulo 28. Thus each transfer carries the choice at the block seven earlier. The two archives record the independent choices at blocks 3 and 31. Further independent entries require capacity or loss of old information (Theorem 3.4).

**Execution at an eligible input.** The two local decisions can control one transaction. At a genuine opportunity each party knows $\ell=e=d$ from its own view. The substitution gives $h'=\ell$, and both local counters go from 1 to 0. Encode those local changes in port states. At either end use the same two disjoint exchanges with a vacant middle, writing $k$ for the payload.
$$
 \begin{aligned}
  (\text{sending }k,V)&\longleftrightarrow(\text{spent},A_k),\\
  (\text{empty},A_k)&\longleftrightarrow(\text{received }k,H_k).
 \end{aligned}
$$
The sending state requires the holder's signal. The empty state requires the other signal and a tagged empty archive. A failed local test disables that port. The spent state clears the sender's counter and restores its work bit. The received state clears the other counter, records $k$ and makes that end holder with $h=\ell$. The tag distinguishes an empty archive from a stored 1. With the roles and $\ell$ retained in the encoding, the displayed exchanges also specify the inverse on their supports.

Each end now has one partial flip. The proof of Proposition 4.2 applies with parity given by the number of completed local exchanges on the three reachable configurations, or by the middle levels $V,A_k,H_k$ of parity even, odd, even. Equal link strengths give Theorem 4.1's solution. The middle record enables the second flip, with the same law in either direction. An unarmed holder and vacant middle cannot start. Autonomous return uncomputes the word unless the continuation is changed. The full 56-block experiment supplies its other substitutions and observations. Neither the specified sequence nor its two retained archives are generated by repeatedly returning this one isolated transaction to its starting state.

### 6.2 Different contact orders with a common prediction

Consider the following specialisation of the recovery question in *What Present Relations Determine*. Write $X=\mathbb F_3^5$ for assignments to the five roles $0,1,2,3,4$. A contact $ij$ keeps all coordinates except the target, which becomes $-x_i-x_j$. Read each word as successive sources, with the last acting on the first. Start just after the reply $01$, so that the first pair in the printed code is executed last. Write $T_i$ for the resulting permutation for order $i$. Each contact is its own inverse.

$$
\begin{aligned}
 A&=01212342412421, & B&=01234121242421,\\
 C&=01212423412421, & D&=01212123424241,\\
 F&=01242341212421, & G&=01242123424121.
\end{aligned}
$$

All six orders have the same directed counts [1, Proposition 8.1]. Write $x=(u,v,w,c,d)$ and fix $x_*=(0,1,0,0,0)$. Direct substitution gives
$$
 (T_Ax)_0=(T_Cx)_0=-u-w,\qquad
 T_Fx_*=(2,0,2,0,1),\qquad T_Gx_*=(1,0,1,2,1).
$$
The present, the assignments of roles and the count of each directed contact are the same in the last two trials. The next form of the receiver differs.

On the full matrix stage indexed by $X$, take the density $\rho=|x_*\rangle\langle x_*|$. Pull the single receiving question “Is the form at role 0 equal to 1?” back along each order. Its projection $P_i$ is diagonal with entries $\mathbf 1\{(T_ix)_0=1\}$. Each $2P_i-I$ is a genuine distinction because each $T_i$ is onto and both answers occur among assignments. We have
$$
 P_A=P_C,\qquad \operatorname{Tr}(\rho P_F)=0,\qquad
 \operatorname{Tr}(\rho P_G)=1.
$$
Equality for A and C survives every change of state. For F and G any probability $t\in[0,1]$ of a positive answer can be obtained by separately supplying branch weights $1-t,t$. Indeed on that two-point space the receiving indicator is $(0,1)$, giving expectation $t$. No particular $t$ follows from the present assignment and directed counts.

The distinction between representation and implementation can be checked at this same state. Each pulled-back sign commutes with $\rho$, so its binary family fails the noncommutation requirement for native activity. More generally the own density and supported logarithmic slope of any diagonal subfamily are diagonal. Its intrinsic conjugation fixes $\rho$ at every extent. The given permutations enter through the proposed encounters. To implement the contacts we must therefore supply a different acting family.

**One extent for every contact.** Here is a preparation and a family for each contact that realise every finite word above. Let $o=(0,0,0,0,0)$, fix $0<r<1$, and encode any assignment $x$ by
$$
 \rho_x=r|o\rangle\langle o|+(1-r)|x\rangle\langle x|.
$$
This new state includes the reference contribution even when reading the output. The encoding is injective because subtracting the common term leaves a nonzero multiple of the coordinate projection for $x$.

For a directed contact $h$ let $G_h$ be its permutation matrix. The contact is an involution fixing $o$. It moves some assignment, for example $(0,1,2,1,0)$ works for every listed edge. Hence $G_h$ is Hermitian, squares to the identity and differs from both scalar signs. Select the binary family generated by $G_h$ and supply the same positive extent at every step,
$$
 \ell_r=\frac{\pi}{\log((1+r)/(1-r))}.
$$
When $h$ moves $x$, the actual mean of $G_h$ at $\rho_x$ is $r$. [3, Lemma 1.26] gives conjugation by $G_h$ at $\ell_r$, since the relative half-angle is $\pi/2$. Thus the new density is $\rho_{h(x)}$. When $h$ fixes $x$, the density commutes with $G_h$ and the act is stationary. The same endpoint formula holds. Induction on the word now implements its assignment permutation, with the own density recomputed on the actual state at each step.

Take the fixed receiving projection for $x_0=1$ at the output. The reference assignment never contributes to that event. Orders A and C give identical readings for each encoded input. Starting at $\rho_{x_*}$, orders F and G give $0$ and $1-r$ respectively. They use the same preparation, the same multiplicity of every family and the same extent per act. Even an explicit native implementation leaves a dependence on order. This construction specifies the preparation, the permitted families and the duration in intrinsic units of each act. It supplies no rule making one family act next or stopping it at that extent.

For this pair the resulting prediction error has a sharp lower bound. Let $n_i$ count each directed contact of order $i$. A predictor $q$ can use the entire common preparation and extent as well as those counts. Since $n_F=n_G$, its output is a single number $z$. The triangle inequality gives
$$
 \max\{|z|,\ |z-(1-r)|\}\ \ge\ \frac{1-r}{2}.
$$
The constant prediction $(1-r)/2$ attains equality. Thus no function of the shared data predicts every order exactly. At $r=1/2$ the least worst-case error in the two readings is $1/4$. The midpoint optimises this particular loss without assigning probabilities to the orders.

**What the present determines.** At a visit write $\delta=u-v$. The last reply puts the preceding receiver form into role 1, so a visit is live when $\delta\ne0$. Read backwards to the first strictly earlier nonzero change $p$, skipping any intervening silent visits. The present is a return exactly when $p+\delta=0$. A silent cycle alone supplies no such $p$.

Fix the full present $\rho_{x_*}$, for which $\delta=2$. In each row the permitted pair is known. Either order may occur at every visit and the choice goes unreported. Reverse the contacts to examine a possible past. The last two columns compare the forms in [1, Theorem 8.2] with the probabilities of our single event after **one further attempt**, in the order shown.

| Orders | Possible $p$ | Return now | Next forms | Next probabilities |
|---|---|---|---|---|
| A, B | $1$ | Yes | $0,\ 0$ | $0,\ 0$ |
| F, G | $1$ | Yes | $2,\ 1$ | $0,\ 1-r$ |
| A, C | $1,2$ | Undetermined | $0,\ 0$ | $0,\ 0$ |
| G, D | $1,2$ | Undetermined | $1,\ 2$ | $1-r,\ 0$ |

**Checking the past.** For A/B take the first nonzero entry of $(v-w,u-v)$. For F/G use the first nonzero entry of
$$
v-d,\quad -u-v+w+d,\quad -u+v-c+d,\quad -u+v+w+c+d.
$$
In each case use zero if all entries vanish. Write $f(x)$ for the resulting value and $y$ for either predecessor of $x$. Substitution in the reversed contacts gives $f(x)=\delta(y)$ if $y$ is live and $f(x)=f(y)$ otherwise. This is the incoming-edge test of [1, Theorem 4.2]. Iteration through the silent visits gives $p=f(x)$ for every compatible witness. Both tests give 1 at $x_*$.

For A/C one inverse A gives 1. One inverse C is silent and a second gives 2. For $G/D$, a single inverse of $G$ gives $1$ and a single inverse of $D$ gives $2$. Since the encoding is injective, these ambiguities persist even for a reader given the whole prepared density.

**One attempt.** The four rows separate recall from prediction after a single visit. Starting at $01000$, all two-attempt A/C choices still give form 2, but AAA gives 1 and CCA gives 2. The point of departure matters. From $01010$, AA and CA already give 2 and 1, respectively.

**Why every horizon matters.** All words are allowed. The routes permute a finite space, so for a common multiple $m$ of their periods each inverse is a forward power of length $m-1$. Agreement of the held form at every length thus gives agreement at every backward depth. Starting one visit back, compare successive forms until they differ. This recovers $p$ through any silence. A change must occur because iterating one inverse returns to the live present ([1, Theorem 2.7] and [1, Corollary 8.4]).

This argument counts every attempt, even if the form stays fixed. Our binary test also merges forms 0 and 2. Its ability to reveal a return in the A/B menu will need a separate argument.

**Selecting a common law.** Which pairs could support a reproducible receiver law? Consider all rooted orders with these directed counts. In a menu require two different maps on full assignments. Require also that two live inputs with the same $(u,v)$ can yield different receiving probabilities under the **same** sequence of orders. This excludes a response determined entirely by that pair. Finally require that, from any one encoded input, alternatives of the same length give the same receiving probability. Count every attempted visit.

These conditions select exactly $\{A,B\}$. In fact the last test can be reduced to the three live inputs $01000,01122,01220$. On each, compare the alternatives after one, two and three repetitions of a single order. Write $1$ for probability $1-r$ and $0$ for zero. The common strings for A and B are $001,000,110$ in that order.

Here is a finite proof. Of the five departures from role 2, two go to 1 and three reach 4, one via 3. Exactly one departure from 4 goes to 1. The closing arrival at 1 leads to 0, while the two earlier arrivals at 1 lead back to 2. There are three positions for the detour among the three passages through 4 and three choices of the exit to 1. In each of these nine arrangements four interleavings end with a direct arrival from 2 to 1. In three arrangements the last passage through 4 exits to 1, allowing six further interleavings each. This gives $36+18=54$ orders.

Group these orders by their nine bits. The finite comparison gives 35 singletons, five pairs, one group of four and one group of five. Four of the pairs and the group of four each have a single assignment map, as equality on the five basis vectors verifies by linearity. Every member of the group of five updates the front pair by $(-u-v,u)$, excluding variation under any common sequence. Only the pair A and B remains. The two maps differ at $x_*$, and the displayed tests give variation. Direct composition on either order gives the same update
$$
 T(u,v,w)=(-u-w,u,v).
$$
This proves the full prediction requirement by induction, including arbitrary switching. Thus role 2 alone suffices in addition to the given pair. No other single extra role suffices, since varying $w$ alone between $01000$ and $01200$ changes the next answer. The counts, the permitted trials, variation and the demand for a common response are assumptions. None of them specifies which order occurs.

**What changes with shorter orders?** The eight orders of length ten in [1, Theorem 7.2] use each directed link once, with one further $12$ contact. Number the printed codes beginning $01$ from 1 in lexicographic order, before moving the reply to the end. The test requires variation at fixed $(u,v)$ and asks whether one extra role, also matched initially, ensures equal final forms under every common sequence. Only the menu consisting of order 4, $0123421241$, with role 2 passes both tests. Order 4 acts by the same $T$ on the front triple. The longer catalogue adds the requirement of distinct full maps.

The result transfers to native trials because every contact commutes with negation. For a form $s$, testing an input and its negative gives the pair of bits $([s=1],[-s=1])$, distinct for the three forms. Negation preserves liveness and every required match of initial coordinates. Hence a discrepancy of forms yields a discrepancy in the binary comparison on one of the two trials.

### 6.3 How many readings identify a future or a return?

The problem in [1, Theorem 2.5] asks for every assignment question that survives an unreported choice. For A and B write $t=(u,v,w)$ and $k=c+d-w$. The complete answer is the family of functions of
$$
 \bigl(t,k,\ \mathbf1_{\{Tt=t\}}c\bigr).
$$
Both orders preserve $k$ and advance $t$ by $T$. Their respective updates of $c$ are $-v-c$ and $v+w-c$. At a fixed triple $u=v=w$ they coincide. Elsewhere the third entry of the summary stays zero. This proves sufficiency.

For necessity, three steps from any assignment fill the fibre of the advanced summary. Indeed at each of the three steps the alternative reflections of $c$ differ by the current $w-v$. At a nonfixed triple at least two of the three differences are nonzero. To see this, the three differences are $w-v,v-u,2u+w$ in the ternary field up to sign, and vanishing of any two forces equality of all three forms. The choices add independently with alternating signs. Two nonzero binary choices already cover the field. The remaining coordinate follows from $k$. At a fixed triple the summary determines the full state. Since three A steps are invertible, every fibre arises this way. Agreement at horizon three on the full state space is therefore sufficient for agreement at every horizon.

**Every common question · 99 classes.** The summary therefore has $24\cdot3+3\cdot3\cdot3=99$ values. Its fixed-line term is essential. Three further questions require successively less information.

**Every common linear question · 81 classes.** The one-step differences span the line $(0,0,0,a,-a)$. It is invariant. Hence the full common linear quotient has four coordinates $(t,k)$ by the invariant closure of [4, Theorem 3.1]. The extra fixed-line information above is genuinely nonlinear. Linearising all questions would lose it.

**Every held receiver form · 27 classes.** The first three forms are $u,-u-w,u+w-v$. These recover $t$, which suffices forever. The invariant $k$ drops out. Even a common conserved quantity can therefore be redundant for prediction.

**The one native test · 14 classes.** With the known nonzero factor $1-r$, the probabilities are equivalent to the bits $[e_n=1]$ where $e_n$ is the first component of $T^n t$. Centre the triple at $(1,1,1)$. The test asks whether a linear row vanishes. Opposite centred vectors give identical bits. There is one zero vector and thirteen pairs. The following calculation proves that all fourteen classes are distinguishable.

These four counts describe partitions of the same 243 assignments. The next question concerns how many readings identify a class. There is a different cost in [1, Proposition 8.3]. There the input is known to be live, the sign of its change is hidden and one linear observation of the assignment must decide return. The minimum rank is 1 for A/B and 4 for F/G. Here the reader can only query the specified binary event at chosen horizons.

**Theorem 6.2 (Fixed and adaptive tests for the binary future).** On all 27 triples, with exact endpoint probabilities from equivalent preparations and arbitrary A/B switching, six preselected horizons are necessary and sufficient to identify the entire binary profile. Five are necessary and sufficient with adaptive choice. Time zero is allowed, or can be replaced by time eight.

*Proof.* Direct iteration gives $T^8=I$. The fourteen strings in one period, starting at zero, are

$$
\begin{array}{llll}
00000000&00001011&00010001&00010110\\
00100010&00101100&01000100&01011000\\
01100001&10000101&10001000&10110000\\
11000010&11111111&&
\end{array}
$$

To reproduce the table, start at each of the 27 triples, write a one whenever the first component equals $1$ and iterate $T$ for one period. Removing duplicates leaves the fourteen rows above. Their first six bits are distinct, proving fixed sufficiency.

For the fixed lower bound consider any five homogeneous rows on centred ternary triples. They are contained in two planes in the dual space. Indeed four projective points are covered by pairing. With five distinct directions, some three lie in a plane. Otherwise choose three as basis. The fourth has all entries nonzero and can be scaled by a change of basis to $(1,1,1)$. The fifth must have all entries nonzero, so two entries agree. It lies in the plane of the fourth and the remaining basis vector, a contradiction. Pair the other two directions. Zero rows cause no obstruction.

Choose nonzero vectors $a,b$ annihilated by the first and second plane respectively. Each proposed row has equal zero status on $a+b$ and $a-b$, which are unequal even up to sign. Thus no five such rows suffice. This lower bound even allows arbitrary centred linear zero tests.

Every first horizon leaves nine classes with bit zero by periodicity and permutation of the triples. Three more bits cannot distinguish nine possibilities. For sufficiency, observe horizons $0,1,2,3$. If the first bit is zero use horizon $6$, otherwise $4$. The table gives distinct five-bit records. $\square$

The probabilities in this argument refer to separately encoded trials of the same preparation. A sample outcome cannot be substituted for its probability. The return question below uses a proper subset of the information contained in a whole binary profile.

How many whole roles are needed to supply a common prediction? Keep the nine directed links and one visit to $e$, but allow a different count table. Write $e,a,b,c,d$ for roles $0,1,2,3,4$. The two orders
$$
 0123424123421,\qquad 0124234123421
$$
have equal counts to each other and distinct full maps, sending $01000$ to $20210$ and $20201$. With $Q=u-v+w+c+d$ they both give
$$
 (u,v,Q)\longmapsto(v-Q,u,Q).
$$
For any directed walk, the sum of the forms plus the form at the next source is conserved as that source advances. On $i\to j$ the changed target is $-x_i-x_j$, so the old contribution $2x_i+x_j$ becomes $x_i+2(-x_i-x_j)$, the same value. After the reply the next source is $a$, giving $Q$. Direct substitution gives the two remaining coordinates. Induction and the prepared contact realisation give a common receiving probability at every horizon. The increments satisfy $\delta'=-\delta-Q$. On a live visit with a preceding change, return is exactly $Q=0$. If the immediately preceding increment vanishes, the one before it equals the current nonzero increment and cannot cancel it.

Three quantities thus suffice for prediction, yet all five roles are necessary for this binary event. The next form is $-u-v-w-c-d$. Starting at $02000$, changing $u$ to $1$ or $v$ to $1$ changes the event. Starting at $01000$, changing any single exterior zero to $1$ also changes it. All inputs remain live. This is the distinction between the information and coordinate requirements of [1, Theorem 5.5] and [1, Theorem 6.3].

For completeness, the shortest such pair under these relaxed counts has length thirteen. Balance excludes lengths below ten. Starting at $01$, extend along the nine links without revisiting $0$ until closure and require every link. The numbers of orders at lengths ten through fourteen are $8,0,36,45,145$. Group by counts. Compare each pair of distinct maps on the five basis columns. Pull the receiver row back by each alternative until a discrepancy or a repeated row. A discrepancy precludes common prediction because the live set spans the space and simultaneous negation separates distinct output forms with the binary event. A repeated row closes the induction. Requiring some row to use a coordinate outside the pair gives just the displayed pair at thirteen and A/B at fourteen. This finite search tests a different hypothesis from the fixed 54-order catalogue.

**Detecting a return.** For A, B and ten-contact order 4 ($0123421241$), roles $0,1$ hold $u,w$ just before delivery $10$. Inverting $T$ gives the preceding change $v-w$. If this vanishes, the change one visit earlier is $u-v$. Hence at a live present $p+\delta=0$ exactly when $u=w$. For example, $01000$ is a return here but has $Q\ne0$ for the thirteen-contact pair. When $u=w$ the delivery permutation has mean $1$ and the state stays fixed. Otherwise its mean is $r$ and the state changes. This joint test alone supplies neither role with a retained report.

There is a second test using only the receiving event. Let $e_n$ be the first component after $n$ further visits in the A/B menu. The recurrence gives
$$
 (e_2,e_4,e_5)=(u+w-v,-v-w,-u-v).
$$
In $\mathbb F_3$ the forward differences satisfy $e_4-e_2=e_5-e_4=w-u$. On return the three forms coincide. Otherwise the common difference is nonzero and all three field values occur, so exactly one of the corresponding probabilities is positive. Thus the three endpoint probabilities agree exactly on return. They refer to separate trials from the specified input. A single random outcome need not identify its probability.

Two endpoint probabilities never suffice uniformly, even with a second horizon chosen after seeing the first probability. The recurrence has $T^8=I$. The live return triples $212,202,121$ have disjoint sets of positive times modulo eight, respectively $\{3,7\},\{2,4,5\},\{0,1,6\}$. The live nonreturn triples $211,200,122$ likewise give $\{4,6,7\},\{1,5\},\{0,2,3\}$. Any two times miss a triple in each list. Both answers can therefore be zero on opposite histories.

### 6.4 Making a return visible and paying for the report

There are two different experiments. If one of the orders occurs, each actual encoded branch obeys $T$. An observer may average the predictions afterwards. If a density is pooled before the next act, the generator uses that pooled density.

For example, prepare $01212$ at $r=\sqrt2-1$. One A or B gives $10111$ or $10120$. Both are live returns. All four separately evolved two-visit histories give probability $1-r$. Prepare instead the equal mixture of the two first outputs. From this same density, the next A gives zero and the next B gives $1-r$.

To check the difference, write a pooled state as $(\rho_x+\rho_y)/2$. If neither label is fixed, the mean is $r$ and the gate permutes both. If both are fixed, the state stays fixed. If just one is fixed the mean is $m=(1+r)/2$. With $q=(1+r)/(1-r)$ the new odds are $(1+m)/(1-m)=2q+1$. At this bias $2q+1=q^2$, so [3, Lemma 1.26] gives relative half-angle $\pi$ and the state stays fixed. Iterating yields the two moving labels $01020,21012$ under A and $11011,11020$ under B. Even A and C can split on a pooled input. At this same bias the equal mixture of $01001$ and $01100$ gives $1-r$ under A and zero under C. Equality of fixed pulled-back projections on all densities remains valid.

The bias matters. At $r=\sqrt5-2$ one has $2q+1=q^3$. With one fixed label the relative half-angle is $3\pi/2$, giving the required conjugation. Every equal pair then follows its two assignment paths at every complete contact, for every word. This is a conditional calibration result. It supplies neither a universal mixing rule nor a physical reason for that bias.

**Which reference makes a return visible?** A prepared event and a spectral level of a reference density answer different operational questions. In the next tests use diagonal assignment weights stationary under the **completed lap permutations** under consideration. Condition once on the initial live event $J=\{u\ne v\}$ of positive mass. For each nonempty coordinate group use its full matrix family. By [3, Definition 1.13] the levels of this diagonal marginal group local words of equal probability **per word**. A label at a degenerate level is unavailable from that level alone.

First allow each of the eight short orders its own stationary law, positive on every nonconstant assignment. With a variable answer only order 4 permits a perfect reading on a proper group. That group is exactly $e,b,d$. Order 6 permits one on the full five roles only. Order 3 gives a constant negative answer. The other orders admit no perfect reading even on the full group. These are existence statements about references. Enlarging the family can merge levels when its density is recomputed.

Here is the finite test. Decompose each completed permutation into cycles. On each cycle delete silent receiver visits and compare the current form with the one two changes earlier. For each local word on each of the 31 groups count its live completions in each cycle separately. The marginal weight is the dot product of this vector with the per-assignment cycle weights, divided by the live mass. Identical vectors at opposite answers rule out every stationary choice. Conversely the following single prescription per order attains all surviving cases. Weight each assignment by the total number of contacts that change a form along its trajectory over a common period of the lap permutation, then normalise. We call this the marked law. The live return counts in order are $84,84,0,54,84,54,72,84$ out of $162$. At order 4 the marked live masses before normalisation are $2988$ returns and $5976$ nonreturns. The classification holds both just before and just after the reply, transporting the same live sample.

Now require a **shared** stationary law. For order 4 and any other short order, or for A and B together, every occupied record $D$ combining any of these levels after fixed completed contact prefixes satisfies
$$
 \Pr(u=w\mid D,J)=\Pr(u=w\mid J)=\tfrac13 .
$$
For the short pairs this scores the original order-4 question. The rival need not have the same return law. For A/B the answer is common to both orders.

To prove the assertion, translate $(u,v)$ by $(1,1)$, fixing the other three coordinates. For a short pair close each assignment under both forward permutations before conditioning. For each of the seven pairs the orbits meeting $J$ have three live intersections of size $54$ each, distinguished by $Q$. The translation preserves $Q$ and hence the weights. For A/B, stationarity implies constancy on the fibres of the common summary proved above. On a live triple the translated triple lies in the same $T$-cycle, as iteration through $T^8=I$ on the 18 live triples verifies. The value of $k$ stays fixed. Thus the live weights again agree across translates.

Each completed prefix is linear. It carries this translation to a translation, giving a weight-preserving bijection of the completions of each projected word with those of the translated word. Every marginal level is unchanged. In each orbit of three translates exactly one has $u=w$. Summing equal weights on each occupied record proves the formula.

This leaves room for the fixed prepared event, intermediate coherent evolution and other choices of reference. The calculation transports a diagonal law by completed permutations. It does not substitute that law into a sequence of pooled generators or condition afresh at each visit.

**The cost of a local report.** Here is a realisation with a different reference and different extents. Use order 4 alone and its unconditioned marked law. Number the printed contacts from zero, beginning with $ea$ just before the reply. Write $W$ for a contact permutation. Up to phase a binary act has the form $\cos\theta\,I+i\sin\theta\,W$. Use angles $\pi/4$ at $db$ in slot 4 and $3\pi/4$ at $da$ in slot 8, with $\pi/2$ elsewhere. The intervening completed substitutions $ba,ab,bd$ transport the first exceptional involution into the second by conjugation. Their transported angles sum to $\pi$, so the uninterrupted lap has the original unitary up to phase.

The actual means on entering these ten acts are
$$
 (74,74,79,79,76,75,75,79,76,74)/240 .
$$
They follow by transporting the marked weights, including the two coherent branches after slot 4. Each entry density fails to commute with its acting involution. By [3, Definition 1.24] and [3, Lemma 1.26] the actions are active with extent $2\theta/\log((1+m)/(1-m))$ at mean $m$. These extents use the unconditioned density throughout. The two conditional ensembles below are scored under this same sequence.

At the immediate reply the forms of $e,a$ alone cannot distinguish $u=w$ from its negation. Later in the lap put $z=-v-w$, $p=d-c$ in post-reply coordinates. Just before $db$, roles $a,b,d$ hold $v,z,z-p$. At the midpoint of slot 6 project $a$ onto the uniform unit vector $|+\rangle$ on three forms. After suppressing common factors the remaining vector at $b$, multiplied by $2\sqrt3$, is
$$
 |z\rangle-|v\rangle+i\bigl(|v\rangle+|z+p\rangle\bigr).
$$
Its squared norm divided by $12$ gives the conditional probability after averaging over the input law $\nu$,
$$
 q_a(\nu)=\tfrac13-\tfrac16\,\mathbb E_\nu
 \bigl(\mathbf1_{\{v=w\}}-\mathbf1_{\{v=w-p\}}\bigr).
$$
The corresponding midpoint at $b$ during slot 5 has the opposite sign. With the marked weights the slot-6 probabilities are $241/720$ unconditionally, $55/166$ on $J$, $385/996$ on return and $605/1992$ on nonreturn. Common form symmetry gives the complementary eigenvalue $(1-q_a)/2$ twice. The unconditioned level is nonscalar, exposing a local contrast of $55/664$. A single outcome still has positive probability on both alternatives.

Let an independent apparatus act on $a$ at this midpoint by a finite instrument with $\sum_j L_j^\dagger L_j=I$. Ignore its outcome and fix the remaining unitary. Requiring the correct change or silence of $e$ on every live input rules out an informative report about return. Consider the 18 nonreturns $(u,w,w,c,c)$ with $u\ne w$. At the intervention $a,b,d$ all hold $w$. Put $\ell_w=\sum_j\sum_{m\ne w}|\langle m|L_j|w\rangle|^2$. For a displacement to $m\ne w$, the rest of $ab$ followed by $bd$ gives two orthogonal paths of equal weight. On the path with $d=w$, the contact $da$ splits $a$ equally between $m$ and $-w-m$. On the path with $d=m$ it fixes $m$. The undisplaced component keeps $a=w$. Thus just before delivery $\Pr(a\ne w)=\ell_w$.

For fixed $w$ this final distribution is independent of $u,c$. Summing over $c$ gives marked weight $54+54+51=159$ for each allowed $(w,u)$. Each final value $a\ne w$ causes false silence exactly when $u=a$, one of the two equally likely choices. The error is therefore $\ell_w/2$ given $w$ and $\sum_w\ell_w/6$ over the 18 inputs. Zero error forces every $L_j$ to be diagonal. Return and nonreturn have the same uniform local diagonal, so all outcome probabilities agree. The argument excludes feedback and postselection.

A different protection requirement gives an exact group test. Require every original pure trajectory to be restored after the common continuation. At the intervention let $V_x$ be the support of the group's reduced state for input $x$. Join inputs with nonorthogonal supports. The possible retained outcome laws are precisely those constant on connected components. Indeed, undoing the continuation leaves a pure state on ignoring the outcome, so each Kraus branch acts on $V_x$ by a scalar $c_{xj}$. Completeness makes the vectors $c_x$ unit and gives $\langle c_x,c_y\rangle=1$ on each edge. Conversely distinct component spans are orthogonal. Projecting onto them and randomising within each reported class realises every such law.

At this same midpoint the inclusion-minimal groups with some evidence are $ed,cd,abd$. The unique least group permitting a perfect reading is $eabd$. To verify the list, multiply each input column by two after removing a common phase. Its coefficients are Gaussian integers. For each group split the column by complementary word, take all inner products of the resulting group vectors and form the components above. A component of marked return and nonreturn masses $r_0,n_0$ provides evidence if $2r_0\ne n_0$. Perfection requires $r_0 n_0=0$ throughout. The lists agree on protecting just the live inputs or all 243. This instrument has access to a group and somewhere to put an outcome. Neither resource follows from the unmeasured local contrast.

### 6.5 Renewal and the choice of route

Can a comparison persist while the roles that carry it keep changing? Use the uniform reference of [1, Proposition 7.4] on the 24 nonconstant assignments
$$
(u,v,w,c,d)=(u,v,w,w,v+w-u)
$$
just after the reply. The final two coordinates are called $y,t$ in Volume I. Use short order 4 with completed contacts. Put $s=u-w$ and $d_\pm=v\pm s$. Track the forms of $a,c,d$ immediately after each contact. Consecutive contacts share a row when these three forms agree. The last column counts the distinct triples across all 24 inputs.

<!-- keep 14 lines -->

| After | Forms at $a,c,d$ | $c-d$ | Triples |
|---|---|---|---:|
| Initial reply, then $ab$ | $(v,w,d_-)$ | $u-v$ | 24 |
| $bc$ | $(v,v,d_-)$ | $s$ | 9 |
| $cd$, then $db$ | $(v,v,d_+)$ | $-s$ | 9 |
| $ba$, then $ab$ | $(u+w-v,v,d_+)$ | $-s$ | 24 |
| $bd$ | $(u+w-v,v,d_-)$ | $s$ | 24 |
| $da$, then $ae$ | $(w,v,d_-)$ | $s$ | 24 |
| Next reply $ea$ | $(u,v,d_-)$ | $s$ | 24 |

**What persists.** At $bc$ the test $c=d$ becomes the comparison $u=w$. From then through the next reply its truth value stays fixed. At $cd$ and $bd$ the difference $c-d$ changes sign, and $bd$ restores $d$. For example, on the live nonreturn $01112$ the pair $(c,d)$ reads $(1,2)$ after $bc$, $(1,0)$ after $cd$ and $(1,2)$ after $bd$. Equality stays false. On a live return both changes of $d$ vanish. The six silent nonconstant inputs also have $s\ne0$, so the promise of a live visit matters.

The triple at the front advances to $(-u-w,u,v)$. At the new reply $a=d$ means $u=v+w-u$, equivalently $-u-w=v$. Thus the old comparison remains available on $c,d$ when the new one can already be made on $a,d$.

**What the levels reveal.** At every row, each equal pair word on $c,d$ occurs twice and each unequal word three times. Indeed the pair map has rank two on the 27 triples $(u,v,w)$ and deleting the constants removes one preimage of each equal word. The unconditioned pair weights are therefore $1/12$ and $1/8$. After $bc$, $cd$ and $db$, $a=c$ so the triple takes just nine values, one for each pair. At the other times the three displayed linear forms are independent. Each of the 24 occupied triples then has weight $1/24$. In particular the pair levels distinguish equality at a reply, while the larger family has just one occupied level.

At every contact six inputs have equal acting forms. The mean of the contact permutation is $1/4$, and the old and new diagonal supports differ in 36 entries. All ten acts are active with common first completion $\pi/\log(5/3)$.

Order B has the same completed map as short order 4 on all inputs, but the intermediate contacts differ. B preserves the whole 24-point support. A keeps six points in it. For both orders to restore $d$ requires $v=w$. A further simultaneous reset on the next lap would require $u=v$, excluded at a live visit. This mechanism for renewal depends on the chosen support, timing and contacts. Their selection in a physical system remains open.

**When the route is free.** A configuration can specify admissible interactions without specifying an ordered schedule. Proposition 4.2 supplies such a configuration. A vacant site can acquire a bit from an active neighbour, leaving a readable held state at the sender. The same local rule applies to every permitted pair. The binary families are present throughout, and it is the newly occupied state that opens the next transfer. The tracial factors, positive strengths and initially active bit are among the data.

For fixed launch variance, delayed perfect delivery at the bound in Theorem 4.1 fixes
$$
       p_R(t)=\sin^4\!\left(\frac{\pi t}{2T}\right)
$$
at every extent. For example, a single intermediate with both strengths $A$ and two alternatives each with first strength $A/\sqrt2$ and onward strength $A$ have the same receiving law and different local records. The latter network is coherent across the alternatives. No classical lottery over orders was assumed. Theorem 4.3 classifies the surviving links, and the additional minimum of total strength times extent selects just one intermediate. Theorem 4.4 instead uses constraints on intermediate occupation and reaches the common law without requiring an optimum. Each conclusion has its own hypotheses.

The retained status has a role in this derivation. Keep a uniform basis alphabet, positive copy and inverse moves and a fixed local decoder of the bit for either status. If an active sender remained active after copying, the first transfer along $S,i,R$ could reverse while $R$ still held the bit. The resulting configuration with $S,R$ occupied would occur positively in $G^3o$. Under delayed receipt defined by occupation it cannot occur in $Go$, contradicting Theorem 4.1 at equality. A distinct retained state for each bit is thus necessary for this copying task at the bound. Along with the vacancy and two active states, this requires five orthogonal symbols. This argument gives no universal lower bound on a physical alphabet.

### 6.6 What a participant can calibrate

One cannot infer the relay law merely by putting two of the ternary contacts used in Proposition 6.1 next to each other. On input $(s,0,0)$ with $s=\pm1$, the involutions $(i,j)\mapsto(i,-i-j)$ modulo three on $SM,MR$ have means zero and one. The first logarithmic slope is scalar and the second commutes with the state, so this two-family preparation is stationary. The fixed contribution used for the earlier calibrated contacts is absent here.

Even if the moving parts alone are activated by Proposition 4.2, the final ternary form cannot perfectly report both signs at a common extent. For $s=1$ the middle and last forms traverse the graph
$$
 (0,0),\quad(-1,0),\quad(-1,1),\quad(0,1),\quad(0,-1),\quad(-1,-1)
$$
with consecutive strengths $a,b,a,b,a>0$. Negation gives the other input. Disjoint final form distributions require certainty of one nonzero sign. On the span of positions 3 and 4, numbering from 1, the squared norm after applying the generator to a unit vector is $a^2+b^2$, exceeding the conserved $a^2$. On positions 5 and 6 conservation forces all mass onto 6.

For transfer from 1 to 6, reflection splits the path into two three-site chains with terminal diagonals $\pm a$. Every eigenvector has nonzero first entry by the recurrence. Symmetric eigenphases must therefore agree and antisymmetric ones have the opposite phase. The two spectra are negatives, forcing the symmetric phase to be $\pm i$. In units $\pi/(2T)$ the symmetric eigenvalues $u,v,w$ would be integers all congruent to the same sign of 1 modulo 4. The trace and determinant give $uvw+(u+v+w)^3=0$. Substitution of three integers congruent to 1 modulo 4 gives 4 modulo 8. Simultaneous negation preserves the contradiction. This obstruction concerns the raw terminal form in this calibration.

**The role of the configuration.** Proposition 6.1 gives two independent ways of recognising the same forthcoming handover. The observer seeing $(e,a,h)$ needs four memory states and the observer seeing $(c,d,h)$ needs three. They agree even though the bit they hand over can vary independently of that decision. The other contacts in the test are supplied. In the continuous realisation of the handover the full return at $2T$ makes the same transfer available again and undoes the local archive.

By Proposition 5.1 a complete real state at receipt forces reflection of a conjugation-symmetric motion. A perfect local record can leave the larger state complex. Construction 5.2 gives equal complete form probabilities and opposite onward currents in the same motion. Theorem 5.3 determines precisely what restores prediction for the specified continuation. The final occupation together with its joint current, or two occupation probabilities at a suitable lag, determines every subsequent occupation probability. For a terminal configuration with one neighbour, a separately measured return curve can supply the calibration even when the internal network is unknown. With two neighbours the same information can fail. A reading sufficient to identify the bit may therefore leave its continuation unsettled.

**From phase to forecast.** The calibration and registration arguments in Theorem 5.4 through Proposition 5.7 distinguish two kinds of prediction. A participant can use a label left idle after preparation to calibrate responses under the same hidden interaction law. In Theorem 5.5 every clock position can occur at every sampled phase. Two conditional signal readings still determine the third. That comparison requires no time assignment to a particular outcome.

A claim about a later reading needs an order. On the first sweep the active-position probabilities of the equal-link relay test whether the observations share a phase. At equal increments of this internal phase, Theorem 5.6 predicts subsequent probabilities from a finite earlier record. It uses no signal observations or calibration trials at the later phases. The comparison presumes equivalent preparations, an uninterrupted fixed signal law, and the stated spectral bound. Proposition 5.7 supplies the record coupling once engaged. With access to the specified pointer levels, a nonblank report certifies a successful write without an accurately timed stop. It cannot establish when to begin that write.

The configuration supplies the scope of each implication. A claim that a sequence arises autonomously must derive its order and timing from that configuration. A claim of a common receiving law may leave the order unresolved, provided the law agrees across every admitted alternative. Applying either conclusion to an observed system requires independent identification of the preparation, available interactions and readings.

## Conclusion

In Construction 5.2 the final site has weight $7/32$ on both visits. The onward currents have opposite signs. Keeping the joint reading in Theorem 5.3 restores the trajectory under the stated dynamics. The participant who must act on a contact has another problem. Proposition 6.1 requires a recognition rule on its own observed history. In Theorem 6.2 a reader chooses queries and separates fourteen possible probability sequences. Six fixed queries suffice, or five with adaptation. Those counts presume the ability to choose the query time. A handover also requires a coupling, a ready receiver and an opportunity the participant can recognise.

Table VI.1 separates the five questions by the information available to the participant. In particular, being able to request an exact probability at a chosen horizon changes the handover problem.

| Task | What the participant has | What follows |
|---|---|---|
| Conditional clock | One pure joint state and a clock event of positive weight | Theorem 1.2 gives a conditional trajectory. A new memory entry still needs a writer. |
| Funded record and recovery | Ready memories, a clock and a recovery operation | Construction 3.3 restores the clock while retaining the record. Theorem 3.4 bounds the capacity needed for repeated use. |
| Delayed delivery | A fixed generator, first-order delay and perfect receipt | At the sharp variance bound Theorem 4.1 fixes the receiving curve. |
| Current and clock calibration | A pair reading and a specified continuation, or overlapping clock reports | Theorem 5.3 recovers the trajectory. Theorem 5.5 extracts a forecast from reports under its sampling assumptions. |
| Handover recognition | Each end sees local changes during a supplied sequence of contacts | Proposition 6.1 gives local decisions. The query counts in Theorem 6.2 require separately prepared trials. |

*Table VI.1. Five operational tasks and the information each requires.*

## Notation and proof guide

| Symbol | Meaning |
|---|---|
| $\mathcal A_S,\operatorname{tr}_S,n_S$ | Family algebra, own trace, own capacity |
| $p_S,r_S$ | Support projection and own support rank |
| $K_S=\log_+\rho_S$ | Zero-extended logarithmic intrinsic slope |
| $B_S$ | Spectral-value algebra $\operatorname{alg}(I,\rho_S)$ |
| $\mathcal R_S,\mathcal B_S$ | Density record algebra and its centre |
| $\mathcal D_C$ | Clock algebra selected by the receiver conditions in Construction 3.2 |
| $D_e$ | Partial flip on the directed link $e$ in Proposition 4.2 |
| $\tau_W,\ell_r$ | Writing extent in Theorem 2.6 and Construction 3.3, and contact extent at bias $r$ in §6.2 |
| $J$ | A specified conjugation transported with all configuration data |
| $q,j$ in Theorem 5.3 | Final occupation probability and its current with respect to the given extent |

The companion maps earlier identifiers to [results](proofs/addresses.tsv), [equations](proofs/equations.tsv) and [sections](proofs/sections.tsv). For example, Theorem 2.2 characterises the laws satisfying (2.2) in §2.2.

### Results used from earlier volumes

The [prerequisite table](proofs/prerequisites.tsv) gives the kind, title and earlier identifier of each result.

| Volume | Results in that volume |
|---|---|
| I · What Present Relations Determine | 2.3, 2.5, 2.7, 4.2, 5.5, 6.3, 7.2, 7.4, 8.1, 8.2, 8.3, 8.4 |
| II · Distinctions in Relation | 6.15, 6.16, 6.17, 6.20, 6.21, 6.22, 6.24, 6.25, 6.27, 6.28, 6.29, 8.4 |
| III · Native Dynamics and Reachability | 1.2, 1.3, 1.4, 1.13, 1.17, 1.23, 1.24, 1.26, 2.1, 2.2, 3.1, 5.2, 5.3, 5.4, 5.6, 5.7, 6.8, 6.9, 6.10 |
| IV · Records and Prediction | 1.2, 1.3, 1.4, 2.1, 2.2, 3.1, 4.1, 4.2, 4.3, 4.4, 5.3 |

## Formal verification

**[Unified Lean library](https://doi.org/10.5281/zenodo.25309815).** The index covers all 34 numbered entries and identifies the formal step for each. Entry 1.5 defines a counter. The rest of this section describes the original companion.

| Record in the companion | Scope |
|---|---|
| `lean/` and `proofs/modules.tsv` | 48 local modules plus 31 from Volume I, 216 from II, 34 from III and seven from IV. The replay covers 336 modules. |
| Audit in `proofs/` (`verification.json`) | 13,467 logical declarations, including definitions, prerequisites and generated terms. The audit checks 18 paths through types or proof terms. |
| `proofs/Statements.md` | Exact types and axiom dependencies of 408 selected Lean theorems. |
| `proofs/selection.tsv` | 142 declarations support steps in 23 numbered entries. The other 266 are grouped by chapter and cover related calculations. |
| `examples/checks.py` | Finite checks of clock readings, the relay, contact orders, return detection and renewal. |

*Table VI.2. Formal and computational evidence. Each module is counted once.*

**Scope of the checks.** The [proof guide](proofs/README.md) maps results to modules. Eleven entries have no separate Lean selection. The aggregate bound in §1.4 assumes perfect registration. Theorem 1.7 has a separate written proof using the Gram matrix. Lean checks the prefix product in Theorem 2.2 and the recovery calculation in Construction 3.3. The text gives the native word, the induction and the resource count.

For Theorem 6.2 the module `MroClocks.Receiver` (namespace `Organization.Receiver`) checks the fourteen representatives, the split into nine and five classes and the two separating codes. The text proves both lower bounds.

**Reproduction.** Place Volumes I–IV alongside Volume VI and run `make check`. Lean 4.36.0 replays the declarations over Mathlib and checks the selected types. The audit reports propositional extensionality, classical choice and quotient soundness.

## Index of results

See the [local result index](results.csv) for the source lines and printed pages.

<!-- result index -->

## References

1. S. Yaman, *What Present Relations Determine: Hidden Histories, Recoverability, and Prediction*, The Mathematics of Relational Organisation, Volume I, review edition, December 2026. [doi:10.5281/zenodo.25184162](https://doi.org/10.5281/zenodo.25184162).

2. S. Yaman, *Distinctions in Relation: Reference Cost, Correlations, and Intrinsic Flows in Finite-Dimensional Operator Algebras*, The Mathematics of Relational Organisation, Volume II, review edition, December 2026. [doi:10.5281/zenodo.25186545](https://doi.org/10.5281/zenodo.25186545).

3. S. Yaman, *Native Dynamics and Reachability*, The Mathematics of Relational Organisation, Volume III, review edition, December 2026. [doi:10.5281/zenodo.25219003](https://doi.org/10.5281/zenodo.25219003).

4. S. Yaman, *Records and Prediction*, The Mathematics of Relational Organisation, Volume IV, review edition, December 2026. [doi:10.5281/zenodo.25220276](https://doi.org/10.5281/zenodo.25220276).

5. D. N. Page and W. K. Wootters, “Evolution without evolution: Dynamics described by stationary observables,” *Physical Review D* **27**, 2885–2892 (1983). [doi:10.1103/PhysRevD.27.2885](https://doi.org/10.1103/PhysRevD.27.2885).

6. A. Connes and C. Rovelli, “Von Neumann algebra automorphisms and time–thermodynamics relation in generally covariant quantum theories,” *Classical and Quantum Gravity* **11**(12), 2899–2917 (1994). [doi:10.1088/0264-9381/11/12/007](https://doi.org/10.1088/0264-9381/11/12/007). The [preprint](https://arxiv.org/abs/gr-qc/9406019) uses “general covariant quantum theories” in the title.

## Data availability

Run `make examples` to reproduce the counter and clock comparisons, the receiving laws, the relay curve and the finite contact calculations, including the return test on all 27 triples. No new experimental data are reported. See the [source repository](https://github.com/Mathematics-of-Relational-Organisation/clocks-and-the-transfer-of-records) for the files and instructions.

**Formal companion DOI**  [10.5281/zenodo.25312610](https://doi.org/10.5281/zenodo.25312610)

## Publication details

**Serdar Yaman** · [ORCID 0009-0005-8060-5126](https://orcid.org/0009-0005-8060-5126)

Volume VI · Review edition · December 2026 · v1.0.1

**Manuscript DOI**  [10.5281/zenodo.25312606](https://doi.org/10.5281/zenodo.25312606)

**Authorship and use of AI**

Serdar Yaman developed the framework, chose the research questions and directed the work. He used large language models and AI agents extensively to develop and refine mathematical definitions, theorem statements and proofs, to produce the Lean formalisations and to draft and revise the text. The author takes responsibility for the mathematics, software and interpretations.

**Rights and permissions**

© 2026 Serdar Yaman. All rights reserved.

Readers may download and read this review edition for personal use. This permission excludes redistribution, republication and sale, including print-on-demand copies. Applicable legal exceptions and independent platform permissions remain unaffected.

Only the original Lean 4 and Python source code is licensed under Apache 2.0. Third-party material retains its own terms.
