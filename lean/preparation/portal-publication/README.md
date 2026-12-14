# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exceptional orders for degree-monotone paths in multipartite graphs

## Original statement

    Fix an integer $r\ge 2$. For each integer $n\ge\binom{r+1}{2}$, let
    
    $$
    f(n,r+1)=\max_{1\le a_1<\cdots<a_r,\;\sum_i a_i=n}
      \left(\binom n2-\sum_{i=1}^r\binom{a_i}{2}\right),
    $$
    
    where the part sizes are integers. A simple path in a finite undirected simple graph $G$ is degree-monotone if its vertex degrees in $G$, read in path order, are nondecreasing or nonincreasing. Call $n$ exceptional for $r$ if there is such a graph on $n$ vertices with a partition into $r$ nonempty independent parts, at least one missing edge between different parts, more than $f(n,r+1)$ edges, and at most $r$ vertices on every degree-monotone path.
    
    Determine all exceptional orders for each $r$ and the greatest exceptional order whenever the set is nonempty. Establish the following finite arithmetic classification.
    
    Write $D=\binom{r+1}{2}$ and $n=D+rq+s$ with $q\ge 0$ and $0\le s<r$. For $i=0,\ldots,r-1$, set $b_i=i+1+\mathbf 1_{i\ge r-s}$ and let $B=\sum_i b_i^2$. If $q\ge 2B+r+1$, the classification excludes $n$. Otherwise, consider the following finite data for this residue.
    
    - Choose integers $-B\le d_i\le B$ with $\sum_i d_i=D+s$. Choose $0\le k\le B$ named labels, indexed by $0,\ldots,k-1$, and assign each to a part $i$. Let $p_i$ count the labels assigned to part $i$.
    - Choose a nonempty set $F$ of unordered pairs of distinct named labels in different parts. Require $\sum_i d_i^2+2|F|<B$ and $q+d_i\ge\max(1,p_i)$ for every $i$.
    - Use the named labels and one additional symbol for each part as a word alphabet. A named label in part $i$ has weight $d_i$ plus the number of pairs of $F$ containing it. The additional symbol for part $i$ has weight $d_i$.
    
    For these data, a word of length $r+1$ is forbidden exactly when its named labels are pairwise distinct, consecutive letters belong to different parts and are never paired in $F$, the weights are nonincreasing, and for each part $i$ its additional symbol occurs at most $q+d_i-p_i$ times.
    
    The order $n$ is exceptional if and only if at least one choice of the finite data meets the conditions and has no forbidden word. The greatest exceptional order is the maximum of the orders selected by the classification, with an empty output when it selects none.

## Source or original work

    Yair Caro and Zsolt Tuza, The Albertson–Turán problem and degree-monotone paths, arXiv:2612.16388v1 (2026), p. 11, §6(1), final clause.

## Definitions and assumptions

    Integers $r\ge 2$ and $n\ge\binom{r+1}{2}$. Graphs are finite, simple, and undirected. The partition has exactly $r$ nonempty independent parts.
