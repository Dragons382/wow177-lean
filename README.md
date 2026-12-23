# Written on the Wall II — Conjecture 177

This repository contains an AI-assisted Lean 4 proof
developed through Project Euclid.

## Mathematical result

For every finite simple connected graph G with at least
two vertices,

    2 alpha(G) + sigma(G) <= Ls(G) + b(G).

Here alpha is the independence number, sigma is the
second-smallest degree, Ls is the maximum number of
leaves in a spanning tree, and b is the order of a
largest induced bipartite subgraph.

The proof uses a strengthened connected-set and
spanning-tree construction together with independent-set
bounds for induced bipartite subgraphs.

## Provenance

Original submission:
https://github.com/google-deepmind/formal-conjectures/pull/11064

Original source commit:
ce6b92788e6e625662312c2296e2a46967a3b0cd

## Verification

    lake exe cache get
    lake build Solution

The final theorem uses only propext, Classical.choice,
and Quot.sound.

Challenge.lean contains the deliberate challenge
placeholder, not an unresolved obligation in Solution.lean.

Independent Comparator verification and editorial
review are pending.

## License

Apache-2.0.
