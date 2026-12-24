# Continuing TREE(3) research

Start with [RESEARCH.md](RESEARCH.md) for previous attempts and [PROGRESS.md](PROGRESS.md) for recent milestones. Check the recorded counterexamples before pursuing a similar argument.

Keep the index current as research proceeds. Add a short entry for each materially different route, including failures. Record the precise model and budget, claim, outcome, evidence, and what would make the idea worth revisiting. Preserve previous failed cases when a repair works. Link longer derivations and reproducible examples separately.

Distinguish finite tests, unchecked arguments and Lean theorems. For a change to a verified result, include the theorem in Check.lean and run ./verify.sh. A bound, a reduction to a remaining maximum or a terminating search leaves the exact-value question open.

## Novelty and review

For each new mathematical result, dispatch a separate research agent to check for prior work. Include the precise rules, quantifiers, theorem statement and closest benchmarks. Group closely related lemmas for one discovery in a single review. Keep working on verification in parallel. If the agent check is still outstanding, mark it pending.

Update [PRIOR_ART.md](PRIOR_ART.md) and the [research index](RESEARCH.md) with the date, searches, direct sources, overlap, remaining uncertainty and whom one could ask about this result. Use public professional contact pages and explain what to ask each person. Distinguish an earlier construction from a universal theorem, and a formalization from a first proof. A missing search hit establishes no priority. Update the README and affected notes if earlier work changes the attribution. Document potential contacts only. The owner has requested confirmation before outreach or submission.


Include GitHub repository and README searches in each prior-work check, alongside the relevant papers, preprints, archives and discussion sites. General web results missed earlier Lean proofs. Record versions, theorem hypotheses, growth conventions and any extra axiom dependencies before claiming an improvement. Put newly identified reviewer routes in the contact table and include a concrete question for each result.
