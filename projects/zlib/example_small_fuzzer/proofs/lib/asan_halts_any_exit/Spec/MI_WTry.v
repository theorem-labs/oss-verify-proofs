(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/openssl/bignum/proofs/lib/Spec/MI_WTry.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl KInv
  MI_Tree MI_Inv MI_Kit MI_Arith MI_Bits MI_List MI_Geom MI_Ext MI_Ext2 MI_Shadow MI_Read MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4
  MI_WFree2 MI_WKill MI_WNtf.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_MI_WTry () := "C47Corelib4Init5Logic3notI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2or00C47Corelib4Init5Logic7and_indC47Corelib4Init5Logic6or_indK47Corelib4Init5Logic3and01I47Corelib4Init5Logic5False00K47Corelib4Init5Logic2or02C47Corelib4Init5Logic9False_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv4one5".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.





Lemma one5_A_to_E (A B C D E A' E' : Prop) : A -> ~ A' -> E' -> one5 A B C D E -> one5 A' B C D E'.
Proof. ltac2:(KReplay.run1 (kr_t_MI_WTry ()) [] "p%1p%2p%3p'2p-0p-0p-0p-0p-0p-0p-0f6g0000S10f2O1f2g000IS11g000dS12f9Q12f8Q12f7Q12f6f5O2O2O2O2Q11Q10Q11f9f8O2O1S13Q11Q10Q11f9f7O2O1S14Q11Q10Q11f9f6O2O1S15Q11Q10Q11f9f5O2O1Q11Q10Q11f8f7O2O1S16Q11Q10Q11f8f6O2O1S17Q11Q10Q11f8f5O2O1Q11Q10Q11f7f6O2O1S18Q11Q10Q11f7f5O2O1Q10Q11f6f5O2O1O2O2O2O2O2O2O2O2O2O2g001>S19Q12f:Q12f9Q12f8Q12f7f6O2O2O2O2S1:Q11Q10Q11f:f9O2O1S1;Q11Q10Q11f:f8O2O1S1<Q11Q10Q11f:f7O2O1S1=Q11Q10Q11f:f6O2O1S1>Q11Q13Q11Q14Q11Q15Q11Q16Q11Q17Q18O2O2O2O2O2O2O2O2O2Q11Q12f5Q12f9Q12f8Q12f7f4O2O2O2O2Q11Q10Q11f5f9O2O1Q11Q10Q11f5f8O2O1Q11Q10Q11f5f7O2O1Q11Q10Q11f5f4O2O1Q11Q13Q11Q14Q11Q10Q11f9f4O2O1Q11Q16Q11Q10Q11f8f4O2O1Q10Q11f7f4O2O1O2O2O2O2O2O2O2O2O2O2Q1:Q11Q10Q11f;f:O2O1S1?Q11Q10Q11f;f9O2O1S1@Q11Q10Q11f;f8O2O1S1AQ11Q10Q11f;f7O2O1Q11Q1;Q11Q1<Q11Q1=Q11Q13Q11Q14Q16O2O2O2O2O2O2O2O2O2Q19Q10Q11f<f;O2O1S1BQ11Q10Q11f<f:O2O1S1CQ11Q10Q11f<f9O2O1S1DQ11Q10Q11f<f8O2O1S1EQ11Q1?Q11Q1@Q11Q1AQ11Q1;Q11Q1<Q13O2O2O2O2O2O2O2O2Q11Q12f7Q12f;Q12f:Q12f9f6O2O2O2O2Q11Q10Q11f7f;O2O1Q11Q10Q11f7f:O2O1Q11Q10Q11f7f9O2O1Q11Q18Q11Q1?Q11Q1@Q11Q10Q11f;f6O2O1Q11Q1;Q11Q1>Q15O2O2O2O2O2O2O2O2O2O2Q1BQ11Q10Q11f=f;O2O1S1FQ11Q10Q11f=f:O2O1S1GQ11Q10Q11f=f9O2O1Q11Q1BQ11Q1CQ11Q1DQ11Q1?Q11Q1@Q1;O2O2O2O2O2O2O2O2Q19Q10Q11f>f<O2O1S1HQ11Q10Q11f>f;O2O1S1IQ11Q10Q11f>f:O2O1S1JQ11Q10Q11f=f<O2O1S1KQ11Q1FQ11Q1GQ11Q1BQ11Q1CQ1?O2O2O2O2O2O2O2Q11Q12f9Q12f=Q12f<Q12f;f8O2O2O2O2Q11Q10Q11f9f=O2O1Q11Q10Q11f9f<O2O1Q11Q10Q11f9f;O2O1Q11Q13Q11Q1KQ11Q1FQ11Q10Q11f=f8O2O1Q11Q1BQ11Q1EQ1AO2O2O2O2O2O2O2O2O2O2Q1HQ11Q10Q11f?f<O2O1S1LQ11Q10Q11f?f;O2O1Q11Q10Q11f>f=O2O1S1MQ11Q1HQ11Q1IQ11Q1KQ11Q1FQ1BO2O2O2O2O2O2O2Q19Q10Q11f@f=O2O1S1NQ11Q10Q11f@f<O2O1S1OQ11Q10Q11f?f>O2O1S1PQ11Q10Q11f?f=O2O1S1QQ11Q1LQ11Q1MQ11Q1HQ1KO2O2O2O2O2O2Q11Q12f;Q12f?Q12f>Q12f=f:O2O2O2O2Q11Q10Q11f;f?O2O1Q11Q10Q11f;f>O2O1Q11Q10Q11f;f=O2O1Q11Q1?Q11Q1PQ11Q1QQ11Q10Q11f?f:O2O1Q11Q1MQ11Q1JQ1GO2O2O2O2O2O2O2O2O2O2Q1NQ11Q10Q11fAf=O2O1Q11Q10Q11f@f?O2O1S1RQ11Q10Q11f@f>O2O1S1SQ11Q1NQ11Q1PQ11Q1QQ1MO2O2O2O2O2O2Q19Q10Q11fBf>O2O1S1TQ11Q10Q11fAf@O2O1S1UQ11Q10Q11fAf?O2O1S1VQ11Q10Q11fAf>O2O1S1WQ11Q1RQ11Q1SQ1PO2O2O2O2O2Q11Q12f=Q12fAQ12f@Q12f?f<O2O2O2O2Q11Q10Q11f=fAO2O1Q11Q10Q11f=f@O2O1Q11Q10Q11f=f?O2O1Q11Q1KQ11Q1UQ11Q1VQ11Q10Q11fAf<O2O1Q11Q1RQ11Q1OQ1LO2O2O2O2O2O2O2O2O2O2Q1TQ11Q10Q11fBfAO2O1S1XQ11Q10Q11fBf@O2O1S1YQ11Q10Q11fBf?O2O1Q11Q1UQ11Q1VQ1RO2O2O2O2O2Q19Q10Q11fCfBO2O1S1ZQ11Q10Q11fCfAO2O1S1[Q11Q10Q11fCf@O2O1S1\Q11Q1XQ11Q1YQ1UO2O2O2O2Q11Q12f?Q12fCQ12fBQ12fAf>O2O2O2O2Q11Q10Q11f?fCO2O1Q11Q10Q11f?fBO2O1Q11Q10Q11f?fAO2O1Q11Q1PQ11Q1ZQ11Q1[Q11Q10Q11fCf>O2O1Q11Q1XQ11Q1TQ1WO2O2O2O2O2O2O2O2O2O2Q1ZQ11Q10Q11fDfBO2O1S1]Q11Q10Q11fDfAO2O1Q11Q1ZQ11Q1[Q1XO2O2O2O2Q19Q10Q11fEfCO2O1S1^Q11Q10Q11fEfBO2O1S1_Q11Q10Q11fDfCO2O1S1`Q11Q1]Q1ZO2O2O2Q11Q12fAQ12fEQ12fDQ12fCf@O2O2O2O2Q11Q10Q11fAfEO2O1Q11Q10Q11fAfDO2O1Q11Q10Q11fAfCO2O1Q11Q1UQ11Q10Q11fEfDO2O1S1aQ11Q1^Q11Q10Q11fEf@O2O1Q11Q1`Q11Q10Q11fDf@O2O1Q1\O2O2O2O2O2O2O2O2O2O2Q1^Q11Q10Q11fFfCO2O1Q11Q1aQ11Q1^Q1`O2O2O2Q19Q10Q11fGfDO2O1S1bQ11Q10Q11fFfEO2O1S1cQ11Q10Q11fFfDO2O1Q1aO2O2Q11Q12fCQ12fGQ12fFQ12fEfBO2O2O2O2Q11Q10Q11fCfGO2O1Q11Q10Q11fCfFO2O1Q11Q10Q11fCfEO2O1Q11Q1ZQ11Q10Q11fGfFO2O1S1dQ11Q10Q11fGfEO2O1S1eQ11Q10Q11fGfBO2O1Q11Q1cQ11Q10Q11fFfBO2O1Q1_O2O2O2O2O2O2O2O2O2O2Q1bQ11Q1dQ11Q1eQ1cO2O2Q19Q10Q11fHfGO2O1S1fQ11Q10Q11fHfFO2O1Q1dO2Q11Q12fEQ12fIQ12fHQ12fGfDO2O2O2O2Q11Q10Q11fEfIO2O1Q11Q10Q11fEfHO2O1Q11Q10Q11fEfGO2O1Q11Q1aQ11Q10Q11fIfHO2O1S1gQ11Q10Q11fIfGO2O1S1hQ11Q10Q11fIfDO2O1Q11Q1fQ11Q10Q11fHfDO2O1Q1bO2O2O2O2O2O2O2O2O2O2Q1fQ11Q1hQ1fO2Q19Q10Q11fJfHO2O1S1iQ1gQ11Q12fGQ12fKQ12fJQ12fIfFO2O2O2O2Q11Q10Q11fGfKO2O1Q11Q10Q11fGfJO2O1Q11Q10Q11fGfIO2O1Q11Q1dQ11Q10Q11fKfJO2O1S1jQ11Q10Q11fKfIO2O1Q11Q10Q11fKfFO2O1Q11Q10Q11fJfIO2O1S1kQ11Q10Q11fJfFO2O1Q10Q11fIfFO2O1O2O2O2O2O2O2O2O2O2O2Q1iQ1kg001[S1lfNQ12fMQ12fLQ12fKfJO2O2O2S1mQ11Q12fIQ12fMQ12fLQ12fKfHO2O2O2O2Q11Q10Q11fIfMO2O1Q11Q10Q11fIfLO2O1Q11Q10Q11fIfKO2O1Q11Q1gQ11Q10Q11fMfLO2O1S1nQ11Q10Q11fMfKO2O1Q11Q10Q11fMfHO2O1Q11Q10Q11fLfKO2O1S1oQ11Q10Q11fLfHO2O1Q10Q11fKfHO2O1O2O2O2O2O2O2O2O2O2O2fNfOfOfDg0027S1pfQfPf1f0O4O1i203H14pB0120i212H3pB0121fOfOg002RS1qpB1000pB1000f0fIO1fOQ1qpB1000fQfPfDQ1pfSfQf1f0O4O1pB0120pB0121fQfPQ1qpB1000pB1000f0fKO1fPQ1qpB1000fSfQfDQ1pfUfRf1f0O4O1pB0120pB0121fSfQQ1qpB1000pB1000f0fMO1fQQ1qpB1000fUfRfDQ1pfWfSf1f0O4O1pB0120pB0121fUfRQ1qpB1000pB1000f0fOO1fRQ1qpB1000fVfVfDQ1pfXfWf1f0O4O1pB0120pB0121fVfVQ1qpB1000pB1000fWfVfCQ1pfYfWf1f0O4O1pB0120i222H7pB0122fWfVQ1qpB1000pB1000fXfVfBQ1pfZfWf1f0O4O1pB0120i232H8pB0123fXfVQ1qpB1000pB1000fXfXfAQ1pfZfYf1f0O4S1rO1pB0120i242H9pB0124fXfXQ1qpB1000pB1000S1sfYfXf@Q1pf[fYf1f0O4O1pB0120i253H10pB0125fYfXQ1qpB1000pB1000fYfYf@Q1pf[fZf1f0O4S1tO1pB0120i263H11pB0126fYfYQ1qpB1000pB1000S1uQ1pQ12fXQ12f\Q12f[Q12fZfWO2S1vO2S1wO2S1xO2Q11Q10Q11fXf\O2S1yO1S1zQ11Q10Q11fXf[O2S1{O1S1|Q11Q10Q11fXfZO2S1}O1S1~Q11Q10Q11fXfWO2S20O1S21Q11Q10Q11f\f[O2S22O1S23Q11Q10Q11f\fZO2S24O1S25Q11Q10Q11f\fWO2S26O1S27Q11Q10Q11f[fZO2S28O1S29Q11Q10Q11f[fWO2S2:O1S2;Q10Q11fZfWO2S2<O1S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2g002oS2FfXQ1xQ2Ff\Q1wQ2Ff[Q1vQ2FfZfWfTO3O3O3O3Q1pQ1zQ2EQ1yQ19fYf]Q1qfYf^fXf1O1Q1qf@f1O1Q1qf:f2O1f`Q1qpB1000f:f3O1f`Q1qpB1000f:f4O1f`Q1qpB1000g003IS2GQ1qf4O2pB2122pB2121i272H2pB2127i282H0pB2128i293H13pB2129i2:3H15pB012:pB0120f0O5pB0129Q1zeQ1pQ1|Q2DQ1{Q19fYf\Q1qfYf]fXf1O1Q1qf>f1O1Q1qf7f2O1f_Q1qpB1000f7f3O1f_Q1qpB1000Q2GQ1qf3O2S2HpB2124i2;2H4pB212;pB2128pB2129pB012:pB0120f0O5pB0129Q1|eQ1pQ1~Q2CQ1}Q19fYf[Q1qfYf\fXf1O1Q1qf<f1O1Q1qf5f2O1f^Q1qpB1000Q2GQ1qf2O2S2Ii2<2H5pB212<pB2128pB2129pB012:pB0120f0O5pB0129Q1~eQ1pQ21Q2BQ20Q19fYfXQ1qfYfYfXf1O1Q1qQ2GQ1qf0O2pB2129pB012:pB0120f0O5pB0129Q21eQ1pQ23Q2AQ22Q19f]f\Q1qf]f]f?f1O1Q1qf9f2O1f_Q1qpB1000f9f3O1f_Q1qpB1000f9f4O1f_Q1qpB1000fAf4O1Q1qf:f5O1fbQ1qpB1000f:f6O1fbQ1qpB1000f5f7O1Q1qQ2GQ1qf7O2pB2125pB2124pB212;pB2123pB2122pB2121pB2127pB2129pB012:pB0120f0O5pB0129Q23eQ1pQ25Q2@Q24Q19f]f[Q1qf]f\f?f1O1Q1qf9f2O1f_Q1qpB1000f9f3O1f_Q1qpB1000f9f4O1f_Q1qpB1000f?f4O1Q1qf8f5O1faQ1qpB1000f3f6O1Q1qQ2GQ1qf6O2pB2126pB212<pB2123pB2122pB2121pB2127pB2129pB012:pB0120f0O5pB0129Q25eQ1pQ27Q2?Q26Q19f]fXQ1qf]fYf?f1O1Q1qf9f2O1f_Q1qpB1000f9f3O1f_Q1qpB1000f9f4O1f_Q1qpB1000Q2HpB2122pB2121pB2127pB2129pB012:pB0120f0O5pB0129Q27eQ1pQ29Q2>Q28Q19f\f[Q1qf\f\f=f1O1Q1qf6f2O1f^Q1qpB1000f6f3O1f^Q1qpB1000f>f3O1Q1qf7f4O1f`Q1qpB1000f3f5O1Q1qQ2GQ1qf5O2pB2126pB212<pB2125pB2124pB212;pB2129pB012:pB0120f0O5pB0129Q29eQ1pQ2;Q2=Q2:Q19f\fXQ1qf\fYf=f1O1Q1qf6f2O1f^Q1qpB1000f6f3O1f^Q1qpB1000Q2IpB2124pB212;pB2129pB012:pB0120f0O5pB0129Q2;eQ2<Q19f[fXQ1qf[fYf;f1O1Q1qf4f2O1f]Q1qpB1000Q2GQ1qf1O2pB212<pB2129pB012:pB0120f0O5pB0129Q2=eO4O4O4O4O4O4O4O4O4O4pB2126pB2125pB2124pB2123pB2122pB2121i2=2H6pB212=pB2121pB212<pB2121pB212;pB2121pB2127pB2121i2>3H12pB012>Q1mQ1lfNQ12fMQ12fLfKO2O2S2JQ11Q12fJQ12fNQ12fMQ12fLfIO2O2O2O2Q11Q10Q11fJfNO2O1Q11Q10Q11fJfMO2O1Q11Q10Q11fJfLO2O1Q11Q1kQ11Q10Q11fNfMO2O1S2KQ11Q10Q11fNfLO2O1Q11Q10Q11fNfIO2O1Q11Q1nQ11Q10Q11fMfIO2O1Q10Q11fLfIO2O1O2O2O2O2O2O2O2O2O2O2fNfPfPfEQ1pfRfQf1f0O4O1pB0120pB012>fPfPQ1qpB1000pB1000f0fJO1fPQ1qpB1000f0f2O1Q1qfSfRfFQ1pfUfSf1f0O4O1pB0120S2LpB0127fSfRQ1qpB1000pB1000S2Mf0fMO1fRQ1qpB1000fUfSfFQ1pfWfTf1f0O4O1pB0120pB0127fUfSQ1qpB1000pB1000f0fOO1fSQ1qpB1000fWfTfFQ1pfYfUf1f0O4O1pB0120pB0127fWfTQ1qpB1000pB1000f0fQO1fTQ1qpB1000fXfXfFQ1rO1pB0120pB0127Q1sf0f:O1fXQ1qpB1000fZfYfFQ1pf\fZf1f0O4O1pB0120S2NpB0127fZfYQ1qpB1000pB1000S2Of0f<O1fYQ1qpB1000f\fZfFQ1pf^f[f1f0O4O1pB0120S2PpB0127f\fZQ1qpB1000pB1000S2Qf0f>O1fZQ1qpB1000f]f]fFQ1pf_f^f1f0O4S2RO1pB0120pB0127f]f]Q1qpB1000pB1000S2Sf^f]fEQ1pf`f^f1f0O4O1pB0120pB0125f^f]Q1qpB1000pB1000f^f^fEQ1pf`f_f1f0O4O1pB0120S2TpB0126f^f^Q1qpB1000pB1000S2UQ1pQ12f]Q12faQ12f`Q12f_f\O2O2O2O2S2VQ11Q10Q11f]faO2S2WO1S2XQ11Q10Q11f]f`O2S2YO1S2ZQ11Q10Q11f]f_O2S2[O1S2\Q11Q10Q11f]f\O2S2]O1S2^Q11Q10Q11faf`O2S2_O1S2`Q11Q10Q11faf_O2S2aO1S2bQ11Q10Q11faf\O2S2cO1S2dQ11Q10Q11f`f_O2S2eO1S2fQ11Q10Q11f`f\O2S2gO1S2hQ10Q11f_f\O2S2iO1S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sQ2GQ2Vf?O2Q1pQ2XQ2rQ2WQ19f^fbQ1qf^fcf]f1O1Q1qQ2GQ1qfCO2S2tpB2129S2upB012:pB0120f0O5pB0129Q2XeQ1pQ2ZQ2qQ2YQ19f^faQ1qf^fbf]f1O1Q1qfAf1O1Q1qf<f2O1Q1qf8f3O1feQ1qpB1000f8f4O1feQ1qpB1000Q2GQ1qfGO2pB2127pB2122pB212;pB2128pB2129pB012:pB0120f0O5pB0129Q2ZeQ1pQ2\Q2pQ2[Q19f^f`Q1qf^faf]f1O1Q1qf?f1O1Q1qf:f2O1Q1qf6f3O1fdQ1qpB1000Q2GQ1qfFO2S2vpB2123pB212<pB2128pB2129pB012:pB0120f0O5pB0129Q2\eQ1pQ2^Q2oQ2]Q19f^f]Q1qf^f^Q2upB012:pB0120f0O5pB0129Q2^eQ1pQ2`Q2nQ2_Q19fbfaQ1qfbfbf@f0O1Q1qf;f1O1Q1qf7f2O1fdQ1qpB1000f7f3O1fdQ1qpB1000Q2vpB2127pB2122pB212;pB2129pB012:pB0120f0O5pB0129Q2`eQ1pQ2bQ2mQ2aQ19fbf`Q1qfbfaf>f0O1Q1qf9f1O1Q1qf5f2O1fcQ1qpB1000Q2GQ1qfEO2S2wpB2123pB212<pB2129pB012:pB0120f0O5pB0129Q2beQ1pQ2dQ2lQ2cQ19fbf]Q1qfbf^Q2GQ1qfBO2S2xpB012:pB0120f0O5pB0129Q2deQ1pQ2fQ2kQ2eQ19faf`Q1qfafaf@f1O1Q1qf;f2O1Q1qf7f3O1fdQ1qpB1000f7f4O1fdQ1qpB1000fBf4O1Q1qf=f5O1Q1qf9f6O1fgQ1qpB1000f4f7O1Q1qQ2GQ1qfJO2pB2126pB2123pB212<pB2125pB2127pB2122pB212;pB2129pB012:pB0120f0O5pB0129Q2feQ1pQ2hQ2jQ2gQ19faf]Q1qfaf^f@f1O1Q1qf;f2O1Q1qf7f3O1fdQ1qpB1000f7f4O1fdQ1qpB1000Q2vpB2127pB2122pB212;pB2129pB012:pB0120f0O5pB0129Q2heQ2iQ19f`f]Q1qf`f^f>f1O1Q1qf9f2O1Q1qf5f3O1fcQ1qpB1000Q2wpB2123pB212<pB2129pB012:pB0120f0O5pB0129Q2jeO4O4O4O4O4O4O4O4O4O4pB2126pB2125pB2127pB2124pB2127pB2123pB2127pB2122pB2127pB212=pB2127pB212<pB2127pB212;pB2127pB212>pB2127pB212>pB0121Q2JQ1lfNQ12fMfLO2S2yQ11Q12fKQ12fOQ12fNQ12fMfJO2O2O2O2Q11Q10Q11fKfOO2O1Q11Q10Q11fKfNO2O1Q11Q10Q11fKfMO2O1Q11Q1jQ11Q10Q11fOfNO2O1S2zQ11Q10Q11fOfMO2O1Q11Q10Q11fOfJO2O1Q11Q2KQ11Q10Q11fNfJO2O1Q10Q11fMfJO2O1O2O2O2O2O2O2O2O2O2O2fNfQfQfFQ1pfSfRf1f0O4O1pB0120pB0121fQfQQ1qpB1000pB1000f0fKO1fQQ1qpB1000fSQ2LpB0121Q2Mf0fMO1fRQ1qpB1000f0f4O1Q1qfVfTfGQ1pfXfUf1f0O4O1pB0120S2{pB012;fVfTQ1qpB1000pB1000S2|f0fPO1fTQ1qpB1000fXfUfGQ1pfZfVf1f0O4O1pB0120S2}pB012;fXfUQ1qpB1000pB1000S2~f0fRO1fUQ1qpB1000fYfYfGQ1tO1pB0120pB012;Q1ufZQ2NpB0122Q2Of[fYfEQ1pf]fZf1f0O4O1pB0120pB0123f[fYQ1qpB1000pB1000f[f[fDQ1pf]f\f1f0O4O1pB0120pB0124f[f[Q1qpB1000pB1000f0f=O1f[Q1qpB1000f]f\fDQ1pf_f]f1f0O4O1pB0120S30pB0124f]f\Q1qpB1000pB1000S31f0f?O1f\Q1qpB1000f^Q2TpB0124Q2UQ1pQ2VQ2sQ2GQ2Vf<O2Q1pQ2XQ2rQ2WQ19f^fbQ1qf^fcf]f1O1Q1qfCf1O1Q1qf<f2O1feQ1qpB1000f0fGO1Q1qf=f4O1ffQ1qpB1000f=f5O1ffQ1qpB1000Q2wpB2122pB2127pB212;pB2127pB2128pB2129pB012:pB0120f0O5pB0129Q2XeQ1pQ2ZQ2qQ2YQ19f^faQ1qf^fbf]f1O1Q1qQ2GQ1qf@O2S32pB2129S33pB012:pB0120f0O5pB0129Q2ZeQ1pQ2\Q2pQ2[Q19f^f`Q1qf^faf]f1O1Q1qf>f1O1Q1qf8f2O1Q1qf6f3O1fdQ1qpB1000Q2tpB2125pB212<pB2128pB2129pB012:pB0120f0O5pB0129Q2\eQ1pQ2^Q2oQ2]Q19f^f]Q1qf^f^Q33pB012:pB0120f0O5pB0129Q2^eQ1pQ2`Q2nQ2_Q19fbfaQ1qfbfbfBf1O1Q1qf;f2O1fdQ1qpB1000f0fFO1Q1qf<f4O1feQ1qpB1000f<f5O1feQ1qpB1000Q2GQ1qfDO2pB2122pB2127pB212;pB2127pB2129S34pB012:pB0120f0O5pB0129Q2`eQ1pQ2bQ2mQ2aQ19fbf`Q1qfbfafBf1O1Q1qf;f2O1fdQ1qpB1000f0fFO1Q1qf<f4O1feQ1qpB1000f<f5O1feQ1qpB1000fBf5O1Q1qf<f6O1Q1qf:f7O1fhQ1qpB1000f4f8O1Q1qQ2GQ1qfHO2pB2124pB2125pB212<pB2123pB2122pB2127pB212;pB2127pB2129pB012:pB0120f0O5pB0129Q2beQ1pQ2dQ2lQ2cQ19fbf]Q1qfbf^Q34pB012:pB0120f0O5pB0129Q2deQ1pQ2fQ2kQ2eQ19faf`Q1qfafaf=f0O1Q1qf7f1O1Q1qf5f2O1fcQ1qpB1000Q2xpB2125pB212<pB2129pB012:pB0120f0O5pB0129Q2feQ1pQ2hQ2jQ2gQ19faf]Q1qfaf^Q2GQ1qf?O2S35pB012:pB0120f0O5pB0129Q2heQ2iQ19f`f]Q1qf`f^f=f1O1Q1qf7f2O1Q1qf5f3O1fcQ1qpB1000Q2xpB2125pB212<pB2129pB012:pB0120f0O5pB0129Q2jeO4O4O4O4O4O4O4O4O4O4pB2124pB2126pB2124pB2125pB2124pB2123pB2122pB212;pB212=pB212;pB212<pB212;pB2121pB212;pB2121pB2127pB2121pB012>Q2yQ1lfNfMQ11Q12fLQ12fPQ12fOQ12fNfKO2O2O2O2Q11Q10Q11fLfPO2O1Q11Q10Q11fLfOO2O1Q11Q10Q11fLfNO2O1Q11Q1oQ11Q10Q11fPfOO2O1Q11Q10Q11fPfNO2O1Q11Q10Q11fPfKO2O1Q11Q2zQ11Q10Q11fOfKO2O1Q10Q11fNfKO2O1O2O2O2O2O2O2O2O2O2O2fNfRfRfGQ1pfTfSf1f0O4O1pB0120pB012>S36fRfRQ1qpB1000pB1000S37f0fLO1fRQ1qpB1000fTfSfGQ1pfVfTf1f0O4O1pB0120pB012>S38fTfSQ1qpB1000pB1000S39f0fNO1fSQ1qpB1000fVQ2{pB012>S3:Q2|f0fPO1fTQ1qpB1000f0f6O1Q1qfYfVfHQ1pf[fWf1f0O4O1pB0120pB012<fYfVQ1qpB1000pB1000f0fSO1fVQ1qpB1000fZfZfHQ1pf\f[f1f0O4O1pB0120S3;pB012<fZfZQ1qpB1000pB1000S3<f[fZfGQ1pf]f[f1f0O4O1pB0120pB0122S3=f[fZQ1qpB1000pB1000S3>f\Q2PpB0123S3?Q2Qf\f\fEQ1pf^f]f1f0O4O1pB0120pB0124S3@f\f\Q1qpB1000pB1000S3Af]Q30pB0125S3BQ31f]f]fDQ2RO1pB0120pB0126S3CQ2Sf0f?O1f]Q1qpB1000Q1pQ2VQ2sQ2GQ2Vf9O2Q1pQ2XQ2rQ2WQ19f^fbQ1qf^fcf]f1O1Q1qfBf1O1Q1qf;f2O1feQ1qpB1000f;f3O1feQ1qpB1000f0fGO1Q1qf<f5O1ffQ1qpB1000Q2xpB212<pB2122pB212<pB2127pB2128pB2126pB012:pB0120f0O5pB0126Q2XeQ1pQ2ZQ2qQ2YQ19f^faQ1qf^fbf]f1O1Q1qf@f1O1Q1qf8f2O1fdQ1qpB1000f0fFO1Q1qf9f4O1feQ1qpB1000Q2GQ1qfAO2S3DpB212;pB2124pB212;pB2128pB2126pB012:pB0120f0O5pB0126Q2ZeQ1pQ2\Q2pQ2[Q19f^f`Q1qf^faf]f1O1Q1qQ2GQ1qf=O2S3EpB2126S3FpB012:pB0120f0O5pB0126Q2\eQ1pQ2^Q2oQ2]Q19f^f]Q1qf^f^Q3FpB012:pB0120f0O5pB0126Q2^eQ1pQ2`Q2nQ2_Q19fbfaQ1qfbfbfAf1O1Q1qf:f2O1fdQ1qpB1000f:f3O1fdQ1qpB1000f0fFO1Q1qf;f5O1feQ1qpB1000fDf5O1Q1qf<f6O1fhQ1qpB1000f0fJO1Q1qf=f8O1fiQ1qpB1000f7f9O1Q1qQ2vpB2125pB212;pB2124pB212;pB2123pB212<pB2122pB212<pB2127pB2126pB012:pB0120f0O5pB0126Q2`eQ1pQ2bQ2mQ2aQ19fbf`Q1qfbfafAf1O1Q1qf:f2O1fdQ1qpB1000f:f3O1fdQ1qpB1000f0fFO1Q1qf;f5O1feQ1qpB1000Q3DpB212<pB2122pB212<pB2127pB2126S3GpB012:pB0120f0O5pB0126Q2beQ1pQ2dQ2lQ2cQ19fbf]Q1qfbf^Q3GpB012:pB0120f0O5pB0126Q2deQ1pQ2fQ2kQ2eQ19faf`Q1qfafaf?f1O1Q1qf7f2O1fcQ1qpB1000f0fEO1Q1qf8f4O1fdQ1qpB1000Q32pB212;pB2124pB212;pB2126S3HpB012:pB0120f0O5pB0126Q2feQ1pQ2hQ2jQ2gQ19faf]Q1qfaf^Q3HpB012:pB0120f0O5pB0126Q2heQ2iQ19f`f]Q1qf`f^Q2GQ1qf<O2S3IpB012:pB0120f0O5pB0126Q2jeO4O4O4O4O4O4O4O4O4O4pB2129pB2126pB2125pB2124pB2123pB2122pB212<pB212=pB212<pB212>pB212<pB212>pB212;pB212>pB2127pB212>pB0121fMQ36Q37f0fLO1fRQ1qpB1000Q38Q39f0fNO1fSQ1qpB1000Q3:Q2|f0fPO1fTQ1qpB1000fXQ2}pB012>Q2~f0fRO1fUQ1qpB1000f0f8O1Q1qfZQ3;pB012=Q3<Q3=Q3>Q3?Q2QQ3@Q3AQ3BQ31Q3CQ2SQ1pQ12f\Q12f`Q12f_Q12f^f[O2O2O2O2S3JQ11Q10Q11f\f`O2S3KO1S3LQ11Q10Q11f\f_O2S3MO1S3NQ11Q10Q11f\f^O2S3OO1S3PQ11Q23Q11Q2fQ11Q10Q11f`f^O2S3QO1S3RQ11Q10Q11f`f[O2S3SO1S3TQ11Q10Q11f_f^O2S3UO1S3VQ11Q10Q11f_f[O2S3WO1S3XQ10Q11f^f[O2S3YO1S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2Q2GQ3Jf6O2Q1pQ3LQ3bQ3KQ19f]faQ1qf]fbf\f1O1Q1qfAf1O1Q1qf:f2O1fdQ1qpB1000f:f3O1fdQ1qpB1000f:f4O1fdQ1qpB1000f0fGO1Q1qQ35pB2123pB2122pB212=pB2127pB2128pB2129pB012:pB0120f0O5pB0129Q3LeQ1pQ3NQ3aQ3MQ19f]f`Q1qf]faf\f1O1Q1qf?f1O1Q1qf7f2O1fcQ1qpB1000f7f3O1fcQ1qpB1000f0fFO1Q1qQ2GQ1qf>O2S3cpB2125pB2124pB212;pB2128pB2129pB012:pB0120f0O5pB0129Q3NeQ1pQ3PQ3`Q3OQ19f]f_Q1qf]f`f\f1O1Q1qf=f1O1Q1qf5f2O1fbQ1qpB1000f0fEO1Q1qQ3EpB2126pB212<pB2128pB2129pB012:pB0120f0O5pB0129Q3PeQ1pQ23Q3_Q22Q19f]f\Q1qf]f]f\f1O1Q1qQ2GQ1qf:O2pB2129pB012:pB0120f0O5pB0129Q23eQ1pQ2fQ3^Q2eQ19faf`Q1qfafaf@f1O1Q1qf9f2O1fcQ1qpB1000f9f3O1fcQ1qpB1000f9f4O1fcQ1qpB1000f0fFO1Q1qfCf5O1Q1qf;f6O1fgQ1qpB1000f;f7O1fgQ1qpB1000f0fJO1Q1qf7f9O1Q1qQ2tpB2124pB2125pB2124pB212;pB2122pB2123pB2122pB212=pB2127pB2129pB012:pB0120f0O5pB0129Q2feQ1pQ3RQ3]Q3QQ19faf_Q1qfaf`f@f1O1Q1qf9f2O1fcQ1qpB1000f9f3O1fcQ1qpB1000f9f4O1fcQ1qpB1000f0fFO1Q1qfAf5O1Q1qf9f6O1ffQ1qpB1000f0fIO1Q1qf5f8O1Q1qQ2xpB212<pB2126pB212<pB2122pB2123pB2122pB212=pB2127pB2129pB012:pB0120f0O5pB0129Q3ReQ1pQ3TQ3\Q3SQ19faf\Q1qfaf]f@f1O1Q1qf9f2O1fcQ1qpB1000f9f3O1fcQ1qpB1000f9f4O1fcQ1qpB1000f0fFO1Q1qQ3cpB2123pB2122pB212=pB2127pB2129pB012:pB0120f0O5pB0129Q3TeQ1pQ3VQ3[Q3UQ19f`f_Q1qf`f`f>f1O1Q1qf6f2O1fbQ1qpB1000f6f3O1fbQ1qpB1000f0fEO1Q1qf@f4O1Q1qf8f5O1feQ1qpB1000f0fHO1Q1qf5f7O1Q1qQ3DpB212<pB2126pB212<pB2124pB2125pB2124pB212;pB2129pB012:pB0120f0O5pB0129Q3VeQ1pQ3XQ3ZQ3WQ19f`f\Q1qf`f]f>f1O1Q1qf6f2O1fbQ1qpB1000f6f3O1fbQ1qpB1000f0fEO1Q1qQ3EpB2125pB2124pB212;pB2129pB012:pB0120f0O5pB0129Q3XeQ3YQ19f_f\Q1qf_f]f<f1O1Q1qf4f2O1faQ1qpB1000f0fDO1Q1qQ3IpB2126pB212<pB2129pB012:pB0120f0O5pB0129Q3ZeO4O4O4O4O4O4O4O4O4O4pB2126pB2125pB2124pB2123pB2122pB212=pB212>pB212=pB212>pB212<pB212>pB212;pB212>pB2127pB212>pB0121f0O6pB012>f0O6pB0121f0O6pB012>fCO6pB0129pB0126f0O5pB012>pB0125f0O5pB0126pB0124f0O5pB0125pB0123f0O5pB0124pB0122f0O5pB0123pB012=f0O5pB0122pB012<f0O5pB012=pB012;f0O5pB012<pB0127f0O5pB012;pB0121f0O5pB0127i2?2H1pB012?pB0128i2@1HpB012@f6Q10f2O1f2g003hS3df9f8f7f6f5O5Q3df5f9f8f7f4O5pB1000pB1000pB1000pB1000ei2A2E'pB012Ai2B2A'pB012Bi2C1EpB012Ci2D1DpB012Di2E1CpB012Ei2F1BpB012Fi2G1ApB012Go").
Qed.

Section TAFIN.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (m bm : aptr) (ai : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis HP : x_pend X = None.
Hypothesis HF : x_fresh X = None.
Hypothesis Hm : s_groups st !! bm = Some (mkGhdr (Some m) ai).
Hypothesis HEAD : head_of (LS (LActive (m_sizeclass (MR st m)))) = Some m.
Let mask := m_avail (MR st m).
Hypothesis MNZ : mask <> 0.
Let first := lowbit mask.
Let idx := ctz32 first.
Let st' := upd_meta m (m_set_avail (mask - first)) st.

Lemma tafin_listed : In m (LS (LActive (m_sizeclass (MR st m)))).
Proof. destruct (LS (LActive (m_sizeclass (MR st m)))); cbn in HEAD; [discriminate|]. inversion HEAD. left. reflexivity. Qed.

Theorem ta_fin_ok :
  INVL (xpend X (Some (fst bm, sstart (MR st m) idx))) st' L BL LS
  /\ 0 <= idx <= m_last_idx (MR st m) /\ first <> 0 /\ 0 <= first
  /\ UNIT * size_class (m_sizeclass (MR st m)) <= get_stride (MR st m).
Proof.
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  pose proof (ig_ok _ _ _ IG _ _ _ Hm) as GO. pose proof (g_masks _ _ _ _ _ _ GO) as (M1 & M2 & M3 & M4 & M5 & M6).
  pose proof (g_li _ _ _ _ _ _ GO) as LI. pose proof (g_ai _ _ _ _ _ _ GO) as AI.
  assert (Hmh : hosts st bm m) by (exists ai; exact Hm).
  assert (MPOS : 0 < mask) by (unfold mask in *; lia).
  destruct (lowbit_idiom mask MPOS) as (k0 & K0 & EL & EC & TB & A0 & TA).
  assert (Eidx : idx = k0) by (unfold idx, first; exact EC).
  assert (Hk0 : k0 <= ai) by (apply M3; [exact K0| exact TB]).
  assert (NU : UNIT * size_class (m_sizeclass (MR st m)) <= get_stride (MR st m)).
  { destruct (g_sc _ _ _ _ _ _ GO) as [[Hsc _]|(E63 & _)].
    - destruct (Z.lt_ge_cases (get_stride (MR st m)) (UNIT * size_class (m_sizeclass (MR st m)))) as [LT|GE]; [| exact GE].
      exfalso. destruct (g_under _ _ _ _ _ _ GO ltac:(rewrite HF; discriminate) ltac:(lia) LT) as [A _]. unfold mask in MNZ. exact (MNZ A).
    - rewrite E63. change (size_class 63) with 0. pose proof (stride_ge _ _ _ IG _ _ Hmh) as [SG _]. unfold UNIT in *. lia. }
  assert (Ef : st' = upd_meta m (fun r => m_set_avail (mask - first) (m_set_freed (m_freed (MR st m)) r)) st).
  { unfold st', upd_meta, MR. destruct (get_meta_rec st m); reflexivity. }
  rewrite Ef.
  assert (FNZ : first <> 0 /\ 0 <= first) by (unfold first; rewrite EL; clear -K0; pose proof (Z.pow_pos_nonneg 2 k0); split; [lia| apply Z.pow_nonneg; lia]).
  rewrite Eidx.
  pose proof (stride_ge _ _ _ IG _ _ Hmh) as [SG _].
  split; [| split; [clear -K0 Hk0 AI; lia| split; [exact (proj1 FNZ)| split; [exact (proj2 FNZ)| exact NU]]]]. replace X with (mkX (x_idle X) (x_zomb X) (x_pend X) (x_orph X) (x_fresh X)) at 1 by (destruct X; reflexivity).
  apply (INVL_mask_change X st L BL LS m bm ai (mask - first) (m_freed (MR st m)) (Some (fst bm, sstart (MR st m) k0)) INV Hm).
  - unfold first. split; [exact A0|]. split; [exact M2|]. split; [| split; [exact M4| split; [| exact M6]]].
    + intros i Hi. unfold tbit. rewrite TA by exact Hi. rewrite Bool.andb_true_iff. intros [H _]. exact (M3 i Hi H).
    + intros i Hi. unfold tbit. rewrite TA by exact Hi. rewrite Bool.andb_true_iff. intros [H _]. exact (M5 i Hi H).
  - intros j Hj. cbn zeta. unfold first, tbit. rewrite TA by (clear -Hj; lia).
    pose proof (is_part _ _ _ IS _ _ _ j Hm Hj) as P. cbn zeta in P. rewrite HP in P. rewrite (slot_start'_eq _ _ _ IM _ _ _ Hmh) in P |- *.
    unfold tbit in P. destruct (Z.eqb_spec k0 j) as [<-|NE].
    + eapply one5_A_to_E; [exact TB| rewrite TB; cbn; discriminate| reflexivity| exact P].
    + rewrite Bool.andb_true_r. eapply one5_iff; [reflexivity| reflexivity| reflexivity| reflexivity| | exact P].
      split; [discriminate|]. intros E. exfalso. inversion E.
      destruct (Z.lt_total k0 j) as [LT|[EQ|LT]]; [| lia|].
      * pose proof (sstart_lt _ _ _ IG _ _ k0 j Hmh LT) as SL. clear -SL SG H0. unfold UNIT in *. lia.
      * pose proof (sstart_lt _ _ _ IG _ _ j k0 Hmh LT) as SL. clear -SL SG H0. unfold UNIT in *. lia.
  - right. split; [rewrite HP; discriminate|]. intros s Hs. inversion Hs. subst s. exists k0. split; [clear -K0 Hk0 AI; lia|]. rewrite (slot_start'_eq _ _ _ IM _ _ _ Hmh). reflexivity.
  - intros _ sc Hin Hnh. exfalso. destruct (il_active _ _ IL sc m Hin) as (_ & _ & Esc). subst sc. exact (Hnh (eq_sym HEAD)).
  - intros _ _ NI. exfalso. apply NI. eexists. exact tafin_listed.
  - intros _ Hsc LT. exfalso. clear -LT NU. lia.
Qed.
End TAFIN.





Section SETAI.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (m b : aptr) (ai ai' : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hm : s_groups st !! b = Some (mkGhdr (Some m) ai).
Hypothesis Hai' : ai <= ai' <= m_last_idx (MR st m).
Hypothesis AV : forall i, 0 <= i -> tbit (m_avail (MR st m)) i = true -> i <= ai'.
Hypothesis LISTED : ai' < m_last_idx (MR st m) -> In m (LS (LActive (m_sizeclass (MR st m)))).
Let st' := Malloc.set_groups (<[b := mkGhdr (Some m) ai']> (s_groups st)) st.

Lemma sa_lookup bb : s_groups st' !! bb = if aptr_eqb bb b then Some (mkGhdr (Some m) ai') else s_groups st !! bb.
Proof.
  unfold st'. cbn. destruct (aptr_eqb_spec bb b) as [->|NE]; [rewrite lookup_insert_eq| rewrite lookup_insert_ne by congruence]; reflexivity.
Qed.
Lemma sa_hosts bb x : hosts st' bb x <-> hosts st bb x.
Proof.
  unfold hosts. rewrite sa_lookup. destruct (aptr_eqb_spec bb b) as [->|NE]; [| tauto].
  split; intros [a H]; [rewrite Hm; inversion H; subst; eexists; reflexivity| rewrite Hm in H; inversion H; subst; eexists; reflexivity].
Qed.
Lemma sa_live x : live_group st' x <-> live_group st x.
Proof. unfold live_group. split; intros [bb H]; exists bb; apply sa_hosts; exact H. Qed.

Theorem INVL_set_ai : INVL X st' L BL LS.
Proof.
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  pose proof (ig_ok _ _ _ IG _ _ _ Hm) as GO. pose proof (g_ai _ _ _ _ _ _ GO) as AI.
  assert (GNE : forall bb h, s_groups st' !! bb = Some h -> (bb = b /\ h = mkGhdr (Some m) ai') \/ (bb <> b /\ s_groups st !! bb = Some h)).
  { intros bb h. rewrite sa_lookup. destruct (aptr_eqb_spec bb b) as [->|NE]; [intros H; inversion H; auto| auto]. }
  assert (GN : forall bb, s_groups st' !! bb <> None <-> s_groups st !! bb <> None).
  { intros bb. rewrite sa_lookup. destruct (aptr_eqb_spec bb b) as [->|NE]; [rewrite Hm; split; discriminate| tauto]. }
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - destruct IR; constructor; try assumption.
    intros rid Ho. destruct (ir_orph rid Ho) as (r & Hr & K & NG). exists r. split; [exact Hr|]. split; [exact K|].
    intros bb Hbb. rewrite sa_lookup. destruct (aptr_eqb_spec bb b) as [->|NE]; [| exact (NG bb Hbb)]. specialize (NG b Hbb). rewrite Hm in NG. discriminate.
  - destruct IA; constructor; try assumption.
    intros sc Hsc. change (usage st' sc) with (usage st sc). rewrite (ia_usage sc Hsc). unfold gcnt.
    change (s_groups st') with (<[b:=mkGhdr (Some m) ai']> (s_groups st)).
    rewrite <- (zsum_perm _ _ (Permutation_map _ (map_to_list_delete (s_groups st) b _ Hm))).
    rewrite <- (zsum_perm _ _ (Permutation_map _ (map_to_list_delete (<[b:=mkGhdr (Some m) ai']> (s_groups st)) b (mkGhdr (Some m) ai') ltac:(apply lookup_insert_eq)))).
    cbn [map zsum fold_right snd g_meta]. rewrite delete_insert_eq. reflexivity.
  - destruct IM as [Q1 Q2 Q3 Q4 Q5]; constructor; try assumption.
    + intros x bb Hx. destruct (Q2 x bb Hx) as [H|H]; [left; apply sa_hosts; exact H| right; exact H].
    + intros bb h Hbb. apply GNE in Hbb as [[-> ->]|[NE Hbb]]; [| exact (Q3 bb h Hbb)].
      exists m. cbn [g_meta g_active_idx]. split; [reflexivity|]. split; [exact (hosts_mem _ _ _ (mkIM _ _ _ Q1 Q2 Q3 Q4 Q5) _ _ (ex_intro _ ai Hm))| change (MR st' m) with (MR st m); lia].
    + intros z Hz. destruct (Q5 z Hz) as (A1 & A2 & A3 & bz & A4 & A5). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
      exists bz. split; [exact A4|]. rewrite sa_lookup. destruct (aptr_eqb_spec bz b) as [->|NE]; [rewrite Hm in A5; discriminate| exact A5].
  - destruct IL as [L1 L2 L3 L4 L5 L6 L7 L9]; constructor; try assumption.
    + intros h. apply (dll_ext_metas st st' eq_refl). apply L2.
    + intros sc x Hx. destruct (L7 sc x Hx) as (B1 & B2 & B3). split; [exact B1|]. split; [apply sa_live; exact B2| exact B3].
  - destruct IG as [G1 G2 G3 G4 G5]; constructor.
    + intros x bb aix Hbb. apply GNE in Hbb as [[-> E]|[NE Hbb]].
      * inversion E. subst x aix. destruct GO; constructor; change (MR st') with (MR st); try assumption.
        -- lia.
        -- destruct g_masks as (W1 & W2 & W3 & W4 & W5 & W6). split; [exact W1|]. split; [exact W2|]. split; [exact AV|]. split; [exact W4|]. split; [exact W5|].
           intros i Hi. apply W6. lia.
        -- intros NF Hlt. apply LISTED. exact Hlt.
        -- intros Hsc0. pose proof (g_full0 Hsc0). lia.
      * apply (group_ok_ext X st st'); [reflexivity| reflexivity| auto| exact (G1 x bb aix Hbb)].
    + intros bb aix Hbb. apply GNE in Hbb as [[_ E]|[NE Hbb]]; [discriminate| exact (G2 bb aix Hbb)].
    + intros m1 m2 b1 b2 ai1 ai2 H1 H2 P1 P2 Esc. change (MR st') with (MR st) in P1, P2, Esc.
      apply GNE in H1 as [[-> E1]|[N1 H1]]; apply GNE in H2 as [[-> E2]|[N2 H2]].
      * inversion E1. inversion E2. subst. reflexivity.
      * inversion E1. subst m1 ai1. eapply G3; [exact Hm| exact H2| lia| exact P2| exact Esc].
      * inversion E2. subst m2 ai2. eapply G3; [exact H1| exact Hm| exact P1| lia| exact Esc].
      * eapply G3; eassumption.
    + intros rid r Hr K Ho. destruct (G4 rid r Hr K Ho) as (x & Hx & Hml). exists x. split; [apply sa_hosts; exact Hx| exact Hml].
    + intros bb h Hbb. apply GNE in Hbb as [[-> _]|[NE Hbb]]; [exact (G5 _ _ Hm)| exact (G5 bb h Hbb)].
  - destruct IS as [S1 S2 S3 S4 S5 S6]; constructor; try assumption.
    + intros s x i Hs. destruct (S1 s x i Hs) as (B1 & B2 & B3). split; [apply sa_live; exact B1| auto].
    + intros bb x i Hbb Hi. apply (S2 bb); [apply sa_hosts; exact Hbb| exact Hi].
    + intros bb x aix i Hbb Hi. cbn zeta. change (MR st') with (MR st) in Hi |- *.
      eapply one5_iff; [reflexivity| reflexivity| reflexivity| apply iff_sym; apply GN| reflexivity|].
      apply GNE in Hbb as [[-> E]|[NE Hbb]]; [inversion E; subst x aix; exact (S3 b m ai i Hm Hi)| exact (S3 bb x aix i Hbb Hi)].
  - destruct ISH as [D1 D2 D3 D4 D5 D6]; constructor; try assumption.
    + intros bb x i Hbb Hi. apply (D3 bb x i); [apply sa_hosts; exact Hbb| exact Hi].
    + intros bb x o Hbb Ho. apply (D4 bb x o); [apply sa_hosts; exact Hbb| exact Ho].
    + intros bb x p i Hbb Hml Hs. apply (D5 bb x p i); [apply sa_hosts; exact Hbb| exact Hml| exact Hs].
Qed.
End SETAI.


Lemma span_loop_ge f : forall cnt span size, cnt <= span_loop f cnt span size.
Proof. induction f as [|f IH]; intros; cbn; [lia|]. destruct (_ <? _); [| lia]. pose proof (IH (cnt + 1) (span + size) size). lia. Qed.
