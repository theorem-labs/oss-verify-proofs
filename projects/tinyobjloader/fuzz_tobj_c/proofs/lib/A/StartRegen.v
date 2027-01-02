(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 from the start-up checks of A/e8.v, A/Start2.v and A/Start3.v: each check over the states of A/StartRegenS.v, for both values of CONFIG_RSEQ, with the facts of those states that the first start-up segments read and the restatements of L_hm as S_hm and of T_hm2 as S_hm2, proved per value as A/e8.v and A/Start2.v proved them of the recorded states; the relaunch rule's leaf-keyed form shown to give each recorded exit and hand-off state back from the recorded sources. *)
(* Modified by Theorem Labs, 2026-12: its lemmas are now in A/StartRegen_a.v and A/StartRegen_b.v, which it exports, so that they compile side by side. *)
(* The checks that A/e8.v (Start1), A/Start2.v and A/Start3.v make of the recorded start-up
   states, made of the states A/StartRegenS.v computes, each for both values of CONFIG_RSEQ
   ([intros [|]]): every run reaches the state the next step starts from, and every recorded CFG
   check holds of the relaunched cut and exit states.  With them, the facts of those states the
   segments' proofs read (next variables, lenient flags, stack-pointer facts) and the two
   restatements ([restate_hm]: [L_hm r] as [S_hm r]; [restate_hm2]: [T_hm2 r] as [S_hm2 r]), by
   the proofs A/e8.v and A/Start2.v gave them over the recorded states, each computation on a
   state destructing [r] first.
   Two files that compile side by side hold them, none uses another:
   A/StartRegen_a.v and A/StartRegen_b.v. *)
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.A Require Export StartRegen_a StartRegen_b.
