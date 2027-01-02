(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamAccessAU StreamViewAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations. Local Open Scope Z_scope.
Section Open.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (LA LBL:list (aptrA*Z*Z))
 (HA:Z->option Z) (idx:N) (z:zstrm) (ist:inflate_state) (hn pv lo:Z) (sp:word).
Let bl:=LBa F LA LBL.
Let lm:=LibRepA.bmapA (d_blocks d) LBL.
Hypotheses (heap:AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) bl m)
 (rep:LibRepFullA.librepFullAH HA m d (pws c) LA LBL) (flo:ATOP<=lo)
 (small:(idx<16)%N) (slot:nthN idx (d_h d) h_empty={|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z ist);h_n:=hn|})
 (ptr:nthN idx (pws c) 0=pv).
Lemma stream : ZiRepA.srep_infA m lm HA pv z ist /\ LibRepA.CARS ist /\
 (exists b,In b (ac_lb F++LA) /\ ab3_addr b<=pv /\ pv+112<=ab3_addr b+ab3_size b) /\
 A_irwStmt.zi_apartA lm pv ist lo sp /\ A_irwStmt.zi_strm_fpA R m lm pv ist.
Proof.
 pose proof rep as (_ & (_ & slots) & _ & _ & _ & _ & hlen & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & car & _) & _).
 pose proof (slots (N.to_nat idx) ltac:(lia)) as sr. rewrite <-!nthN_nth,slot,ptr in sr. destruct sr as (_ & _ & ar & sr).
 pose proof (StreamViewAU.arena F LA LBL pv ar) as obj. destruct ar as (b & ib & bptr & size).
 split;[exact sr|]. split.
 - apply (car {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z ist);h_n:=hn|} z ist);[|reflexivity].
   rewrite <-slot,nthN_nth;apply nth_In;lia.
 - split.
   + exists b;split;[apply in_or_app;right;apply A_minvA.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact ib|unfold ab3_addr,ab3_size in *;lia].
   + assert (block:forall id blk,lm id=Some blk -> In blk (ac_lb F++LA++LBL)).
     { intros id blk eqb;apply in_or_app;right;apply in_or_app;right;eapply LibRepAP.bmapA_In;exact eqb. }
     destruct obj as (pid & addr & sz & member & lower & upper).
     pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap member) as (_ & _ & lt). change (addr+sz<=ATOP) in lt.
     split.
     * constructor;[right;cbn;lia|]. apply StreamAccessAU.block_ranges. intros id blk _ eqb;right;cbn [snd].
       pose proof (blkA_range AI _ _ _ F LA LBL m _ heap (block id blk eqb));lia.
     * split.
       -- intros P n H1 H2 H3. eapply (StreamAccessAU.slice AI _ _ _ _ _ pid addr sz P n);[exact heap|exact member|lia|lia|lia].
       -- intros id [[bid a] n] _ eqb P len H1 H2 H3. eapply (StreamAccessAU.slice AI _ _ _ _ _ bid a n P len); [exact heap| |exact H1|exact H2|exact H3].
          exact (In_LBa_l F LA LBL _ (block id _ eqb)).
Qed.
End Open.
