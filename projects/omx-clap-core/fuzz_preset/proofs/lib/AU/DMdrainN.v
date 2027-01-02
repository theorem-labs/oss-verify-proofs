(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10-31: from proofs/plugin-hostd/fuzz_reply/lib/B/DMdrainN.v (file sha256 8b0c9a18140a) onto omx-clap-core/fuzz_preset's ASan+UBSan image B' (fuzz_preset.asan-ubsan, pin d663f82d7f48, twin c90d4fa54d43); module paths changed; reply's image-instance names mapped to preset's B' instance (AGif2reply / AImg_reply -> AGif2cgif / AImg_cgif) and its image-row names to preset's (ReplyImg_* -> PresetImg_*, *reply -> *preset); its 0 image numerals moved by symbol from fuzz_reply.asan-ubsan (pin 10ffb5f9202a) to B' (port_addr_check 3d2eee813cce predictions; object addresses written in decimal by the same symbol map), and 1 addresses named in comments; comment references to people and refs dropped; no other numeral changed. *)
(* Modified by Theorem Labs, 2026-10: from proofs/cgif/cgif_file_fuzzer/lib/DMdrainN.v (Quarantine::Drain walk set; file sha256 1377526521b4) onto plugin-hostd/fuzz_reply's asan image (unstripped fuzz_reply.asan, sha256 d751b179ea49; pin 42c58610e125); module paths changed; its 0 image addresses moved by code-verified function pairs (0 port_addr_check e55e1b52a8a0 MAPS predictions, each code one re-derived by the internal file funcpair.py; 0 code pcs the tool read as sizes, by the internal file funcpair.py), and 1 pcs named in comments; no other numeral changed. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/plugin-hostd/fuzz_reply/lib/A/DMdrainN.v, with its module paths changed (lib.A to lib.B; the image twins A<r> to Y<r>), and its fuzz_reply.asan-ubsan addresses relocated from fuzz_reply.asan (1 numerals; per-numeral report). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: other line numbers in 1 comment. *)
(* Modified by Theorem Labs, 2026-12: 1 line number in comments corrected. *)
(* Theorem Labs, 2026-10-30 (lane B1, WalkB1): the dequeue loop's premise DMdeq.deq_pre (DMdeq.v:686-713) at the
   loop head 0x34558 on the NO-MERGE arm, where Recycle's test sends the drain straight to the loop
   (YFgj.at_L0, YFgj.v:307-325, the third case of DMsegD.postDm): the extracted list is empty and the kept list
   is the transferred quarantine (the global cache's batches followed by the thread cache's).
   Plus [lcn_relink], the list fact the transfer needs: the global list's last next word is rewritten to the
   thread list's first batch (YFgj.at_L0's last clause), which turns two linked lists into one.
   rule 24: no function proved (kind: the premise of a loop already walked, DMdeq.tfib_deq_ok; the lane's reuse
   search is the internal file LOOKUP-B1-drain.txt, `proof-index MergeBatches Recycle QuarantineCallback_Recycle Drain`
   2026-10-29T23:07:48Z exit 0, rule-24 check B1LookupCheck CONFIRM).
   Additive: no existing file is touched. *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s YO0d.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YP0j.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YN3v YI04.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK04 YA0i YA0n YA0o YA0p YA0q.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YG00 YG0a YG01 YG04 YG02 YG06 YG07 YG03 YG0f YG0v YG0n YG0d YG0s YG0q YG0o.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YB1v YB1q YB1t YF0l YF0m YF0x YFl0 YFl1.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YO0a.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YB1w YFeq YFew YFeu YFey.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YM05 YGcfNames YG00cf.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU Require Import DMwalkIF DMdrainQ.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU Require DMdeq. From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YFer.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Ltac splits := repeat lazymatch goal with |- _ /\ _ => split end.
Local Set Warnings "-abstract-large-number".
Open Scope Z_scope.
Section c. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.

Lemma la_cons2 : forall ly a b l, la ly (a :: b :: l) = la ly (b :: l).
Proof. intros ly a b l. unfold la. cbn [rev]. rewrite <- app_assoc. cbn [app]. destruct (rev l); reflexivity. Qed.

(* The transfer: a linked list whose last next word has been rewritten to [z'] is a linked list ending in [z']. *)
Lemma lcn_relink : forall ly iw m l z',
lcn ly iw m l 0 -> (l <> [] -> val_mem tfibsegs m (la ly l) 8 z') -> lcn ly iw m l z'.
Proof.
intros ly iw m l. induction l as [|b t IH]; intros z' HL HZ; [exact I|].
destruct t as [|b2 t2].
- cbn [lcn] in *. destruct HL as [Hb _]. destruct Hb as (V0 & V8 & V16 & VS). split; [|exact I].
  unfold bcell, fa. split; [| split; [exact V8 | split; [exact V16 | exact VS]]].
  pose proof (HZ ltac:(discriminate)) as V. unfold la in V. cbn [rev app] in V. exact V.
- cbn [lcn] in HL |- *. destruct HL as [Hb Ht]. split.
  + unfold fa in *. exact Hb.
  + apply IH; [exact Ht|]. intros _. rewrite <- (la_cons2 ly b b2 t2). exact (HZ ltac:(discriminate)).
Qed.

Section nm.
Variables (W : world tfibsegs) (ly : alayout) (regs1 : bvmap 5 word) (mem1 : word -> option byte).
Variable Lk : list batch.
Variable iw : chunk -> Z.
Let m1 := mrestrict (w_H W) mem1.
Let sp1 : Z := bv_unsigned (getr regs1 2).
(* the batch facts, in deq_pre's form (the transferred quarantine) *)
Hypothesis HLY : layout_ok ly.
Hypothesis HBF : forall b, In b Lk ->
  ly_prim ly <= addrb ly b /\ addrb ly b + kBatchBytes <= ly_space ly + kSpaceSize /\ addrb ly b mod 8192 = 0 /\ kBatchBytes <= b_bytes b.
Hypothesis HND : List.NoDup (map b_self Lk).
Hypothesis HSUM : sum_bytes Lk <= 2 ^ 31.
(* Recycle's frame *)
Hypothesis Hsp : ly_stk_lo ly + DRSTACK <= sp1 /\ sp1 + LFRAME <= ly_stk_hi ly.
Hypothesis HAL : sp1 mod 16 = 0.
Hypothesis HPRS : forall a, sp1 - DRSTACK <= a < sp1 + LFRAME -> apresent (w_H W) mem1 a.
Hypothesis Htp : getr regs1 4 = w64 TFIB_TP.
Hypothesis Hra : YK0s.ret_ok (getr regs1 1).
(* YFgj.at_L0's registers (a4 = a5 = 0: the temp list is empty on this arm) *)
Hypothesis R10 : getr regs1 10 = w64 A_QUAR.
Hypothesis R11 : getr regs1 11 = w64 kQuarantineMin.
Hypothesis R14 : getr regs1 14 = w64 0.
Hypothesis R15 : getr regs1 15 = w64 0.
Hypothesis R16 : getr regs1 16 = w64 (Z.of_nat (length Lk)).
Hypothesis R5 : getr regs1 5 = w64 (fa ly Lk 0).
(* YFgj.at_L0's cells *)
Hypothesis CQW : val_mem tfibsegs m1 (A_QUAR + 152) 4 257.
Hypothesis CQS : val_mem tfibsegs m1 (A_QUAR + 160) 8 (Z.of_nat (length Lk)).
Hypothesis CQF : val_mem tfibsegs m1 (A_QUAR + 168) 8 (fa ly Lk 0).
Hypothesis CQL : val_mem tfibsegs m1 (A_QUAR + 176) 8 (la ly Lk).
Hypothesis CQB : val_mem tfibsegs m1 (A_QUAR + 184) 8 (sum_bytes Lk).
Hypothesis CT8 : val_mem tfibsegs m1 (sp1 + 8) 8 0.
Hypothesis CT24 : val_mem tfibsegs m1 (sp1 + 24) 8 0.
Hypothesis CLK : lcn ly iw m1 Lk 0.

Theorem deq_pre_nomerge : DMdeq.deq_pre W ly regs1 mem1 [] Lk.
Proof.
constructor.
- exact HLY.
- intros b Hb. cbn [app] in Hb. exact (HBF b Hb).
- cbn [app]. exact HND.
- cbn [app]. exact HSUM.
- exact Hsp.
- exact HAL.
- exact HPRS.
- exact Htp.
- exact Hra.
- exact R10.
- exact R11.
- cbn [length Z.of_nat]. exact R14.
- cbn [YFer.lastaddr rev]. exact R15.
- exact R16.
- rewrite <- fa_firstaddr. exact R5.
- exact CQW.
- exact CQS.
- rewrite <- fa_firstaddr. exact CQF.
- rewrite <- la_lastaddr. exact CQL.
- exact CQB.
- intros i b Hi. destruct i; discriminate.
- intros i b Hi. split.
  + exact (lcn_next ly iw m1 Lk i b CLK Hi).
  + exact (lcn_size ly iw m1 Lk 0 i b CLK Hi).
- cbn [YFer.firstaddr]. exact CT8.
- cbn [sum_bytes fold_right]. exact CT24.
Qed.
End nm.
End c.
