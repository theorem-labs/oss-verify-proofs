(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.    
Import ListNotations.
Open Scope Z_scope.

Section MsgsTopA.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.



Definition msgs_lawA (glob_shzA : (word -> option byte) -> Prop) : Prop :=
  forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m -> glob_shzA m -> forall msg p, 10 <= msg <= 27 -> In p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZApiMisc.zmsg msg) + 1)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZApiMisc.zmsg msg) + 1).



Definition msgs_rows_okb : bool :=
  forallb (fun msg =>
    forallb (fun p =>
      existsb (fun r => (fst r =? p) && (snd r =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZApiMisc.zmsg msg) + 1)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A
      && (p <? AddrAU.seg0_hi + 0x1000))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg))
    (map Z.of_nat (seq 10 18)).

Lemma msgs_rows_okb_true : msgs_rows_okb = true.
Proof. vm_compute. reflexivity. Qed.

Lemma msgs_rowsA : forall msg p, 10 <= msg <= 27 -> In p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg) ->
  In (p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZApiMisc.zmsg msg) + 1) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.GlobShzA.relro_globA p.
Proof.
  intros msg p R I. pose proof msgs_rows_okb_true as B. unfold msgs_rows_okb in B.
  rewrite forallb_forall in B.
  assert (IM : In msg (map Z.of_nat (seq 10 18))).
  { replace msg with (Z.of_nat (Z.to_nat msg)) by lia. apply in_map. apply in_seq. lia. }
  specialize (B msg IM). rewrite forallb_forall in B. specialize (B p I).
  apply andb_true_iff in B as [EX NR]. apply existsb_exists in EX as ([P n] & IN & EQ).
  cbn [fst snd] in EQ. apply andb_true_iff in EQ as [E1 E2]. apply Z.eqb_eq in E1, E2. subst P n.
  split; [exact IN|].
  unfold GlobShzA.relro_globA. apply Z.ltb_lt in NR. lia.
Qed.



End MsgsTopA.
