(*                      (                      ,            's YES       ;               row 288): r2 AU kit
   D17b/DUAU/Tr2/Sp/MsgsTopA.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.MsgsTopA: the 11-15       Both
   DUA/Sp/MsgsTopA.v by            's                  (TOOLS a6ae4f0b: port_r4 +             + retarget_r5; namecheck / decscan /
   hexdec clean; dsl_step-class check 0), the 11-15 names. KEPT with their 11-15 statements: msgs_lawA (the law an arm takes,
   MSGS : msgs_lawA glob_shzA), msgs_rows_okb, msgs_rows_okb_true (vm_compute over r2's AU J6A/MsgA.msgA_addrs and the AU
   GlobShzA.ASAN_GLOBALS_A table, so the rows are checked by content on the AU pin), msgs_rowsA. RETARGET: msgs_rows_okb's page bound
   (the R segment's end page, an 11-15 literal) = AddrAU.seg0_hi + 0x1000 (the ACI_RSEG bound; not the REVIEW suggestion
   f___do_fini + 0x70). DEFERRED (                  ): msgs_topA and its GlobShzTopA import (no AU GlobShzTopA yet; the
   composition C-INST / C-TOP proves the law at its glob_shzA). *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b6 (                ), seat of               both twin of                   (template md5         ); made by                         *)
(*           (ASan layer, r0           ,        's MSGS_A (       item 3); note rfi1fit): the global shadow of the
   inflate texts strm->msg may point at. Every copy J6A/MsgA.msgA_addrs lists for a message id 10 .. 27 is a row of
   GlobShzA.ASAN_GLOBALS_A whose size is the text's length plus its NUL, in .rodata (none of the five RELRO globals),
   so GlobShzA.glob_okA gives its shz and its window, as for        's MSTR (note d2w2,       ).
     [msgs_lawA glob_shzA]: the law an arm takes over its abstract glob_shzA (note_msg on an inflate stream; arms 13,
       15, 16, 18, 20 ..), next to        's image-only MSGB_A;
     [msgs_rowsA]: the rows, checked once by computation;
     [msgs_topA]: the law at the composition's glob_shzA (GlobShzTopA.glob_shzTopA).
   Statements and proofs only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* r2: the R segment's page bound, AddrAU.seg0_hi + 0x1000 *)
Import ListNotations.
Open Scope Z_scope.

Section MsgsTopA.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** the law: at a memory where the image globals' shadow is as start-up left it, each copy of an inflate text has its
    shadow addressable over the text and its NUL, and its 64-byte window (what the string interceptors read) *)
Definition msgs_lawA (glob_shzA : (word -> option byte) -> Prop) : Prop :=
  forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> glob_shzA m -> forall msg p, 10 <= msg <= 27 -> In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg) + 1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg) + 1).

(** the rows, as one boolean over the 18 ids and their copies; "below the R segment's end page" (a page bound, which
    S17 does not move) keeps every copy out of the RELRO globals at either set *)
Definition msgs_rows_okb : bool :=
  forallb (fun msg =>
    forallb (fun p =>
      existsb (fun r => (fst r =? p) && (snd r =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg) + 1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A
      && (p <? AddrAU.seg0_hi + 0x1000))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg))
    (map Z.of_nat (seq 10 18)).

Lemma msgs_rows_okb_true : msgs_rows_okb = true.
Proof. vm_compute. reflexivity. Qed.

Lemma msgs_rowsA : forall msg p, 10 <= msg <= 27 -> In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg) ->
  In (p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg) + 1) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.relro_globA p.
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

(* r2 (                  ): msgs_topA (the law at the composition's glob_shzA, 11-15 l.60-65, the only user of GlobShzTopA)
   is DEFERRED to the composition (C-INST / C-TOP), or to an additive edition once AU GlobShzTopA exists. *)
End MsgsTopA.
