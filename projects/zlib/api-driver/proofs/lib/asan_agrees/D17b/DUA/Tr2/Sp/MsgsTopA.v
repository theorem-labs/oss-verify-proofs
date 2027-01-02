(*                      (api r2         , ASan pin         , lps         ;                      ,           's word       ;
   rows A_A16, A_A20, A_A22):                            = the r2 twin (            same base name, same names) of        
   D17b/DUA/Sp/MsgsTopA.v (replay-free by grep -c). Made by           's mkone_a1 recipe in my                (relabel_a1:
   1 LIT row; repath_a1: 5 From lines, 1 qualified name; no           pass) and HAND ROW 2 (                        , as for
   r2's D6A/GlobShzA): msgs_rows_okb's page bound, which relabel wrote as Allocator::ReInitialize + 0x170, is
   (AddrA.seg1_lo + 0x1000), the end page of the R segment. No proof line changed.
   SPLIT OF 11-15 MsgsTopA (                 ): msgs_topA, the one item that needs GlobShzTopA, moved unchanged to the new
   leaf D17b/DUA/Tr2/Sp/MsgsTopTopA; msgs_lawA, msgs_rows_okb, msgs_rows_okb_true and msgs_rowsA stay here word for word,
   so the arm tops that state MSGS (A_A16, A_A20, A_A22) build before EkitPresA / UnregA / ExitA. *)
(*           (ASan layer, r0           ,        's MSGS_A (       item 3); note rfi1fit): the global shadow of the
   inflate texts strm->msg may point at. Every copy J6A/MsgA.msgA_addrs lists for a message id 10 .. 27 is a row of
   GlobShzA.ASAN_GLOBALS_A whose size is the text's length plus its NUL, in .rodata (none of the five RELRO globals),
   so GlobShzA.glob_okA gives its shz and its window, as for        's MSTR (note d2w2,       ).
     [msgs_lawA glob_shzA]: the law an arm takes over its abstract glob_shzA (note_msg on an inflate stream; arms 13,
       15, 16, 18, 20 ..), next to        's image-only MSGB_A;
     [msgs_rowsA]: the rows, checked once by computation;
     [msgs_topA]: the law at the composition's glob_shzA (GlobShzTopA.glob_shzTopA): r2: in Sp/MsgsTopTopA.
   Statements and proofs only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
(* r2 (          split): no GlobShzTopA here; msgs_topA, its one user, is in Sp/MsgsTopTopA *)
Import ListNotations.
Open Scope Z_scope.

Section MsgsTopA.
Context {rc : runConstT}.

(** the law: at a memory where the image globals' shadow is as start-up left it, each copy of an inflate text has its
    shadow addressable over the text and its NUL, and its 64-byte window (what the string interceptors read) *)
Definition msgs_lawA (glob_shzA : (word -> option byte) -> Prop) : Prop :=
  forall m, mem_inv psegs m -> glob_shzA m -> forall msg p, 10 <= msg <= 27 -> In p (MsgA.msgA_addrs msg) ->
    shz psegs m p (Prelim.zlength (ZApiMisc.zmsg msg) + 1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m p (Prelim.zlength (ZApiMisc.zmsg msg) + 1).

(** the rows, as one boolean over the 18 ids and their copies; "below the R segment's end page" (a page bound, which
    S17 does not move) keeps every copy out of the RELRO globals at either set *)
Definition msgs_rows_okb : bool :=
  forallb (fun msg =>
    forallb (fun p =>
      existsb (fun r => (fst r =? p) && (snd r =? Prelim.zlength (ZApiMisc.zmsg msg) + 1)) GlobShzA.ASAN_GLOBALS_A
      && (p <? (AddrA.seg1_lo + 0x1000)))
      (MsgA.msgA_addrs msg))
    (map Z.of_nat (seq 10 18)).

Lemma msgs_rows_okb_true : msgs_rows_okb = true.
Proof. vm_compute. reflexivity. Qed.

Lemma msgs_rowsA : forall msg p, 10 <= msg <= 27 -> In p (MsgA.msgA_addrs msg) ->
  In (p, Prelim.zlength (ZApiMisc.zmsg msg) + 1) GlobShzA.ASAN_GLOBALS_A /\ ~ GlobShzA.relro_globA p.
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

(* r2 (          split): [msgs_topA] (the law at GlobShzTopA.glob_shzTopA) is in Sp/MsgsTopTopA, word for word, so
   that this module needs no GlobShzTopA (EkitPresA / UnregA / ExitA) and the arm tops that state MSGS can build *)
End MsgsTopA.
