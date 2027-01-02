(*                     (row A_A06;                 row 14, RULED         the     's place,           's table):
        verbatim copy of                         l.50-68 (image-free note-line facts);            
   The ASan home of arm 6's note line "def_setdict n=%lu rc=%d adler=%08lx\n" (r2 dsl.c           the same line;      
   ZArmsGen.op_def_setdict and Printf_zfmts.ZF_def_setdict_n unchanged), for A6_setdictA, which used to Require the UBSan
   arm-6 module D17b.DU.Sp.A6 for these four items only. Names, statements and proofs are the 11-15 ones, with ONE proof
   change: l.59's `hexw_length 8 adler ltac:(lia)` is `hexw_length 8 adler` here, because the placed helper (P_A13_line's,
   = 11-15 D17b/DP/Sp/P_fr_mut2.v l.56: (w <= length (hexw w v) <= w + 20)%nat) has no `(w <= 20)%nat` premise, unlike
   11-15 D17b/DU/Sp/U_info.v l.57's (that module has no r2 home;      's P_A06_proof makes the same change). The helpers
   udecZ_length, sdecZ_length, hexw_length, bytes_ok_hexw come from         's image-free D17b/DP/Tr2/Pf/P_A13_line
   (    restatements of 11-15 PA_model / P_fr_mut2); the bytes_ok_* lemmas from DslSpec/KitFacts, as in 11-15 A6.v.
   Imports: the parts of 11-15 A6.v's list these lines use, in its order (l.9-16's `Import -(notations)` of DslBytes and
   DslZlib, so nl is DslZlib.nl; Spec Prelim after them, so zlength is Prelim.zlength as there); DU/Sp/A6_line is the
   placed 11-15 text. No image, no address. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A6_line.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Pf Require Import P_A13_line.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the note's line *)
Definition sdict_line (n rc adler : Z) : list Z :=
  s"def_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rc ++ s" adler=" ++ DslZlib.hex8 adler ++ nl.
(** dsl.c:984  "def_setdict n=%lu rc=%d adler=%08lx\n" *)
Lemma zline_def_setdict' : forall n rc adler, 0 <= n < 2^64 -> -2^31 <= rc < 2^31 -> 0 <= adler < 2^64 ->
  renders ZF_def_setdict_n [PA_lu n; PA_i rc; PA_lu adler] (sdict_line n rc adler).
Proof. intros. exact (A6_line.zline_def_setdict n rc adler H H0 H1). Qed.
Lemma sdict_line_len : forall n rc adler, 0 <= adler < 2^64 -> 1 <= zlength (sdict_line n rc adler) <= 239.
Proof.
  intros n rc adler HA. unfold sdict_line, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (udecZ_length n) as L1. pose proof (sdecZ_length rc) as L2. pose proof (hexw_length 8 adler) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ n). generalize dependent (sdecZ rc). generalize dependent (DslZlib.hexw 8 adler). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma sdict_line_bytes : forall n rc adler, Forall (fun ch => 0 <= ch < 256) (sdict_line n rc adler).
Proof.
  intros. unfold sdict_line, nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexw| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
