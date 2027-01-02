(*                      D17b/DP/Tr2/Pf/P_A13_line.v = arm 13's note line on r2, IMAGE FREE (no address). The r2 dsl.c         
   l.1190 note is "def_reset rc=%d adler=%08lx\n" (11-15: "def_reset full=%d rc=%d adler=%08lx\n", DU/Sp/A13_line.v and
   Common/PrintfL/Printf_zfmts.v l.97-99 ZF_def_reset_full). So the format and its render lemma are NEW here, in the 11-15
   A13_line.zline_def_reset style (pp_zline, in a small import cone: the 11-15 note says pp_zline stalls in a larger one).
   The pure length / byte lemmas of the line are restated under their 11-15 names (RULING    ): udigits_aux_length,
   udecZ_length, sdecZ_length (11-15 D17b/DP/Sp/PA_model.v l.66-79), hexdigits_aux_length, hexw_length,
   bytes_ok_hexdigits_aux, bytes_ok_hexw (11-15 D17b/DP/Sp/P_fr_mut2.v l.54-74); reset_line_r2_len / _bytes follow
   11-15 P_dresetO_tail.v l.123-135 (reset_line13_len / reset_line13_bytes). *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** dsl.c fa6ddf48 l.1190 dsl_note  "def_reset rc=%d adler=%08lx\n"  conversions: %d %08lx (the image text at
    AddrP.a_target_run_68 = target_run's 68th auipc-pair address, ".rodata def_reset rc=%d adler=%08lx.") *)
Definition ZF_def_reset_r2 : list Z := str "def_reset rc=%d adler=%08lx" ++ [10] ++ [0].

Lemma zline_def_reset_r2 : forall rc adler, -2^31 <= rc < 2^31 -> 0 <= adler < 2^64 ->
  renders ZF_def_reset_r2 [PA_i rc; PA_lu adler]
    (s"def_reset rc=" ++ sdecZ rc ++ s" adler=" ++ DslZlib.hex8 adler ++ [10]).
Proof. intros. pp_zline. Qed.

(** the line the model notes (Op13_r2.op_def_reset_r2's note, with [nl] = [10]) *)
Definition reset_line_r2 (rcx adler : Z) : list Z :=
  s"def_reset rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ [10].

(** (11-15 PA_model.v l.66-79, restated) *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.

(** (11-15 P_fr_mut2.v l.54-74, restated) *)
Lemma hexdigits_aux_length : forall fuel v acc, (length (DslZlib.hexdigits_aux fuel v acc) <= fuel + length acc)%nat.
Proof.
  induction fuel as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|].
  destruct (v =? 0); [cbn; lia|]. specialize (IH (Z.shiftr v 4) (DslBytes.hexdigit (Z.land v 15) :: acc)). cbn [length] in IH. lia.
Qed.
Lemma hexw_length : forall w v, (w <= length (DslZlib.hexw w v) <= w + 20)%nat.
Proof.
  intros w v. unfold DslZlib.hexw. pose proof (hexdigits_aux_length 20 v []) as L. cbn [length] in L.
  rewrite length_app, KitFacts.repeatN_repeat, repeat_length. lia.
Qed.
Lemma bytes_ok_hexdigits_aux : forall fuel v acc, Forall (fun c => 0 <= c < 256) acc -> Forall (fun c => 0 <= c < 256) (DslZlib.hexdigits_aux fuel v acc).
Proof.
  induction fuel as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|].
  destruct (v =? 0); [exact H|]. apply IH. constructor; [| exact H]. apply KitFacts.hexdigit_range. apply KitFacts.land15_range.
Qed.
Lemma bytes_ok_hexw : forall w v, Forall (fun c => 0 <= c < 256) (DslZlib.hexw w v).
Proof.
  intros w v. unfold DslZlib.hexw. apply Forall_app. split.
  - generalize (N.of_nat (w - length (DslZlib.hexdigits_aux 20 v []))) as k. intros k. rewrite KitFacts.repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia.
  - apply bytes_ok_hexdigits_aux. constructor.
Qed.

(** (11-15 P_dresetO_tail.v l.123-135, reset_line13_len / reset_line13_bytes, for the r2 line) *)
Lemma reset_line_r2_len : forall rcx adler, 1 <= zlength (reset_line_r2 rcx adler) <= 239.
Proof.
  intros. unfold reset_line_r2, zlength, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length rcx) as L2. pose proof (hexw_length 8 adler) as L3.
  cbv delta [DslBytes.byte] in L2, L3.
  generalize dependent (sdecZ rcx). generalize dependent (DslZlib.hexw 8 adler). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma reset_line_r2_bytes : forall rcx adler, Forall (fun ch => 0 <= ch < 256) (reset_line_r2 rcx adler).
Proof.
  intros. unfold reset_line_r2, DslZlib.hex8.
  repeat first [apply bytes_ok_hexw| apply KitFacts.bytes_ok_sdecZ| apply KitFacts.bytes_ok_s| apply KitFacts.bytes_ok_nil
               | apply KitFacts.bytes_ok_app| apply KitFacts.bytes_ok_cons; [lia|]].
Qed.
