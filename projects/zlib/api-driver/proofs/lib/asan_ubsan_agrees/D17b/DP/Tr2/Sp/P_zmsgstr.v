(*                        for        (claim                             ;     path D17b/DP/Tr2/Sp/P_zmsgstr.v): the message
   strings of the r2 PLAIN pin (        ), retargeted from the 11-15 w2 D17b/DP/Sp/P_zmsgstr.v.
   What is here (      's direction, its message          of       ): the 11-15 lemmas zmsgP_null / zmsgP_str restated over
         's site table note_msg_siteO_r2.zmsgP_r2 (= ZdStmtDP.zmsgP word for word, by r2 AddrP names), named zmsgPr2_null /
   zmsgPr2_str, with the 11-15 proofs. The 11-15 lemmas over ZRepP.zmsgP / ZdStmtDP.zmsgP (zmsgP_null, zmsgP_str, zmsgPd_null,
   zmsgPd_str) are NOT here: ZRepP, ZdStmtDP and P_zmisc are image-dependent modules not built for r2 yet; when they are,
   they follow from these by conversion (the tables are the same text).
   r2 changes, each checked against the frozen pin by                  (           ) and again by Rocq (ro_bytes_b_sound):
   - the slack table (the 7 image bytes after each string's NUL) is recomputed for the r2 addresses: zerr_slacks_r2 (ids 0..9,
     copied here because P_zmisc is not built; 11-15 P_zmisc.zerr_slacks) differs from 11-15 at id 7 only; zlit_slacks (ids
     10..27) is unchanged from 11-15;
   - the address bound: 11-15 had a bare address literal as the upper bound of ma; r2 states it by name: ma < AddrP.sec_rodata_hi (the
     end of r2's .rodata; every message string and its slack lies inside .rodata, checked by                 ).
   Imports: Sp/PSpFrame -> Tr2/PSpFrame, D17b/DslSpec/ArmStmtP -> D17b/DP/Tr2/ArmStmtP, plus the site (    root). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc Deflate.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_msg_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** z_errmsg's ten (ids 0..9): the 7 image bytes after each one's NUL on r2 (11-15 P_zmisc.zerr_slacks; r2: id 7 differs) *)
Definition zerr_slacks_r2 : list (list Z) :=
  [[37;115;32;114;101;112;61]; [99;111;109;112;114;101;115]; [100;101;102;95;104;101;97]; [105;110;118;97;108;105;100]; [101;120;112;101;99;116;32];
   [122;108;105;98;0;101;120]; [100;101;102;95;112;117;115]; [105;110;102;111;32;102;108]; [110;97;110;0;105;110;102]; [100;101;102;95;104;101;97]].

(** inflate's 18 literals (ids 10..27): the 7 image bytes after each one's NUL (r2 = 11-15) *)
Definition zlit_slacks : list (list Z) :=
  [[105;110;118;97;108;105;100]; [105;110;99;111;114;114;101]; [105;110;99;111;114;114;101]; [100;101;102;95;116;117;110];
   [115;116;114;101;97;109;32]; [101;120;112;101;99;116;32]; [45;48;88;43;48;88;32]; [110;101;101;100;32;100;105];
   [47;100;101;118;47;110;117]; [105;110;118;97;108;105;100]; [99;108;105;58;32;99;97]; [117;115;97;103;101;58;32];
   [78;65;78;0;105;110;99]; [101;120;112;101;99;116;32]; [99;108;105;58;32;111;117]; [101;120;112;101;99;116;32];
   [99;108;105;58;32;105;110]; [97;108;108;111;99;115;32]].

(** strlen's slack after the string of message id [msg]: z_errmsg's ten (ids 0..9), then the literals *)
Definition zmsg_slackP_r2 (msg : Z) : list Z := nth (Z.to_nat msg) (zerr_slacks_r2 ++ zlit_slacks) [].

(** zmsgP_r2's rows, one goal per message id (the 11-15 zmsg_rows, over the r2 table) *)
Local Ltac zmsg_rows H :=
  repeat match type of H with
         | (if (?msg =? ?c) then _ else _) = _ =>
             let E := fresh "E" in destruct (Z.eqb_spec msg c) as [E|E]; [subst msg; injection H as <-|]
         | (if (10 <=? ?msg) && (?msg <=? 27) then _ else _) = _ =>
             let R := fresh "R" in let C := fresh "C" in
             destruct ((10 <=? msg) && (msg <=? 27)) eqn:R; [injection H as <-| discriminate H];
             apply andb_prop in R as [R R']; apply Z.leb_le in R; apply Z.leb_le in R';
             assert (C : msg = 10 \/ msg = 11 \/ msg = 12 \/ msg = 13 \/ msg = 14 \/ msg = 15 \/ msg = 16 \/ msg = 17
                         \/ msg = 18 \/ msg = 19 \/ msg = 20 \/ msg = 21 \/ msg = 22 \/ msg = 23 \/ msg = 24 \/ msg = 25
                         \/ msg = 26 \/ msg = 27) by lia;
             clear R R'; repeat (destruct C as [->|C]); try subst msg
         | None = Some _ => discriminate H
         end.

(** zmsgP_r2's value is 0 exactly at MSG_NULL (11-15 P_zmsgstr.zmsgP_null) *)
Lemma zmsgPr2_null : forall msg ma, zmsgP_r2 msg = Some ma -> (ma = 0 <-> msg = MSG_NULL).
Proof.
  intros msg ma H. unfold zmsgP_r2 in H. zmsg_rows H.
  all: split; intros X; [vm_compute in X; first [reflexivity| discriminate X]
                        | vm_compute in X; first [reflexivity| discriminate X]].
Qed.

(** speed (    size gate): the two per-row [cbv] checks of the 11-15 proof (no NUL in the string; every byte below 256) are
    decided once for the whole message table instead, by one boolean check *)
Lemma zbytes_ok : forall l, forallb (fun c => (0 <? c) && (c <? 256)) l = true ->
  ~ In (Z_to_bv 8 0) (to_bytes l) /\ Forall (fun b => 0 <= b < 256) l.
Proof.
  induction l as [|c l IH]; intros H; [split; [intros []| constructor]|].
  cbn [forallb] in H. apply andb_prop in H as [Hc Hl]. apply andb_prop in Hc as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.ltb_lt in H2.
  destruct (IH Hl) as [IN FA]. split.
  - unfold to_bytes in *. cbn [map In]. intros [E|E]; [| exact (IN E)].
    assert (U : bv_unsigned (Z_to_bv 8 c : bv 8) = bv_unsigned (Z_to_bv 8 0 : bv 8)) by (rewrite E; reflexivity).
    rewrite !Z_to_bv_unsigned in U. unfold bv_wrap, bv_modulus in U. change (2 ^ Z.of_N 8) with 256 in U.
    rewrite !Z.mod_small in U by lia. lia.
  - constructor; [lia| exact FA].
Qed.

Lemma zmsg_ok : forall msg, forallb (fun c => (0 <? c) && (c <? 256)) (zmsg msg) = true.
Proof.
  intros msg. unfold zmsg. destruct (msg <? 0); [reflexivity|].
  assert (T : forallb (fun s => forallb (fun c => (0 <? c) && (c <? 256)) (ZApiMisc.cbytes s)) ZApiMisc.zmsg_table = true)
    by (vm_compute; reflexivity).
  destruct (Nat.lt_ge_cases (Z.to_nat msg) (length ZApiMisc.zmsg_table)) as [LT|GE].
  - rewrite forallb_forall in T. apply T. apply nth_In. exact LT.
  - rewrite nth_overflow by exact GE. reflexivity.
Qed.

(** the string of every non-NULL message id zmsgP_r2 names, as strlen and the reports read it (11-15 P_zmsgstr.zmsgP_str;
    r2: the address bound by name) *)
Lemma zmsgPr2_str : forall m msg ma, mem_inv psegs m -> zmsgP_r2 msg = Some ma -> ma <> 0 ->
  bytes_at psegs m ma (to_bytes (zmsg msg) ++ Z_to_bv 8 0 :: to_bytes (zmsg_slackP_r2 msg))
  /\ ~ In (Z_to_bv 8 0) (to_bytes (zmsg msg)) /\ length (to_bytes (zmsg_slackP_r2 msg)) = 7%nat
  /\ (length (to_bytes (zmsg msg)) <= 40)%nat /\ AddrP.img_lo < ma < AddrP.sec_rodata_hi
  /\ Forall (fun b => 0 <= b < 256) (zmsg msg).
Proof.
  intros m msg ma MI H N. pose proof (zbytes_ok _ (zmsg_ok msg)) as [NZ FB]. unfold zmsgP_r2 in H. zmsg_rows H.
  (* MSG_NULL: ma = 0 *)
  1: exfalso; apply N; reflexivity.
  all: split; [apply ro_bytes_at; [exact MI| cbv; discriminate| cbv; discriminate| apply ro_bytes_b_sound; vm_compute; reflexivity]|].
  all: split; [exact NZ|].
  all: split; [reflexivity|].
  all: split; [cbv; lia|].
  all: split; [cbv; split; reflexivity|].
  all: exact FB.
Qed.
