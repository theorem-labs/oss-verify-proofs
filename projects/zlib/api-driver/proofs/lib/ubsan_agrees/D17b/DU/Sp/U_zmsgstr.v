(*                           r3 of this r2 text (r2:         ): ONE edit, the dead import of D17b/DU/Sp/USpFrame dropped (     
   USpFrame stays unbuilt on r2; no USpFrame name is used,                 ). Nothing else changed. *)
(*                           r2 text of D17b/DU/Sp/U_zmsgstr.v, from       's r39_v2 text          (its     re-point kept).
   (1) FORCED: zmsgU_str's upper bound on the string address, the 11-15 image literal, is AddrU.sec_rodata_hi (the strings
   lie in .rodata; as U_zmisc a12d0ac6's zerr_rom and            's DP Tr2/Sp/P_zmsgstr). zlit_slacks unchanged: the 18
   slacks equal the r2 UBSan image's bytes (                  ,       ); z_errmsg's ten come from U_zmisc (id 7 re-read).
   (2)      zmsgU_str's no-NUL / byte-range conjuncts by ONE boolean check (zbytes_ok / zmsg_ok,            's DP text,
   image free) instead of a cbv per goal (2.24 s). Statements unchanged. By                                           *)
(* reloc14 a0a4518bed193f13c9e7719d8a727a15 *)
(*         (FP1,           ): every string ZRepU.zmsgU names, in one lemma: for a non-NULL message id with table
   address ma, the image bytes at ma are the model's zmsg id, a NUL, and 7 slack bytes (strlen's word reads). It is
   proved by unfolding zmsgU, so it covers z_errmsg's eight rows and inflate's 18 literal rows (ids 10..27, the one-table
          of        /       ) alike; the print sites (A_notemsg, H_serkinfB, H_serki1, H_serkd1) read the string through
   it and need no case per row. The literal slacks were read from DUImg (      DU/PB_b3_zlit). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc Deflate.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_zmisc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** inflate's 18 literals (ids 10..27): the 7 image bytes after each one's NUL *)
Definition zlit_slacks : list (list Z) :=
  [[105;110;118;97;108;105;100]; [105;110;99;111;114;114;101]; [105;110;99;111;114;114;101]; [100;101;102;95;116;117;110];
   [115;116;114;101;97;109;32]; [101;120;112;101;99;116;32]; [45;48;88;43;48;88;32]; [110;101;101;100;32;100;105];
   [47;100;101;118;47;110;117]; [105;110;118;97;108;105;100]; [99;108;105;58;32;99;97]; [117;115;97;103;101;58;32];
   [78;65;78;0;105;110;99]; [101;120;112;101;99;116;32]; [99;108;105;58;32;111;117]; [101;120;112;101;99;116;32];
   [99;108;105;58;32;105;110]; [97;108;108;111;99;115;32]].

(** strlen's slack after the string of message id [msg]: z_errmsg's ten (ids 0..9), then the literals *)
Definition zmsg_slackU (msg : Z) : list Z := nth (Z.to_nat msg) (zerr_slacks ++ zlit_slacks) [].

(** zmsgU's rows, one goal per message id: a row `msg =? c` substitutes msg := c, inflate's literal row (ids 10..27,
    ZRepU.zlit_addr) is split into its 18 ids; ma := the row's address; the else-None row is closed *)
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

(** zmsgU's value is 0 exactly at MSG_NULL *)
Lemma zmsgU_null : forall msg ma, zmsgU msg = Some ma -> (ma = 0 <-> msg = MSG_NULL).
Proof.
  intros msg ma H. unfold zmsgU in H. zmsg_rows H.
  all: split; intros X; [vm_compute in X; first [reflexivity| discriminate X]
                        | vm_compute in X; first [reflexivity| discriminate X]].
Qed.

(**     (      , from            's DP Tr2/Sp/P_zmsgstr.v l.79-101, image free): the no-NUL and byte-range facts of every
    message string, decided once for the whole message table by one boolean check *)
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

(** the string of every non-NULL message id zmsgU names, as strlen and the reports read it *)
Lemma zmsgU_str : forall m msg ma, mem_inv psegs m -> zmsgU msg = Some ma -> ma <> 0 ->
  bytes_at psegs m ma (to_bytes (zmsg msg) ++ Z_to_bv 8 0 :: to_bytes (zmsg_slackU msg))
  /\ ~ In (Z_to_bv 8 0) (to_bytes (zmsg msg)) /\ length (to_bytes (zmsg_slackU msg)) = 7%nat
  /\ (length (to_bytes (zmsg msg)) <= 40)%nat /\ AddrU.img_lo < ma < AddrU.sec_rodata_hi
  /\ Forall (fun b => 0 <= b < 256) (zmsg msg).
Proof.
  intros m msg ma MI H N. pose proof (zbytes_ok _ (zmsg_ok msg)) as [NZ FB]. unfold zmsgU in H. zmsg_rows H.
  (* MSG_NULL: ma = 0 *)
  1: exfalso; apply N; reflexivity.
  all: split; [apply ro_bytes_at; [exact MI| cbv; discriminate| cbv; discriminate| apply ro_bytes_b_sound; vm_compute; reflexivity]|].
  all: split; [exact NZ|].
  all: split; [reflexivity|].
  all: split; [cbv; lia|].
  all: split; [cbv; split; reflexivity|].
  all: exact FB.
Qed.
