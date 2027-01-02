(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZChecksum ZApiMisc Deflate.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_msg_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition zerr_slacks_r2 : list (list Z) :=
  [[37;115;32;114;101;112;61]; [122;108;105;98;45;115;121]  ; [100;101;102;95;104;101;97]; [102;100;95;99;108;111;115]  ; [101;120;112;101;99;116;32];
   [101;120;112;101;99;116;32]  ; [102;105;108;101;95;99;97]  ; [105;110;102;111;32;102;108]; [110;97;110;0;105;110;102]; [100;101;102;95;104;101;97]].

 
Definition zlit_slacks : list (list Z) :=
  [[105;110;118;97;108;105;100]; [105;110;99;111;114;114;101]; [105;110;99;111;114;114;101]; [100;101;102;95;116;117;110];
   [115;116;114;101;97;109;32]; [101;120;112;101;99;116;32]; [45;48;88;43;48;88;32]; [110;101;101;100;32;100;105];
   [47;100;101;118;47;110;117]; [105;110;118;97;108;105;100]; [99;108;105;58;32;99;97]; [117;115;97;103;101;58;32];
   [78;65;78;0;103;122;95]  ; [101;120;112;101;99;116;32]; [99;108;105;58;32;111;117]; [101;120;112;101;99;116;32];
   [99;108;105;58;32;105;110]; [97;108;108;111;99;115;32]].

 
Definition zmsg_slackP_r2 (msg : Z) : list Z := nth (Z.to_nat msg) (zerr_slacks_r2 ++ zlit_slacks) [].

 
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

 
Lemma zmsgPr2_null : forall msg ma, zmsgP_S msg = Some ma -> (ma = 0 <-> msg = MSG_NULL).
Proof.
  intros msg ma H. unfold zmsgP_S in H. zmsg_rows H.
  all: split; intros X; [vm_compute in X; first [reflexivity| discriminate X]
                        | vm_compute in X; first [reflexivity| discriminate X]].
Qed.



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



Lemma zmsgPr2_str : forall m msg ma, mem_inv psegsS m -> zmsgP_S msg = Some ma -> ma <> 0 ->
  bytes_at psegsS m ma (to_bytes (zmsg msg) ++ Z_to_bv 8 0 :: to_bytes (zmsg_slackP_r2 msg))
  /\ ~ In (Z_to_bv 8 0) (to_bytes (zmsg msg)) /\ length (to_bytes (zmsg_slackP_r2 msg)) = 7%nat
  /\ (length (to_bytes (zmsg msg)) <= 40)%nat /\ AddrPS.img_lo < ma < AddrPS.sec_rodata_hi
  /\ Forall (fun b => 0 <= b < 256) (zmsg msg).
Proof.
  intros m msg ma MI H N. pose proof (zbytes_ok _ (zmsg_ok msg)) as [NZ FB]. unfold zmsgP_S in H. zmsg_rows H.
   
  1: exfalso; apply N; reflexivity.
  all: split; [apply ro_bytes_at; [exact MI| cbv; discriminate| cbv; discriminate| apply ro_bytes_b_sound; vm_compute; reflexivity]|].
  all: split; [exact NZ|].
  all: split; [reflexivity|].
  all: split; [cbv; lia|].
  all: split; [cbv; split; reflexivity|].
  all: exact FB.
Qed.
