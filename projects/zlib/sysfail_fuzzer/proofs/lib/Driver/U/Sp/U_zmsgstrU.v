(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc.
Import -(notations) ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition img_bytesSU (a : Z) (k : nat) : list Z :=
  map (fun i => match seg_rom psegsUS (wa (a + Z.of_nat i)) with Some b => bv_unsigned b | None => 0 end) (seq 0 k).

 
Definition zmsg_slackSU (msg : Z) : list Z :=
  match zmsgU msg with
  | Some a => img_bytesSU (a + Z.of_nat (length (zmsg msg)) + 1) 7
  | None => []
  end.

 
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

 
Lemma zmsgU_nullSU : forall msg ma, zmsgU msg = Some ma -> (ma = 0 <-> msg = MSG_NULL).
Proof.
  intros msg ma H. unfold zmsgU in H. zmsg_rows H.
  all: split; intros X; [vm_compute in X; first [reflexivity| discriminate X]
                        | vm_compute in X; first [reflexivity| discriminate X]].
Qed.

 
Lemma zbytes_okSU : forall l, forallb (fun c => (0 <? c) && (c <? 256)) l = true ->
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

Lemma zmsg_okSU : forall msg, forallb (fun c => (0 <? c) && (c <? 256)) (zmsg msg) = true.
Proof.
  intros msg. unfold zmsg. destruct (msg <? 0); [reflexivity|].
  assert (T : forallb (fun s => forallb (fun c => (0 <? c) && (c <? 256)) (ZApiMisc.cbytes s)) ZApiMisc.zmsg_table = true)
    by (vm_compute; reflexivity).
  destruct (Nat.lt_ge_cases (Z.to_nat msg) (length ZApiMisc.zmsg_table)) as [LT|GE].
  - rewrite forallb_forall in T. apply T. apply nth_In. exact LT.
  - rewrite nth_overflow by exact GE. reflexivity.
Qed.

 
Lemma zmsgU_strSU : forall m msg ma, mem_inv psegsUS m -> zmsgU msg = Some ma -> ma <> 0 ->
  bytes_at psegsUS m ma (to_bytes (zmsg msg) ++ Z_to_bv 8 0 :: to_bytes (zmsg_slackSU msg))
  /\ ~ In (Z_to_bv 8 0) (to_bytes (zmsg msg)) /\ length (to_bytes (zmsg_slackSU msg)) = 7%nat
  /\ (length (to_bytes (zmsg msg)) <= 40)%nat /\ AddrUS.img_lo < ma < AddrUS.sec_rodata_hi
  /\ Forall (fun b => 0 <= b < 256) (zmsg msg).
Proof.
  intros m msg ma MI H N. pose proof (zbytes_okSU _ (zmsg_okSU msg)) as [NZ FB].
  unfold zmsg_slackSU. rewrite H. unfold zmsgU in H. zmsg_rows H.
   
  1: exfalso; apply N; reflexivity.
  all: split; [apply ro_bytes_at; [exact MI| cbv; discriminate| cbv; discriminate| apply ro_bytes_b_sound; vm_compute; reflexivity]|].
  all: split; [exact NZ|].
  all: split; [reflexivity|].
  all: split; [cbv; lia|].
  all: split; [cbv; split; reflexivity|].
  all: exact FB.
Qed.

Lemma map_unsigned_to_bytesSU : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  induction l as [|c l IH]; intros FA; [reflexivity|]. inversion FA as [|? ? Hc Hl]; subst.
  unfold to_bytes in *. cbn [map]. rewrite IH by exact Hl. f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. lia.
Qed.

 
Lemma msg_foldSU : forall (m : word -> option byte) (z : zstrm) (ma : Z), mem_inv psegsUS m -> zmsgU (zs_msg z) = Some ma ->
  DslState.ser_str (if ma =? 0 then None else Some (map bv_unsigned (to_bytes (zmsg (zs_msg z))))) = DslZlib.ser_msg z.
Proof.
  intros m z ma MI H. unfold DslZlib.ser_msg. destruct (Z.eqb_spec ma 0) as [E|E].
  - pose proof (proj1 (zmsgU_nullSU _ _ H) E) as EN. rewrite EN, Z.eqb_refl. reflexivity.
  - assert (NN : zs_msg z <> MSG_NULL) by (intros X; apply E; apply (proj2 (zmsgU_nullSU _ _ H)); exact X).
    rewrite (proj2 (Z.eqb_neq _ _) NN).
    destruct (zmsgU_strSU m _ ma MI H E) as (_ & _ & _ & _ & _ & FB).
    rewrite (map_unsigned_to_bytesSU _ FB). reflexivity.
Qed.
