(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Segs6 DS6 Callee6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a DS6a TreesRod6a DKBase6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZsPtrsZin0S.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.



Definition ZRH6aE (K : Z) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop :=
  ZRH6a K mem S sp p (zin0 zp) ds /\ arr_len (cs_input (ds_strm ds)) = 0 /\ 0 <= zp_in zp < 2 ^ 64.

Lemma ZRH6aE_L : forall K mem S sp p zp ds, ZRH6aE K mem S sp p zp ds -> ZRH6a K mem S sp p (zin0 zp) ds.
Proof. intros K mem S sp p zp ds H. exact (proj1 H). Qed.
Lemma ZRH6aE_I0 : forall K mem S sp p zp ds, ZRH6aE K mem S sp p zp ds -> arr_len (cs_input (ds_strm ds)) = 0.
Proof. intros K mem S sp p zp ds H. exact (proj1 (proj2 H)). Qed.
Lemma ZRH6aE_IN : forall K mem S sp p zp ds, ZRH6aE K mem S sp p zp ds -> 0 <= zp_in zp < 2 ^ 64.
Proof. intros K mem S sp p zp ds H. exact (proj2 (proj2 H)). Qed.

 
Lemma ZRF_zin0_6a : forall K S sp p zp ds, ZRF K S sp p (zin0 zp) ds = ZRF K S sp p zp ds.
Proof. reflexivity. Qed.

 
Lemma zsl_input_nil_6a : forall (mem : word -> option byte) (zp : zs_ptrs) (st : cstrm),
  arr_len (cs_input st) = 0 -> zsl_input s6a_segs mem zp st.
Proof.
  intros mem zp st H0. unfold zsl_input, cells. rewrite H0. intros i Hi. lia.
Qed.

End FXG.
