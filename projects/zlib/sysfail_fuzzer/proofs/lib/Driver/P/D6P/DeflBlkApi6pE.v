(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p TreesRod6p DeflBlkApi6p.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition zin0 (zp : zs_ptrs) : zs_ptrs :=
  ZSP 0 (zp_out zp) (zp_zalloc zp) (zp_zfree zp) (zp_opaque zp) (zp_reserved zp) (zp_msg zp).

Lemma zin0_in : forall zp, zp_in (zin0 zp) = 0.
Proof. reflexivity. Qed.
Lemma zin0_out : forall zp, zp_out (zin0 zp) = zp_out zp.
Proof. reflexivity. Qed.
Lemma zin0_zalloc : forall zp, zp_zalloc (zin0 zp) = zp_zalloc zp.
Proof. reflexivity. Qed.
Lemma zin0_zfree : forall zp, zp_zfree (zin0 zp) = zp_zfree zp.
Proof. reflexivity. Qed.
Lemma zin0_msg : forall zp, zp_msg (zin0 zp) = zp_msg zp.
Proof. reflexivity. Qed.



Definition ZRH6pE (K : Z) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop :=
  ZRH6p K mem S sp p (zin0 zp) ds /\ arr_len (cs_input (ds_strm ds)) = 0 /\ 0 <= zp_in zp < 2 ^ 64.

Lemma ZRH6pE_L : forall K mem S sp p zp ds, ZRH6pE K mem S sp p zp ds -> ZRH6p K mem S sp p (zin0 zp) ds.
Proof. intros K mem S sp p zp ds H. exact (proj1 H). Qed.
Lemma ZRH6pE_I0 : forall K mem S sp p zp ds, ZRH6pE K mem S sp p zp ds -> arr_len (cs_input (ds_strm ds)) = 0.
Proof. intros K mem S sp p zp ds H. exact (proj1 (proj2 H)). Qed.
Lemma ZRH6pE_IN : forall K mem S sp p zp ds, ZRH6pE K mem S sp p zp ds -> 0 <= zp_in zp < 2 ^ 64.
Proof. intros K mem S sp p zp ds H. exact (proj2 (proj2 H)). Qed.

 
Lemma ZRF_zin0 : forall K S sp p zp ds, ZRF K S sp p (zin0 zp) ds = ZRF K S sp p zp ds.
Proof. reflexivity. Qed.

 
Lemma zsl_input_nil : forall (mem : word -> option byte) (zp : zs_ptrs) (st : cstrm),
  arr_len (cs_input st) = 0 -> zsl_input DPSImg.psegsS mem zp st.
Proof.
  intros mem zp st H0. unfold zsl_input, cells. rewrite H0. intros i Hi. lia.
Qed.

 
Definition lz_contract6pE (ROM : (word -> option byte) -> Prop) (entry K : Z)
           (f : deflate_state -> Z -> deflate_state * block_state)
           (SAFE : deflate_state -> Z -> Prop) : Prop :=
  forall (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word),
    ZRH6pE K mem S sp p zp ds -> ret_ok ra -> ZR6p mem S p zp ds -> ROM mem -> SAFE ds flush ->
    0 <= flush <= 5 ->
    getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps DPSImg.psegsS (mkst regs (zw entry) mem s6p_rom) (mkst R ra m' s6p_rom)
      /\ ZR6p m' S p zp (fst (f ds flush))
      /\ getr R 10 = zw (bs_code (snd (f ds flush)))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (f ds flush))))))) mem m'
      /\ rod6p m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (f ds flush)).

 
Definition deflate_slow_run6pE (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  lz_contract6pE ROM A6P_DEFLATE_SLOW DSLOW_FRAME6 deflate_slow SAFE.

End FXG.
