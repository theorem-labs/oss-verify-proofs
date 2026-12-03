(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflBlkApi6uE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/DeflBlkApi6u.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Segs6 DS6 Callee6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Export DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u TreesRod6u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflBlkApi6u.
Local Open Scope Z_scope.
 
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Record ZRH6uE (K : Z) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop := {
  zrh_spE : K <= sp <= 2 ^ 63;
  zrh_rngE : Forall (fun r => 0 <= fst r /\ fst r + snd r <= 2 ^ 63) (ZRF K S sp p zp ds);
  zrh_in64E : 0 <= zp_in zp < 2 ^ 64;
  zrh_ilenE : arr_len (cs_input (ds_strm ds)) = 0;
  zrh_WE : 0 < p_window p;
  zrh_HDE : 2 <= p_head p;
  zrh_PVE : 2 <= p_prev p;
  zrh_mapE : Forall (fun r => mapped mem (fst r) (snd r)) (ZRF K S sp p zp ds);
  zrh_apartE : apart_all (ZRF K S sp p zp ds);
  zrh_rodE : rod6u mem;
  zrh_imgE : forall x, in_franges (ZRF K S sp p zp ds) x -> IMG6U_LO <= x < IMG6U_HI -> False;
   
  zrh_OE : 0 < zp_out zp;
   
  zrh_S8E : S mod 8 = 0;
  zrh_S1E : 0 < S;
  zrh_strm1E : 0 < p_strm p;
  zrh_strm8E : p_strm p mod 8 = 0;
  zrh_HD2E : p_head p mod 2 = 0;
  zrh_PV2E : p_prev p mod 2 = 0;
  zrh_PB1E : 0 < p_pending_buf p }.

 
Lemma zrh_I0E : forall K mem S sp p zp ds, ZRH6uE K mem S sp p zp ds -> 0 <= zp_in zp.
Proof. intros K mem S sp p zp ds H. exact (proj1 (zrh_in64E _ _ _ _ _ _ _ H)). Qed.

 
 
 

Definition lz_contract6uE (ROM : (word -> option byte) -> Prop) (entry K : Z)
           (f : deflate_state -> Z -> deflate_state * block_state)
           (SAFE : deflate_state -> Z -> Prop) : Prop :=
  forall (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word),
    ZRH6uE K mem S sp p zp ds -> ret_ok ra -> ZR6u mem S p zp ds -> ROM mem -> SAFE ds flush ->
    0 <= flush <= 5 ->
    getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps s6u_segs (mkst regs (zw entry) mem s6u_rom) (mkst R ra m' s6u_rom)
      /\ ZR6u m' S p zp (fst (f ds flush))
      /\ getr R 10 = zw (bs_code (snd (f ds flush)))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (f ds flush))))))) mem m'
      /\ rod6u m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (f ds flush)).

Definition deflate_slow_run6uE (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  lz_contract6uE ROM A6U_DEFLATE_SLOW DSLOW_FRAME6u deflate_slow SAFE.

 
 
 

 
End FXG.
