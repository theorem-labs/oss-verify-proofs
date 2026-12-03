(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflBlkApi6a to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/DeflBlkApi6u.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Segs6 DS6 Callee6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Export DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import DKBase6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition zsl_outA6a (mem : word -> option byte) (zp : zs_ptrs) (st : cstrm) : Prop :=
  cells s6a_segs mem (zp_out zp) 1 1 (Z.of_nat (length (cs_out_rev st)))
        (fun i => nth (Z.to_nat i) (cs_output st) 0).

Definition ZR6a (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop :=
  ds6a_scalars mem S p ds /\ ds6a_arrays mem S ds /\ tree_lens ds
  /\ ds6a_windowA mem p ds /\ ds6a_prevA mem p ds /\ ds6a_headA mem p ds /\ ds6a_pendA mem p ds
  /\ zsl_scalars s6a_segs mem (p_strm p) zp S (ds_strm ds)
  /\ zsl_input s6a_segs mem zp (ds_strm ds)
  /\ zsl_outA6a mem zp (ds_strm ds).

Definition rod6a (mem : word -> option byte) : Prop := trees_rod_clear6a mem.

Record ZRH6a (K : Z) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop := {
  zrh_sp : K <= sp <= 2 ^ 63;
  zrh_rng : Forall (fun r => 0 <= fst r /\ fst r + snd r <= 2 ^ 63) (zr_regions K S sp p zp ds);
  zrh_in : zp_in zp + arr_len (cs_input (ds_strm ds)) < 2 ^ 63;
  zrh_W : 0 < p_window p;
  zrh_HD : 2 <= p_head p;
  zrh_PV : 2 <= p_prev p;
  zrh_map : Forall (fun r => mapped mem (fst r) (snd r)) (ZRF K S sp p zp ds);
  zrh_apart : apart_all (zr_regions K S sp p zp ds);
  zrh_rod : rod6a mem;
  zrh_img : forall x, in_franges (ZRF K S sp p zp ds) x -> IMG6A_LO <= x < IMG6A_HI -> False;
  zrh_O : 0 < zp_out zp;
  zrh_S8 : S mod 8 = 0;
  zrh_S1 : 0 < S;
  zrh_strm1 : 0 < p_strm p;
  zrh_strm8 : p_strm p mod 8 = 0;
  zrh_HD2 : p_head p mod 2 = 0;
  zrh_PV2 : p_prev p mod 2 = 0;
  zrh_PB1 : 0 < p_pending_buf p;
  zrh_I : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0;
   
  zrh_band : Forall (fun r => amem_rng (fst r) (snd r)) (zr_regions K S sp p zp ds) }.

Lemma zrh_I0 : forall K mem S sp p zp ds, ZRH6a K mem S sp p zp ds -> 0 <= zp_in zp.
Proof.
  intros K mem S sp p zp ds H. pose proof (zrh_rng _ _ _ _ _ _ _ H) as R. unfold zr_regions in R.
  rewrite Forall_forall in R.
  destruct (R (zp_in zp, arr_len (cs_input (ds_strm ds)))) as [R0 _]; [cbn; do 8 right; left; reflexivity | exact R0].
Qed.

End FXG.
