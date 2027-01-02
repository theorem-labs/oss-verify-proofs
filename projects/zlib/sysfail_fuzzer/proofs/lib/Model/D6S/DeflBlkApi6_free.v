(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflBlkApi6_free to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/DeflBlkApi6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
 

 

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition zr_regions (K S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : list (Z * Z) :=
  [(sp - K, K); (S, ds6_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_pending_buf p, ds_lit_bufsize ds * 4); (p_strm p, zsl_SIZE);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds));
   (zp_in zp, arr_len (cs_input (ds_strm ds)))].
Definition ZRF (K S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : franges :=
  [(sp - K, K); (S, ds6_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_pending_buf p, ds_lit_bufsize ds * 4); (p_strm p, zsl_SIZE);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds))].
Definition ZRFo (K S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (olen' : Z) : franges :=
  [(sp - K, K); (S, ds6_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_pending_buf p, ds_lit_bufsize ds * 4); (p_strm p, zsl_SIZE);
   (zp_out zp, olen')].
Definition bs_code (b : block_state) : Z :=
  match b with need_more => 0 | block_done => 1 | finish_started => 2 | finish_done => 3 end.
Definition LZ_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
Definition lzk (ds X : deflate_state) : Prop :=
  ds_w_size X = ds_w_size ds /\ ds_hash_size X = ds_hash_size ds /\ ds_lit_bufsize X = ds_lit_bufsize ds
  /\ arr_len (ds_window X) = 2 * ds_w_size ds /\ arr_len (ds_prev X) = ds_w_size ds /\ arr_len (ds_head X) = ds_hash_size ds
  /\ arr_len (ds_pending_buf X) = ds_lit_bufsize ds * 4
  /\ cs_input (ds_strm X) = cs_input (ds_strm ds)
  /\ Z.of_nat (length (cs_out_rev (ds_strm X))) + cs_avail_out (ds_strm X)
     = Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds)
  /\ 0 <= cs_avail_out (ds_strm X)
  /\ Z.of_nat (length (cs_out_rev (ds_strm ds))) <= Z.of_nat (length (cs_out_rev (ds_strm X))).
End FXG.
