(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6_6_free to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/Defl6_6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Segs6 DS6 Callee6 CalleeKits6_free DeflBlkApi6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_6_free Defl6_1_free. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import TreesRod.
Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

 

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Variable SSAFE : deflate_state -> Z -> Prop.
Definition trl_st (X : deflate_state) : deflate_state :=
  let a := cs_adler (ds_strm X) in
  let p0 := ds_pending X in
  let b0 := ds_pending_buf X in
  let b1 := arr_set b0 p0 (wrap8 (a / 2 ^ 24)) in
  let b2 := arr_set b1 (p0 + 1) (wrap8 (a / 2 ^ 16)) in
  let b3 := arr_set b2 (p0 + 2) (wrap8 (a / 2 ^ 8)) in
  let b4 := arr_set b3 (p0 + 3) (wrap8 a) in
  set_pending_buf (set_pending (set_pending_buf (set_pending (set_pending_buf (set_pending (set_pending_buf (set_pending X
    (p0 + 1)) b1) (p0 + 2)) b2) (p0 + 3)) b3) (p0 + 4)) b4.
Definition t2_st (X : deflate_state) : deflate_state :=
  if 0 <? ds_wrap X then set_wrap X (- ds_wrap X) else X.
End Walk.
End FXG.
