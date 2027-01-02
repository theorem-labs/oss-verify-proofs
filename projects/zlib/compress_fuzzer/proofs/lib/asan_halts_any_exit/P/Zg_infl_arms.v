(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the lemma inf_loop_of_arms, which no proof uses, is taken out; files that
   nothing here uses are no longer loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_ikit Z_infl_defs Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Record arms_okg (flush : Z) : Prop := mkArms {
  a_HEAD : arm_stmtg flush HEAD PC_HEAD (arm_HEAD ivar_ref);
  a_DICTID : arm_stmtg flush DICTID PC_DICTID (arm_DICTID ivar_ref flush);
  a_DICT : arm_stmtg flush DICT PC_DICT (arm_DICT ivar_ref flush);
  a_TYPE : arm_stmtg flush TYPE PC_TYPE (arm_TYPE ivar_ref flush);
  a_TYPEDO : arm_stmtg flush TYPEDO PC_TYPEDO (arm_TYPEDO ivar_ref flush);
  a_STORED : arm_stmtg flush STORED PC_STORED (arm_STORED ivar_ref flush);
  a_COPY_ : arm_stmtg flush COPY_ PC_COPY_ arm_COPY_;
  a_COPY : arm_stmtg flush COPY PC_COPY arm_COPY;
  a_TABLE : arm_stmtg flush TABLE PC_TABLE (arm_TABLE ivar_ref flush);
  a_LENLENS : arm_stmtg flush LENLENS PC_LENLENS (arm_LENLENS ivar_ref flush);
  a_CODELENS : arm_stmtg flush CODELENS PC_CODELENS (arm_CODELENS ivar_ref flush);
  a_LEN_ : arm_stmtg flush LEN_ PC_LEN_ (arm_LEN_ ivar_ref);
  a_LEN : arm_stmtg flush LEN PC_LEN (arm_LEN ivar_ref);
  a_LENEXT : arm_stmtg flush LENEXT PC_LENEXT (arm_LENEXT ivar_ref);
  a_DIST : arm_stmtg flush DIST PC_DIST (arm_DIST ivar_ref);
  a_DISTEXT : arm_stmtg flush DISTEXT PC_DISTEXT (arm_DISTEXT ivar_ref);
  a_MATCH : arm_stmtg flush MATCH PC_MATCH (arm_MATCH ivar_ref);
  a_LIT : arm_stmtg flush LIT PC_LIT arm_LIT;
  a_CHECK : arm_stmtg flush CHECK PC_CHECK arm_CHECK;
  a_LENGTH : arm_stmtg flush LENGTH PC_LENGTH arm_LENGTH;
  a_DONE : arm_stmtg flush DONE PC_DONE arm_DONE;
  a_BAD : arm_stmtg flush BAD PC_BAD arm_BAD;
  a_MEM : arm_stmtg flush MEM PC_MEM arm_MEM
}.
