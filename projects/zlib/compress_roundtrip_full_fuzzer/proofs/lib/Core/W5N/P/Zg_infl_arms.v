(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                      md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                      md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* W5N at 1.4 (pc-inflate           , round B inflate class,                      ): diff3 merge of live W5N (       's N4 edits) with             's 1.4 W5R port over their common W5R base. *)
(* w5-carry r2 (unit-d): P/Zg_infl_arms.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zg_infl_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Record arms_okg (flush : Z) : Prop := mkArms {
  a_HEAD : arm_stmtgL flush HEAD PC_HEAD (arm_HEAD ivar_ref);   (* [N6] post LINV: the gzip magic goes to PATGz *)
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

(* [N6] the PATG-only loop (inf_loop_of_arms over Zg_infl_loop.inf_loop_spec) is retired: HEAD's post is LINV, so the
   loop is Zn_infl_loop0's, over LINV *)
