(* w5b-carry P4 (          ): W5B/P/Z_infl_arms.v reused from c14 W5A/P/Z_infl_arms.v (no ASan image named), md5                                  *)
(* [N4a]                     c14 W5A/P/Z_infl_arms.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* w5a-carry (            ): P/Z_infl_arms.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Record arms_ok (flush : Z) : Prop := mkArms {
  a_HEAD : arm_stmt flush HEAD PC_HEAD (arm_HEAD ivar_ref);
  a_DICTID : arm_stmt flush DICTID PC_DICTID (arm_DICTID ivar_ref flush);
  a_DICT : arm_stmt flush DICT PC_DICT (arm_DICT ivar_ref flush);
  a_TYPE : arm_stmt flush TYPE PC_TYPE (arm_TYPE ivar_ref flush);
  a_TYPEDO : arm_stmt flush TYPEDO PC_TYPEDO (arm_TYPEDO ivar_ref flush);
  a_STORED : arm_stmt flush STORED PC_STORED (arm_STORED ivar_ref flush);
  a_COPY_ : arm_stmt flush COPY_ PC_COPY_ arm_COPY_;
  a_COPY : arm_stmt flush COPY PC_COPY arm_COPY;
  a_TABLE : arm_stmt flush TABLE PC_TABLE (arm_TABLE ivar_ref flush);
  a_LENLENS : arm_stmt flush LENLENS PC_LENLENS (arm_LENLENS ivar_ref flush);
  a_CODELENS : arm_stmt flush CODELENS PC_CODELENS (arm_CODELENS ivar_ref flush);
  a_LEN_ : arm_stmt flush LEN_ PC_LEN_ (arm_LEN_ ivar_ref);
  a_LEN : arm_stmt flush LEN PC_LEN (arm_LEN ivar_ref);
  a_LENEXT : arm_stmt flush LENEXT PC_LENEXT (arm_LENEXT ivar_ref);
  a_DIST : arm_stmt flush DIST PC_DIST (arm_DIST ivar_ref);
  a_DISTEXT : arm_stmt flush DISTEXT PC_DISTEXT (arm_DISTEXT ivar_ref);
  a_MATCH : arm_stmt flush MATCH PC_MATCH (arm_MATCH ivar_ref);
  a_LIT : arm_stmt flush LIT PC_LIT arm_LIT;
  a_CHECK : arm_stmt flush CHECK PC_CHECK arm_CHECK;
  a_LENGTH : arm_stmt flush LENGTH PC_LENGTH arm_LENGTH;
  a_DONE : arm_stmt flush DONE PC_DONE arm_DONE;
  a_BAD : arm_stmt flush BAD PC_BAD arm_BAD;
  a_MEM : arm_stmt flush MEM PC_MEM arm_MEM
}.

