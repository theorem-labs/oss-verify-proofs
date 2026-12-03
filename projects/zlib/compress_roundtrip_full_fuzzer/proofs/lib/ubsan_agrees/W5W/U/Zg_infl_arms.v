(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W at 1.4 (pc-inflate           , DEV, route Z): the W layer's change replayed on my route Z W5U text (zl14lu's
   1.4 U kit carried to the round trip). Normalised 3-way merge (mine = route Z W5U, base = the W5U text the W5V copy
   was made from, theirs = the world's W5W text; the three md5s are in                        ), gd/tools/
                      ; conflicts resolved by                                no KReplay (route Z has none), the W
   layer's N4 / N6 edits (window bits, PATGz, LINV, the retired PATG-only loop). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(* [N4->U] definition merged *)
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
