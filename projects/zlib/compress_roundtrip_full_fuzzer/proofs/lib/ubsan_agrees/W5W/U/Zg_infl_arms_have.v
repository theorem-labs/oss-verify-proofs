(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W at 1.4 (                  , DEV;                     ): the 1.3.1 W5W text W5W/Zg_infl_arms_have.v re-based onto route Z's 1.4 W5U/U text W5U/Zg_infl_arms_have.v by declaration blocks (base = the 1.3.1 U text W5V/Zg_infl_arms_have.v). NOT A DELIVERABLE until checked. *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Zg_infl_arms_have.v md5                                  over W5R/P/Zg_infl_arms_have.v) on W5V/U/Zg_infl_arms_have.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* W5V (                  , the UBSan bridge): copy of                           md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Zg_infl_arms_have.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_t_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_t_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_arms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_lit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_term.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_type.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_dict.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_dictid.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_head.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_table.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_lenlens.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_check.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_stored.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_match.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_distext.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_dist1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_dist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_lenext.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_len1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_len.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_lenfast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_a_codelens.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface InflateState InflateArms Inflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep ] ]
        | lia ].
Ltac2 kr_t_Zg_infl_arms_have () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs8ix_flushI47Corelib4Init5Logic2eq00K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z03C45stdpp9bitvector;definitions7Z_to_bvC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5ILOOPI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5ix_ok00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z?RefInflateSafeD4WINVC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState3w_sC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z@RefInflateSafeTY3ATYC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U<Zg_infl_defs4PATGC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7is_modeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs?ILOOPh_of_ILOOPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs6ILOOPhC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs3h26C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs3h12I47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs2h9C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs4ix_LC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5il_NOC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState3w_rC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState6ir_putC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs3h10C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs3h11C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs3h13C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs3h18C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateArms<arm_CODELENSC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U<Zg_infl_defs9arm_stmtgC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5hhomeI47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5IPOSTC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z@RefInflateSafeTY3wofC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Exec3evtC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep4il_SC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7ir_bitsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs3h25C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5il_NIC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7ir_nextC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs3h24C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7ir_haveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs3h22C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7ir_holdC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8ivar_refI47Corelib4Init9Datatypes4unit00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4ZL2W8RtImageU9rtu_psegsI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs4ictx00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState2iw00K47Corelib7Numbers7BinNums8positive03I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs;PC_CODELENSC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8CODELENSI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5iscrh00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_infl_a_head;arm_HEAD_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U@Zg_infl_a_dictid=arm_DICTID_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_infl_a_dict;arm_DICT_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_infl_a_type;arm_TYPE_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_infl_a_type=arm_TYPEDO_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U@Zg_infl_a_stored=arm_STORED_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_infl_a_copy<arm_COPY__okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_infl_a_copy;arm_COPY_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_infl_a_table<arm_TABLE_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1UAZg_infl_a_lenlens>arm_LENLENS_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U=Zg_infl_a_len;arm_LEN__ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U=Zg_infl_a_len:arm_LEN_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U@Zg_infl_a_lenext=arm_LENEXT_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_infl_a_dist;arm_DIST_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1UAZg_infl_a_distext>arm_DISTEXT_ofC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateArms9arm_MATCHC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U=Zg_infl_a_lit:arm_LIT_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_infl_a_check<arm_CHECK_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_infl_a_check=arm_LENGTH_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_infl_a_term;arm_DONE_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_infl_a_term:arm_BAD_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_infl_a_term:arm_MEM_okK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U<Zg_infl_arms8arms_okg01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_infl_a_copy=copy__core_okc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1UAZg_infl_arms_haveDarm_CODELENS_of_coreC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs8PC_MATCHC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState5MATCH".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Open.
  Variable flush : Z.
  Hypothesis RF : 0 <= flush <= 6.

  Hypothesis ITABLE : inflate_table_stmt.
  Hypothesis INFFAST : inflate_fast_stmt.
  Hypothesis ADLER32 : adler32_stmt.
  Let LEN_FAST : len_fast_stmt := len_fast INFFAST.

  Let MATCH_CORE : match_core_stmt := match_core_ok.
  Let DISTEXT_CORE : distext_core_stmt := distext_core_ok MATCH_CORE.
  Let DIST_CORE : dist_core_stmt := dist_core_ok DISTEXT_CORE.
  Let LENEXT_ON : lenext_core_on_stmt := lenext_core_on_ok DIST_CORE.
  Let LENEXT_OFF : lenext_core_off_stmt := lenext_core_off_ok DIST_CORE.
  Let LEN_CORE : len_core_stmt := len_core_ok LENEXT_ON LENEXT_OFF LEN_FAST.
  Let LEN__CORE : len__core_stmt := len__core_ok LENEXT_ON LENEXT_OFF LEN_FAST.
  Let CODELENS_CORE : codelens_core_stmt flush := codelens_core flush ITABLE RF LEN__CORE.
  Let LENLENS_CORE : lenlens_core_stmt flush := lenlens_core flush CODELENS_CORE ITABLE.

  Lemma arm_CODELENS_of_core : arm_stmtg flush CODELENS PC_CODELENS (arm_CODELENS ivar_ref flush).
  Proof using flush RF ITABLE INFFAST ADLER32 LEN_FAST MATCH_CORE DISTEXT_CORE DIST_CORE LENEXT_ON LENEXT_OFF LEN_CORE LEN__CORE CODELENS_CORE LENLENS_CORE.
    intros X w x12 ms EF HL XO HW HA HP HM.
    destruct (ILOOPh_of_ILOOP X w _ _ _ ms HL) as (q & HLh & _ & _ & (E9 & E10 & _ & _ & E18 & E22 & E24 & E25)).
    exact (CODELENS_CORE X w q ms EF HLh E9 E10 E18 E22 E24 E25 XO HW HA HP HM).
  Qed.
  Lemma arms_okg_of : arms_okg flush.
  Proof using flush RF ITABLE INFFAST ADLER32 LEN_FAST MATCH_CORE DISTEXT_CORE DIST_CORE LENEXT_ON LENEXT_OFF LEN_CORE LEN__CORE CODELENS_CORE LENLENS_CORE.
    constructor.
    - exact (arm_HEADg_ok flush).
    - exact (arm_DICTID_ok flush RF).
    - exact (arm_DICT_ok flush RF).
    - exact (arm_TYPE_ok flush RF).
    - exact (arm_TYPEDO_ok flush RF).
    - exact (arm_STORED_of copy__core_ok flush RF).
    - exact (arm_COPY__ok flush).
    - exact (arm_COPY_ok flush).
    - exact (arm_TABLE_of flush LENLENS_CORE).
    - exact (arm_LENLENS_of flush CODELENS_CORE ITABLE).
    - exact arm_CODELENS_of_core.
    - exact (arm_LEN__of LENEXT_ON LENEXT_OFF LEN_FAST flush).
    - exact (arm_LEN_of LENEXT_ON LENEXT_OFF LEN_FAST flush).
    - exact (arm_LENEXT_of DIST_CORE flush).
    - exact (arm_DIST_of DISTEXT_CORE flush).
    - exact (arm_DISTEXT_of MATCH_CORE flush).
    - intros X w x12 ms EF HL XO HW HA HP HM. exact (MATCH_CORE X w _ x12 ms HL XO HW HP HM).
    - exact (arm_LIT_ok flush).
    - exact (arm_CHECK_of ADLER32 flush).
    - exact (arm_LENGTH_ok flush).
    - exact (arm_DONE_ok flush).
    - exact (arm_BAD_ok flush).
    - exact (arm_MEM_ok flush).
  Qed.
End Open.

