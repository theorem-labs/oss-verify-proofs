(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZG_irep () := "c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep3isAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_AsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview8agree_ivc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep9isA_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>rw_cells_agreeK47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dviewAagree_iv_of_munchc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep9isA_agreeK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3ivlI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I47Corelib7Numbers7BinNums1Z00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep3isTI45stdpp9bitvector;definitions2bv00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep9isT_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsK47Corelib4Init5Logic2ex01I47Corelib4Init5Logic2ex00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep9isT_agreec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep5ilensC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7is_lensC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4av16C56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview;av16_lengthC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview<u16arr_agreeI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview<u16arr_boundC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega7EnvRing5PExpr05c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep;ilens_agreeC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqK47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep5iworkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7is_workc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep;iwork_agreec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep6icodesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState8is_codesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4av32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview;av32_lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview<u32arr_agreeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr<u32arr_boundc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep<icodes_agreeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState=is_window_blkI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_AwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState9is_windowC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview3av8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr5u8arrC47Corelib4Init5Logic3notK47Corelib4Init9Datatypes6option01C47Corelib4Init5Logic9False_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview:av8_lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview;u8arr_agreec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep4iwinC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z5ZProg3blkI47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr;u8arr_boundc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep:iwin_agreec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep3izsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep4il_Sc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep>izs_call_cellsI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5icall00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep9izs_agreec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep3izqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface6zs_msgC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface8zs_adlerc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep>izs_priv_cellsI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface5zstrm00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep9izq_agreec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep:in_iblocksc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep:iag_blocksi99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep3IST00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5iarrsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep8ilay_okAc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep=iag_blocks_ivK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2or02k99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep3IST01K46Stdlib9micromega=RingMicromega3Op205c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep5IREPqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview<agree_iv_subc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep9IST_agreec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep4IREPI47Corelib4Init9Datatypes4prod00C47Corelib4Init9Datatypes3appC46Stdlib5Lists4List2InK47Corelib4Init5Logic2or01C46Stdlib5Lists4List9in_or_appc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep7ichunksK47Corelib4Init9Datatypes4prod01I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep4ilay00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState=inflate_state00C47Corelib4Init5Logic6eq_symc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep9ichunk_okc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep8istrm_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8sh_apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame@disjoint_outsideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem;wa_unsignedC56Stdlib6ZArith6BinInt1Z6moduloc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep6ii_topC45stdpp9bitvector;definitions;bv_unsignedi99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep4iimg00C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonneg".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Record iimg : Type := mkIimg {
  ii_top : Z;
  ii_zcalloc : Z;
  ii_zcfree : Z;
  ii_lenfix : Z;
  ii_distfix : Z;
  ii_order : Z;
  ii_errmsg : list Z;
  ii_imsgs : list Z
}.

Definition imsg_ptr (I : iimg) (k : Z) : Z :=
  if k <? 0 then 0 else if k <? 10 then nth (Z.to_nat k) (ii_errmsg I) 0 else nth (Z.to_nat (k - 10)) (ii_imsgs I) 0.

Definition cp_addr (I : iimg) (L : ilay) (p : codeptr) : Z :=
  match p with CDyn ofs => il_As L + 1384 + 4 * ofs | CLenfix => ii_lenfix I | CDistfix => ii_distfix I end.

Definition ichunk_ok (I : iimg) (A n : Z) : Prop := 0 < A /\ A mod 16 = 0 /\ A + n <= 2^47 /\ (A + n <= 0x10000 \/ ii_top I <= A).

Definition istrm_ok (I : iimg) (S : Z) : Prop := 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ii_top I <= S.

Definition ilay_okA (I : iimg) (L : ilay) (s : inflate_state) : Prop :=
  ichunk_ok I (il_As L) ZI_SIZE /\ istrm_ok I (il_S L)
  /\ apart (il_S L) 112 (il_As L) ZI_SIZE /\ sh_apart (il_S L) (il_As L) ZI_SIZE /\ sh_apart (il_S L) (il_S L) 112
  /\ (is_window_blk s <> None ->
        ichunk_ok I (il_Aw L) ZI_WIN /\ apart (il_As L) ZI_SIZE (il_Aw L) ZI_WIN /\ apart (il_S L) 112 (il_Aw L) ZI_WIN /\ sh_apart (il_S L) (il_Aw L) ZI_WIN).

Definition ilay_below (L : ilay) (s : inflate_state) (lo hi : Z) : Prop :=
  0x10000 <= lo /\ il_As L + ZI_SIZE <= lo /\ (is_window_blk s <> None -> il_Aw L + ZI_WIN <= lo) /\ il_S L + 112 <= lo /\ lo <= hi.

Definition ichunks (L : ilay) (s : inflate_state) : list (Z * Z) :=
  match is_window_blk s with Some _ => [(il_Aw L, ZI_WIN)] | None => [] end ++ [(il_As L, ZI_SIZE)].

Definition in_iblocks (L : ilay) (s : inflate_state) (a : Z) : Prop :=
  il_As L <= a < il_As L + ZI_SIZE \/ (is_window_blk s <> None /\ il_Aw L <= a < il_Aw L + ZI_WIN).

Section Groups.
Variables (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (s : inflate_state).

Definition isA_cells : list cell :=
  [C8 (wz (il_S L));
   C4 (wz (is_mode s)); C4 (wz (is_last s)); C4 (wz (is_wrap s)); C4 (wz 5);
   C4 (wz (is_havedict s)); C4 (wz (is_flags s)); C4 (wz (is_dmax s)); C4 (wz 0);
   C8 (wz (is_check s)); C8 (wz (is_total s)); C8 (wz (is_head s));
   C4 (wz 15); C4 (wz (is_wbits s)); C4 (wz (is_wsize s)); C4 (wz (is_whave s)); C4 (wz (is_wnext s)); C4 (wz 0);
   C8 (wz (win_addr L (is_window_blk s)));
   C8 (wz (is_hold s)); C4 (wz (is_bits s)); C4 (wz (is_length s)); C4 (wz (is_offset s)); C4 (wz (is_extra s));
   C8 (wz (cp_addr I L (is_lencode s))); C8 (wz (cp_addr I L (is_distcode s)));
   C4 (wz (is_lenbits s)); C4 (wz (is_distbits s)); C4 (wz (is_ncode s)); C4 (wz (is_nlen s)); C4 (wz (is_ndist s)); C4 (wz (is_have s));
   C8 (wz (il_As L + 1384 + 4 * is_next s))].
Definition isA : Prop := rw_cells segs m (il_As L) isA_cells.
Definition isT : Prop := exists pad, rw_cells segs m (il_As L + 7160) (isT_cells s pad).
Definition ilens : Prop := u16arr segs m (il_As L + 168) (av16 (is_lens s) 320).
Definition iwork : Prop := u16arr segs m (il_As L + 808) (av16 (is_work s) 288).
Definition icodes : Prop := u32arr segs m (il_As L + 1384) (av32 (is_codes s) 1444).
Definition iwin : Prop :=
  match is_window_blk s with Some _ => u8arr segs m (il_Aw L) (av8 (is_window s) ZI_WIN) | None => True end.
End Groups.

Record IST (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (s : inflate_state) : Prop := mkIST {
  ist_A : isA I segs m L s;
  ist_T : isT segs m L s;
  ist_lens : ilens segs m L s;
  ist_work : iwork segs m L s;
  ist_codes : icodes segs m L s;
  ist_win : iwin segs m L s;
  ist_arrs : iarrs s;
  ist_lay : ilay_okA I L s
}.

Definition izs_priv_cells (I : iimg) (L : ilay) (msg adler : Z) (dt : word) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (imsg_ptr I msg)); C8 (wz (il_As L)); C8 (wz (ii_zcalloc I)); C8 (wz (ii_zcfree I)); C8 (wz 0);
   C4 dt; CB 4 p3; C8 (wz adler); C8 resv].

Definition izs_call_cells (I : iimg) (L : ilay) (c : icall) (p1 p2 : list byte) (dt : word) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (il_NI L + ic_next_in c)); C4 (wz (ic_avail_in c)); CB 4 p1; C8 (wz (ic_total_in c));
   C8 (wz (il_NO L + ic_next_out c)); C4 (wz (ic_avail_out c)); CB 4 p2; C8 (wz (ic_total_out c))]
  ++ izs_priv_cells I L (ic_msg c) (ic_adler c) dt p3 resv.
Definition izs (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (c : icall) : Prop :=
  exists p1 p2 dt p3 resv, rw_cells segs m (il_S L) (izs_call_cells I L c p1 p2 dt p3 resv).

Definition izq (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (z : zstrm) : Prop :=
  exists dt p3 resv, rw_cells segs m (il_S L + 48) (izs_priv_cells I L (zs_msg z) (zs_adler z) dt p3 resv).

Definition IREP (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (s : inflate_state) (c : icall) : Prop := izs I segs m L c /\ IST I segs m L s.
Definition IREPq (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (s : inflate_state) (z : zstrm) : Prop := izq I segs m L z /\ IST I segs m L s.

Ltac zlit_of_nat B := match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.

Section Frame.
Variables (I : iimg) (segs : list Segment) (m m' : mem) (L : ilay) (s : inflate_state).

Lemma isA_agree : isA I segs m L s -> agree_iv (il_As L) (il_As L + 168) m m' -> isA I segs m' L s.
Proof.
  intros H AG. unfold isA in *. apply (rw_cells_agree segs m); [exact H|].
  match goal with |- context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v end.
  exact AG.
Qed.
Lemma isA_munch : forall W, isA I segs m L s -> munch W m m' -> disjoint_from W (il_As L) 168 -> isA I segs m' L s.
Proof.
  intros W H MU D. apply isA_agree; [exact H|].
  unfold isA in H. pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma isT_agree : isT segs m L s -> agree_iv (il_As L + 7160) (il_As L + 7160 + 16) m m' -> isT segs m' L s.
Proof. intros (pad & H) AG. exists pad. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma isT_munch : forall W, isT segs m L s -> munch W m m' -> disjoint_from W (il_As L + 7160) 16 -> isT segs m' L s.
Proof.
  intros W H MU D. apply isT_agree; [exact H|]. destruct H as (pad & H). pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma ilens_agree : ilens segs m L s -> agree_iv (il_As L + 168) (il_As L + 168 + 640) m m' -> ilens segs m' L s.
Proof. intros H AG. apply (u16arr_agree segs m); [exact H|]. rewrite av16_length. exact AG. Qed.
Lemma ilens_munch : forall W, ilens segs m L s -> munch W m m' -> disjoint_from W (il_As L + 168) 640 -> ilens segs m' L s.
Proof.
  intros W H MU D. apply ilens_agree; [exact H|]. pose proof (u16arr_bound segs m _ _ H) as B. rewrite av16_length in B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma iwork_agree : iwork segs m L s -> agree_iv (il_As L + 808) (il_As L + 808 + 576) m m' -> iwork segs m' L s.
Proof. intros H AG. apply (u16arr_agree segs m); [exact H|]. rewrite av16_length. exact AG. Qed.
Lemma iwork_munch : forall W, iwork segs m L s -> munch W m m' -> disjoint_from W (il_As L + 808) 576 -> iwork segs m' L s.
Proof.
  intros W H MU D. apply iwork_agree; [exact H|]. pose proof (u16arr_bound segs m _ _ H) as B. rewrite av16_length in B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma icodes_agree : icodes segs m L s -> agree_iv (il_As L + 1384) (il_As L + 1384 + 5776) m m' -> icodes segs m' L s.
Proof. intros H AG. apply (u32arr_agree segs m); [exact H|]. rewrite av32_length. exact AG. Qed.
Lemma icodes_munch : forall W, icodes segs m L s -> munch W m m' -> disjoint_from W (il_As L + 1384) 5776 -> icodes segs m' L s.
Proof.
  intros W H MU D. apply icodes_agree; [exact H|]. pose proof (u32arr_bound segs m _ _ H) as B. rewrite av32_length in B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma iwin_agree : iwin segs m L s -> (is_window_blk s <> None -> agree_iv (il_Aw L) (il_Aw L + ZI_WIN) m m') -> iwin segs m' L s.
Proof.
  unfold iwin. destruct (is_window_blk s); [|intros; exact Logic.I].
  intros H AG. apply (u8arr_agree segs m); [exact H|]. rewrite av8_length. apply AG. discriminate.
Qed.
Lemma iwin_munch : forall W, iwin segs m L s -> munch W m m' ->
  (is_window_blk s <> None -> disjoint_from W (il_Aw L) ZI_WIN) -> iwin segs m' L s.
Proof.
  intros W H MU D. apply iwin_agree; [exact H|]. intros NE. unfold iwin in H. destruct (is_window_blk s) eqn:E; [|exfalso; apply NE; reflexivity].
  pose proof (u8arr_bound segs m _ _ H) as B. rewrite av8_length in B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact (D NE)].
Qed.

Lemma izs_agree : forall c, izs I segs m L c -> agree_iv (il_S L) (il_S L + 112) m m' -> izs I segs m' L c.
Proof. intros c (p1 & p2 & dt & p3 & resv & H) AG. exists p1, p2, dt, p3, resv. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma izs_munch : forall W c, izs I segs m L c -> munch W m m' -> disjoint_from W (il_S L) 112 -> izs I segs m' L c.
Proof.
  intros W c H MU D. apply izs_agree; [exact H|]. destruct H as (p1 & p2 & dt & p3 & resv & H). pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.
Lemma izq_agree : forall z, izq I segs m L z -> agree_iv (il_S L + 48) (il_S L + 48 + 64) m m' -> izq I segs m' L z.
Proof. intros z (dt & p3 & resv & H) AG. exists dt, p3, resv. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma izq_munch : forall W z, izq I segs m L z -> munch W m m' -> disjoint_from W (il_S L + 48) 64 -> izq I segs m' L z.
Proof.
ltac2:(KReplay.run1 (kr_t_ZG_irep ()) ["Frame"] "p'0h04resvh14__p1h26__sat5h34__x1h42p3h51Hh62H0h72Hah87__arithh94__ffh:6__sat4h;8__varmaph<5__with=2dth>1Bh?1Dh@2MUhA1WhB1zi001xp;1p;5p;3p;2p;7p;4p;6p;9p;8g00:Dj1<Tg01k@j5dTg00:dj3QTg01e2j1ITg003Pj1cTg002kj10Tg0045j1;Tg004Sj24Tg00<Cj3OTg00Mfj1?Tg00\lj1=Tg01l]j12Tg01n<j11Tg01o]j73Tg00_1j45Tg00`lR0j26Tg0050j4WTg00=jj5UTg00?Qj1TTg00A5j1STg00AUj2RTg00B2j28Tg00BNj2:Tg00Bij2PTg00CQj2@Tg00Cmj3NTg00DQj2MTg00E2j2>Tg00ELj1JTg00Elj2KTg00FJj1HTg00Fhj1LTg00GSj29Tg00H6j2GTg00MCj3DTg00HYj4BTg00IDj6FTg00Ihj1bTg00JJj2aTg00Jlj2]Tg00KXj3\Tg00L2j3YTg00LQj4XTg00NDj3ZTg00Ngl9[Tg022ej3VTg00R6j7^Tg00RZj7_Tg00S>j8`Tg00SbR1f0R2'8p=7f1R3g00T@R4g00T_R5P5g00U?R6P2g00U_F^p=Af2R7P4P5P5P6P3P2F_p=Cf3R8P4P5P5P6P7P3P2G`p=Eg00V?#<g021Ep,1IR9p,4segsR:p,1mR;p,1LR<P2Ddp,2m'R=9Q7;%I<R>g009_R?#c#0#0#0#0#;R@'4RA%0?RB#0#0RC#0#0#0RD#;RE5O8P0%?DRD#=RF%?C#=#<RCP:P;PAP9P<f6RG#2%1GP7P3P2F3C5X0F,6FX4C'6X=FPA14AERHP;P=CWRIP7P:P;PAP9P<f8RJ#2%1JP7P3P2F3C5X0F,6FX4C,6CP0PCP:P;PAP9P<f9RK#2%1KP8P3P2F3C5X0F,6FX4CPIP2P:P;PAP9P<f;RL#2%1Lf5RLP3P2F3C5X0F,6FP0PFP:P;PAP9P<f<R0#2%10PGP7P2F3C5X0FPIP2P:P;PAP9P<f>RI#2%1IPJf4RJP2F3C5P:P;PAP9P<f?R<#2%1<PKPLP3F3RLP2DU%7ARK%TL#S,4A%;BRB/RERL'8':fAP;P=PAPEPI1PBERI1@1BRA%7E1@1L[R=[R;%7BR<g00W\R9ANBE3UW7R:%7L\9^7<R<P3g00X81M1B'>PAeO1RAP=p-0R9g00X^RGg00Y<R0#JRM%<0R01KG3RN%HGRO%LGRPPG19G1g00YhRQ1GG?19G@5DGR?CB,APRRPPP4P5P5P6P8EFR45CP%b5R5PRCE1aP6R6P2P7g00ZORRg00ZoRS'>1]27=\RSdAYG13CXR1b9b;b<W3W1142@RS#7/:3143@R@#7[^3G^19P218HLP>PJO3b8b2b:b2PIP;P:P<PAP=PMP0PNPOPPPG19GE9DG?PQ19GB=ZGDCB,APRD9CP4P5PDCEP6P1b9b;b<X3GX1914SE/8L,:314@E/8L[^3G^19P2PKP>PJO3b8b2b:b2f=M9[b>W5X0FP3P2O2n2001000000121100000W6X4CP3P2O2n2001000000121100000W6X=FP3P2O2n20010000001211000009V87W?W@W5WBWAo"). Qed.

Definition iag_blocks : Prop := forall a, in_iblocks L s a -> m' (wa a) = m (wa a).

Lemma iag_blocks_iv : forall lo hi, iag_blocks -> (forall a, lo <= a < hi -> in_iblocks L s a) -> agree_iv lo hi m m'.
Proof. intros lo hi AB H a Ha. apply AB, H, Ha. Qed.

Lemma IST_agree : IST I segs m L s -> iag_blocks -> IST I segs m' L s.
Proof.
  intros D AB.
  assert (G : forall lo hi, il_As L <= lo -> hi <= il_As L + 7176 -> agree_iv lo hi m m')
    by (intros lo hi H1 H2; apply iag_blocks_iv; [exact AB|]; intros a Ha; unfold in_iblocks; left; lia).
  destruct D. constructor.
  - apply isA_agree; [assumption| apply G; lia].
  - apply isT_agree; [assumption| apply G; lia].
  - apply ilens_agree; [assumption| apply G; lia].
  - apply iwork_agree; [assumption| apply G; lia].
  - apply icodes_agree; [assumption| apply G; lia].
  - apply iwin_agree; [assumption|]. intros Hw. apply iag_blocks_iv; [exact AB|]. intros a Ha.
    unfold in_iblocks. right. split; [exact Hw| lia].
  - assumption.
  - assumption.
Qed.

Lemma IREPq_agree : forall z, IREPq I segs m L s z -> iag_blocks -> agree_iv (il_S L + 48) (il_S L + 112) m m' -> IREPq I segs m' L s z.
Proof.
  intros z [Z D] AB AS. split; [eapply izq_agree; [exact Z|]| apply IST_agree; assumption].
  eapply agree_iv_sub; [exact AS| lia| lia].
Qed.
Lemma IREP_agree : forall c, IREP I segs m L s c -> iag_blocks -> agree_iv (il_S L) (il_S L + 112) m m' -> IREP I segs m' L s c.
Proof. intros c [Z D] AB AS. split; [eapply izs_agree; eauto| apply IST_agree; assumption]. Qed.
End Frame.

Lemma in_ichunks : forall L s a, in_iblocks L s a -> exists p n, In (p, n) (ichunks L s) /\ p <= a < p + n.
Proof.
  intros L s a H. unfold in_iblocks in H. unfold ichunks.
  destruct H as [H|[Hn H]].
  - exists (il_As L), 7176. split; [apply in_or_app; right; left; reflexivity| lia].
  - exists (il_Aw L), 32768. split; [|lia]. destruct (is_window_blk s) eqn:E; [cbn; left; reflexivity| congruence].
Qed.
Lemma ichunks_in : forall L s p n, In (p, n) (ichunks L s) ->
  (p, n) = (il_As L, 7176) \/ (is_window_blk s <> None /\ (p, n) = (il_Aw L, 32768)).
Proof.
  intros L s p n H. unfold ichunks in H. destruct (is_window_blk s) eqn:E.
  - cbn in H. destruct H as [H|[H|[]]].
    + right. split; [congruence| symmetry; exact H].
    + left. symmetry. exact H.
  - cbn in H. destruct H as [H|[]]. left. symmetry. exact H.
Qed.
Lemma ichunks_state : forall L s, In (il_As L, 7176) (ichunks L s).
Proof.
  intros L s. unfold ichunks. apply in_or_app. right. left. reflexivity.
Qed.
Lemma ichunks_window : forall L s, is_window_blk s <> None -> In (il_Aw L, 32768) (ichunks L s).
Proof.
  intros L s Hn. unfold ichunks. destruct (is_window_blk s) eqn:E; [cbn; left; reflexivity| congruence].
Qed.

Lemma iag_blocks_munch : forall I W (m m' : mem) L s, ilay_okA I L s -> munch W m m' ->
  disjoint_from W (il_As L) ZI_SIZE -> (is_window_blk s <> None -> disjoint_from W (il_Aw L) ZI_WIN) -> iag_blocks m m' L s.
Proof.
  intros I W m m' L s LA MU D1 D2 a Ha.
  destruct LA as (HS & _ & _ & _ & _ & HW). unfold ichunk_ok in HS.
  unfold in_iblocks in Ha. destruct Ha as [Ha|[Hn Ha]].
  - assert (G : agree_iv (il_As L) (il_As L + 7176) m m') by (apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D1]).
    unfold agree_iv in G. apply G. lia.
  - destruct (HW Hn) as (HW1 & _). unfold ichunk_ok in HW1.
    assert (G : agree_iv (il_Aw L) (il_Aw L + 32768) m m')
      by (apply (agree_iv_of_munch W); [exact MU| lia| lia| exact (D2 Hn)]).
    unfold agree_iv in G. apply G. lia.
Qed.

Lemma iag_blocks_of_pw : forall I (P : Z -> Prop) (m m' : mem) L s, ilay_okA I L s ->
  (forall a : word, P (bv_unsigned a) -> m' a = m a) -> (forall x, in_iblocks L s x -> P x) -> iag_blocks m m' L s.
Proof.
  intros I P m m' L s LA HP HX a Ha.
  destruct LA as (HS & _ & _ & _ & _ & HW). unfold ichunk_ok in HS.
  assert (K : forall lo hi, 0 <= lo -> hi <= 2^64 -> (forall x, lo <= x < hi -> in_iblocks L s x) -> lo <= a < hi ->
            m' (wa a) = m (wa a)).
  { intros lo hi H1 H2 H3 H4. assert (G : agree_iv lo hi m m').
    { apply (agree_iv_of_pw P); [exact HP| exact H1| exact H2| intros x Hx; apply HX; apply H3; exact Hx]. }
    unfold agree_iv in G. apply G. exact H4. }
  pose proof Ha as Hb. unfold in_iblocks in Hb. destruct Hb as [Hb|[Hn Hb]].
  - apply (K (il_As L) (il_As L + 7176)); [lia| lia| intros x Hx; unfold in_iblocks; left; lia| lia].
  - destruct (HW Hn) as (HW1 & _). unfold ichunk_ok in HW1.
    apply (K (il_Aw L) (il_Aw L + 32768)); [lia| lia| intros x Hx; unfold in_iblocks; right; split; [exact Hn| lia]| lia].
Qed.

Lemma ilayA_ranges : forall I L s, ilay_okA I L s ->
  (0 < il_As L /\ il_As L mod 16 = 0 /\ il_As L + 7176 <= 2^47)
  /\ (0 < il_S L /\ il_S L mod 8 = 0 /\ il_S L + 112 <= 2^47 /\ ii_top I <= il_S L)
  /\ (is_window_blk s <> None -> 0 < il_Aw L /\ il_Aw L mod 16 = 0 /\ il_Aw L + 32768 <= 2^47).
Proof.
  intros I L s H. destruct H as (HS & HT & _ & _ & _ & HW). unfold ichunk_ok, istrm_ok in *.
  split; [lia|]. split; [lia|].
  intros Hn. destruct (HW Hn) as (HW1 & _). unfold ichunk_ok in HW1. lia.
Qed.

Lemma ilay_okA_wb : forall I L s s', is_window_blk s' = is_window_blk s -> ilay_okA I L s -> ilay_okA I L s'.
Proof. intros I L s s' E H. unfold ilay_okA in *. rewrite E. exact H. Qed.

