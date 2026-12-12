(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeT RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel FlushBlockModel RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFastM RefDeflFast1 RefDeflFast2 RefDeflFast3 RefDeflFast6.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BoundFw BoundSlow BoundPat.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Export DeflPat2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require SendModel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model Z_defl_path Zg_defl_path Zg_defl_path2 Zg_defl_pathi Zg_defl_pathi2 Zg_defl_path3.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_defl_pathi3 () := "C:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P>Zg_defl_pathi3;PathProofG34P2g3I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI42STI99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z8DeflPat25PATG200C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P=Zg_defl_path3;defl_pathg3C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z7Deflate<deflate_coreC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI12DCI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z5ZProg3blkI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI22KVC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI12DDI99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI12SV00I99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflateRel3dwf00I99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI12DX00C:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P>Zg_defl_pathi3;PathProofG3:P2g3_factsC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState7ds_strmC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P<Zg_defl_path8din_tiegC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState9ds_w_bitsC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState>ds_lit_bufsizeC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P>Zg_defl_pathi3;PathProofG35Hfl5cC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI16sv_ninC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI18sv_inlenC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState8cs_inputC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface;arr_of_listC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface7zlengthC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface?arr_len_of_listC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflateRel5df_lfK47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=ds_last_flushC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflateRel7df_pendC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState:ds_pendingC56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init5Logic8eq_ind_rI99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00I47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes3orbC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z7DeflateAdeflateStateCheckC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface7Z_BLOCKK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface>Z_STREAM_ERRORC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState9ds_statusC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState<FINISH_STATEC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface8Z_FINISHC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z7Deflate:err_returnC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface;Z_BUF_ERRORC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P;Z_defl_path7dc_pendC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P;Z_defl_path7dc_bodyC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P;Z_defl_path3oleI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthC47Corelib4Init5Logic3notC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z;DeflateSafe5fp_okC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState>set_last_flushC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z9DeflateLz=flush_pendingC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P=Zg_defl_path3;body_pathg3C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z;DeflateSafe8rank_errK47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface:Z_NO_FLUSHC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface<Z_FULL_FLUSHK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflateRel9df_statusK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z8DeflPat26pg2_stC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic6eq_symC46Stdlib4Bool4Bool>andb_false_iffK47Corelib4Init5Logic2or02K47Corelib4Init5Logic2or01K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z7eqb_neqC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P>Zg_defl_pathi3;PathProofG38P2g3_slfK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface4Z_OKC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z7Deflate4RANKC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P>Zg_defl_pathi3;PathProofG37P2g3_fpC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI4@ST_flush_pendingC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState7ds_wrapC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState:INIT_STATEC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState:BUSY_STATEK46Stdlib9micromega=RingMicromega3Op205C:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P>Zg_defl_pathi3;PathProofG3>body_pathg3_okC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P;Z_defl_path8ole_strmI99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState5cstrm00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P=Zg_defl_path3=blocks_pathg3C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z;DeflateSafe7zhdr_stC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState8ds_levelC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState8cs_adlerC46Stdlib4Bool4Bool=andb_true_iffC56Stdlib6ZArith6BinInt1Z6eqb_eqC56Stdlib6ZArith6BinInt1Z6leb_leI47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C56Stdlib6ZArith6BinInt1Z6leb_gtC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P;Z_defl_path7ole_errC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P;Z_defl_path8ole_stepC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI2:OUTLE_strmC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z7BoundFw3fwTC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI2@DC_flush_pendingC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI25OUTLEC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI28dx_core2C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z=RefDeflSafeI2;OUTLE_transC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P;Z_defl_pathAfwT_flush_pendingC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P;Z_defl_path?deflate_core_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* P/Zg_defl_pathi.v's slow_frames5 with Z_FULL_FLUSH admitted: deflate_tail treats 3 as it treats 5 *)
Theorem slow_frames5_3 : forall c0 s flush, FB_CALL -> BFPRE c0 s flush -> dmode s = 4 -> ds_w_size s = 32768 ->
  flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK \/ flush = Z_FULL_FLUSH ->
  let r := deflate_slow s flush in
  CF (fst r) = CF s /\ (snd r = block_done -> flush = Z_BLOCK \/ flush = Z_FULL_FLUSH).
Proof.
  intros c0 s flush HFB (HC0 & HDC & Hp & Hst & Hfl) Hm HW HFL.
  assert (HF : STI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  destruct (sloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ HR].
  pose proof (loop_noflush_some c0 s flush HC0 HFB (lz_fuel s) s) as NS.
  pose proof (cfloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as CL.
  cbv zeta. rewrite deflate_slow_eq.
  set (lp := deflate_slow_loop (lz_fuel s) s flush) in *. clearbody lp. destruct lp as [s1 o]. cbn [fst snd] in *.
  destruct o as [bs|].
  - cbn [fst snd]. destruct HR as (_ & _ & _ & ->). split; [exact CL| intros HH; discriminate HH].
  - destruct HFL as [F0|F45]; [exfalso; exact (NS F0 HF (lz_fuel_meas s Hmz) eq_refl)|].
    assert (CU' : CF (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = CF s)
      by (destruct (negb _); [rewrite CF_break1|]; exact CL).
    cbv zeta.
    set (u := if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) in *. clearbody u.
    destruct F45 as [F4|[F5|F3]]; subst flush.
    + destruct (deflate_tail_finish (tail_st u)) as (E1 & E2 & E3).
      rewrite E1. split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'|].
      intros HH. exfalso. rewrite HH in E3. destruct E3 as [E3|E3]; discriminate E3.
    + unfold deflate_tail. change (Z_BLOCK =? Z_FINISH) with false. cbv iota.
      destruct (negb (ds_sym_next (tail_st u) =? 0)).
      * rewrite flush_block_eq'. destruct (cs_avail_out _ =? 0); cbn [fst snd negb Z.eqb].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros HH; discriminate HH].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros _; left; reflexivity].
      * cbn [fst snd]. split; [rewrite CF_tail_st; exact CU'| intros _; left; reflexivity].
    + unfold deflate_tail. change (Z_FULL_FLUSH =? Z_FINISH) with false. cbv iota.
      destruct (negb (ds_sym_next (tail_st u) =? 0)).
      * rewrite flush_block_eq'. destruct (cs_avail_out _ =? 0); cbn [fst snd negb Z.eqb].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros HH; discriminate HH].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros _; right; reflexivity].
      * cbn [fst snd]. split; [rewrite CF_tail_st; exact CU'| intros _; right; reflexivity].
Qed.

Lemma CF_clear_reset : forall t, CF (clear_hash t) = CF t /\ CF (set_insert (set_block_start (set_strstart (clear_hash t) 0) 0) 0) = CF t.
Proof. intros t. destruct t. split; reflexivity. Qed.

Lemma CF_ch_tsb : forall s, CF (clear_hash (tr_stored_block s None 0 0)) = CF s.
Proof.
  intros s. destruct (CF_clear_reset (tr_stored_block s None 0 0)) as [C _]. rewrite C.
  exact (k_tr_stored_block CF true true keeps_CF eq_refl s None 0 0).
Qed.

(* bdone_st at the two flushes the path predicates name.  flush stays a VARIABLE and each test is decided by its
   reflect lemma: a kernel conversion that has to compute `Z_FULL_FLUSH =? Z_PARTIAL_FLUSH` here goes on to reduce
   _tr_stored_block's body and does not finish (measured: probe ZZ_bff1, Qed > 90 s; this form, ZZ_bff2, 1 s). *)
Lemma bdone_ff : forall s flush, flush = Z_FULL_FLUSH -> bdone_st s flush = ff_st s.
Proof.
  intros s flush F. unfold bdone_st, ff_st.
  destruct (Z.eqb_spec flush Z_PARTIAL_FLUSH) as [E|_]; [exfalso; rewrite F in E; unfold Z_FULL_FLUSH, Z_PARTIAL_FLUSH in E; lia|].
  destruct (Z.eqb_spec flush Z_BLOCK) as [E|_]; [exfalso; rewrite F in E; unfold Z_FULL_FLUSH, Z_BLOCK in E; lia|].
  destruct (Z.eqb_spec flush Z_FULL_FLUSH) as [_|E]; [|exfalso; exact (E F)].
  cbv beta iota zeta delta [negb]. reflexivity.
Qed.

Lemma bdone_blk : forall s flush, flush = Z_BLOCK -> bdone_st s flush = s.
Proof.
  intros s flush F. unfold bdone_st.
  destruct (Z.eqb_spec flush Z_PARTIAL_FLUSH) as [E|_]; [exfalso; rewrite F in E; unfold Z_BLOCK, Z_PARTIAL_FLUSH in E; lia|].
  destruct (Z.eqb_spec flush Z_BLOCK) as [_|E]; [|exfalso; exact (E F)].
  cbv beta iota delta [negb]. reflexivity.
Qed.

(* the block_done arm's state change keeps level, strategy, wrap, status and the stream *)
Lemma CF_bdone : forall s flush, flush <> Z_PARTIAL_FLUSH -> CF (bdone_st s flush) = CF s.
Proof.
  intros s flush NP. unfold bdone_st.
  replace (flush =? Z_PARTIAL_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact NP).
  pose proof (k_tr_stored_block CF true true keeps_CF eq_refl s None 0 0) as E.
  destruct (negb (flush =? Z_BLOCK)); [|reflexivity]. cbv zeta.
  destruct (flush =? Z_FULL_FLUSH); [|exact E].
  destruct (CF_clear_reset (tr_stored_block s None 0 0)) as [C1 C2].
  destruct (ds_lookahead (clear_hash (tr_stored_block s None 0 0)) =? 0); [rewrite C2; exact E| rewrite C1; exact E].
Qed.

Section PathProofG3.
  Variables (inp : list Z) (flush : Z).
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK \/ flush = Z_FULL_FLUSH.
  Hypothesis HAO : cs_avail_out c0 < 2^31.
  Hypothesis HIN : cs_input c0 = arr_of_list inp.
  Hypothesis HIL : zlength inp < 2^31.
  Hypothesis HIB : Forall (fun b => 0 <= b < 256) inp.
  Hypothesis HWS : ds_w_size s0 = 32768.
  Hypothesis HHS : ds_hash_size s0 = 32768.
  Hypothesis HLBS : ds_lit_bufsize s0 = 16384.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation ST := (RefDeflSafeI4.ST c0 s0).

  Definition P2g3 (s : deflate_state) : Prop := ST s /\ PATG2 s.

  Lemma Hfl5c : 0 <= flush <= 5.
  Proof. destruct HFL as [-> | [-> | [-> | ->]]]; unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK, Z_FULL_FLUSH; lia. Qed.

  Lemma P2g3_slf : forall s v, P2g3 s -> - 2 <= v <= 5 -> P2g3 (set_last_flush s v).
  Proof. intros s v [H P] Hv. split; [exact (ST_set_last_flush c0 s0 s v H Hv) | exact (PATG2_slf s v P)]. Qed.
  Lemma P2g3_err : forall s e, P2g3 s -> P2g3 (fst (err_return s e)).
  Proof. intros s e [H P]. split; [exact (ST_err_return c0 s0 s e H) | exact (PATG2_err s e P)]. Qed.
  Lemma P2g3_fp : forall s, P2g3 s -> P2g3 (flush_pending s) /\ (ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0).
  Proof.
    intros s [H P]. destruct (ST_flush_pending c0 s0 HC0 s H) as (H' & _ & Hor & _).
    split; [split; [exact H' | exact (PATG2_CF _ _ (CF_flush_pending s) P)] | exact Hor].
  Qed.

  Lemma P2g3_facts : forall X, P2g3 X ->
    0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ din_tieg inp X
    /\ ds_hash_size X = 32768 /\ ds_w_bits X = 15 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_strstart X < 2^31
    /\ ds_w_size X = 32768 /\ ds_lit_bufsize X = 16384.
  Proof.
    intros X [[[[D XX] V] K] P].
    pose proof (sv_ain _ _ V) as A1. pose proof (sv_inlen _ _ V) as A2. pose proof (sv_nin _ _ V) as A3.
    rewrite HIN, arr_len_of_list in A2. unfold zlength in HIL, A2.
    pose proof (sv_out _ _ V) as O1. pose proof (sv_aout _ _ V) as O2. rewrite (c0_out _ HC0w) in O1. unfold zlen in O1. cbn [length Z.of_nat] in O1.
    pose proof (KV_fields _ _ K) as (Kw & Kh & Kl & _). rewrite HWS in Kw. rewrite HHS in Kh. rewrite HLBS in Kl.
    pose proof (df_wsize _ D) as E1. pose proof (df_wbits _ D) as Rw. rewrite Kw in E1.
    assert (WB : ds_w_bits X = 15) by (symmetry; apply pow2_inj_small; [lia | lia | exact E1]).
    pose proof (df_look _ D) as L1. pose proof (df_sl _ D) as L2. pose proof (df_strstart _ D) as L3. rewrite Kw in L2.
    split; [lia|]. split; [lia|]. split; [split; [rewrite (sv_input _ _ V); exact HIN| exact HIB]|].
    split; [exact Kh|]. split; [exact WB|]. split; [lia|]. split; [lia|]. split; [exact Kw| exact Kl].
  Qed.

  Lemma fin_pathg3_ok : forall X, P2g3 X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    fin_path flush (dc_fin X flush) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    pose proof (df_wrap _ D) as RW.
    pose proof (PATG2_wrap2 X P) as W2.
    destruct (P2g3_facts X PP) as (_ & RAO & _ & _ & _ & _ & _ & _ & LBS).
    destruct (trailer_facts c0 X H Hp) as ((H1 & Po1 & P1) & K1 & O1 & St1 & Wr1 & Lk1).
    assert (HS1 : ST (trailer_st X)) by (split; [exact H1| rewrite K1; exact K]).
    destruct (ST_flush_pending c0 s0 HC0 (trailer_st X) HS1) as (HS2 & Hfp & Hor & Hp2 & St2 & Wr2 & Lk2 & Ai2).
    destruct (DC_flush_pending c0 (trailer_st X) HC0w H1) as (_ & _ & O2 & _).
    pose proof HS2 as [[[D2 _] _] _]. pose proof (df_pend _ D2) as Pd2. pose proof (dwf_sizes _ D2) as (_ & _ & Sl2 & _).
    pose proof (sv_adler _ _ V) as RAD.
    rewrite (trailer_st_put_adler X W2) in *.
    unfold fin_path, dc_fin.
    destruct (Z.eq_dec flush Z_FINISH) as [F4|NF4].
    2:{ replace (negb (flush =? Z_FINISH)) with true by (symmetry; destruct (Z.eqb_spec flush Z_FINISH); [contradiction| reflexivity]). cbv iota.
        split; [apply ole_strm; reflexivity|]. split; [exact RW|]. split; [exact W2|].
        split; [intros _; reflexivity|]. split; [intros F4; contradiction|]. intros F4; contradiction. }
    rewrite F4. change (negb (Z_FINISH =? Z_FINISH)) with false. cbv iota.
    split.
    {
      destruct (ds_wrap X <=? 0); [apply ole_strm; reflexivity|].
      rewrite deflate_trailer_eq, (trailer_st_put_adler X W2). cbv zeta.
      apply (ole_step _ X (flush_pending (put_adler X))); [exact (OUTLE_trans _ _ _ O1 O2)| rewrite fwT_flush_pending; apply fwT_put_adler|].
      generalize (flush_pending (put_adler X)). intros s2. apply ole_strm. cbn [fst]. destruct (0 <? ds_wrap s2); [apply strm_set_wrap| reflexivity]. }
    split; [exact RW|]. split; [exact W2|].
    split; [intros C; contradiction|].
    split.
    { intros _ WN. replace (ds_wrap X <=? 0) with true by (symmetry; apply Z.leb_le; exact WN). reflexivity. }
    intros _ WP. cbv zeta.
    split; [lia|]. split; [lia|]. split; [exact RAD|]. split; [exact LBS|]. split; [exact RAO|]. split; [exact Hfp|].
    split; [rewrite Wr2; exact Wr1|]. split; [lia|].
    replace (ds_wrap X <=? 0) with false by (symmetry; apply Z.leb_gt; exact WP).
    rewrite deflate_trailer_eq, (trailer_st_put_adler X W2). cbv zeta.
    assert (W2' : 0 < ds_wrap (flush_pending (put_adler X))) by (rewrite Wr2, Wr1; exact WP).
    revert W2'. generalize (flush_pending (put_adler X)). intros s2 W2'.
    replace (0 <? ds_wrap s2) with true by (symmetry; apply Z.ltb_lt; exact W2').
    rewrite pending_set_wrap.
    split; [apply ole_strm; apply strm_set_wrap|]. split.
    - intros E. rewrite E. reflexivity.
    - intros E. replace (ds_pending s2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). reflexivity.
  Qed.

  Lemma bf_g3 : forall X, P2g3 X -> ds_pending X = 0 -> ds_status X <> FINISH_STATE ->
    let r := dblk2 X flush in
    run_compress_func X flush = r
    /\ BFPOST c0 X flush r /\ CF (fst r) = CF X /\ (snd r = block_done -> flush = Z_BLOCK \/ flush = Z_FULL_FLUSH)
    /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
    /\ (1 <= ds_level X <= 3 -> fast_safe X flush)
    /\ (4 <= ds_level X -> slow_safe X flush).
  Proof.
    intros X PP Hp Hst0. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g3_facts X PP) as (_ & _ & _ & _ & _ & _ & _ & WS & LBS).
    assert (PRE : BFPRE c0 X flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | exact Hfl5c]).
    cbv zeta. rewrite run_compress_func_dmode.
    destruct (PATG2_cases X D P) as [[M L]|[[M L]|[M L]]]; rewrite M.
    -
      rewrite (dblk2_stored X flush L).
      destruct (stored_bf_spec c0 X flush PRE M) as [_ POST].
      split; [reflexivity|]. split; [exact POST|]. split; [apply CF_stored|].
      split.
      { intros BD. destruct (sto_bstate X flush BD) as [N0 N4]. destruct HFL as [F|[F|[F|F]]]; [contradiction| contradiction| left; exact F| right; exact F]. }
      split.
      { intros _. split.
        + apply (SI_st_entry c0 X HC0 X). split; [exact H|]. split; [reflexivity|]. split; [exact M|]. split; [exact Hst0|]. split; [apply OUTLE_refl| exact Hp].
        + rewrite (df_pbs _ D), LBS. reflexivity. }
      split; [intros C; exfalso; lia| intros C; exfalso; lia].
    -
      rewrite (dblk2_fast X flush L).
      destruct (fast_bf_spec FB_CALL_ok c0 X flush PRE M) as [SAFE POST].
      split; [reflexivity|]. split; [exact POST|]. split; [apply CF_fast|].
      split.
      { intros BD. destruct (fast_bstate X flush SAFE BD) as [N0 N4]. destruct HFL as [F|[F|[F|F]]]; [contradiction| contradiction| left; exact F| right; exact F]. }
      split; [intros C; exfalso; lia|]. split; [intros _; exact SAFE| intros C; exfalso; lia].
    -
      rewrite (dblk2_slow X flush ltac:(lia)).
      destruct (slow_bf_spec FB_CALL_ok c0 X flush PRE M) as [SAFE POST].
      pose proof (slow_frames5_3 c0 X flush FB_CALL_ok PRE M WS HFL) as [ECF BD].
      split; [reflexivity|]. split; [exact POST|]. split; [exact ECF|]. split; [exact BD|].
      split; [intros C; exfalso; lia|]. split; [intros C; exfalso; lia| intros _; exact SAFE].
  Qed.

  Lemma deflate_blocks_unfold3 : forall X,
    deflate_blocks X flush =
      if blk_cond X flush then
        (let '(s, bstate) := run_compress_func X flush in
         let s := if block_state_eqb bstate finish_started || block_state_eqb bstate finish_done then set_status s FINISH_STATE else s in
         if block_state_eqb bstate need_more || block_state_eqb bstate finish_started then
           (if Z.eqb (cs_avail_out (ds_strm s)) 0 then set_last_flush s (-1) else s, Some Z_OK)
         else if block_state_eqb bstate block_done then
           (let s' := if Z.eqb flush Z_PARTIAL_FLUSH then tr_align s
                      else if negb (Z.eqb flush Z_BLOCK) then
                        let s := tr_stored_block s None 0 0 in
                        if Z.eqb flush Z_FULL_FLUSH then
                          let s := clear_hash s in
                          if Z.eqb (ds_lookahead s) 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s
                        else s
                      else s in
            let s' := flush_pending s' in
            if Z.eqb (cs_avail_out (ds_strm s')) 0 then (set_last_flush s' (-1), Some Z_OK) else (s', None))
         else (s, None))
      else (X, None).
  Proof. intros X. reflexivity. Qed.

  Lemma P2g3_blocks : forall X, P2g3 X -> ds_pending X = 0 ->
    (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    let r := deflate_blocks X flush in
    P2g3 (fst r) /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE)).
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    rewrite deflate_blocks_unfold3.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{ cbn [fst snd]. split; [exact PP|]. intros _. split; [exact Hp|]. intros Hf.
        unfold blk_cond in Hcond. apply orb_false_iff in Hcond as [Hcond C3]. apply andb_false_iff in C3. destruct C3 as [C3|C3].
        - exfalso. rewrite Hf in C3. cbn in C3. discriminate C3.
        - destruct (Z.eqb_spec (ds_status X) FINISH_STATE); [assumption | discriminate C3]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    clear Hcond.
    destruct (bf_g3 X PP Hp Hst0) as (ER & POST & ECF & BD & _). rewrite ER.
    revert POST ECF BD. generalize (dblk2 X flush). intros [s1 bst] POST ECF BD. cbn [fst snd] in POST, ECF, BD. cbv beta iota zeta.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG2_CF _ _ ECF P) as P1.
    assert (Est1 : ds_status s1 = ds_status X) by exact (proj1 (proj2 (proj2 (proj2 (CF_fields _ _ ECF))))).
    assert (P1f : PATG2 (set_status s1 FINISH_STATE)) by (apply PATG2_finish; [exact P1| rewrite Est1; exact Hst0]).
    destruct bst; cbn [block_state_eqb orb]; cbv iota.
    -
      destruct (cs_avail_out (ds_strm s1) =? 0); cbn [fst snd].
      + split; [apply P2g3_slf; [exact (conj HS1 P1) | lia] | intros E; discriminate E].
      + split; [exact (conj HS1 P1) | intros E; discriminate E].
    -
      destruct (Pbd eq_refl) as (Hp1 & Hnf & Hma1).
      assert (NPF : flush <> Z_PARTIAL_FLUSH)
        by (destruct HFL as [F|[F|[F|F]]]; rewrite F; unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK, Z_FULL_FLUSH, Z_PARTIAL_FLUSH; lia).
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & _).
      assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2, K1; exact K]).
      pose proof (PATG2_CF _ _ (CF_bdone s1 flush NPF) P1) as Pb.
      match goal with |- context [flush_pending ?b] => replace b with (bdone_st s1 flush) by (unfold bdone_st; reflexivity) end.
      destruct (P2g3_fp (bdone_st s1 flush) (conj HSb Pb)) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [Ea|Ea]; cbn [fst snd].
      + split; [apply P2g3_slf; [exact PPf | lia] | intros E; discriminate E].
      + split; [exact PPf|]. intros _. split; [destruct Hor as [X0|X0]; [exact X0 | contradiction]|].
        intros F4. exfalso. exact (Hnf F4).
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_introl eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      revert HS2 P1f. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2.
      destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst snd].
      + split; [apply P2g3_slf; [exact (conj HS2 PP2) | lia] | intros E; discriminate E].
      + split; [exact (conj HS2 PP2) | intros E; discriminate E].
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_intror eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      assert (Pd2 : ds_pending (set_status s1 FINISH_STATE) = ds_pending s1) by reflexivity.
      assert (St2 : ds_status (set_status s1 FINISH_STATE) = FINISH_STATE) by reflexivity.
      revert HS2 P1f Pd2 St2. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2 Pd2 St2.
      cbn [fst snd]. split; [exact (conj HS2 PP2)|]. intros _. split; [rewrite Pd2; exact (Pfd eq_refl) | intros _; exact St2].
  Qed.

  Lemma blocks_pathg3_ok : forall X, P2g3 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    blocks_pathg3 inp flush (dc_blocks X flush) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g3_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (RST : 0 <= ds_status X < 1000) by (destruct (pg2_st _ P) as [E|[E|E]]; rewrite E; unfold INIT_STATE, BUSY_STATE, FINISH_STATE; lia).
    pose proof (P2g3_blocks X PP Hp Hfin) as PB. cbv zeta in PB.
    unfold blocks_pathg3, dc_blocks.
    rewrite deflate_blocks_unfold3 in PB |- *.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{
        cbn [fst snd] in PB. destruct PB as [_ PB2]. destruct (PB2 eq_refl) as [_ Hf].
        pose proof (fin_pathg3_ok X PP Hp Hf) as FP.
        split; [exact (proj1 FP)|]. split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
        split; [intros HH; discriminate HH| intros _; exact FP]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    destruct (bf_g3 X PP Hp Hst0) as (ER & POST & ECF & BD & SAFE0 & SAFEF & SAFE4). rewrite ER in PB |- *.
    pose proof (PATG2_level X D P) as LV. pose proof (PATG2_strategy X P) as SG. pose proof (PATG2_wrap2 X P) as W2.
    revert POST ECF BD PB. generalize (dblk2 X flush). intros [s1 bst] POST ECF BD PB.
    cbn [fst snd] in POST, ECF, BD, PB |- *. cbv beta iota zeta in PB |- *.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG2_CF _ _ ECF P) as P1. pose proof (fwT_of_CF _ _ ECF) as FT1.
    destruct (P2g3_facts s1 (conj HS1 P1)) as (_ & RAO1 & _ & HSZ1 & _ & _ & _ & _ & LBS1).
    split.
    {   apply (ole_step _ X s1 O1 FT1).
      destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
      - apply ole_strm. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - destruct (Pbd eq_refl) as (Hp1 & Hnf & Hma1).
        destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & B3 & _).
        match goal with |- context [flush_pending ?b] => replace b with (bdone_st s1 flush) by (unfold bdone_st; reflexivity) end.
        destruct (DC_flush_pending c0 (bdone_st s1 flush) HC0w B1) as (_ & _ & O2 & _).
        assert (FWb : fwT (flush_pending (bdone_st s1 flush)) = fwT s1) by (rewrite fwT_flush_pending; unfold fwT; rewrite B3; reflexivity).
        apply (ole_step _ s1 (flush_pending (bdone_st s1 flush)) (OUTLE_trans _ _ _ (OUTLE_strm _ _ B3) O2) FWb).
        apply ole_strm. destruct (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) =? 0); cbn [fst]; [apply strm_set_last_flush|].
        unfold dc_fin. replace (negb (flush =? Z_FINISH)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hnf). reflexivity.
      - apply ole_strm. rewrite strm_set_status. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
        exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 (fin_pathg3_ok _ PP2 Hp2 Hf2))). }
    split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
    split; [|intros HH; discriminate HH]. intros _.
    split; [exact LV|]. split; [exact SG|]. split; [exact TIE|].
    split; [exact WS|]. split; [exact HSZ|]. split; [exact LBS|].
    split; [destruct (pg2_wrap _ P) as [W|[_ Fw]]; [exact W| contradiction (Hst0 Fw)]|]. split; [exact RAO|].
    split; [exact SAFE0|]. split; [exact SAFEF|]. split; [exact SAFE4|].
    destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
    -
      split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. intros E; discriminate E.
    -
      destruct (Pbd eq_refl) as (Hp1 & Hnf & Hma1).
      assert (NPF : flush <> Z_PARTIAL_FLUSH)
        by (destruct HFL as [F|[F|[F|F]]]; rewrite F; unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK, Z_FULL_FLUSH, Z_PARTIAL_FLUSH; lia).
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & B3 & B4 & B5 & R1 & R2).
      assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2, K1; exact K]).
      pose proof (PATG2_CF _ _ (CF_bdone s1 flush NPF) P1) as Pb.
      match goal with |- context [flush_pending ?b] => replace b with (bdone_st s1 flush) by (unfold bdone_st; reflexivity) end.
      unfold dc_fin. replace (negb (flush =? Z_FINISH)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hnf). cbv iota.
      destruct (DC_flush_pending c0 (bdone_st s1 flush) HC0w B1) as (_ & _ & O2 & _).
      destruct (ST_flush_pending c0 s0 HC0 (bdone_st s1 flush) HSb) as (HSf & FPOK & _).
      pose proof (PATG2_CF _ _ (CF_flush_pending (bdone_st s1 flush)) Pb) as Pf.
      destruct (P2g3_facts (flush_pending (bdone_st s1 flush)) (conj HSf Pf)) as (_ & RAOf & _).
      destruct (P2g3_facts (bdone_st s1 flush) (conj HSb Pb)) as (_ & _ & _ & _ & _ & _ & _ & _ & LBSb).
      pose proof (df_wrap _ (proj1 (proj1 (proj1 HSf)))) as RWf. pose proof (PATG2_wrap2 _ Pf) as W2f.
      assert (FWb : fwT (flush_pending (bdone_st s1 flush)) = fwT s1) by (rewrite fwT_flush_pending; unfold fwT; rewrite B3; reflexivity).
      split.
      { apply (ole_step _ s1 (flush_pending (bdone_st s1 flush)) (OUTLE_trans _ _ _ (OUTLE_strm _ _ B3) O2) FWb). apply ole_strm.
        destruct (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) =? 0); cbn [fst]; [apply strm_set_last_flush| reflexivity]. }
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros E; discriminate E|].
      intros _.
      destruct (BD eq_refl) as [F5|F3].
      + assert (EB : bdone_st s1 flush = s1) by exact (bdone_blk s1 flush F5).
        rewrite EB in FPOK, LBSb, RAOf, RWf, W2f |- *.
        left. split; [exact F5|].
        split; [exact FPOK|]. split; [exact LBSb|].
        revert RAOf RWf W2f. generalize (flush_pending s1). intros s2 RAOf RWf W2f.
        split; [apply ole_strm; destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst]; [apply strm_set_last_flush| reflexivity]|].
        split; [exact RAOf|].
        split; [intros E; rewrite E; reflexivity|].
        intros E. replace (cs_avail_out (ds_strm s2) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). cbn [fst].
        unfold fin_path. split; [apply ole_strm; reflexivity|]. split; [exact RWf|]. split; [exact W2f|].
        split; [intros _; reflexivity|]. split; [intros F4; exfalso; exact (Hnf F4)|]. intros F4; exfalso; exact (Hnf F4).
      + assert (EB : bdone_st s1 flush = ff_st s1) by exact (bdone_ff s1 flush F3).
        assert (FFP : ff_pre s1).
        { pose proof H1 as [[D1 _] _]. pose proof (df_bi _ D1) as BI1.
          assert (BV1 : SendModel.BINV 65536 s1) by (unfold SendModel.BINV; clear - BI1 Hp1; lia).
          assert (NBL : flush <> Z_BLOCK) by (clear - F3; rewrite F3; unfold Z_FULL_FLUSH, Z_BLOCK; lia).
          destruct (tsb0_facts c0 s1 H1 Hp1) as (T1 & T2 & _).
          destruct (DC_clear_hash c0 _ T1) as (C1 & C2 & _).
          assert (PPc : P2g3 (clear_hash (tr_stored_block s1 None 0 0))).
          { split; [split; [exact C1| rewrite C2, T2, K1; exact K]|]. exact (PATG2_CF _ _ (CF_ch_tsb s1) P1). }
          destruct (P2g3_facts _ PPc) as (_ & _ & _ & _ & _ & RLAc & _).
          pose proof (R2 NPF NBL) as RP2. rewrite LBS1 in RP2.
          unfold ff_pre. split; [exact BV1|]. split; [exact RP2|]. split; [exact HSZ1| exact RLAc]. }
        rewrite EB in FPOK, LBSb, RAOf, RWf, W2f |- *.
        right. split; [exact F3|]. split; [exact FFP|].
        split; [exact FPOK|]. split; [exact LBSb|].
        revert RAOf RWf W2f. generalize (flush_pending (ff_st s1)). intros s2 RAOf RWf W2f.
        split; [apply ole_strm; destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst]; [apply strm_set_last_flush| reflexivity]|].
        split; [exact RAOf|].
        split; [intros E; rewrite E; reflexivity|].
        intros E. replace (cs_avail_out (ds_strm s2) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). cbn [fst].
        unfold fin_path. split; [apply ole_strm; reflexivity|]. split; [exact RWf|]. split; [exact W2f|].
        split; [intros _; reflexivity|]. split; [intros F4; exfalso; exact (Hnf F4)|]. intros F4; exfalso; exact (Hnf F4).
    -
      rewrite ?strm_set_status. split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. intros E; discriminate E.
    -
      cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
      pose proof (fin_pathg3_ok _ PP2 Hp2 Hf2) as FP.
      rewrite ?strm_set_status. split; [exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 FP))|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _; exact FP|]. intros E; discriminate E.
  Qed.

  Lemma dc_hdr_skip3 : forall X, ds_status X <> INIT_STATE -> ds_status X <> GZIP_STATE -> dc_hdr X flush = dc_blocks X flush.
  Proof.
    intros X E1 E2. unfold dc_hdr, dc_gz.
    replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact E1).
    replace (ds_status X =? GZIP_STATE) with false by (symmetry; apply Z.eqb_neq; exact E2). reflexivity.
  Qed.

  Lemma body_pathg3_ok : forall X, P2g3 X -> ds_pending X = 0 -> body_pathg3 inp flush (dc_body X flush) X.
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g3_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (HST : ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) by exact (pg2_st _ P).
    assert (E4 : ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) = false).
    { destruct (Z.eqb_spec (ds_status X) INIT_STATE) as [E|E]; [| reflexivity].
      destruct (pg2_wrap _ P) as [W|[_ F]]; [rewrite W; reflexivity | rewrite E in F; discriminate F]. }
    unfold body_pathg3, dc_body. rewrite E4.
    destruct (Z.eq_dec (ds_status X) 666) as [E6|N6].
    -
      destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0|AN].
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
          by (rewrite A0; cbn; rewrite andb_false_r; reflexivity).
        rewrite (dc_hdr_skip3 X ltac:(rewrite E6; discriminate) ltac:(rewrite E6; discriminate)).
        pose proof (blocks_pathg3_ok X PP Hp (fun _ => A0)) as BP.
        split; [exact (proj1 BP)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros _ C; contradiction|]. split; [intros _ _; exact BP|].
        split; [intros C; rewrite E6 in C; discriminate C|]. intros C; rewrite E6 in C; discriminate C.
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with true
          by (rewrite E6; replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN); reflexivity).
        split; [apply (ole_err X Z_BUF_ERROR Z_BUF_ERROR)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros _ _; reflexivity|]. split; [intros _ C; contradiction|].
        split; [intros C; rewrite E6 in C; discriminate C|]. intros C; rewrite E6 in C; discriminate C.
    - replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
        by (replace (ds_status X =? FINISH_STATE) with false by (symmetry; apply Z.eqb_neq; exact N6); reflexivity).
      destruct (Z.eq_dec (ds_status X) 113) as [E1|N1].
      + rewrite (dc_hdr_skip3 X ltac:(rewrite E1; discriminate) ltac:(rewrite E1; discriminate)).
        pose proof (blocks_pathg3_ok X PP Hp (fun C => False_ind _ (N6 C))) as BP.
        split; [exact (proj1 BP)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros C; contradiction|]. split; [intros C; contradiction|].
        split; [intros _; exact BP|]. intros C; rewrite E1 in C; discriminate C.
      +
        assert (E : ds_status X = INIT_STATE) by (unfold INIT_STATE; lia).
        destruct (hdr_zlib c0 s0 HC0 Hs0 D0 X HS Hp E) as (HOK & HSz & Stz & Horz & Aiz & Lkz & Wrz).
        destruct (zhdr_facts c0 X H Hp E) as ((H1 & _ & _) & K1 & O1 & _).
        destruct (DC_flush_pending c0 (zhdr_st X) HC0w H1) as (_ & _ & O2 & _).
        assert (Pz : PATG2 (flush_pending (zhdr_st X))).
        { apply (PATG2_CF _ _ (CF_flush_pending (zhdr_st X))). destruct (PF_zhdr_pre X) as (t & Et & Pt). rewrite Et.
          apply PATG2_busy; [exact (PATG2_PF _ _ Pt P)|].
          pose proof (PF_fields _ _ Pt) as (_ & _ & (Est & _) & _). rewrite Est. exact E. }
        destruct HOK as (_ & _ & _ & FPOK & HOK2). cbv zeta in HOK2. destruct HOK2 as (_ & RP5 & _).
        assert (W1 : ds_wrap X = 1) by (destruct (pg2_wrap _ P) as [W|[_ F]]; [exact W| rewrite E in F; discriminate F]).
        pose proof (sv_adler _ _ V) as RAD. pose proof (df_level _ D) as RLV. pose proof (PATG2_strategy X P) as RSG.
        unfold dc_hdr. replace (ds_status X =? INIT_STATE) with true by (symmetry; apply Z.eqb_eq; exact E).
        rewrite deflate_zlib_header_eq. cbv zeta.
        assert (BPK : ds_pending (flush_pending (zhdr_st X)) = 0 -> blocks_pathg3 inp flush (dc_blocks (flush_pending (zhdr_st X)) flush) (flush_pending (zhdr_st X))).
        { intros P0. apply (blocks_pathg3_ok _ (conj HSz Pz) P0). intros C. rewrite Stz in C. discriminate C. }
        assert (EGZ : dc_gz (flush_pending (zhdr_st X)) flush = dc_blocks (flush_pending (zhdr_st X)) flush).
        { unfold dc_gz. rewrite Stz. reflexivity. }
        assert (FW5 : fwT (flush_pending (zhdr_st X)) = fwT X) by (rewrite fwT_flush_pending; apply fwT_zhdr_g).
        revert O2 Stz RP5 BPK EGZ FPOK FW5. generalize (flush_pending (zhdr_st X)). intros X5 O2 Stz RP5 BPK EGZ FPOK FW5.
        assert (OL5 : ole (if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush) X5).
        { destruct (Z.eqb_spec (ds_pending X5) 0) as [P0|PN]; cbn [negb].
          - exact (proj1 (BPK P0)).
          - apply ole_strm. reflexivity. }
        assert (ER : (let '(s, r) := if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Some Z_OK) else (X5, None) in
                      match r with Some rc => (s, rc) | None => dc_gz s flush end)
                     = (if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush)).
        { destruct (negb (ds_pending X5 =? 0)); [reflexivity| exact EGZ]. }
        rewrite ER.
        split; [exact (ole_step _ X X5 (OUTLE_trans _ _ _ O1 O2) FW5 OL5)|].
        split; [exact HST|]. split; [exact RAI|].
        split; [intros C; contradiction|]. split; [intros C; contradiction|]. split; [intros C; contradiction|].
        intros _.
        split; [exact W1|]. split; [exact WB|]. split; [exact RLV|]. split; [exact RSG|]. split; [exact RSS|].
        split; [lia|]. split; [lia|]. split; [exact LBS|]. split; [exact RAD|]. split; [exact RAO|]. split; [exact FPOK|].
        split; [exact Stz|]. split; [exact RP5|]. split; [exact OL5|].
        split.
        * intros PN. replace (ds_pending X5 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). reflexivity.
        * intros P0. rewrite P0. cbn [negb Z.eqb]. exact (BPK P0).
  Qed.

  Theorem defl_pathg3_ok : P2g3 s0 -> defl_pathg3 inp flush (deflate_core s0 flush) s0.
  Proof.
    ltac2:(KReplay.run1 (kr_t_Zg_defl_pathi3 ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10p,2s0O1f0Q10p,2s0O1g001gS11g002BS12p,2c0p,2s0p,2s0O3S13g003jS14p,2s0O1g005Rp,3inpp,5flushg007Cp,2s0p,5flushO2S15p,2s0O4S16f0Q13Q14p,2s0O1f1Q13Q11g008oS17p,2c0p,2s0O2S18g00:WS19g00;1S1:Q1:Q1:g00;QS1;Q1;O2Q1;O2S1<Q1:Q1:Q1:Q1:g00;oS1=g00=PS1>Q1=O1O2Q1>Q1=O1O2Q1>Q1=O1O2Q1>Q1=O1O2O2S1?g00>2S1@p,2s0O1Q1@p,2s0O1O3S1AQ16f0Q18Q1Af1Q18Q11g00?ZS1Bp,2s0O1g00ABp,2c0p,2s0O2S1CQ16f0Q1Bp,2s0O1Q11g00BlS1Dp,2s0O1g00DWS1Ep,2s0O1Q1CQ16pB1000f0Q1Dp,2s0O1Q1Ep,2s0O1Q1Cg00FAp,2s0fCO2Q11Q11g00H>S1Fg00HZS1Gg00I8S1Hg00JhS1Ip,2s0O1O1S1JO2g00LTS1KQ1Jg00M0S1Lg00MMS1Mg00MkS1Ng00NPS1OO1O1S1PQ1Mg00O5S1QQ1QQ1QQ1QQ1OO1O1S1RO1S1SO1S1TO1S1UO2S1VO2S1WO2S1XQ11Q11Q1FQ1Gg00OZS1YQ1Ip,2s0O1O1S1ZO2Q1KQ1ZQ1VO2O2S1[Q11g00QKp,3inpp,2s0O2S1\Q11Q19Q1;g00S8p,2s0O1Q1MQ1NQ1NQ1NQ1NQ1NQ1NQ1NQ1NQ1NQ1NQ1NQ1NQ1NQ1NQ1NQ1OO1O1S1]O1O1O1O1S1^O1O1O1O1O1O1O1O1S1_O1S1`O1S1aO3S1bQ11Q19Q1;g00TiS1cp,2s0O1Q1MQ1SO1S1dO3S1eQ11Q11Q1FQ1Gg00VWS1fp,2s0O1O2Q1KQ1fp,2s0O1Q1VO2O2S1gQ11Q11Q1FQ1Gg00XHS1hp,2s0O1O2Q1KQ1hp,2s0O1Q1VO2O2S1iQ11Q19Q1;g00Z8p,2s0O1Q1aO3S1jQ19Q1;g00[fS1kp,2s0O1Q1MQ1_O1S1lO3S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2Q11Q1XQ1tQ16f0Q1XQ1tQ11Q1[Q1sQ16f0Q1[Q1sQ11Q1\Q1rQ16f0Q1\Q1rQ11Q1bQ1qQ16f0Q1bQ1qQ11Q1eQ1pQ16f0Q1eQ1pQ11Q1gQ1oQ16f0Q1gQ1oQ11Q1iQ1nQ16f0Q1iQ1nQ11Q1jQ1mQ16f0Q1jQ1mg00]YQ11Q1FQ1Gp,5flushO2Q1Fp,5flushQ1MQ1QQ1NQ1OO1O1S1uO1S1vO2O2g00_Qp,2c0p,2s0fRO3Q1FQ1Gg00a=S1wQ1Ip,2s0O1O1S1xO2S1yg00blp,2c0p,2s0fSO3Q19Q1;g00dZS1zQ1xQ1JO2S1{g00e7S1|Q1;g00f]S1}p,2c0O1O2O3g00hJS1~g00hfS20Q1}p,2c0O1Q20Q19Q1;Q1{Q1|Q1;f0O2O3i201apB0120f0g00jHS21p,3inpO1p,3HINO6Q19Q1;Q1{Q1|Q1;Q21p,3inpO1O2S22O3Q1~Q1;Q22Q1;Q19Q1;Q1{f0O3i211zpB0121f0g00l2Q1;p,3inpO2S23g00mXp,3inpO1O6Q19Q1;Q1{Q23O3g00oFp,2s0fXO2Q11Q1Fg0111S24Q1NQ1OO1O1S25g011OS26p,2s0O1O2Q1FQ26p,2s0O1Q1vO2O2S27g013Ap,2s0fYO2Q11Q1FQ1Gg014nS28p,2s0O1O2S29Q11Q1FQ1Gg016aS2:p,2s0O1O2S2;Q1FQ1zQ28p,2s0O1Q2:p,2s0O1O2S2<g018PS2=Q1kp,2s0O1Q1MQ1]O1S2>O2O2S2?O2S2@O2Q11Q29Q2@Q16f0Q29Q2@Q11Q2;Q2?Q16f0Q2;Q2?Q1~Q1;Q1kp,2s0O1Q1;Q1FQ2<Q2=f0Q2>O2O2pB0121f0Q1lf?O6Q1FQ2<Q2=Q1lQ2>O2S2AO2g018mS2BQ1:g019KS2CQ1;O2S2Dg01;?S2EQ2Dg01;_S2FQ2Fg01<<S2Gp,2s0O1g01=mS2Hg01>JS2Ip,5flushO2S2JO2Q2Hp,5flushQ1GO2S2KO2S2Lg01@0S2MQ2CQ1;p,2s0g01@PS2NO4S2OQ2EQ2Dg01B=S2Pg01B[S2Qg01C8S2Rp,2s0O1g01DfS2SO2S2Tg01FWS2UQ2Qp,5flushg01G5S2VO2S2WO1S2XO2S2Yg01H\S2Zp,2s0Q2NO2S2[Q2EQ2DQ2QQ1ZQ1GO2S2\Q2Zp,2s0g01JFS2]O2S2^Q1:Q2CQ1>Q1;O1Q2Dg01L0p,2s0p,5flushO2Q1>Q1;Q2Df0Q2MQ2CQ1;f2f0O4g01M[S2_f1p,5flushO2i221ri232rcn10112200021012300S2`i241xi252s2n2001124000120125122S2an0100000020000S2bn0100000020000S2cn0100000020001Q2DQ11g01OFS2df0p,2s0O2S2eQ11g01PmS2fQ19Q1;Q2Rp,2s0O1Q1MQ1NQ1QQ1NQ1uO1S2gO1S2hO1O1S2iO3Q2fQ19Q1;Q2Rp,2s0O1Q1MQ1QQ1NQ1NQ1NQ1RO1O1O1O1O1S2jO3Q19Q1;Q2Rp,2s0O1Q1MQ1NQ1QQ1NQ1QQ1QQ1NQ2gO1S2kO1O1O1O1O1O1S2lO3S2mO2O2S2nQ11Q1XQ11Q11Q1yQ1FQ1xg01QGg01QgQ1;p,3inpO2S2oO1S2pO2O2S2qQ11Q11Q2mg01RGS2rQ19Q1;p,5flushQ2>O3S2sO1S2tO2S2uQ19Q2Df1Q2MQ2CQ1;g01R`S2vQ2CQ1;Q2[O3Q25O4S2wO3pB1000Q2rQ2uO1S2xQ11Q1[Q11Q27Q11Q11Q2;Q1FQ2:p,2s0O1Q1MQ1NQ1`O1O1S2yO2O2S2zQ11Q1mQ11Q19Q1;Q1ZQ1GO3S2{Q19Q2Df2Q2MQ2CQ1;Q2vQ2CQ1;Q2^O3Q24Q1uO1S2|O4S2}O3pB1000Q2rQ2{O1S2~Q11Q2rQ19Q1;Q2:p,2s0O1Q1GO3S30O1S31Q11g01S=S32g01TfS33p,2s0p,5flushO2S34O1S35Q11Q11Q1FQ1GQ2Rg01VYS36Q34O1S37O1S38O2Q1KQ38Q1MQ1NQ1NQ1NQ1QQ1NQ1TO1O1O1O1O1O1S39O2O2S3:Q11Q2df3Q37O2Q11Q19Q1;Q1YQ1IQ37O1S3;O1S3<Q1GO3S3=Q19Q2Df4Q2MQ2CQ1;Q33Q37Q24Q1OO1O2S3>Q1GO4S3?O3pB1000Q2rQ3=O1S3@g01XHS3Ap,3inpp,5flushf4Q37O4pB1000O2O2O2O2pB1000Q30Q11g01Z9p,2s0p,5flushO2S3BQ19Q2Df4Q2MQ2CQ1;Q2vQ2CQ1;Q2ZQ34Q2]O2S3CO3Q2|O4S3DO3pB1000Q2rQ3BO1S3EQ3Ap,3inpp,5flushf4Q34O4pB1000O2pB1000O2pB1000O2O2O2O2O2pB1000O2O2O2O2O2i261ppB0126Q2BQ2Eg01[eS3FQ2EQ19Q2EQ3FQ2FQ2Ff0Q2JO2Q2KO2O3i271bpB0127p,3HFLQ2fQ19Q1;p,5flushg01\ES3GO3S3HQ2fQ19Q1;p,5flushQ2VO3S3IQ2fQ19Q1;p,5flushQ2IO3S3JQ19Q1;p,5flushg01]nS3KO3S3LO2S3MO2S3NO2Q2fQ3HQ3NQ19Q2EQ3FQ2FQ2FQ3FQ2JO2Q2KO2O3S3Of0Q3HQ2BQ1;Q3GQ1;Q2fQ19Q1;f0Q3GO3Q2fQ19Q1;f0Q2VO3Q2fQ19Q1;f0Q2IO3Q19Q1;f0Q3KO3O2O2O2Q11Q1FQ1Gf1O2S3PQ1Ff1Q1vO2S3QO2Q19Q2EQ3FQ2FQ2FQ3FQ2HQ2If2O2O2Q2Hf2Q1GO2O2O3i283HflpB1128i293HFLpB1129i2:5flushpB012:S3RQ2fQ19Q1;Q3GQ3GO3Q2fQ19Q1;Q3GQ2VO3Q2fQ19Q1;Q3GQ2IO3Q19Q1;Q3GQ3KO3O2O2O2Q11Q1FQ1GQ3GO2Q1FQ3GQ1vO2O2g01_YS3SQ2EQ2FQ2FQ3FQ2HQ2IQ3GO2O2Q2HQ3GQ1GO2O2O2pB0128pB0129p,5flushf0p,3HFLfBO8i2;2H0pB012;f0O1Q3NQ2fQ3IQ3MQ3Of0Q3IQ2BQ1;Q2VQ3RQ2fQ19Q1;Q2VQ3GO3Q2fQ19Q1;Q2VQ2VO3Q2fQ19Q1;Q2VQ2IO3Q19Q1;Q2VQ3KO3O2O2O2Q11Q1FQ1GQ2VO2Q1FQ2VQ1vO2O2Q3SQ2EQ2FQ2FQ3FQ2HQ2IQ2VO2O2Q2HQ2VQ1GO2O2O2pB0128pB0129p,5flushf0p,3HFLfDO8pB012;f0O1Q3MQ2fQ3JQ3LQ3Of0Q3JQ2BQ1;Q2IQ3RQ2fQ19Q1;Q2IQ3GO3Q2fQ19Q1;Q2IQ2VO3Q2fQ19Q1;Q2IQ2IO3Q19Q1;Q2IQ3KO3O2O2O2Q11Q1FQ1GQ2IO2Q1FQ2IQ1vO2O2Q3SQ2EQ2FQ2FQ3FQ2HQ2IQ2IO2O2Q2HQ2IQ1GO2O2O2pB0128pB0129p,5flushf0p,3HFLfFO8pB012;f0O1Q3LQ2BQ1;Q3KQ3RQ2fQ19Q1;Q3KQ3GO3Q2fQ19Q1;Q3KQ2VO3Q2fQ19Q1;Q3KQ2IO3Q19Q1;Q3KQ3KO3O2O2O2Q11Q1FQ1GQ3KO2Q1FQ3KQ1vO2O2Q3SQ2EQ2FQ2FQ3FQ2HQ2IQ3KO2O2Q2HQ3KQ1GO2O2O2pB0128pB0129p,5flushf0p,3HFLfFO8pB012;f0O1n200100000021100011000pB012;f0O1n200100000021100011000pB012;f0O1n200100000021100011000i2<1opB212<Q2Gp,2s0O1g01`3p,2s0fcO2O6Q19Q2EQ3FQ2LO3Q1~Q2EQ3FQ2EQ11Q2dQ2EQ2Df0Q2OQ2cn0100000020001p,2s0O2Q11Q2nQ11Q1XQ11Q2qQ11Q2uQ19Q2DQ2EQ2Df1Q2OQ2cn0100000020001Q2wO3pB1000Q2xQ11Q1[Q11Q27Q11Q2zQ11Q1mQ11Q2{Q19Q2DQ2EQ2Df2Q2OQ2cn0100000020001Q2}O3pB1000Q2~Q11Q31Q11Q35Q11Q3:Q11Q2dQ2EQ2Df3Q2OQ2cn0100000020001Q37O2Q11Q3=Q19Q2DQ2EQ2Df4Q2OQ2cn0100000020001S3TQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ3TQ37O4pB1000O2O2O2O2pB1000Q30Q11Q3BQ19Q2DQ3TQ3DO3pB1000Q3EQ3Ap,3inpp,5flushQ3TQ34O4pB1000O2pB1000O2pB1000O2O2O2O2O2pB1000O2O2O2O2O2pB0127g01abS3UQ2nQ11Q1XQ11Q2qQ11Q2uQ19Q2DQ2cQ2wO3S3VpB1000S3WQ2xQ11Q1[Q11Q27Q11Q2zQ11Q1mQ11Q2{Q19Q2DQ2cQ2}O3pB1000S3XQ2~Q11Q31Q11Q35Q11Q3:Q11Q2dQ2cQ37O2S3YQ11Q3=Q19Q2DQ2cQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ2cQ37O4pB1000O2S3ZO2S3[O2S3\O2S3]pB1000S3^Q30Q11Q3BQ19Q2DQ2cQ3DO3S3_pB1000S3`Q3EQ3Ap,3inpp,5flushQ2cQ34O4pB1000S3aO2S3bpB1000S3cO2S3dpB1000S3eO2S3fO2S3gO2S3hO2S3iO2S3jpB1000S3kO2S3lO2S3mO2S3ng01b=S3op,2s0fpO2Q3UQ1XQ3mf^Q3UQ2qQ3lg01cdQ2oO1S3pQ1FQ1GQ2pO2S3qg01dIQ1PQ1UO2S3rQ1KQ1GQ1PO2S3sQ1FQ1GQ1UO2Q1KQ1GQ1VO2pB1000S3tpB1000S3uQ1FQ1GQ1PO2S3vg01e1S3wg01eMQ1PQ1Uf1O3pB0000i2=2HapB012=S3xQ3vQ3wQ1FQ1GQ1VO2pB1000pB112=S3yf1Q3Sg01f1g01fWQ1GQ1PO2O2Q3seO1S3zQ3tp-0Q1;Q1;Q1;g01g8g01gXS3{g01hDg01i0S3|Q1;g01iYS3}Q1;g01jBS3~Q3~Q3~g01jaS40O1O1O1O2Q3|Q1;Q3}Q1;Q3~Q40O1O2Q3}Q1;Q40O2O3O3g01k@O2g01klS41Q3{O1O3S42g01lLS43Q3{O1g01llS44Q1;g01mJS45Q1;f2O2S46f1Q44Q1;Q44Q1;g01mhS47Q1;O1f3Q45Q1;f3O2O4f3Q47Q1;O1O4O4g01nFS48Q1;O1g01ndS49g01oHS4:Q1;O1g0203S4;g020RS4<Q4<g0212S4=g021RS4>Q4:Q1;O1Q4;Q4<Q4<Q4=g0226S4?Q1;g022aS4@Q1;g023DS4AQ1;Q1OO2S4BQ4AQ1;Q1QQ1NQ1QQ1OO1O1S4CO1O2S4DO3g023gQ4AQ1;Q1NQ1OO1O2S4EO4g024NS4FO7g024nS4GQ4<O1Q49Q4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;g025PS4HQ1;Q1GO2S4Ig0263S4JQ4BO4Q4FO7S4KQ4GQ4<O1Q49Q4:Q1;O1Q4;Q4<Q4<Q4=g026ZS4LQ4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4IQ4JQ4DO4Q4FO7g027>S4MQ4:Q1;O1Q4;Q4<Q4<Q4=f5O6O7Q4GQ4<O1Q4LQ4:Q1;O1Q4;Q4<Q4<Q4=Q4KQ4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4BQ4JQ4EO4Q4FO7O7O8O8O8g027bQ4:Q1;O1Q4=O2S4Ng028Df0f2Q3SQ2Eg0296S4OO2Q19Q2Eg029Vf0f2O2Q4OO3dg02:BQ1;Q1Gf1O3O4S4Pi2>4__ffpB212>i2?8__varmappB212?i2@5__witpB212@i2A4__x1pB012Ai2B4__x2pB012Bi2C4__x3pB012Ci2D4__p1pB012Dp-0Q1;Q1;Q1;Q19Q1;Q1zf0f2O2f1O3Q3PQ11Q1FQ1Gf4O2f5O2Q11Q1FQ1Gf3O2S4QQ1Ff3f4O2O2pB1000pB1000pB1000pB112ApB112BpB112CpB112Df0Q1WQ1JQ2pQ1xfAfDfcO7i2E7__arithpB212Ei2F6__sat5pB212Fi2G6__sat4pB212GpB212Fi2H4cstrpB212HQ3UQ3WQ3kQ2uQ11Q2mQ2tQ3Vf0Q2mQ2tQ2BQ1;Q2lQ1;Q19Q2EQ4OQ2PQ2Qf0Q2SO2Q2XO2O3pB0121g02:aS4Rp,5flushQ2VO2S4Sg02;CS4TQ3IQ2WO2S4UQ2WQ2EQ4TQ3IQ19Q2EQ4OQ2PQ2QQ2lQ2SO2S4VQ2Uf1O1O2O3f1Q3Ig02;fS4WQ19Q2EQ4OQ2PQ4VQ2UQ4OO1O2O3f4f0O1O2i2I1FpB012If0O1Q2rQ3IO1S4XQ3SQ2EQ2PQ4VQ2UQ3FO1O2O2pB012If0O1i2J1ei2K1nn10212712200021012J1012KpB2127pB2122Q2Rp,2s0O1f1O6Q19Q2EQ4OQ2YO3Q1~Q2EQ4OQ2EQ19Q2DQ2EQ2Df0Q2[Q2bn0100000020000Q2wO3pB0127Q3SQ2DQ2wO2Q2Yf0O6pB212;i2L2F4pB012Li2M2E6pB012Mf1f0O2n2001000010121000000pB012;Q2xg02<ES4YQ2EQ2YQ3FQ2EQ2EQ11Q19Q2EQ2Pf1f0O2S4ZQ3FO3Q2fQ19Q2Ef2Q3FO3S4[Q19Q2Ef1Q3FO3S4\O2S4]pB1000S4^Q2fQ4\Q19Q2Ef0Q3FO3O2Q19Q2EQ2Pf2f1O2S4_Q3FO3S4`pB1000S4aQ4]Q19Q2EQ2Pf3f2O2Q3FO3pB1000g02<af1f0O2S4bf0n2001000000120000000i2N2b2pB012Ni2O2b1pB012OQ2EQ2EQ4apB112NpB112Of0Q2TQ2XQ4RQ2Rp,2s0O1Q2SO2Q4TQ19Q1;Q2Rp,2s0O1Q2SO3S4cQ2TO2Q2TQ2EQ4TQ4cQ2fQ4\Q19Q2EQ2XQ3FO3S4dO2f1Q4cg02=CQ19Q2EQ4OQ3FO3Q4dQ4SQ4UQ2WQ2EQ4TQ3IQ19Q2EQ2Uf1O1Q3FO3S4ef1Q3IQ3SQ2EQ3FO2S4fpB012If0O1Q4XQ4WQ19Q2EQ2UQ3FO1Q3FO3S4gf9Q3UQ2mQ2tf4f0O4O1O2pB012If0O1n10212712200021012J1112KpB2127pB2122O3i2P1EpB012Pf0O1Q2rQ4cO1g02=]Q19Q2EQ3FQ3FO3Q4dQ4fO3pB012Pf0O1n10212712200021112J1012KpB2127pB2122O3pB212;O4Q19Q2EQ3FQ2YO3Q1~Q2EQ3FQ2EQ11Q1[Q11Q27Q11Q2zQ11Q1mQ11Q2{Q19Q2DQ2EQ2Df1Q2[Q2bn0100000020000Q2}O3pB1000Q2~Q11Q31Q11Q35Q11Q3:Q11Q2dQ2EQ2Df2Q2[Q2bn0100000020000Q37O2Q11Q3=Q19Q2DQ2EQ2Df3Q2[Q2bn0100000020000S4hQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ4hQ37O4pB1000O2O2O2O2pB1000Q30Q11Q3BQ19Q2DQ4hQ3DO3pB1000Q3EQ3Ap,3inpp,5flushQ4hQ34O4pB1000O2pB1000O2pB1000O2O2O2O2O2pB0127Q3UQ1[Q11Q27Q11Q2zQ11Q1mQ11Q2{Q19Q2DQ2bQ2}O3pB1000S4iQ2~Q11Q31Q11Q35Q11Q3:Q11Q2dQ2bQ37O2Q11Q3=Q19Q2DQ2bQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ2bQ37O4pB1000O2O2O2O2pB1000Q30Q11Q3BQ19Q2DQ2bQ3DO3pB1000Q3EQ3Ap,3inpp,5flushQ2bQ34O4pB1000O2pB1000O2pB1000S4jO2S4kO2S4lO2S4mO2f\Q3UQ27Q4mf=Q3UQ2zQ4lQ3pQ3qQ3rQ3uQ3xQ3yQ3zQ3tQ1;Q1;Q42Q43Q3{O1Q44Q1;Q44Q1;Q44Q1;Q47Q1;O1f2Q44Q1;Q46f2Q47Q1;O1O4O4S4nf2Q47Q1;O1O4f1Q47Q1;O1O4Q48Q1;O1Q49Q4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4@Q1;Q4AQ1;Q2kO2S4oQ4BO3Q4Jg02>7Q1;Q4HQ1;Q1lO2Q4HQ1;Q2>O2O3O4Q4FO7Q4GQ4<O1Q49Q4:Q1;O1Q4;Q4<Q4<Q4=Q4KQ4GQ4<O1Q49Q4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4IQ4JQ4oO4Q4FO7Q4GQ4<O1Q4LQ4:Q1;O1Q4;Q4<Q4<Q4=Q4KQ4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4BQ4JQ4HQ1;Q2yO2O4Q4FO7O7O8O8O8Q4NQ4PpB212>pB212?pB212@pB012ApB012BQ1;Q1;Q1FQ1zf1f0O2Q2AO2Q3PQ4QQ11Q4QQ1Ff3Q2yO2O2pB1000pB1000pB1000pB112ApB112Bf0Q28p,2s0O1Q2:p,2s0O1f8f:f>O5pB212EpB212FpB212GpB212FpB212HQ3UQ1mQ4kfCQ3UQ4iQ4jQ2{Q2BQ1;Q1GQ1;Q19Q2DQ2EQ2DQ2Qf0Q1GO2Q2^Q2an0100000020000Q2}O3pB0121Q3SQ2DQ2}O2Q1Zf0O6i2Q2A0pB012QQ2~Q4YQ2EQ2\Q3FQ1;Q1;Q11Q19Q2EQ2Qf1f0O2S4pQ3FO3Q2rQ19Q1;f2f1O3S4qO1S4rpB1000S4sQ2rQ19Q1;f1f0O3S4tO1Q19Q2EQ2Qf2f1O2S4uQ3FO3S4vpB1000S4wQ4rQ19Q2EQ2Qf3f2O2Q3FO3pB1000g02>Zf1f0O2S4xf0n2001000000120000000i2R1ypB012RpB0124S4yQ1;Q1;Q4wpB112RpB1124S4zf0Q1ZQ1Gf1O3pB212;O4Q19Q2EQ3FQ2\O3Q1~Q2EQ3FQ2EQ11Q31Q11Q35Q11Q3:Q11Q2dQ2EQ2Df1Q2^Q2an0100000020000Q37O2Q11Q3=Q19Q2DQ2EQ2Df2Q2^Q2an0100000020000S4{Q3?O3pB1000Q3@Q3Ap,3inpp,5flushQ4{Q37O4pB1000O2O2O2O2pB1000Q30Q11Q3BQ19Q2DQ4{Q3DO3pB1000Q3EQ3Ap,3inpp,5flushQ4{Q34O4pB1000O2pB1000O2pB0127g02?;S4|p,2s0p,5flushfyQ3pQ3qQ3rQ3uQ3xQ3yQ3zQ3tQ1;Q41Q3{O1Q43Q3{O1Q45Q1;f1O2S4}Q48Q1;O1Q49Q4:Q1;O1Q4;Q4<Q4<Q4=Q4LQ4:Q1;O1Q4;Q4<Q4<Q4=Q4KQ4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4BQ4JQ4HQ1;Q1vO2O4Q4FO7S4~O7Q4GQ4<O1Q4LQ4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4HQ1;Q25O2Q4JQ4BO4Q4FO7Q4~O7O8Q4NQ4PpB212>pB212?pB212@pB012AS50Q1;Q11Q1FQ1Gf0O2S51Q1Ff0Q1vO2O2Q11Q1FQ25f1O2Q3QO2pB1000pB112AS52f0p,5flushfIO2pB212EpB212FpB212GpB212FpB212HO4Q10Q34O1Q3UQ31Q11Q35Q11Q3:Q11Q2dQ1:Q2CQ1>Q1;O1Q2DQ2EQ1:Q2CQ1>Q1;O1O2S53Q2UQ2QQ2:p,2s0O1Q1GO2S54O1Q2EQ53Q2QQ3<Q1GO2Q2MQ2CQ1>Q1;O1Q3>g02A6S55Q1;g02AXS56O2S57O4Q2MQ2CQ1>Q1;O1Q37Q4GQ1;O1O4n0100000020000S58Q2EQ53Q2PQ2PQ2QQ1JQ1GO2S59g02C;S5:g02CXS5;p,5flushO1Q5;Q26p,2s0O1O1S5<O2S5=O2S5>Q2XO2S5?Q1:Q2CQ1;Q53Q3CQ2MQ2CQ1>Q1;O1f1Q55Q1;f0O2O4i2S1sn200112400012012S123S5@Q2MQ2CQ1>Q1;O1Q34Q4GQ1;O1O4S5An0100000020000S5Bn0100000020001Q2`n2001124000120125122S5CQ37O2Q11Q3=Q19Q2DQ5CQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ5CQ37O4pB1000O2O2O2O2pB1000Q30Q11Q3BQ19Q2DQ5CQ3DO3pB1000Q3EQ3Ap,3inpp,5flushQ5CQ34O4pB1000O2pB1000Q31Q4YQ2EQ54Q3FQ4yQ4zf0Q2:p,2s0O1Q1Gf1O3pB212;O4Q19Q2EQ3FQ54O3Q1~Q2EQ3FQ2EQ11Q35Q11Q3:Q11Q2dQ1:Q2CQ1>Q1;O1Q2DQ2EQ53Q2Uf0O1Q58Q5Bn0100000020001Q2`n2001124000120125122Q37O2Q11Q3=Q19Q2DQ1:Q2CQ1>Q1;O1Q2DQ2EQ53Q2Uf1O1Q58Q5Bn0100000020001Q2`n2001124000120125122S5DQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ5DQ37O4pB1000O2O2O2O2pB0127g02E<Q34f2O2Q11Q10Q37O1S5EQ2fQ19Q1;Q2:Q37O1S5FQ1GO3S5GQ3=O2S5HO2Q11Q5EQ5HQ11Q35Q11Q3:Q11Q2dQ1:Q2CQ1>Q1;O1Q2DQ58Q2`n2001124000120125122S5IQ37O2Q11Q3=Q19Q2DQ5IQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ5IQ37O4pB1000O2O2O2O2S5Jf0Q5EQ5Hg02G6p,2c0p,2s0p,3HC0Q34g02HlS5KQ12p,2c0p,2s0Q34O3S5LQ14Q34O1S5Mf7O3O5Q11Q12p,2c0p,2s0Q37O3S5NQ11Q35Q11Q5HQ11Q11Q1FQ1GQ5FO2Q1FQ5FQ2:Q34O1S5OO2O2S5PQ11Q19Q1;Q38Q2RQ34O1S5QO3Q11Q19Q1;g02IGS5RQ37O1Q5RQ34O1S5SO3Q11Q19Q1;Q1fQ37O1Q1fQ34O1O3Q19Q1;Q1HQ3;O1Q1HQ1IQ34O1S5TO1S5UO3S5VO2O2O2O2O2S5WO2S5XO2Q11Q5NQ5XQ5Jf0Q5NQ5XQ11Q35Q5WQ5Jf0Q35Q5WQ3oQ37g02K3Q5NQ14Q37O1f:O3O2Q2fQ19Q1;Q38g02KNS5YO3S5ZQ2fQ19Q1;Q38g02M=S5[O3S5\Q19Q1;Q38Q2SO3S5]O2S5^O2Q2fQ5ZQ5^Q3:f0Q5ZQ2BQ1;Q5YQ1;Q11Q51Q1Kf0Q39O2O2pB0121S5_Q3pQ3qQ3rQ3uQ3xQ3yQ3zQ3tQ41Q3{O1Q43Q3{O1Q47Q1;O1Q48Q1;O1Q4LQ4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4IQ4JQ4HQ1;Q2iO2S5`O4Q4FO7Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q5`g02NlS5aQ4HQ1;Q39O2S5bO4Q4FO7O7Q4NQ4PpB212>pB212?pB212@Q11Q1FQ1GQ2iO2Q1KQ2iQ39O2O2f0pB212EpB212FpB212GpB212FpB212HQ11Q1FQ1GQ5YO2Q1KQ5YQ39O2O2eQ38f0O6pB012Pf0O1Q5^Q2fQ5\Q5]Q3:f0Q5\Q2BQ1;Q5[Q5_Q3pQ3qQ3rQ3uQ3xQ3yQ3zQ3tQ41Q3{O1Q43Q3{O1Q47Q1;O1Q48Q1;O1Q4LQ4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4IQ4JQ4HQ1;Q2jO2S5cO4Q4FO7Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q5cQ5aQ5bO4Q4FO7O7Q4NQ4PpB212>pB212?pB212@Q11Q1FQ1GQ2jO2Q1KQ2jQ39O2O2f0pB212EpB212FpB212GpB212FpB212HQ11Q1FQ1GQ5[O2Q1KQ5[Q39O2O2eQ38f0O6pB012Pf0O1Q5]Q2BQ1;Q2SQ5_Q3pQ3qQ3rQ3uQ3xQ3yQ3zQ3tQ41Q3{O1Q43Q3{O1Q47Q1;O1Q48Q1;O1Q4LQ4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4IQ4JQ4HQ1;Q2lO2S5dO4Q4FO7Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q5dQ5aQ5bO4Q4FO7O7Q4NQ4PpB212>pB212?pB212@Q11Q1FQ1GQ2lO2Q1KQ2lQ39O2O2f0pB212EpB212FpB212GpB212FpB212HQ11Q1FQ1GQ2SO2Q1KQ2SQ39O2O2eQ38f0O6pB012Pf0O1n200100000021100011000pB012;f0O1n200100000021100011000pB212<Q3:Q3@g02OSS5eQ37f<Q2fQ5GQ3=Q5Gf;Q5Gf0i2T2X0pB012Tf0O1Q3=Q4WQ5Gf2f0O1O2pB012Tf0O1n200100000021000010000O3i2U2A2pB012UQ3@Q3Ap,3inpp,5flushQ2_Q37p,5flushO2Q37O4pB1000Q2CQ11Q1FQ1GQ2Rf0O1O2Q1KQ2Rf0O1Q39O2O2Q2rQ19Q1;Q1YQ1If1O1O1Q1GO3O1Q3Ap,3inpp,5flushQ2_f2p,5flushO2f2O4pB1000Q3UQ35Q11Q11Q1FQ1GQ2Rf2O1O2Q1KQ2Rf2O1Q39O2O2S5fQ11Q2dQ1:Q2CQ1>Q1;O1Q2DQ2EQ53Q2QQ1YQ1If2O1O1S5gQ1GO2S5hQ2MQ2CQ1>Q1;O1Q33f2Q24Q1OO1O2Q57O4Q2MQ2CQ1>Q1;O1f2Q4GQ1;O1O4n0100000020000Q2`n2001124000120125122f2O2Q11Q19Q1;Q5gQ1GO3S5iQ19Q2DQ1:Q2CQ1>Q1;O1Q2DQ2EQ53Q2QQ1YQ1If3O1O1Q1GO2S5jQ2MQ2CQ1>Q1;O1Q33f3Q24Q1OO1O2S5kQ57O4Q2MQ2CQ1>Q1;O1f3Q4GQ1;O1O4n0100000020000Q2`n2001124000120125122S5lQ2MQ2CQ1;Q5kQ1GO4O3pB1000Q2rQ5iO1Q3Ap,3inpp,5flushQ5lf3O4pB1000O2O2S5mO2f6Q3UQ5fQ5mf1Q4RQ5gQ1GO2Q4TQ5iQ5hO2Q5jQ2EQ4TQ19Q1;Q1YQ1If4O1O1Q1GO3Q11Q2dQ1:Q2CQ1>Q1;O1Q2DQ2EQ53f1Q2MQ2CQ1>Q1;O1Q33f6Q24Q1OO1O2S5nQ57O4Q2MQ2CQ1>Q1;O1f6Q4GQ1;O1O4n0100000020000Q2`n2001124000120125122f6O2Q11Q19Q1;Q1YQ1If6O1O1Q1GO3S5oQ19Q2DQ1:Q2CQ1>Q1;O1Q2DQ2EQ53f2Q2MQ2CQ1>Q1;O1Q33f7Q24Q1OO1O2S5pQ57O4Q2MQ2CQ1>Q1;O1f7Q4GQ1;O1O4n0100000020000Q2`n2001124000120125122S5qQ2MQ2CQ1;Q5pQ1GO4S5rO3pB1000Q2rQ5oO1S5sQ3Ap,3inpp,5flushQ5qf7O4pB1000O2O2f1Q19Q1;Q1YQ1If5O1O1Q1GO3S5tQ3UQ2dQ2MQ2CQ1;Q5nQ56O4S5uf6O2Q11Q5oQ19Q2DQ2MQ2CQ1;Q5pQ56O4S5vQ5rO3pB1000S5wQ5sQ3Ap,3inpp,5flushQ5vf7O4S5xpB1000S5yO2g02QTQ5uf6Q3Sg02S@S5zQ1If6O1O2O3Q3UQ5wQ5yQ5oQ3SQ2DQ5rO2i2V2_HpB012VQ5sQ4WQ5xf0f1O1O2i2W1CpB012WO4O4pB012Uf0O1Q2rQ5tO1Q3UQ2dQ2_f6p,5flushO2f6O2S5{Q11Q5oQ19Q2DQ2_f7p,5flushO2S5|Q5rO3S5}pB1000S5~Q5sQ3Ap,3inpp,5flushQ5|f7O4pB1000S60O2Q5KQ5{Q11Q2fQ19Q1;Q2Rf6O1Q2iO3S61Q2fQ19Q1;Q2Rf6O1Q2jO3S62Q19Q1;Q2Rf6O1Q2lO3S63O2O2Q11Q11Q1FQ1GQ1HQ1If6O1O1S64O2Q1KQ64Q1VO2O2Q11Q63Q2rQ19Q1;Q1HQ1If7O1O1Q1GO3S65O1Q19Q2DQ2_f8p,5flushO2S66Q2MQ2CQ1;Q2vQ2CQ1;Q2Zf8Q2]O2O3Q2|O4O3pB1000pB1000Q11Q63Q65g02TlS67p,3inpp,5flushQ66f8O4pB1000pB1000Q11Q62Q67p,3inpp,5flushQ5|f7O4pB1000Q61Q36g02V_S68f7O1O1Q2CQ11Q19Q1;Q5Rf8O1Q1MQ1OO1O3Q11Q19Q1;Q1cf8O1Q1dO3Q11Q11Q1FQ1Gg02XJS69f8O1O2Q1FQ69f8O1Q1MQ1QQ1]O1O1S6:O2O2Q11Q11Q1FQ1Gg02Z7S6;f8O1O2Q1FQ6;f8O1Q1MQ1OO1O2O2Q11Q11Q1FQ1GQ1hf8O1O2Q1KQ1hf8O1Q1VO2O2Q11Q1FQ1GQ2:f8O1O2Q11Q1FQ1zQ2:f8O1Q1MQ4CO1S6<O2Q2yO2Q11Q19Q1;Q1kf8O1Q1lO3Q11Q11Q1FQ1Gg02[gS6=Q1If8O1O1S6>O2Q1KQ6>Q1LQ1PQ1MQ1^O1O2S6?O2O2Q11Q11Q1FQ1GQ1YQ1If8O1O1S6@O2Q1KQ6@Q1VO2O2Q11Q32Q68f8O1O1Q11Q19Q1;Q2Rf0O1Q2jO3S6AQ11Q11Q1FQ1GQ2:f0O1O2Q1KQ2:f0O1Q6?O2O2S6BQ11Q2dQ66f0O2Q11Q2rQ19Q1;Q2:f0O1Q1GO3S6CO1S6DQ19Q2DQ2_f9p,5flushO2S6EQ2MQ2CQ1;Q33f1Q24Q1OO1O2Q1GO4S6FO3pB1000Q6CQ67p,3inpp,5flushQ6Ef1O4pB1000O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2i2X2X5pB212XpB1000O2O2O2O2O2f4f0O1O3Q3UQ5~Q60Q5oQ4WQ5}f1f0O1O2pB012WQ5sf5f1O1pB012VO4O4pB012Uf0O1n10212712201021112J1112KpB2127pB2122O4O4i2Y3BPKpB012Yi2Z4RST2pB012ZpB0125Q37f1f0O3pB212YpB212Zi2[3_H0pB012[i2\4FPOKpB012\f1f0O2n2011000010121000000pB012;pB012Vf1f0O2n2011000010121000000pB2120i2]3HorpB012]i2^3PPfpB012^f1f0O2n2001000010121000000pB2120Q11Q35Q11Q3:Q11Q2dQ1:Q2CQ1>Q1;O1Q2DQ2EQ53Q2UQ3FO1Q58Q5Bn0100000020001Q2`n2001124000120125122S6GQ37O2Q11Q3=Q19Q2DQ6GQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ6GQ37O4pB1000O2O2O2O2eQ54f0O6pB212;i2_2PNpB012_Q30Q2BQ1;Q1GQ1;Q11Q3BQ19Q2DQ1:Q2CQ1>Q1;O1Q2DQ2EQ53Q2UQ2Qf1Q1GO2O1Q58Q5Bn0100000020001Q2`n2001124000120125122S6HQ3DO3pB1000Q3EQ3Ap,3inpp,5flushQ6HQ34O4pB1000O2pB0121Q5?Q2EQ3SQ2Ef0O2S6IQ19Q2EQ5?f0O3S6JQ2EQ6JQ11Q3BQ19Q2DQ1:Q2CQ1>Q1;O1Q2DQ2EQ53f2Q5@Q5An0100000020000Q2`n2001124000120125122S6KQ3DO3pB1000Q3EQ3Ap,3inpp,5flushQ6KQ34O4pB1000O2i2`3ERKpB112`f1Q19Q2EQ5?Q4OO3S6LQ3UQ3BQ19Q2DQ1:Q2CQ1>Q1;O1Q2DQ5@Q2`n2001124000120125122S6MQ3DO3pB1000Q3EQ3Ap,3inpp,5flushQ6MQ34O4S6NpB1000Q3BQ3SQ2DQ3DO2pB012VQ3EQ4WQ6Nf0Q2EQ2EQ11Q19Q2EQ4ZQ4OO3Q11Q19Q2Ef2Q4OO3S6OQ19Q2Ef1Q4OO3S6PO2pB1000S6QQ11Q6PQ19Q2Ef0Q4OO3O2Q19Q2EQ4_Q4OO3S6RpB1000Q6RQ11Q19Q2Ef3Q4OO3Q6OO2pB1000g02]Tf1f0O2f1n2001000000120000000pB012NpB012OS6SQ2EQ2EQ6QpB112NpB112OS6Tf0Q5>Q2Xf2O3Q11Q19Q2EQ5>Q4OO3S6UQ19Q2EQ2XQ4OO3S6VO2S6WQ11Q6UQ6VQ3Bf0Q6UQ6VQ6SQ6Tf0Q59Q5=f2O3Q11Q19Q2EQ59Q4OO3S6XQ19Q2EQ5=Q4OO3S6YO2Q11Q6XQ6YQ3Bf0Q6XQ6YQ3UQ19Q1;Q1JQ1GO3S6ZQ11Q1FQ5;p,5flushO1Q5<O2S6[Q4XO2S6\Q1;Q1;Q11Q19Q2EQ4pQ4OO3Q4qpB1000S6]Q4tQ19Q2EQ4uQ4OO3S6^pB1000Q6^Q19Q1;f3f2O3S6_pB1000g02^5f1f0O2f1n2001000000120000000i2a1mpB012apB012KQ1;Q1;Q6]pB112apB112Kf0Q1JQ1Gf2O3pB212;Q3UQ6[Q4XQ1;Q1;Q11Q19Q2EQ5:f1f0O2S6`Q4OO3Q1Ff2f1O2pB1000S6aQ1Ff1f0O2S6bQ19Q2EQ5:f2f1O2S6cQ4OO3S6dpB1000Q6dQ1Ff3f2O2pB1000g02^Uf1f0O2f1n2001000000120000000pB012apB012KQ1;Q1;Q6apB112apB112Kf0Q5;p,5flushO1Q5<f1O3S6epB212;Q3IQ1~Q1;p,5flushQ1;Q19Q2EQ2UQ2Qf0Q2VO2O1Q4OO3pB012:f7Q2Vf0O6Q19Q2EQ2UQ2QQ2VQ2VO2O1S6fQ4OO3Q1~Q2EQ6fQ2EQ2Ep-0f0g02_5S6gQ3wn0112700020000pB012Jg02_RS6hQ4Of0O6Q6gQ4WQ6gf0O2S6ipB212;i2b2E3pB212bpB012IQ4XeO4O4i2c2E2pB012ci2d2E1pB012df1f0O2n2001000000121000000pB212`pB212;pB012bpB012`f1f0O2n2001000000121000000S6jpB212`pB212;O1O2i2e2NRpB012eO4pB012`Q19Q2EQ5?Q3FO3S6kQ3UQ3BQ19Q2DQ2_Q34p,5flushO2S6lQ3DO3S6mpB1000Q3EQ3Ap,3inpp,5flushQ6lQ34O4pB1000Q3BQ11Q6ZQ6\Q6mf0Q6ZQ6\Q11Q6[Q4XQ6mf0Q6[Q4XQ4WQ6mQ2EQ2EQ11Q4^Q4aQ4`Q2fQ19Q2Ef3Q3FO3Q4[O2pB1000Q4bf1n2001000000120000000pB012NpB012OS6nQ2EQ2EQ4^pB112NpB112OS6of0Q5>Q2Xf:O3S6pQ2fQ19Q2EQ5>Q3FO3S6qQ4dO2S6rQ2fQ6qQ4dQ6gf0Q6qQ6nQ6of0Q59Q5=f1O3S6sQ2fQ19Q2EQ59Q3FO3S6tQ19Q2EQ5=Q3FO3S6uO2S6vQ2fQ6tQ6uQ6gf0Q6tQ1;Q1;Q11Q4sQ4wQ4vQ2rQ6_O1pB1000Q4xf1n2001000000120000000pB012RpB0124S6wQ1;Q1;Q4spB112RpB1124S6xf0Q1JQ1Gf1O3S6yQ2rQ6ZO1S6zQ4WQ6gf0f?O1O2pB212dpB212;pB012df0O1Q6uQ1;Q1;Q11Q19Q2EQ6`Q3FO3Q1Kf1f2O2S6{pB1000S6|Q1Kf0f1O2Q19Q2EQ6cQ3FO3S6}pB1000Q6}Q1Kf2f3O2pB1000g02_nf1f0O2f1n2001000000120000000pB012RpB0124S6~Q1;Q1;Q6|pB112RpB1124S70Q6eQ1KQ5<Q5;p,5flushO1O2S71Q3pQ3qQ3rQ3uQ3xQ3yQ3zQ3tp-0Q1;Q1;Q41Q3{O1Q43Q3{O1Q44Q1;Q44Q1;Q47Q1;O1f2Q4nO4S72f2Q44Q1;Q44Q1;Q47Q1;O1f2Q44Q1;Q4}f2Q47Q1;O1O4O4S73f2Q47Q1;O1O4O4Q48Q1;O1Q49Q4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4AQ1;Q1NQ1QQ1uO1S74O1O2S75Q4JQ4AQ1;Q2hO2S76O4Q4FO7Q4GQ4<O1Q49Q4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q76Q5aQ75O4Q4FO7Q4GQ4<O1Q4MQ4:Q1;O1Q4;Q4<Q4<Q4=f4O6S77O8O8Q4NQ4PpB212>pB212?pB212@pB012ApB012BpB012Dp-0Q1;Q1;Q6bQ6{f4pB1000pB1000pB112ApB112BpB112DS78f0Q6gQ5;p,5flushO1Q5<f@f5O5S79pB212EpB212FpB212GpB212FpB212HpB212cpB212;pB012cf0O1n200100000021100011000pB212`pB212;pB012`f0O1S7:Q4dQ4SQ4UQ2WQ2EQ4TQ3IQ4eQ6gpB112bf1Q3IQ19Q2EQ2UQ4OO1Q3FO3S7;Q4WQ6gf9f1O1O2pB012bpB012If0O1Q4XQ4gQ1~Q2EQ2UQ3FO1Q2EQ2Ep-0f0Q3wQ6gn0112700020000pB012JQ6hQ3Ff0O6Q6gQ6ipB212;pB012bS7<pB012If0O1n10212712200021012J1012Kf2O1pB2127pB2122pB012bf0O1n200100000021100011000pB212`pB212;O2i2f2R3pB012fi2g2R2pB012gf1f0O2n2001000000121000000pB012;i2h2R1pB012hf1f0O2n2001000000121000000pB012;Q3EQ5eQ34f5f4O3pB012VO4pB012`n0112701020101f0O1pB212`pB2127Q11Q3BQ19Q2DQ1:Q2CQ1>Q1;O1Q2DQ2EQ53Q2UQ2QQ1GQ1GO2O1Q58Q5Bn0100000020001Q2`n2001124000120125122S7=Q3DO3pB1000Q3EQ3Ap,3inpp,5flushQ7=Q34O4pB1000O2eQ2:p,2s0O1f0O6i2i2P0pB012iO4Q11Q31Q11Q35Q11Q3:Q11Q2dQ1:Q2CQ1>Q1;O1Q2DQ2EQ53Q2UQ2QQ5OQ1GO2O1Q58Q2EQ53Q2PQ2PQ2QQ5UQ1GO2Q5=O2Q2XO2Q5@Q5An0100000020000n0100000020001Q2`n2001124000120125122S7>Q37O2Q11Q3=Q19Q2DQ7>Q3?O3pB1000Q3@Q3Ap,3inpp,5flushQ7>Q37O4pB1000O2O2O2O2pB1000Q30Q11Q3BQ19Q2DQ7>Q3DO3pB1000Q3EQ3Ap,3inpp,5flushQ7>Q34O4pB1000O2pB1000O2eQ11Q31Q11Q35Q11Q3:Q11Q2dQ2aQ37O2Q11Q3=Q19Q2DQ2aQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ2aQ37O4pB1000O2O2O2O2pB1000Q30Q11Q3BQ19Q2DQ2aQ3DO3pB1000Q3EQ3Ap,3inpp,5flushQ2aQ34O4pB1000O2pB1000O2ei2j3PP1pB212jQ2\f0O6pB212;i2k2ANpB012kO4O4O4O4O4Q2Yf0O6pB212;i2l2NEpB012lO4O4O4O4Q11Q2nQ3nO2S7?Q3UQ2dQ2cp,2s0O2S7@Q7?Q11Q2nQ3nQ7@f0Q2nQ3nQ11Q1XQ3mQ7@f0Q1XQ3mQ11Q2qQ3lQ7@f0Q2qQ3lQ11Q3WQ3kQ7@f0Q3WQ3kg02`NS7AQ2Rp,2s0O1Q2lO2g02`nS7BQ2mQ2rQ2mO1S7CO2Q7BQ2mQ7CQ7@f0Q2mQ7Ap,5flushQ2>O2Q7BQ2sQ2tO2Q7BQ2sQ2tQ7@f0Q2sQ2uQ11Q2mQ2tQ6gf0Q2mQ2tf0f5O1i2m2C2pB012mi2n2C1pB012nf1f0O2n2001000000120000000pB012;Q2xeQ2xf7f0O1Q3jQ11Q1[Q3iQ7@f0Q1[Q3iQ11Q27Q3hQ7@f0Q27Q3hQ11Q2zQ3gQ7@f0Q2zQ3gQ11Q1mQ3fQ7@f0Q1mQ3fQ11Q3XQ3eQ7@f0Q3XQ3eQ7AQ1ZQ1GO2S7DQ7BQ2{Q2~O2S7EQ7BQ2{Q2~Q7@f0Q2{Q2BQ2DQ2}Q2DQ2epB0126S7Fg02aNS7Gp,2s0Q2]Q2|O3Q2cf4f0O1O6pB012Qf0O1S7HQ2~f3f0O1Q3dQ11Q3^Q3cQ7@f0Q3^Q3cQ7AQ2:p,2s0O1Q1GO2S7IQ7BQ30Q31O2S7JQ7BQ30Q31Q7@f0Q30f3f0O1Q3bQ11Q3`Q3aQ7@f0Q3`Q3aQ5?Q2EQ6IQ6JQ2EQ6JQ7@pB112`S7Kf1Q6LQ6SQ6Tf0Q5>Q2Xf1O3Q6WQ6jpB212`pB212;Q3BQ2BQ2DQ3DQ7Fg02c9S7LQ3Dp,2s0Q34g02deQ34Q34Q3SQ5zQ5TO2O3S7MQ3SQ1;g02fUS7NQ34O1S7OO2S7PQ7GQ34Q2]Q2|O3O6Q2cf5f0O1O6i2o2RKpB212opB012`S7QQ6kQ3BQ11Q6ZQ6\Q6gf0Q6ZQ6\Q11Q6[Q4XQ6gf0Q6[Q4XQ6nQ6oQ6pQ6rQ2fQ6qQ4dQ6gf0Q6qQ6nQ6oQ6sQ6vQ2fQ6tQ6uQ6gf0Q6tQ6wQ6xQ6yQ6zQ4WQ6gf:flO1O2pB212dpB212;pB012df0O1Q6uQ6~Q70Q6eQ71Q3pQ3qQ3rQ3uQ3xQ3yQ3zQ3tp-0Q1;Q1;Q41Q3{O1Q43Q3{O1Q44Q1;Q44Q1;Q47Q1;O1f2Q73O4f2Q72O4Q48Q1;O1Q49Q4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q4AQ1;Q1QQ74O1O2S7RQ4JQ75O4Q4FO7Q4GQ4<O1Q49Q4:Q1;O1Q4;Q4<Q4<Q4=Q4>Q4:Q1;O1Q4;Q4<Q4<Q4=Q4?Q1;Q75Q5aQ7RO4Q4FO7Q4GQ4<O1Q77O8O8Q4NQ4PpB212>pB212?pB212@pB012ApB012BpB012DQ78Q79pB212Ei2p6__sat8pB212pi2q6__sat7pB212qpB212ppB212HpB212cpB212;pB012cf0O1n200100000021100011000pB212`pB212;pB012`f0O1Q4dQ4SQ4UQ2WQ2EQ4TQ3IQ2uQ19Q2DQ2EQ2DQ2PQ2TQ2Uf2O1O2Q2[Q2bn0100000020000Q2wO3pB1000Q2xQ11Q1[Q11Q27Q11Q2zQ11Q1mQ11Q2{Q19Q2DQ2EQ2DQ2PQ2TQ2Uf4O1O2Q2[Q2bn0100000020000Q2}O3pB1000S7SQ2~Q11Q31Q11Q35Q11Q3:Q11Q2dQ2EQ2DQ2PQ2TQ2Uf5O1O2Q2[Q2bn0100000020000Q37O2Q11Q3=Q19Q2DQ2EQ2DQ2PQ2TQ2Uf6O1O2Q2[Q2bn0100000020000S7TQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ7TQ37O4pB1000O2O2O2O2pB1000Q30Q11Q3BQ19Q2DQ7TQ3DO3pB1000Q3EQ3Ap,3inpp,5flushQ7TQ34O4pB1000O2pB1000O2pB1000O2O2O2O2O2pB1000Q7SQ2~Q11Q31Q11Q35Q11Q3:Q11Q2dQ7TQ37O2Q11Q3=Q19Q2DQ2EQ2DQ2PQ2TQ2Uf7O1O2Q2[Q2bn0100000020000S7UQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ7UQ37O4pB1000O2O2O2O2pB1000S7VQ30Q11Q3BQ19Q2DQ7UQ3DO3pB1000Q3EQ3Ap,3inpp,5flushQ7UQ34O4pB1000O2pB1000O2pB1000Q7VQ30Q11Q3BQ19Q2DQ2EQ2DQ2PQ2TQ2Uf8O1O2Q2[Q2bn0100000020000S7WQ3DO3pB1000S7XQ3EQ3Ap,3inpp,5flushQ7WQ34O4pB1000O2pB1000Q7XQ3EQ3Ap,3inpp,5flushQ2EQ2DQ2PQ2TQ2Uf9O1O2Q2[Q2bn0100000020000Q34O4pB1000Q19Q2EQ2Uf9O1Q3FO3Q6gpB112bi2r3RK2pB112ri2s3RK1pB112si2t3PG2pB112ti2u3PG1pB112ui2v3PGOpB112vi2w4EBUFpB112wi2x3POKpB112xi2y4PERRpB112yf1Q3IQ2uQ19Q2DQ2EQ2DQ2PQ2TQ2UQ4OO1O2Q2[Q2bn0100000020000S7YQ2wO3pB1000Q2xQ11Q1[Q11Q27Q11Q2zQ11Q1mQ11Q2{Q19Q2DQ7YQ2}O3pB1000S7ZQ2~Q11Q31Q11Q35Q11Q3:Q11Q2dQ7YQ37O2Q11Q3=Q19Q2DQ7YQ3?O3pB1000Q3@Q3Ap,3inpp,5flushQ7YQ37O4pB1000O2O2O2O2pB1000S7[Q30Q11Q3BQ19Q2DQ7YQ3DO3pB1000S7\Q3EQ3Ap,3inpp,5flushQ7YQ34O4pB1000S7]O2pB1000S7^O2pB1000S7_O2O2O2O2O2pB1000Q7ZQ7_Q7[Q7^Q7\Q7]Q7;Q4WQ6gfAf9O1O2pB012bpB012rpB012spB012tpB012upB012vpB012wpB012xpB012ypB012If0O1Q4XQ2uQ19Q2DQ2EQ2DQ2PQ2TQ2UQ3FO1O2Q2[Q2bn0100000020000S7`Q2wO3pB1000Q2xQ11Q1[Q11Q27Q11Q2zQ11Q1mQ11Q2{Q19Q2DQ7`Q2}O3pB1000S7aQ2~Q11Q31Q11Q35Q11Q3:Q11Q2dQ7`Q37O2Q11Q3=Q19Q2DQ7`Q3?O3pB1000Q3@Q3Ap,3inpp,5flushQ7`Q37O4pB1000O2O2O2O2pB1000S7bQ30Q11Q3BQ19Q2DQ7`Q3DO3pB1000S7cQ3EQ3Ap,3inpp,5flushQ7`Q34O4pB1000S7dO2pB1000S7eO2pB1000S7fO2O2O2O2O2pB1000Q7aQ7fQ7bQ7eQ7cQ7dQ7<pB012rpB012spB012tpB012upB012vpB012wpB012xpB012ypB012If0O1n10212712201021112J1112KS7gfofnfSfRfKfJfCfBf2O9pB2127pB2122pB012bf0O1n200100000021100011000pB212`pB212;pB012fpB012gf1f0O2n2001000000121000000pB012;pB012hf1f0O2n2001000000121000000pB012;Q3EeQ3EQ7LQ2cp,2s0Q34Q7MQ7PQ5KQ2dQ2cQ34O2Q11Q2fQ19Q1;Q5QQ2iO3S7hQ2fQ19Q1;Q5QQ2jO3S7iQ19Q1;Q5QQ2lO3S7jO2O2Q11Q11Q1FQ1GQ5UO2Q1KQ5UQ1VO2O2Q11Q7jQ2rQ19Q1;Q5UQ1GO3S7kO1Q3_pB1000pB1000Q11Q7jQ7kQ67p,3inpp,5flushQ2cQ34O4S7lpB1000pB1000Q11Q7iQ7lpB1000Q7hQ36Q68Q34O1S7mO1Q2CQ11Q19Q1;Q5SQ1MQ1OO1O3Q11Q19Q1;Q1cQ34O1Q1dO3Q11Q11Q1FQ1GQ69Q34O1S7nO2Q1FQ7nQ6:O2O2Q11Q11Q1FQ1GQ6;Q34O1S7oO2Q1FQ7oQ1MQ1OO1O2O2Q11Q11Q1FQ1GQ1hQ34O1S7pO2Q1KQ7pQ1VO2O2Q11Q1FQ1GQ5OO2Q11Q1FQ1zQ5OQ6<O2Q2yO2Q11Q19Q1;Q1kQ34O1Q1lO3Q11Q11Q1FQ1GQ6=Q5TO1S7qO2Q1KQ7qQ6?O2O2Q11Q11Q1FQ1GQ1YQ5TO1S7rO2Q1KQ7rQ1VO2O2Q11Q32Q7mO1Q11Q6AQ11Q6BQ11Q2dQ2cf0O2Q11Q6DQ19Q2DQ2cQ6FO3pB1000Q6CQ67p,3inpp,5flushQ2cf1O4pB1000O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2pB212XpB1000O2O2O2O2O2f4f0O1O3O6S7si2z3NRKpB212zpB012`n0112701020101f0O1pB212`pB2127pB012rpB012sf1f0O2n2111000010121000000pB2120pB012if0O1Q31f4f0O1Q3]Q11Q35Q3\Q7@f0Q35Q3\Q11Q3:Q3[Q7@f0Q3:Q3[Q11Q3YQ3ZQ7@f0Q3YQ3Zg02h8S7tp,2c0Q34p,4HC0wQ5KQ17p,2c0Q34O2S7uQ19Q1?Q1@Q34O1S7vQ1@p,2s0O1O3S7wQ5KQ5LQ5MQ4|p,2s0p,5flushp+02;Q3pQ3qQ3rQ3uQ3xQ3yQ3zQ3tQ50Q52f0p,5flushp+01KO2pB212EpB212ppB212qpB212ppB212HO4O3O3O4Q11Q17p,2c0Q37O2S7xQ11Q19Q1?Q1@Q37O1Q7vO3S7yQ11g02inQ34Q37O2S7zQ11Q19Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1<Q1;O2S7{Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q7{Q20O2Q20O2Q20O2Q20O2Q20O2Q20O2Q20O2Q20O2Q1;O2Q1;O2Q20O2Q20O2Q1;O2Q1;O2Q1;O2O2g02kYS7|Q37O1Q7|Q34O1O3Q11Q35Q11Q5PQ11Q5HQ11Q19Q1;Q5OQ1GO3Q19Q2CQ37Q34O3pB1000Q11Q19Q1;g02mGS7}Q37O1Q7}Q34O1O3Q11Q19Q20g02o7S7~Q37O1Q7~Q34O1O3Q11Q5VQ19Q1;Q1wQ3;O1Q1wQ5TO1O3O2O2O2O2O2O2O2O2S80O2S81O2S82O2S83Q11Q7xQ82Q7@f0Q7xQ82Q11Q7yQ81Q7@f0Q7yQ81Q11Q7zQ80Q7@f0Q7zQ80Q7LQ2cp,2s0Q37g030jQ34Q34Q37Q7Mf1O5g032[Q1;Q7NQ37O1Q7OQ7Og0339Q34O1Q7PO6f>O6i2{3_H1pB012{i2|2O2pB012|f1f0O2n2011000010121000000pB012;pB012[f1f0O2n2011000010121000000pB012;pB012Vf1f0O2n2011000010121000000S84pB2120pB012{i2}3OL2pB012}f1f0O2n2111000010121000000pB012;pB012[f1f0O2n2011000010121000000pB012;pB012Vf1f0O2n2011000010121000000i2~2PGpB212~pB012_f0O1n200112S01021112J1112KpB212SpB012tpB012uf1f0O2n2111000010121000000pB2120pB012kf0O1n200112S01021112J1112KpB212SpB012vpB012wf1f0O2n2111000010121000000pB012;i303_H2pB0130f1f0O2n2011000010121000000pB012;pB012{f1f0O2n2011000010121000000pB012;pB012[f1f0O2n2011000010121000000pB012;pB012Vf1f0O2n2011000010121000000pB2120pB212lpB012Lf0O1Q2tQ2BQ2DQ2wQ7FQ7Gp,2s0Q2NQ25O3Q2cf7Q3UQ2mQ2tf3f0O4O1O6pB012Lf0O1n200112S01021112J1112KpB212SpB012Mf0O1Q7CQ2uQ11Q2mQ2tQ6gf0Q2mQ2tf5f1O1pB012mpB012nf1f0O2n2001000000120000000pB012;Q2xeQ2xf4f0O1Q3jQ11Q1[Q3iQ7@f0Q1[Q3iQ11Q27Q3hQ7@f0Q27Q3hQ11Q2zQ3gQ7@f0Q2zQ3gQ11Q1mQ3fQ7@f0Q1mQ3fQ11Q3XQ3eQ7@f0Q3XQ3eQ7DQ7EQ7BQ2{Q2~Q7@f0Q7HQ2~f3f0O1Q3dQ11Q3^Q3cQ7@f0Q3^Q3cQ7IQ7JQ7BQ30Q31Q7@f0Q30f3f0O1Q3bQ11Q3`Q3aQ7@f0Q3`Q3aQ5?Q2EQ6IQ6JQ2EQ7Kf1Q7QQ6kQ3BQ11Q6ZQ6\Q6gf0Q6ZQ6\Q11Q6[Q4XQ6gf0Q6[Q4XQ6nQ6oQ6pQ6rQ2fQ6qQ4dQ6gf0Q7:Q4dQ4SQ4UQ2WQ2EQ7gflfkfSfRfKfJfCfBf2O9pB2127pB2122pB012bf0O1n200100000021100011000pB212`pB212;pB012fpB012gf1f0O2n2001000000121000000pB012;pB012hf1f0O2n2001000000121000000pB012;Q3EeQ3EQ7spB212zpB012`n0112701020101f0O1pB212`pB2127pB012rpB012sf1f0O2n2111000010121000000pB2120pB012if0O1Q31f4f0O1Q3]Q11Q35Q3\Q7@f0Q35Q3\Q11Q3:Q3[Q7@f0Q3:Q3[Q11Q3YQ3ZQ7@f0Q3YQ3ZQ7tp,2c0Q34p,4HC0wQ5KQ7uQ7wQ5KQ5LQ5MQ4|p,2s0p,5flushp+028Q3pQ3qQ3rQ3uQ3xQ3yQ3zQ3tQ50Q52f0p,5flushp+01HO2pB212EpB212FpB212GpB212FpB212HO4O3O3O4Q83Q84pB2120pB012{pB012}f1f0O2n2111000010121000000pB012;pB012[f1f0O2n2011000010121000000pB012;pB012Vf1f0O2n2011000010121000000pB212~pB012_f0O1n200112S01021112J1112KpB212SpB012tpB012uf1f0O2n2111000010121000000pB2120pB012kf0O1n200112S01021112J1112KpB212SpB012vpB012wf1f0O2n2111000010121000000pB012;pB0130f1f0O2n2011000010121000000pB012;pB012{f1f0O2n2011000010121000000pB012;pB012[f1f0O2n2011000010121000000pB012;pB012Vf1f0O2n2011000010121000000pB2120pB212li312N6pB0131f0O1n200112S01021112J1112KpB212SpB012xpB012yf1f0O2n2111000010121000000pB012;pB012{f1f0O2n2011000010121000000pB012;pB012[f1f0O2n2011000010121000000pB012;pB012Vf1f0O2n2111000010121000000f0O4i324RESTpB2132Q2Lf0O6pB212;Q15g034np,2s0p,5flushO2O6Q11Q2dQ15p,2s0O2Q11Q2nQ11Q1XQ11Q2qQ11Q2uQ19Q2DQ15Q2wO3pB1000Q2xQ11Q1[Q11Q27Q11Q2zQ11Q1mQ11Q2{Q19Q2DQ15Q2}O3pB1000Q2~Q11Q31Q11Q35Q11Q3:Q11Q2dQ15Q37O2Q11Q3=Q19Q2DQ15Q3?O3pB1000Q3@Q3Ap,3inpp,5flushQ15Q37O4pB1000O2O2O2O2pB1000Q30Q11Q3BQ19Q2DQ15Q3DO3pB1000Q3EQ3Ap,3inpp,5flushQ15Q34O4pB1000O2pB1000O2pB1000O2O2O2O2O2pB1000O2O2O2O2O2eQ16ei333Pd3pB2133pB0133i343Pd2pB0134f1f0O2n2001000000121000000pB012;i353Pd1pB0135f1f0O2n2001000000121000000pB212;i363RLFpB2136i372N2pB2137pB2137pB2137i382N1pB2138pB2128i393LBSpB0139i3:2WSpB013:f1f0O2n2001000000121000000pB012;i3;3RSSpB013;f1f0O2n2011000000121000000pB012;i3<3RLApB013<f1f0O2n2011000000121000000pB012;i3=2WBpB013=f1f0O2n2011000000121000000pB012;i3>3HSZpB013>f1f0O2n2011000000121000000pB012;i3?3TIEpB013?f1f0O2n2011000000121000000pB012;i3@3RAOpB013@f1f0O2n2011000000121000000pB012;i3A3RAIpB013Af1f0O2n2011000000121000000pB2120i3B1VpB013Bi3C2XXpB013Ci3D1DpB013Df1f0O2n2001000000121000000pB012;f1f0O2n2001000000121000000pB212;i3E1KpB013Ei3F1HpB013Ff1f0O2n2001000000121000000pB212;i3G1PpB013Gi3H2HSpB013Hf1f0O2n2001000000121000000pB213Fi3I2PPpB013Io").
Qed.

  Theorem patg3_core : P2g3 s0 -> P2g3 (fst (deflate_core s0 flush)).
  Proof.
    intros PP0. pose proof PP0 as [HS0 P0]. pose proof Hfl5c as Hfl.
    unfold deflate_core.
    destruct (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)); [cbn [fst]; exact PP0|].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply P2g3_err; exact PP0|].
    destruct (cs_avail_out (ds_strm s0) =? 0); [apply P2g3_err; exact PP0|].
    cbv zeta.
    pose proof (P2g3_slf s0 flush PP0 ltac:(lia)) as PP1.
    assert (Pd1 : ds_pending (set_last_flush s0 flush) = ds_pending s0) by reflexivity.
    revert PP1 Pd1. generalize (set_last_flush s0 flush). intros s1 PP1 Pd1.
    match goal with |- P2g3 (fst (let '(s, r) := ?head in _)) => destruct head as [s2 r2] eqn:Ehead end.
    assert (H2 : P2g3 s2 /\ (r2 = None -> ds_pending s2 = 0)).
    { destruct (negb (ds_pending s1 =? 0)) eqn:Ep.
      - destruct (P2g3_fp s1 PP1) as [PPf Hor].
        destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending s1))) 0) as [Ea|Ea]; inversion Ehead; subst s2 r2.
        + split; [apply P2g3_slf; [exact PPf | lia] | intros HH; discriminate HH].
        + split; [exact PPf | intros _; destruct Hor as [X0|X0]; [exact X0 | contradiction]].
      - destruct ((cs_avail_in (ds_strm s1) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)).
        + unfold err_return in Ehead. inversion Ehead; subst s2 r2. split; [exact (P2g3_err s1 Z_BUF_ERROR PP1) | intros HH; discriminate HH].
        + inversion Ehead; subst s2 r2. split; [exact PP1|]. intros _. destruct (Z.eqb_spec (ds_pending s1) 0); [assumption | discriminate Ep]. }
    clear Ehead. destruct H2 as [PP2 Hp2].
    destruct r2 as [rc|]; [cbn [fst]; exact PP2|]. specialize (Hp2 eq_refl).
    destruct ((ds_status s2 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s2) =? 0)) eqn:Efa; [apply P2g3_err; exact PP2|].
    pose proof PP2 as [HS2 P2'].
    assert (E4 : ((ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0)) = false).
    { destruct (Z.eqb_spec (ds_status s2) INIT_STATE) as [E|E]; [| reflexivity].
      destruct (pg2_wrap _ P2') as [W|[_ F]]; [rewrite W; reflexivity | rewrite E in F; discriminate F]. }
    rewrite E4.
    rewrite deflate_zlib_header_eq.
    match goal with |- P2g3 (fst (let '(s, r) := ?head in _)) => destruct head as [s5 r5] eqn:Ehead end.
    assert (H5 : P2g3 s5 /\ (r5 = None -> ds_pending s5 = 0 /\ cs_avail_in (ds_strm s5) = cs_avail_in (ds_strm s2)
                                        /\ (ds_status s5 = FINISH_STATE -> ds_status s2 = FINISH_STATE))).
    { destruct (Z.eqb_spec (ds_status s2) INIT_STATE) as [E|E].
      - destruct (hdr_zlib c0 s0 HC0 Hs0 D0 s2 HS2 Hp2 E) as (_ & HSz & Stz & Horz & Aiz & _).
        assert (Pz : PATG2 (flush_pending (zhdr_st s2))).
        { apply (PATG2_CF _ _ (CF_flush_pending (zhdr_st s2))). destruct (PF_zhdr_pre s2) as (t & Et & Pt). rewrite Et.
          apply PATG2_busy; [exact (PATG2_PF _ _ Pt P2')|].
          pose proof (PF_fields _ _ Pt) as (_ & _ & (Est & _) & _). rewrite Est. exact E. }
        cbv zeta in Ehead. destruct (negb (ds_pending (flush_pending (zhdr_st s2)) =? 0)) eqn:Ep; inversion Ehead; subst s5 r5.
        + split; [apply P2g3_slf; [exact (conj HSz Pz) | lia] | intros HH; discriminate HH].
        + split; [exact (conj HSz Pz)|]. intros _. rewrite Aiz, Stz.
          split; [destruct (Z.eqb_spec (ds_pending (flush_pending (zhdr_st s2))) 0); [assumption | discriminate Ep]|].
          split; [reflexivity | unfold BUSY_STATE, FINISH_STATE; intros; lia].
      - inversion Ehead; subst s5 r5. split; [exact PP2|]. intros _. split; [exact Hp2|]. split; [reflexivity | intros X; exact X]. }
    clear Ehead. destruct H5 as [PP5 Hr5].
    destruct r5 as [rc|]; [cbn [fst]; exact PP5|]. destruct (Hr5 eq_refl) as (Hp5 & Ai5 & Fin5).
    assert (E6 : (ds_status s5 =? GZIP_STATE) = false).
    { destruct (pg2_st _ (proj2 PP5)) as [E|[E|E]]; rewrite E; reflexivity. }
    rewrite E6.
    assert (Hfin5 : ds_status s5 = FINISH_STATE -> cs_avail_in (ds_strm s5) = 0).
    { intros E. rewrite Ai5. pose proof (Fin5 E) as E2. rewrite E2 in Efa. cbn in Efa.
      destruct (Z.eqb_spec (cs_avail_in (ds_strm s2)) 0); [assumption | discriminate Efa]. }
    destruct (P2g3_blocks s5 PP5 Hp5 Hfin5) as [PP7 Hr7]. cbv zeta in PP7, Hr7.
    destruct (deflate_blocks s5 flush) as [s7 r7]. cbn [fst snd] in PP7, Hr7.
    destruct r7 as [rc|]; [cbn [fst]; exact PP7|]. destruct (Hr7 eq_refl) as [Hp7 Hfin7].
    destruct (negb (flush =? Z_FINISH)) eqn:Ef; [cbn [fst]; exact PP7|].
    assert (Hf : flush = Z_FINISH) by (destruct (Z.eqb_spec flush Z_FINISH); [assumption | discriminate Ef]).
    destruct (Z.leb_spec (ds_wrap s7) 0) as [Hw|Hw]; [cbn [fst]; exact PP7|].

    destruct PP7 as [HS7 P7].
    pose proof (proj2 (finish_stage c0 s0 HC0 Hs0 D0 s7 flush HS7 Hp7 Hfl Hfin7) Hf Hw) as HT.
    revert HT. rewrite deflate_trailer_eq. cbv zeta.
    assert (Pt : PATG2 (flush_pending (trailer_st s7))) by (apply (PATG2_CF _ _ (CF_flush_pending (trailer_st s7))); exact (PATG2_PF _ _ (PF_trailer s7) P7)).
    assert (St : ds_status (flush_pending (trailer_st s7)) = FINISH_STATE).
    { pose proof (PF_fields _ _ (PF_flush_pending (trailer_st s7))) as (_ & _ & (E1 & _) & _).
      pose proof (PF_fields _ _ (PF_trailer s7)) as (_ & _ & (E2 & _) & _). rewrite E1, E2. exact (Hfin7 Hf). }
    assert (Wt : ds_wrap (flush_pending (trailer_st s7)) = 1).
    { destruct (pg2_wrap _ Pt) as [W|[W _]]; [exact W|].
      pose proof (PF_fields _ _ (PF_flush_pending (trailer_st s7))) as (_ & (_ & _ & _ & _ & _ & _ & _ & E1) & _).
      pose proof (PF_fields _ _ (PF_trailer s7)) as (_ & (_ & _ & _ & _ & _ & _ & _ & E2) & _). rewrite E1, E2 in W. lia. }
    revert Pt St Wt. generalize (flush_pending (trailer_st s7)). intros s8 Pt St Wt.
    rewrite Wt. change (0 <? 1) with true. cbv iota. change (Z.opp 1) with (-1). cbn [fst]. intros HT.
    split; [exact HT | exact (PATG2_wrapneg s8 Pt St)].
  Qed.
End PathProofG3.

Section Api3.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HDD : DD ds.
  Hypothesis Hzc : dcall_wf zc.
  Hypothesis P : PATG2 ds.
  Hypothesis HWS : ds_w_size ds = 32768.
  Hypothesis HHS : ds_hash_size ds = 32768.
  Hypothesis HLBS : ds_lit_bufsize ds = 16384.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK \/ flush = Z_FULL_FLUSH.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let c0 := cstrm_of_call zc.
  Let d0 := set_strm ds c0.

  Lemma api3_HC0 : C0OK' c0. Proof. exact (C0OK'_of_call zc Hzc). Qed.
  Lemma api3_DC0 : DC c0 d0. Proof. split; [apply DD_set_strm; exact HDD | subst d0 c0; apply SV_entry; exact Hzc]. Qed.
  Lemma api3_P2g : P2g3 c0 d0 d0. Proof. split; [split; [exact api3_DC0| reflexivity]| exact (PATG2_set_strm ds c0 P)]. Qed.

  Theorem defl_pathg3_intro : defl_pathg3 (zc_input zc) flush (deflate_core d0 flush) d0.
  Proof.
    destruct Hzc as (_ & _ & _ & HB).
    apply (defl_pathg3_ok (zc_input zc) flush c0 d0 api3_HC0 eq_refl (proj1 (proj1 api3_DC0)) HFL).
    - exact HAO. - reflexivity. - exact HIL. - exact HB. - exact HWS. - exact HHS. - exact HLBS. - exact api3_P2g.
  Qed.

  Theorem deflate_core_P2g3 : PATG2 (fst (deflate_core d0 flush)) /\ RefDeflSafeI4.ST c0 d0 (fst (deflate_core d0 flush)).
  Proof.
    destruct Hzc as (_ & _ & _ & HB).
    destruct (patg3_core (zc_input zc) flush c0 d0 api3_HC0 eq_refl (proj1 (proj1 api3_DC0)) HFL HAO eq_refl HIL HB HWS HHS HLBS api3_P2g) as [A B].
    split; [exact B| exact A].
  Qed.
End Api3.

