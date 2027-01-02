(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the shared stream postcondition. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; the faster step tactics of
   asan_agrees_alloc_forced_only/Lib/WalkMem.v are loaded. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Private Dictionary.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Framework Require Spatial.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.FP.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd
  asan_agrees_alloc_forced_only.P.Startup_glue asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Zlib_iface Z_dview Zp_drep Zp_dkit Zp_zrd Zp_defl_iface Zp_slow_model Zp_slow_kit Zp_tr_kit Zp_fw_model Zp_fw_kit Zgp_fw_model Zp_ukit Zgp_defl_iface Zg_adler32_iface Zgp_dend2 Zd_zrd Zd_h_iface Zd_sdkit Zd_sdpre Zd_sdfill Zd_sdloop Zd_sdexit Zd_sdmodel Zd_sdouter.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface ZChkAdl DeflateState DeflateLz Deflate DeflateSafe FillWinModel LmatchModel RefDeflateRel RefDeflSafeG RefDeflSafeI1 RefDeflSafeW RefDeflSafeLW0 RefDeflSafeI5 RefDeflateDictM.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZApiInst ZApiInstD
  ZTaint ZTaintDD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel DeflPatD AdlerModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import HarnessSmall.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZSetDictFrameD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma le4_sx32 : forall w : word, le4 (sx32 w) = le4 w.
Proof.
  intros w. symmetry. unfold sx32. apply le4_wz_mod. rewrite <- (Z_to_bv_bv_unsigned w) at 1. rewrite Z_to_bv_unsigned.
  pose proof (bv_unsigned_in_range 64 w) as R. unfold bv_modulus in R.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div]. cbn in R.
  change (2 ^ 32) with 4294967296 in *. change (4294967296 / 2) with 2147483648.
  rewrite (Z.mod_small (bv_unsigned w) 18446744073709551616) by lia.
  Z.div_mod_to_equations. lia.
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
#[local] Transparent the_zapiD.

Lemma dd_setdict_eq : @dd_setdict the_zapiD = zdd_setdict. Proof using. reflexivity. Qed.

Theorem deflateSetDictionary_proofD : forall R : zreps,
  U.Zlib_iface.zr_d R = zr_dD -> adler32_stmt -> fill_window_stmtg -> deflateSetDictionary_stmtD R.
Proof using.
  intros R RD AD32 HFW. unfold deflateSetDictionary_stmtD. intros until B.
  intros PUB ZR WRX DBY DRG D0 D63 DLEN TIN0 TIN63 DLO SEPB ZLS SIF STK ACL GT LOSP SP16 SPB B63 MI -> -> ->.
  rewrite RD in ZR.
  destruct (zr_dD_facts _ _ _ _ ZR) as (L & sa & b & ELB & ES & DQ & DR & PT & DC & ZO & DDsa & REACH & DWF & PT' & ECL & Ews & Ehs & Elb & LVnz).
  destruct DQ as [ZQ ST]. destruct ZQ as (p3 & resv & ZQ). pose proof (st_lay _ _ _ _ ST) as LAY. subst S. subst LBz.
  destruct b as [[[[b1 b2] b3] b4] b5].
  pose proof (st_A _ _ _ _ ST) as GA0. destruct GA0 as (h1 & h2 & h3 & h4 & h5 & GA).
  assert (WR1 : ds_wrap sa = 1) by (rewrite (DREL_cleanD sa ds ds_wrap DR ltac:(reflexivity)); exact WRX).
  pose proof (dx_insh _ (proj2 DDsa)) as HIH. pose proof (dx_hw _ (proj2 DDsa)) as HHW.
  assert (HBS : 0 <= ds_strstart sa - ds_block_start sa < 2 ^ 40).
  { pose proof (dx_nsym _ (proj2 DDsa)) as N1. pose proof (dx_ma _ (proj2 DDsa)) as N2. pose proof (lo_lb _ (st_lay _ _ _ _ ST)) as N3.
    assert (DM : dmode sa <> 0) by (unfold dmode; rewrite (proj2 (Z.eqb_neq (ds_level sa) 0) LVnz); repeat (destruct (_ =? _) || destruct (_ <=? _)); lia).
    pose proof (dx_ext _ (proj2 DDsa) DM) as N4. rewrite Elb in N1. lia. }
  unfold dsd_tin, dsd_tout in PUB, TIN0, TIN63.
  lay_open LAY. pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct SIF as (SUP & SB & S8). unfold ZS_SIZEOF in SB. unfold Z_DEFLATE_STACK in LOSP. unfold GLOBALS_TOP in GT.
  pose proof DC as DC'. unfold dlay_ceil in DC'. destruct DC' as (Cs & Cw & Cp & Ch & Cb).
  pose proof (zlength_nonneg dict) as DL0.

  assert (SEPA : apart DD (zlength dict) (dl_As L) DS_SIZE /\ apart DD (zlength dict) (dl_Aw L) (DS_WIN L) /\ apart DD (zlength dict) (dl_Ap L) (2 * DS_NPREV L)
                 /\ apart DD (zlength dict) (dl_Ah L) (2 * DS_NHEAD L) /\ apart DD (zlength dict) (dl_Ab L) (DS_PEND L)).
  { unfold zd_blocks in SEPB. unfold apart.
    pose proof (SEPB (b1, dl_As L, 5968) ltac:(cbn; tauto)) as X1. pose proof (SEPB (b2, dl_Aw L, 2 * dl_ws L) ltac:(cbn; tauto)) as X2.
    pose proof (SEPB (b3, dl_Ap L, 2 * dl_ws L) ltac:(cbn; tauto)) as X3. pose proof (SEPB (b4, dl_Ah L, 2 * dl_hs L) ltac:(cbn; tauto)) as X4.
    pose proof (SEPB (b5, dl_Ab L, dl_lb L * 4) ltac:(cbn; tauto)) as X5. cbn [blk_addr blk_size fst snd] in X1, X2, X3, X4, X5. lia. }
  assert (BEL : dlay_below L lo (bv_unsigned sp + -80)) by (unfold dlay_below; lia).
  eapply (sd_entry ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L sa (dz_z ds) DD dict ni ai no ao p1 p2 p3 resv h1 h2 h3 h4 h5 lo
            LAY DWF PT WR1 D0 D63 ltac:(lia) STK ltac:(unfold Z_DEFLATE_STACK; lia) ltac:(lia) ltac:(lia) SUP MI PUB ZQ GA).
  -
    unfold KERR. intros BAD fj v5 v6 v7 v8 v9 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v28 v29 v30 v31 m0 MU0 WM0 MI0 STK0 FR0.
    eapply (sd_epi F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fj lo ltac:(lia) ltac:(lia) ltac:(unfold Z_DEFLATE_STACK; lia));
      [exact FR0| exact STK0| exact MI0|].
    intros STK'.

    pose proof (zr_dD_setdict sa ds dict DR PT WRX ZO DRG DLEN) as SDF. cbv zeta in SDF.
    rewrite (sd_model_bad sa (dz_z ds) dict WR1 (zr_dD_check sa PT) BAD) in SDF. cbn [fst snd] in SDF.
    unfold deflateSetDictionary_postD.
    cbv beta iota delta [Dictionary.install Spatial.holds Private.direct Private.shadow]. rewrite RD. rewrite dd_setdict_eq.
    destruct (zdd_setdict ds dict) as [x' rc1]. cbv beta iota. destruct SDF as (DR' & EZ' & ERC & PTf & ZO').
    unfold zret_of_cs in EZ', ERC. cbn [zr_strm zr_rc] in EZ', ERC. subst rc1.
    assert (EZ : dz_z x' = dz_z ds).
    { rewrite <- EZ'. unfold sd_cs0, zstrm_of_cs, cstrm_of_call, zc_none. destruct (dz_z ds); reflexivity. }
    unfold sd_ret. do 15 eexists. exists m0, p1, p2.
    split; [reflexivity|].
    split. { unfold ZS_SIZEOF, zd_blocks. cbn [map app blk_addr blk_size fst snd].
             eapply munch_weaken; [| exact MU0]. unfold sub_fp. cbn [outside]. intros ox Hox. clear - Hox. tauto. }
    split; [exact WM0|]. split; [exact MI0|]. split; [exact STK'|].
    split; [unfold wint, Z_STREAM_ERROR; apply bv_eq; vm_compute; reflexivity|].
    assert (AGS : agree_on (dl_S L) (dl_S L + 112) m m0).
    { eapply (agree_on_munch _ m m0); [exact MU0| exact WM0| lia| lia|]. cbn [disjoint_from]. lia. }
    split.
    { unfold dsd_tin, dsd_tout. rewrite EZ. eapply rw_cells_agree; [exact PUB|]. eapply agree_on_sub; [exact AGS| lia| cbn; lia]. }
    apply (zr_dD_intro m0 L (set_strm sa (sd_cs0 (dz_z ds))) (b1, b2, b3, b4, b5) x'); [| exact DR'| exact PTf| exact DC| exact ZO'].
    split.
    + exists p3, resv. rewrite EZ. eapply rw_cells_agree; [exact ZQ|]. eapply agree_on_sub; [exact AGS| lia| cbn; lia].
    + apply DST_strm. eapply DST_agree; [exact ST|].
      eapply (ag_blocks_munch _ m m0 L LAY MU0 WM0); cbn [disjoint_from]; lia.
  -
    unfold KOK. intros fj v14 v15 v16 v17 m0 ST42 LA0 MU0 WM0 MI0 STK0 FR0.
    assert (AGS : agree_on (dl_S L) (dl_S L + 112) m m0).
    { eapply (agree_on_munch _ m m0); [exact MU0| exact WM0| lia| lia|]. cbn [disjoint_from]. lia. }
    pose proof (ag_blocks_munch _ m m0 L LAY MU0 WM0) as AGB. cbn [disjoint_from] in AGB.
    specialize (AGB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). destruct AGB as (AGs & AGw & AGp & AGh & AGb).
    assert (PUB0 : rw_cells usegs m0 (dl_S L) (zs_pub ni ai (zs_total_in (dz_z ds)) no ao (zs_total_out (dz_z ds)) p1 p2)).
    { eapply rw_cells_agree; [exact PUB|]. eapply agree_on_sub; [exact AGS| lia| cbn; lia]. }
    assert (ZQ0 : rw_cells usegs m0 (dl_S L + 48) (zs_priv_cells L (zs_msg (dz_z ds)) (zs_data_type (dz_z ds)) (zs_adler (dz_z ds)) p3 resv)).
    { eapply rw_cells_agree; [exact ZQ|]. eapply agree_on_sub; [exact AGS| lia| cbn; lia]. }
    assert (GA0 : rw_cells usegs m0 (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5)).
    { eapply rw_cells_agree; [exact GA|]. eapply agree_on_sub; [exact AGs| lia| cbn; lia]. }
    assert (DBY0 : bytes_at usegs m0 DD (to_bytes dict)).
    { eapply bytes_at_agree; [exact DBY|]. rewrite to_bytes_length'. change (Z.of_nat (length dict)) with (zlength dict).
      eapply (agree_on_munch _ m m0); [exact MU0| exact WM0| lia| lia|]. cbn [disjoint_from]. lia. }
    assert (ST0 : DST m0 L sa) by (eapply DST_agree; [exact ST| split; [exact AGs| split; [exact AGw| split; [exact AGp| split; [exact AGh| exact AGb]]]]]).
    eapply (sd_prep ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L sa (dz_z ds) DD dict ni ai no ao p1 p2 p3 resv h1 h2 h3 h4 h5 lo
              LAY DWF WR1 D0 ltac:(lia) ltac:(unfold Z_DEFLATE_STACK; lia) ltac:(lia) ltac:(lia) SUP AD32 m0 fj ZO DBY0 DLO MI0 STK0 FR0 PUB0 ZQ0 GA0).

    unfold KFILL. intros v5 v6 v7 v11 v12 v13 w14 w15 w16 w17 v28 v29 v30 v31 m1 MU1 WM1 MI1 STK1 FR1 PUB1 ZQ1 GA1.
    pose proof (lo_sw _ LAY) as Xsw. pose proof (lo_sp _ LAY) as Xsp. pose proof (lo_sh _ LAY) as Xsh. pose proof (lo_sb _ LAY) as Xsb. unfold apart in Xsw, Xsp, Xsh, Xsb.
    destruct (sd_agrees _ m0 m1 L LAY MU1 WM1 ltac:(cbn [disjoint_from]; lia) ltac:(cbn [disjoint_from]; lia) ltac:(cbn [disjoint_from]; lia)
                ltac:(cbn [disjoint_from]; lia) ltac:(cbn [disjoint_from]; lia)) as (QGs & QGw & QGp & QGh & QGb).
    assert (ST1 : DST m1 L (set_wrap sa 0)) by (exact (DST_newA m0 m1 L sa 0 ST0 QGs QGw QGp QGh QGb ltac:(do 5 eexists; exact GA1))).
    assert (MU01 : munch ([(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_Ab L, dl_Ab L + dl_lb L * 4); (dl_Ah L, dl_Ah L + 2 * dl_hs L);
                          (dl_Ap L, dl_Ap L + 2 * dl_ws L); (dl_Aw L, dl_Aw L + 2 * dl_ws L); (dl_As L, dl_As L + 5968)]) m m1).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU0]| eapply munch_weaken; [| exact MU1]]; unfold sub_fp; cbn [outside]; intros ox Hox; clear - Hox LOSP; lia. }
    assert (WM01 : wmono usegs m m1) by (eapply wmono_trans; [exact WM0| exact WM1]).
    pose proof SEPA as SEPA'. unfold apart in SEPA'. destruct SEPA' as (SA1 & SA2 & SA3 & SA4 & SA5).
    assert (DBY1 : bytes_at usegs m1 DD (to_bytes dict)).
    { eapply bytes_at_agree; [exact DBY|]. rewrite to_bytes_length'. change (Z.of_nat (length dict)) with (zlength dict).
      eapply (agree_on_munch _ m m1); [exact MU01| exact WM01| lia| lia|]. cbn [disjoint_from]. lia. }
    clear MU0 WM0 MU1 WM1 MI0 STK0 FR0 PUB0 ZQ0 GA0 DBY0 ST0 QGs QGw QGp QGh QGb AGS AGs AGw AGp AGh AGb.
    eapply evt_mono.
    { eapply (sd_body ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L sa (dz_z ds) DD dict ni no ao (sx32 (wz ai)) fj lo
                HFW LAY DWF Ews Ehs LA0 HIH HHW HBS ZO DRG D0 DLEN DLO SEPA BEL SUP ltac:(unfold Z_DEFLATE_STACK; lia) SP16 ltac:(lia) m1 DBY1);
        [exact MI1| exact STK1| exact FR1| exact PUB1| exact ZQ1| exact ST1]. }
    cbv beta. intros ms' (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & -> & MU' & WM' & MI' & STK' & ST' & FW' & (q1 & q2 & q3 & q4 & ZS')).

    pose proof (zr_dD_setdict sa ds dict DR PT WRX ZO DRG DLEN) as SDF. cbv zeta in SDF.
    rewrite (sd_model_run sa (dz_z ds) dict DWF WR1 ST42 LA0 DLEN) in SDF.
    rewrite sd_fin_finP, sd_fin_rc in SDF. cbn [fst snd] in SDF.
    unfold deflateSetDictionary_postD.
    cbv beta iota delta [Dictionary.install Spatial.holds Private.direct Private.shadow]. rewrite RD. rewrite dd_setdict_eq.
    destruct (zdd_setdict ds dict) as [x' rc1]. cbv beta iota. destruct SDF as (DR' & EZ' & ERC & PTf & ZO').
    unfold zret_of_cs in EZ', ERC. cbn [zr_strm zr_rc] in EZ', ERC. subst rc1.
    destruct (sd_model_strm sa (dz_z ds) DD dict WR1 ZO DRG D0) as (Mo & Mao & Mto & Mmsg & Mdt & Mad & Min).
    destruct (sd_model_strmW L sa (dz_z ds) DD no lo ao dict DWF Ews Ehs WR1 LA0 HIH HHW ZO DRG DLEN D0) as (Wo & Wao & Wto & Wmsg & Wdt & Wad & Wti).
    pose proof (sd_model_oa L sa (dz_z ds) DD no lo ao dict DWF Ews Ehs WR1 LA0 HIH HHW ZO DRG DLEN D0) as WOA.
    rewrite WOA in ST'.
    assert (EZ : dz_z x' = ZIface.mkZS (cs_total_in (ds_strm (sd_Tm sa (dz_z ds) dict))) (zs_total_out (dz_z ds)) (adler32_z_spec (zs_adler (dz_z ds)) DD (to_bytes dict))
                                      (zs_data_type (dz_z ds)) (zs_msg (dz_z ds))).
    { rewrite <- EZ'. unfold zstrm_of_cs, sd_rest. dsred. rewrite Mto, Mad, Mdt, Mmsg. reflexivity. }

    unfold sd_zsX in ZS'. rewrite Wo, Wao, Wto, Wmsg, Wdt, Wad, Wti, outj_cell in ZS'.
    assert (ZSf : rw_cells usegs m' (dl_S L) (zs_pub ni ai (cs_total_in (ds_strm (sd_Tm sa (dz_z ds) dict))) no ao (zs_total_out (dz_z ds)) q1 q2
                                            ++ zs_priv_cells L (zs_msg (dz_z ds)) (zs_data_type (dz_z ds)) (adler32_z_spec (zs_adler (dz_z ds)) DD (to_bytes dict)) q3 q4)).
    { unfold zs_pub, zs_priv_cells. cbn [app]. unfold zs_priv_cells in ZS'. close_cells ZS'; apply le4_sx32. }
    apply (proj1 (Startup_glue.rw_cells_app usegs m' (dl_S L) _ _)) in ZSf. destruct ZSf as [PUBf ZQf].
    lazymatch type of ZQf with rw_cells _ _ (_ + Z.of_nat ?n) _ => replace (Z.of_nat n) with 48 in ZQf by reflexivity end.
    unfold sd_ret. do 15 eexists. exists m', q1, q2.
    split; [reflexivity|].
    split. { unfold ZS_SIZEOF, zd_blocks. cbn [map app blk_addr blk_size fst snd].
             eapply munch_trans; [exact MU01|]. eapply munch_weaken; [| exact MU']. unfold sub_fp. cbn [outside]. intros ox Hox. clear - Hox. tauto. }
    split; [eapply wmono_trans; [exact WM01| exact WM']|]. split; [exact MI'|]. split; [exact STK'|].
    split; [unfold wint, Z_OK; apply bv_eq; vm_compute; reflexivity|].
    split; [unfold dsd_tin, dsd_tout; rewrite EZ; cbn [zs_total_in zs_total_out]; exact PUBf|].
    apply (zr_dD_intro m' L (set_strm (sd_finP (sd_Tm sa (dz_z ds) dict)) (sd_rest (sd_saved sa (dz_z ds) dict) (ds_strm (sd_Tm sa (dz_z ds) dict))))
             (b1, b2, b3, b4, b5) x'); [| exact DR'| exact PTf| exact DC| exact ZO'].
    split.
    + exists q3, q4. rewrite EZ. cbn [zs_msg zs_data_type zs_adler]. exact ZQf.
    + apply DST_strm. apply DST_oa_back with (o := outj no lo) (a := ao). rewrite <- sd_finP_oa. exact ST'.
Qed.

End WithCeiling0.
