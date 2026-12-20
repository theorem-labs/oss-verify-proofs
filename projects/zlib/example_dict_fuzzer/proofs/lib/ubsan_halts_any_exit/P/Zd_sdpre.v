(* reloc-zl14c bd25e130341481494e9500c827061b6d *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import FP.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Target Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd Layout Zlib_iface Z_kit Z_dview Zp_drep Zp_dkit Zp_zrd Zp_defl_iface Zp_slow_kit Zgp_defl_iface Zg_adler32_iface Zgp_dend2 Zd_zrd Zd_h_iface Zd_sdkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz Deflate DeflateSafe FillWinModel RefDeflateRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import ZApiInst ZApiInstD ZTaint ZTaintDD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel DeflPatD AdlerModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac kill_br K := exfalso; zify_cond K; rewrite ?unsigned_lit, ?signed_wz, ?bv_swrap32_id in K by lia;
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite ?Z.land_ones in K by lia; change (Z.ones 64) with 18446744073709551615 in K); lia.
Ltac br_taken := first [ if_true | let K := fresh "K" in if_cases K; [ clear K | kill_br K ] ].
Ltac br_fall := first [ if_false | let K := fresh "K" in if_cases K; [ kill_br K | clear K ] ].

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Section ENTRY.

  Variables (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (L : dlay) (sa : deflate_state) (z : zstrm) (DD : Z) (dict : list Z) (ni ai no ao : Z) (p1 p2 p3 : list byte) (resv : word)
            (h1 h2 h3 h4 h5 : list byte) (lo : Z).
  Notation usp := (bv_unsigned sp).
  Notation len := (zlength dict).
  Hypothesis LAY : dlay_ok L.
  Hypothesis DWF : dwf sa.
  Hypothesis PT : PAT3 sa.
  Hypothesis WR1 : ds_wrap sa = 1.
  Hypothesis D0 : 0 < DD.
  Hypothesis D63 : DD + len < 2^63.
  Hypothesis DLEN : 0 <= len < 256.
  Hypothesis STK : stk psegs m lo usp.
  Hypothesis LOSP : lo <= usp - Z_DEFLATE_STACK.
  Hypothesis SP63 : usp < 2^63.
  Hypothesis BELs : dl_As L + DS_SIZE <= lo.
  Hypothesis SUP : usp <= dl_S L.
  Hypothesis MI : mem_inv psegs m.
  Hypothesis PUB : rw_cells psegs m (dl_S L) (zs_pub ni ai (zs_total_in z) no ao (zs_total_out z) p1 p2).
  Hypothesis ZQ : rw_cells psegs m (dl_S L + 48) (zs_priv_cells L (zs_msg z) (zs_data_type z) (zs_adler z) p3 resv).
  Hypothesis GA : rw_cells psegs m (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5).

  Definition KERR (Q : machine_state -> Prop) : Prop :=
    ds_status sa <> INIT_STATE \/ ds_lookahead sa <> 0 ->
    forall (v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v28 v29 v30 v31 : word) (m0 : mem),
      munch [(lo, usp)] m m0 -> wmono psegs m m0 -> mem_inv psegs m0 -> stk psegs m0 lo (usp + -64) ->
      rw_cells psegs m0 (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      evt psegs Q (MS (mkR ra (wz (usp + -64)) gp tp v5 v6 v7 v8 v9 v10 v11 v12 (wz (-2)) v14 v15 v16 v17 v18 v19 v20 v21
                        s6 s7 s8 s9 s10 s11 v28 v29 v30 v31) F (wz 0x16864) fc None m0 (seg_rom psegs)).

  Definition KOK (Q : machine_state -> Prop) : Prop :=
    forall (v14 v15 v16 v17 : word) (m0 : mem),
      ds_status sa = INIT_STATE -> ds_lookahead sa = 0 ->
      munch [(lo, usp)] m m0 -> wmono psegs m m0 -> mem_inv psegs m0 -> stk psegs m0 lo (usp + -64) ->
      rw_cells psegs m0 (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      evt psegs Q (MS (mkR ra (wz (usp + -64)) gp tp t0 t1 t2 (wz (dl_As L)) s1 (wz (dl_S L)) (wz DD) (wz len) (wz (-2)) v14 v15 v16 v17
                        s2 (wz 1) (wz (dl_As L + 5932)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x168e8) fc None m0 (seg_rom psegs)).

  Lemma sd_entry : forall (Q : machine_state -> Prop) (a3 a4 a5 a6 a7 : word),
    KERR Q -> KOK Q ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz DD) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (wz ZD_DSETDICT) fc None m (seg_rom psegs)).
  Proof using GA ZQ PUB MI SUP BELs SP63 LOSP STK DLEN D63 D0 WR1 PT DWF LAY h5 h4 h3 h2 h1 resv p3 p2 p1 ao no ai ni z.
    intros Q a3 a4 a5 a6 a7 KE KO. unfold KERR in KE. unfold KOK, INIT_STATE in KO.
    pose proof (lo_S _ LAY) as BKS0. pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs. pose proof (dlay_ranges3 _ LAY) as (Rws & Rhs & Rlb).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold Z_DEFLATE_STACK in LOSP.
    assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
    assert (EUD : bv_unsigned (wz DD) = DD) by (apply unsigned_lit; lia).
    pose proof (df_status _ DWF) as CHK. pose proof (df_look _ DWF) as Rla. pose proof (df_sl _ DWF) as Rsl. pose proof (df_wsize _ DWF) as Ewsz. pose proof (df_wbits _ DWF) as Rwb. pose proof (df_strstart _ DWF) as Rss.
    assert (Rla31 : 0 <= ds_lookahead sa < 2^31).
    { split; [lia|]. assert (P2 : 2 ^ ds_w_bits sa <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2 ^ 15) with 32768 in P2. lia. }
    unfold zs_pub in PUB. unfold zs_priv_cells, Z_ZCALLOC, Z_ZCFREE in ZQ. unfold dsA_cells in GA. rewrite WR1 in GA.
    pose proof (munch_refl [(lo, usp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold ZD_DSETDICT.

    zstep. zstep. br_fall. zstep. zstep. if_false. zstep. zstep. if_false.

    carve_frame 64%nat STK.
    do 9 zstep.

    zstep. zstep. br_fall. zstep. zstep. br_taken.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      let bs := eval vm_compute in (option.default [] (image_bytes psegs 0x106e8 8)) in
      assert (MASK : ro_cells psegs mm 0x106e8 [CB (length bs) bs])
        by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
    cbn [length] in MASK.
    destruct (p3_st _ PT) as [E|[E|E]]; unfold INIT_STATE, BUSY_STATE, FINISH_STATE in E; rewrite E in GA; rewrite ?E in KO.
    -
      zstep. zstep. zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_false. zstep.
      zstep. br_fall.
      zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. if_false.
      zstep. zstep. if_false.
      zstep. rewrite ?sx32_wz by lia. zstep. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
      +
        eapply (KE ltac:(right; lia)); [exact MU| exact WM| eassumption| exact STK| exact FR].
      + replace (wz (ds_lookahead sa)) with (wz 0) by (f_equal; lia).
        eapply (KO _ _ _ _ _ eq_refl ltac:(lia)); [exact MU| exact WM| eassumption| exact STK| exact FR].
    -
      zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. if_false.
      zstep. br_fall.
      zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. if_false.
      zstep. zstep. if_true.
      eapply (KE ltac:(left; unfold INIT_STATE; lia)); [exact MU| exact WM| eassumption| exact STK| exact FR].
    -
      zstep. zstep. zstep. zstep. if_true. zstep. zstep. if_true.
      zstep. br_fall.
      zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. if_false.
      zstep. zstep. if_true.
      eapply (KE ltac:(left; unfold INIT_STATE; lia)); [exact MU| exact WM| eassumption| exact STK| exact FR].
  Qed.

  Hypothesis ADLER32 : adler32_stmt.
  Variables (m0 : mem).
  Hypothesis ZOK : zstrm_okP z.
  Hypothesis DBY0 : bytes_at psegs m0 DD (to_bytes dict).
  Hypothesis DLO : DD + len <= lo.
  Hypothesis MI0 : mem_inv psegs m0.
  Hypothesis STK0 : stk psegs m0 lo (usp + -64).
  Hypothesis FR0 : rw_cells psegs m0 (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Hypothesis PUB0 : rw_cells psegs m0 (dl_S L) (zs_pub ni ai (zs_total_in z) no ao (zs_total_out z) p1 p2).
  Hypothesis ZQ0 : rw_cells psegs m0 (dl_S L + 48) (zs_priv_cells L (zs_msg z) (zs_data_type z) (zs_adler z) p3 resv).
  Hypothesis GA0 : rw_cells psegs m0 (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5).

  Notation adler' := (adler32_z_spec (zs_adler z) DD (to_bytes dict)).

  Definition KFILL (Q : machine_state -> Prop) : Prop :=
    forall (v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word) (m1 : mem),
      munch [(lo, usp + -64); (dl_S L, dl_S L + 12); (dl_S L + 96, dl_S L + 104); (dl_As L + 48, dl_As L + 52)] m0 m1 -> wmono psegs m0 m1 -> mem_inv psegs m1 ->
      stk psegs m1 lo (usp + -64) ->
      rw_cells psegs m1 (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      rw_cells psegs m1 (dl_S L) (zs_pub DD len (zs_total_in z) no ao (zs_total_out z) p1 p2) ->
      rw_cells psegs m1 (dl_S L + 48) (zs_priv_cells L (zs_msg z) (zs_data_type z) adler' p3 resv) ->
      rw_cells psegs m1 (dl_As L) (dsA_cells L (set_wrap sa 0) h1 h2 h3 h4 h5) ->
      evt psegs Q (MS (mkR (wz 0x16974) (wz (usp + -64)) gp tp v5 v6 v7 (wz (dl_As L)) (sx32 (wz ai)) (wz (dl_As L)) v11 v12 v13 v14 v15 v16 v17
                        (wz ni) (wz 1) (wz (dl_As L + 5932)) (wz (dl_S L)) s6 s7 s8 s9 s10 s11 v28 v29 v30 v31) F (wz Z_FILL_WINDOW) fc None m1 (seg_rom psegs)).

  Lemma sd_prep : forall (Q : machine_state -> Prop) (v14 v15 v16 v17 : word),
    KFILL Q ->
    evt psegs Q (MS (mkR ra (wz (usp + -64)) gp tp t0 t1 t2 (wz (dl_As L)) s1 (wz (dl_S L)) (wz DD) (wz len) (wz (-2)) v14 v15 v16 v17
                      s2 (wz 1) (wz (dl_As L + 5932)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x168e8) fc None m0 (seg_rom psegs)).
  Proof using GA0 ZQ0 PUB0 FR0 STK0 MI0 DLO DBY0 ZOK ADLER32 SUP BELs SP63 LOSP DLEN D0 WR1 DWF LAY.
    intros Q v14 v15 v16 v17 KF. unfold KFILL in KF.
    pose proof (lo_S _ LAY) as BKS0. pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs. pose proof (dlay_ranges3 _ LAY) as (Rws & Rhs & Rlb).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold Z_DEFLATE_STACK in LOSP.
    assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
    assert (EUD : bv_unsigned (wz DD) = DD) by (apply unsigned_lit; lia).
    assert (E64 : bv_unsigned (wz (usp + -64)) = usp + -64) by (apply unsigned_lit; lia).
    pose proof (df_wsize _ DWF) as Ewsz. pose proof (df_wbits _ DWF) as Rwb.
    assert (Rwsz : 512 <= ds_w_size sa <= 32768).
    { rewrite Ewsz. split; [change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia| change 32768 with (2 ^ 15); apply Z.pow_le_mono_r; lia]. }
    destruct ZOK as (Rti & Rto & Rad & Rdt).
    assert (LDB : length (to_bytes dict) = length dict) by (unfold to_bytes; apply length_map).
    unfold zs_pub in PUB0. unfold zs_priv_cells, Z_ZCALLOC, Z_ZCFREE in ZQ0. unfold dsA_cells in GA0. rewrite WR1 in GA0.
    unfold zs_pub, zs_priv_cells, Z_ZCALLOC, Z_ZCFREE, dsA_cells in KF. cbn [ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzhead ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
         ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available
         ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match
         ds_pending_out ds_gzindex set_wrap] in KF.
    pose proof (munch_refl [(lo, usp + -64); (dl_S L, dl_S L + 12); (dl_S L + 96, dl_S L + 104); (dl_As L + 48, dl_As L + 52)] m0) as MU. pose proof (wmono_refl psegs m0) as WM.

    zstep. zstep. zstep. zstep. zstep. zstep.
    unfold zlength in *. rewrite <- LDB.
    call (ADLER32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (zs_adler z) DD lo (to_bytes dict));
      [lia| lia| lia| lia| exact DBY0| assumption| rewrite E64; exact STK0| rewrite E64; lia| rewrite E64; lia| left; lia|].
    rewrite !LDB. name_mem mA. rename POST into STKA. rewrite E64 in STKA.

    zstep. zstep. zstep. zstep.
    zstep. zstep.
    zstep. rewrite ?sx32_wz by lia.
    zstep. zstep. br_taken.

    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply KF; [exact MU| exact WM| eassumption| eassumption| exact FR0| exact PUB0| exact ZQ0| exact GA0].
  Qed.
End ENTRY.
End WithCeiling0.
