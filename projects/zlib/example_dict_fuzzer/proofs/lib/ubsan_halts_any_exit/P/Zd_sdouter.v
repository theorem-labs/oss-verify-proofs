(* reloc-zl14c 1266e881506fd941f6c133922ff955f2 *)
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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd Layout Startup_glue Zlib_iface Z_kit Z_dview Zp_drep Zp_dkit Zp_zrd Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.P Require Import Zp_slow_kit Zp_tr_kit Zp_fw_model Zp_fw_kit Zgp_fw_model Zgp_defl_iface Zg_adler32_iface Zgp_dend2 Zd_zrd Zd_h_iface Zd_sdkit Zd_sdfill Zd_sdloop Zd_sdexit Zd_sdmodel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz Deflate DeflateSafe FillWinModel LmatchModel RefDeflateRel RefDeflSafeW RefDeflSafeLW0 RefDeflSafeI5 RefDeflateDictM.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import ZApiInst ZApiInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import AdlerModel ZSetDictFrameD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma le4_zx32 : forall w : word, le4 w = le4 (zx32 w).
Proof.
  intros w. unfold zx32. apply le4_wz_mod. change (2 ^ 32) with 4294967296. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Ltac name_memv id := lazymatch goal with |- evt _ _ (?f ?mm) => is_var mm; rename mm into id end.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section MAIN.

  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
  Variables (L : dlay) (sa : deflate_state) (z : zstrm) (DD : Z) (dict : list Z) (ni no ao : Z) (wai : word) (lo : Z) (fj : list byte).
  Notation usp := (bv_unsigned sp).
  Notation len := (zlength dict).
  Notation adler' := (adler32_z_spec (zs_adler z) DD (to_bytes dict)).
  Notation L' := (dl_iop L DD lo).
  Notation d0 := (sd_d0 sa dict no lo ao z adler').

  Notation WB := [(lo, usp); (dl_S L, dl_S L + 112); (dl_Ab L, dl_Ab L + dl_lb L * 4); (dl_Ah L, dl_Ah L + 2 * dl_hs L);
                  (dl_Ap L, dl_Ap L + 2 * dl_ws L); (dl_Aw L, dl_Aw L + 2 * dl_ws L); (dl_As L, dl_As L + 5968)].
  Hypothesis HFW : fill_window_stmtg.
  Hypothesis LAY : dlay_ok L.
  Hypothesis DWF : dwf sa.
  Hypothesis Ews : ds_w_size sa = dl_ws L.
  Hypothesis Ehs : ds_hash_size sa = dl_hs L.
  Hypothesis LA0 : ds_lookahead sa = 0.
  Hypothesis HIH : 0 <= ds_ins_h sa < 65536.
  Hypothesis HHW : ds_high_water sa <= ds_window_size sa.
  Hypothesis ZOK : zstrm_okP z.
  Hypothesis DRG : Forall (fun c => 0 <= c < 256) dict.
  Hypothesis D0 : 0 < DD.
  Hypothesis DLEN : len < 256.
  Hypothesis DLO : DD + len <= lo.
  Hypothesis SEPA : apart DD len (dl_As L) DS_SIZE /\ apart DD len (dl_Aw L) (DS_WIN L) /\ apart DD len (dl_Ap L) (2 * DS_NPREV L)
                    /\ apart DD len (dl_Ah L) (2 * DS_NHEAD L) /\ apart DD len (dl_Ab L) (DS_PEND L).
  Hypothesis BEL : dlay_below L lo (usp + -64).
  Hypothesis SUP : usp <= dl_S L.
  Hypothesis LOSP : lo <= usp - Z_DEFLATE_STACK.
  Hypothesis SP16 : usp mod 16 = 0.
  Hypothesis SP63 : usp < 2^63.

  Variable m1 : mem.
  Hypothesis DBY1 : bytes_at psegs m1 DD (to_bytes dict).

  Notation sd_Tw := (sd_TwM sa z DD no lo ao dict).

  Definition sd_zsX (c : cstrm) (p1 p2 p3 : list byte) (resv : word) : list cell :=
    C8 (wz ni) :: C4 wai :: CB 4 p1 :: C8 (wz (cs_total_in c)) :: C8 (wz (lo + Z.of_nat (length (cs_out_rev c))))
    :: C4 (wz (cs_avail_out c)) :: CB 4 p2 :: C8 (wz (cs_total_out c)) :: zs_priv_cells L (cs_msg c) (cs_data_type c) (cs_adler c) p3 resv.

  Definition sd_body_post (T : deflate_state) : machine_state -> Prop :=
    fun ms' => exists y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 m',
      ms' = sd_ret F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) y5 y6 y7 y11 y12 (wz 0) y14 y15 y16 y17 y28 y29 y30 y31 m'
      /\ munch WB m1 m'
      /\ wmono psegs m1 m' /\ mem_inv psegs m' /\ stk psegs m' lo usp
      /\ DST m' L (sd_finP T)
      /\ fw_wf (dl_ws L) (dl_hs L) T
      /\ (exists p1 p2 p3 resv, rw_cells psegs m' (dl_S L) (sd_zsX (ds_strm T) p1 p2 p3 resv)).

  Lemma sd_finish : forall (T : deflate_state) (mA : mem) (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31 : word),
    fw_wf (dl_ws L) (dl_hs L) T ->
    dzs mA L' (ds_strm T) -> DST mA L T ->
    rw_cells psegs mA (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegs mA lo (usp + -64) -> mem_inv psegs mA ->
    munch WB m1 mA -> wmono psegs m1 mA ->
    evt psegs (sd_body_post T)
      (MS (mkR y1 (wz (usp + -64)) gp tp y5 y6 y7 (wz (dl_As L)) wai (wz (ds_lookahead T)) y11 y12 y13 y14 y15 y16 y17
               (wz ni) (wz 1) (wz (dl_As L + 5932)) (wz (dl_S L)) y22 s7 s8 s9 s10 s11 y28 y29 y30 y31) F (wz ZSD_EXIT) fc None mA (seg_rom psegs)).
  Proof using SP63 LOSP SUP BEL HIH LAY sa.
    intros until y31. intros FW ZS ST FR STK MI MU WM.
    lay_open LAY. pose proof BEL as BEL'. below_open BEL'. pose proof LOSP as LOSP'. unfold Z_DEFLATE_STACK in LOSP'.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    destruct ZS as (q1 & q2 & q3 & q4 & ZS). unfold zs_call_cells, zs_priv_cells, dl_iop in ZS. cbn [dl_S dl_As dl_NI dl_NO app] in ZS.
    pose proof ST as ST'. open_DST ST'. clear LAY0. open_A GA. open_D GD.
    pose proof (munch_refl [(dl_S L, dl_S L + 12); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] mA) as MUx.
    pose proof (wmono_refl psegs mA) as WMx.
    clear ST.
    eapply evt_cut.
    { eapply (sd_exit L F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo LAY SP63 ltac:(lia) ltac:(lia) SUP ltac:(lia)
                hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 _ (wz ni) wai T y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31 _ _ mA
                FW FR STK MI GA GD ZS).
      apply le4_zx32. }
    clear GA GD ZS FR STK MI. post_call psegs mA.
    rename PC into STK'. rename PC0 into GA'. rename PC1 into GD'. rename POST into ZS'. name_memv m'.
    tr_groups MUx WMx.
    apply evt_done. unfold sd_body_post. do 13 eexists. exists m'.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK'|].
    split.
    { change (sd_finX T) with (sd_finP T) in GA', GD'.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA'| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; exact GD'
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY].
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
      constructor; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13]. }
    split; [exact FW|].
    exists q1, q2, q3, q4. unfold sd_zsX, zs_priv_cells. exact ZS'.
  Qed.

  Lemma sd_call_frame :
    lo <= (usp + -64) - Z_FILLWIN_STACKG /\ (usp + -64) mod 16 = 0 /\ dlay_below L' lo (usp + -64) /\ dio_sep L' len 0 lo.
  Proof using SP16 LOSP BEL SEPA DLO D0 HIH LAY sa.
    lay_open LAY. pose proof BEL as BEL'. below_open BEL'. pose proof LOSP as LOSP'. unfold Z_DEFLATE_STACK in LOSP'.
    pose proof (zlength_nonneg dict) as DL0.
    split; [unfold Z_FILLWIN_STACKG; lia|].
    split; [replace (usp + -64) with (usp - 64) by lia; rewrite <- Zminus_mod_idemp_l, SP16; reflexivity|].
    split; [unfold dlay_below, dl_iop; cbn [dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_S dl_ws dl_hs dl_lb]; unfold dlay_below in BEL; exact BEL|].
    exact (sd_dio_sep L DD len lo (usp + -64) LAY BEL D0 DL0 DLO SEPA).
  Qed.

  Lemma sd_din : forall mA, munch WB m1 mA -> wmono psegs m1 mA -> din mA L' dict.
  Proof using DBY1 SP16 LOSP SUP BEL SEPA DLO D0 HIH LAY sa.
    intros mA MU WM. lay_open LAY. pose proof BEL as BEL'. below_open BEL'. pose proof LOSP as LOSP'. unfold Z_DEFLATE_STACK in LOSP'.
    pose proof (zlength_nonneg dict) as DL0. pose proof SEPA as SEPA'. unfold apart in SEPA'. destruct SEPA' as (SA1 & SA2 & SA3 & SA4 & SA5).
    unfold din, dl_iop. cbn [dl_NI]. rewrite zb8_to_bytes.
    eapply bytes_at_agree; [exact DBY1|]. rewrite to_bytes_length'. change (Z.of_nat (length dict)) with len.
    eapply (agree_on_munch _ m1 mA); [exact MU| exact WM| lia| lia|]. cbn [disjoint_from]. lia.
  Qed.

  Lemma sd_after2 : forall (X3 : deflate_state) (mA : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    fw_wf (dl_ws L) (dl_hs L) X3 -> ds_lookahead X3 = 2 ->
    DREP mA L' X3 ->
    rw_cells psegs mA (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegs mA lo (usp + -64) -> mem_inv psegs mA ->
    munch WB m1 mA -> wmono psegs m1 mA ->
    evt psegs (sd_body_post X3)
      (MS (mkR (wz 0x16a0c) (wz (usp + -64)) gp tp y5 y6 y7 (wz (dl_As L)) wai y10 y11 y12 y13 y14 y15 y16 y17
               (wz ni) (wz 1) (wz (dl_As L + 5932)) (wz (dl_S L)) (wz 2) s7 s8 s9 s10 s11 y28 y29 y30 y31) F (wz 0x16a0c) fc None mA (seg_rom psegs)).
  Proof using SP63 LOSP SUP BEL HIH LAY sa.
    intros until y31. intros FW3 ELK3 DREP FR STK MI MU WM.
    lay_open LAY. pose proof BEL as BEL'. below_open BEL'. pose proof LOSP as LOSP'. unfold Z_DEFLATE_STACK in LOSP'.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs.
    destruct DREP as [ZS ST]. apply DST_iop_back in ST. pose proof ST as ST'. open_DST ST'. clear LAY0. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MU0. pose proof (wmono_refl psegs mA) as WM0.
    zs. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia; [exfalso; lia|].
    clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS MU0 WM0 K4.
    eapply sd_finish; [exact FW3| exact ZS| exact ST| exact FR| exact STK| exact MI| exact MU| exact WM].
  Qed.

  Lemma sd_after1 : forall (X1 : deflate_state) (mA : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    fw_wf (dl_ws L) (dl_hs L) X1 -> ds_lookahead X1 = len -> cs_avail_in (ds_strm X1) = 0 -> ds_wrap X1 = 0 ->
    cs_input (ds_strm X1) = arr_of_list dict -> 0 <= ds_ins_h X1 < 65536 ->
    DREP mA L' X1 ->
    rw_cells psegs mA (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegs mA lo (usp + -64) -> mem_inv psegs mA ->
    munch WB m1 mA -> wmono psegs m1 mA ->
    evt psegs (sd_body_post (if 3 <=? len then fill_window (sd_trip X1) else X1))
      (MS (mkR (wz 0x16974) (wz (usp + -64)) gp tp y5 y6 y7 (wz (dl_As L)) wai y10 y11 y12 y13 y14 y15 y16 y17
               (wz ni) (wz 1) (wz (dl_As L + 5932)) (wz (dl_S L)) s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) F (wz 0x16974) fc None mA (seg_rom psegs)).
  Proof using DBY1 SP63 SP16 LOSP SUP BEL SEPA DLO DLEN D0 DRG HIH LAY HFW sa.
    intros until y31. intros FW1 ELK1 EAI1 EW1 ECI1 IH1 DREP FR STK MI MU WM.
    lay_open LAY. pose proof BEL as BEL'. below_open BEL'. pose proof LOSP as LOSP'. unfold Z_DEFLATE_STACK in LOSP'.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs. pose proof (lo_S _ LAY) as BKS0.
    assert (E64 : bv_unsigned (wz (usp + -64)) = usp + -64) by (apply unsigned_lit; lia).
    pose proof (zlength_nonneg dict) as DL0.
    destruct sd_call_frame as (CF1 & CF2 & CF3 & CF4).
    destruct DREP as [ZS ST]. apply DST_iop_back in ST. pose proof ST as ST'. open_DST ST'. clear LAY0. open_A GA.
    pose proof FW1 as FW1'. destruct FW1' as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr Wad1 Wad2 Wwb Wpb Whb Wib].

    zs. zs. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
    -
      rewrite (proj2 (Z.leb_gt 3 len) ltac:(lia)).
      clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS K3.
      eapply sd_finish; [exact FW1| exact ZS| exact ST| exact FR| exact STK| exact MI| exact MU| exact WM].
    -
      rewrite (proj2 (Z.leb_le 3 len) ltac:(lia)).
      destruct (sd_trip_factsW L X1 FW1 ltac:(lia) EAI1 EW1) as (FW2 & ELK2 & ES2 & EW2 & FW3 & ELK3 & EAI3).
      pose proof (sd_trip_run X1 ltac:(lia)) as ETR. rewrite ELK1 in ETR.
      destruct ZS as (q1 & q2 & q3 & q4 & ZS). unfold zs_call_cells, zs_priv_cells, dl_iop in ZS. cbn [dl_S dl_As dl_NI dl_NO app] in ZS.

      zs. zs. zs. zs. zs. zs. zs. zs. zs.
      zs. zs.

      open_win Gwin. open_u16 Gprev. open_u16 Ghead.
      pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * dl_ws L); (dl_Ah L, dl_Ah L + 2 * dl_hs L)] mA) as MUf.
      pose proof (wmono_refl psegs mA) as WMf.
      lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
        eapply evt_cut; [ eapply (sd_inner L F fc hA1 hA2 hA3 hA4 hA5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ds_lookahead X1 + ds_strstart X1 + -2) LAY ltac:(lia)
                                   (Z.to_nat (len - 2)) X1 (ds_strstart X1))
                        | clear GA Gwin Gprev Ghead; post_call segs mm ] end.
      + lia.
      + lia.
      + exact FW1.
      + lia.
      + exact GA.
      + exact Gwin.
      + exact Gprev.
      + exact Ghead.
      + assumption.
      +
        name_mem m3. rename PC into GA3. rename PC0 into W3. rename PC1 into P3. rename POST into H3.
        destruct (sdi_run_shape (Z.to_nat (len - 2)) X1 (ds_strstart X1)) as (pv & hd & ih & ES & Lp & Lh).
        rewrite ES in GA3, W3, P3, H3, ETR |- *.
        unfold dsA_cells in GA3. dsred in GA3. dsred in W3. dsred in P3. dsred in H3. dsred.
        pose proof (av16_zlength pv (dl_ws L) ltac:(lia)) as L16p. pose proof (av16_zlength hd (dl_hs L) ltac:(lia)) as L16h.
        zs. zs. zs. zstep.
        name_mem m4. tr_groups MUf WMf. clear MUf WMf.

        zh_drop_defs.
        eapply evt_cut.
        { eapply (HFW (dl_iop L DD lo) (sd_trip X1) dict 0 lo);
          [ rewrite ETR; split;
            [ exists q1, q2, q3, q4; unfold zs_call_cells, zs_priv_cells, dl_iop; cbn [dl_S dl_As dl_NI dl_NO app]; dsred; close_cells ZS
            | apply DST_iop; constructor;
              [ do 5 eexists; unfold dsA_cells; dsred; close_cells GA3| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
              | unfold dwin; dsred; exact W3| unfold dprev, u16arr; dsred; exact P3| unfold dhead, u16arr; dsred; exact H3| exact Gpend
              | destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]; constructor; dsred;
                [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| rewrite Lp; exact l11| rewrite Lh; exact l12| exact l13]
              | exact LAY ] ]
          | exact (sd_din _ MU WM)
          | split; [rewrite ES2; exact ECI1| exact DRG]
          | assumption
          | rewrite E64; exact STK
          | rewrite E64; exact CF1
          | rewrite E64; exact CF2
          | rewrite E64; exact CF3
          | exact CF4
          | exact FW2
          | rewrite EW2; lia
          | rewrite ES2, EAI1; lia
          | reflexivity ]. }
        cbv beta. intros ms'' POST.
        destruct POST as (w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m5 & -> & MU5 & WM5 & MI5 & STK5 & DREP5 & DIN5).
        rewrite E64 in MU5, STK5. unfold dl_iop in MU5. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_ws dl_hs] in MU5. clear DIN5.
        replace (ret_pc (wz 0x16a0c)) with (wz 0x16a0c) by (apply bv_eq; vm_compute; reflexivity).
        assert (FR5 : rw_cells psegs m5 (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { eapply rw_cells_agree; [exact FR|].
          lazymatch goal with |- agree_on _ (_ + Z.of_nat ?n) _ _ => replace (Z.of_nat n) with 64 by reflexivity end.
          eapply (agree_on_munch _ m4 m5); [exact MU5| exact WM5| lia| lia|]. cbn [disjoint_from]. lia. }
        assert (MU' : munch WB m1 m5).
        { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU5]. unfold sub_fp. cbn [outside]. intros ox Hox. lia. }
        assert (WM' : wmono psegs m1 m5) by (eapply wmono_trans; [exact WM| exact WM5]).
        clear GA3 W3 P3 H3 ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gpend LENS FR STK MU WM MU5 WM5.
        eapply sd_after2; [exact FW3| exact ELK3| exact DREP5| exact FR5| exact STK5| exact MI5| exact MU'| exact WM'].
  Qed.

  Lemma sd_body : forall (v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word) (p1 p2 p3 : list byte) (resv : word),
    mem_inv psegs m1 -> stk psegs m1 lo (usp + -64) ->
    rw_cells psegs m1 (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegs m1 (dl_S L) (zs_pub DD len (zs_total_in z) no ao (zs_total_out z) p1 p2) ->
    rw_cells psegs m1 (dl_S L + 48) (zs_priv_cells L (zs_msg z) (zs_data_type z) adler' p3 resv) ->
    DST m1 L (set_wrap sa 0) ->
    evt psegs (sd_body_post sd_Tw)
       (MS (mkR (wz 0x16974) (wz (usp + -64)) gp tp v5 v6 v7 (wz (dl_As L)) wai (wz (dl_As L)) v11 v12 v13 v14 v15 v16 v17
                 (wz ni) (wz 1) (wz (dl_As L + 5932)) (wz (dl_S L)) s6 s7 s8 s9 s10 s11 v28 v29 v30 v31) F (wz Z_FILL_WINDOW) fc None m1 (seg_rom psegs)).
  Proof using DBY1 SP63 SP16 LOSP SUP BEL SEPA DLO DLEN D0 DRG ZOK HHW HIH LA0 Ehs Ews DWF LAY HFW.
    intros until resv. intros MI1 STK1 FR1 PUB1 ZQ1 ST1.
    pose proof (lo_S _ LAY) as BKS0. pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs. lay_open LAY.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof LOSP as LOSP'. unfold Z_DEFLATE_STACK in LOSP'. pose proof BEL as BEL'. below_open BEL'.
    assert (E64 : bv_unsigned (wz (usp + -64)) = usp + -64) by (apply unsigned_lit; lia).
    pose proof (zlength_nonneg dict) as DL0.
    destruct sd_call_frame as (CF1 & CF2 & CF3 & CF4).
    destruct (sd_d0_misc sa z DD no lo ao dict DRG) as (W0 & AI0 & LK0 & TIE0).
    pose proof (sd_walk_facts L sa z DD no lo ao dict DWF Ews Ehs LA0 HIH HHW ZOK DRG DLEN D0) as WF. cbv zeta in WF.
    destruct WF as (FW0 & FW1 & ELK1 & EAI1 & EW1 & ECI1 & IH1).
    pose proof (munch_refl WB m1) as MU. pose proof (wmono_refl psegs m1) as WM.

    eapply evt_cut.
    { eapply (HFW (dl_iop L DD lo) (sd_d0 sa dict no lo ao z (adler32_z_spec (zs_adler z) DD (to_bytes dict))) dict 0 lo);
      [ eapply sd_drep1; [exact ST1| exact PUB1| exact ZQ1]
      | exact (sd_din m1 MU WM)
      | exact TIE0
      | exact MI1
      | rewrite E64; exact STK1
      | rewrite E64; exact CF1
      | rewrite E64; exact CF2
      | rewrite E64; exact CF3
      | exact CF4
      | exact FW0
      | rewrite W0; lia
      | rewrite AI0; lia
      | reflexivity ]. }
    cbv beta. intros ms' POST.
    destruct POST as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & DREP2 & DIN2).
    rewrite E64 in MU2, STK2. unfold dl_iop in MU2. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_ws dl_hs] in MU2. clear DIN2.
    replace (ret_pc (wz 0x16974)) with (wz 0x16974) by (apply bv_eq; vm_compute; reflexivity).

    assert (FR2 : rw_cells psegs m2 (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply rw_cells_agree; [exact FR1|].
      lazymatch goal with |- agree_on _ (_ + Z.of_nat ?n) _ _ => replace (Z.of_nat n) with 64 by reflexivity end.
      eapply (agree_on_munch _ m1 m2); [exact MU2| exact WM2| lia| lia|]. cbn [disjoint_from]. lia. }
    assert (MU' : munch WB m1 m2).
    { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp. cbn [outside]. intros ox Hox. lia. }
    assert (WM' : wmono psegs m1 m2) by (eapply wmono_trans; [exact WM| exact WM2]).
    clear FR1 PUB1 ZQ1 STK1 MI1 ST1 MU WM MU2 WM2.
    unfold sd_TwM.
    eapply sd_after1; [exact FW1| exact ELK1| exact EAI1| exact EW1| exact ECI1| exact IH1| exact DREP2| exact FR2| exact STK2| exact MI2| exact MU'| exact WM'].
  Qed.
End MAIN.
End WithCeiling0.
