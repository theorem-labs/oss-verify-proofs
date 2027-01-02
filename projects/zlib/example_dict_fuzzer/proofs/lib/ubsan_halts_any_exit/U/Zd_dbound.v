(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: adapted for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12. Share the deflateBound calculation. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; the faster step tactics of
   asan_agrees_alloc_forced_only/Lib/WalkMem.v are loaded; a comment that says nothing about the proof is taken
   out. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Framework Require DeflateLength.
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
  asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Zlib_iface Z_dview Zp_drep Zp_dkit Zp_zrd Zp_ukit Zgp_dend2 Zd_zrd Zd_h_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe RefDeflateRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZApiInst ZApiInstD
  ZTaint ZTaintDD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel DeflPatD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Lemma shr_bound : forall n k, 0 <= n -> 0 <= k -> 0 <= Z.shiftr n k <= n.
Proof.
  intros n k Hn Hk. rewrite Z.shiftr_div_pow2 by lia. assert (P : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|]. rewrite <- (Z.div_1_r n) at 2. apply Z.div_le_compat_l; lia.
Qed.
Lemma deflateStateCheck_status : forall s s', ds_status s = ds_status s' -> deflateStateCheck s = deflateStateCheck s'.
Proof. intros s s' E. unfold deflateStateCheck. rewrite E. reflexivity. Qed.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Definition wraplen_of (wrap ss : Z) : Z :=
  if Z.abs wrap =? 0 then 0 else if Z.abs wrap =? 1 then 6 + (if negb (ss =? 0) then 4 else 0) else 18.
Ltac kill_br K := exfalso; zify_cond K; rewrite ?unsigned_lit, ?signed_wz, ?bv_swrap32_id in K by lia;
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite ?Z.land_ones in K by lia; change (Z.ones 64) with 18446744073709551615 in K); lia.
Ltac br_taken := first [ if_true | let K := fresh "K" in if_cases K; [ clear K | kill_br K ] ].
Ltac br_fall := first [ if_false | let K := fresh "K" in if_cases K; [ kill_br K | clear K ] ].
Ltac sat_zero_ltb := repeat match goal with
  | |- context [Z.b2z (Z.ltb ?x ?y)] =>
      let H := fresh "HL" in
      assert (H : Z.ltb x y = false) by (apply Z.ltb_ge; lia); rewrite H
  end.
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
#[local] Transparent the_zapiD.
Theorem deflateBound_proofD : forall R : zreps, U.Zlib_iface.zr_d R = zr_dD -> deflateBound_stmtD R.
Proof.
  intros R RD. unfold deflateBound_stmtD. intros until n. intros ZR HS0 HS Hn MI -> ->.
  rewrite RD in ZR.
  destruct (zr_dD_facts _ _ _ _ ZR) as (L & sa & b & ELB & ES & DQ & DR & PT & DC & ZO & DDsa & REACH & DWF & PT' & ECL & Ews & Ehs & Elb & LVnz).
  pose proof (DREL_cleanD sa ds ds_status DR ltac:(reflexivity)) as Est.
  pose proof (DREL_cleanD sa ds ds_wrap DR ltac:(reflexivity)) as Ewr.
  pose proof (DREL_cleanD sa ds ds_strstart DR ltac:(reflexivity)) as Ess.
  pose proof (DREL_cleanD sa ds ds_w_bits DR ltac:(reflexivity)) as Ewb.
  pose proof (DREL_cleanD sa ds ds_hash_bits DR ltac:(reflexivity)) as Ehb.
  pose proof (DREL_cleanD sa ds ds_level DR ltac:(reflexivity)) as Elv.
  pose proof (df_status _ DWF) as CHK. pose proof (df_wbits _ DWF) as Rwb. pose proof (df_hbits _ DWF) as Rhb. pose proof (df_level _ DWF) as Rlv.
  pose proof (df_strstart _ DWF) as Rss. pose proof (df_look _ DWF) as Rla. pose proof (df_sl _ DWF) as Rsl.
  destruct DQ as [ZQ ST]. destruct ZQ as (p3 & resv & ZQ). unfold zs_priv_cells in ZQ.
  pose proof (st_lay _ _ _ _ ST) as LAY. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. destruct GA as (h1 & h2 & h3 & h4 & h5 & GA). unfold dsA_cells in GA.
  lay_open LAY. subst S. unfold Z_ZCALLOC, Z_ZCFREE in ZQ.
  pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (Rss31 : 0 <= ds_strstart sa < 2^31) by lia.
  pose proof (shr_bound n 3 ltac:(lia) ltac:(lia)) as B3. pose proof (shr_bound n 5 ltac:(lia) ltac:(lia)) as B5.
  pose proof (shr_bound n 7 ltac:(lia) ltac:(lia)) as B7. pose proof (shr_bound n 8 ltac:(lia) ltac:(lia)) as B8.
  pose proof (shr_bound n 9 ltac:(lia) ltac:(lia)) as B9. pose proof (shr_bound n 11 ltac:(lia) ltac:(lia)) as B11.
  pose proof (shr_bound n 12 ltac:(lia) ltac:(lia)) as B12. pose proof (shr_bound n 14 ltac:(lia) ltac:(lia)) as B14.
  pose proof (shr_bound n 25 ltac:(lia) ltac:(lia)) as B25.
  set (FIX := n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4).
  set (STO := n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)).
  assert (MODEL : dd_bound the_zapiD ds n =
     wrap64 (if negb (ds_w_bits sa =? 15) || negb (ds_hash_bits sa =? 15)
             then (if (ds_w_bits sa <=? ds_hash_bits sa) && negb (ds_level sa =? 0) then FIX else STO) + wraplen_of (ds_wrap sa) (ds_strstart sa)
             else n + 7 + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + wraplen_of (ds_wrap sa) (ds_strstart sa))).
  { cbn [dd_bound the_zapiD zinstD]. unfold zdd_bound, deflateBound_m. cbv zeta.
    rewrite (deflateStateCheck_status (dz_s ds) sa (eq_sym Est)), CHK. cbv iota.
    rewrite <- Ewr, <- Ess, <- Ewb, <- Ehb, <- Elv.
    exact (DeflateLength.agree n (ds_w_bits sa) (ds_hash_bits sa)
      (ds_level sa) (ds_wrap sa) (ds_strstart sa) ltac:(lia)). }
  unfold ZD_DBOUND.
  pose proof (lo_S _ LAY) as BKS0.
  (* 1.4: deflateBound (0x18740) is `j deflateBound_z`; the 20 sum instructions come first *)
  zstep. do 14 zstep. do 6 zstep.
  zstep. br_fall. zstep. al8 (dl_S L). gF. zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. br_fall. zstep. al8 (dl_As L). gF. zstep. zstep. br_taken.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (evt_cut usegs (fun ms' => exists v10 v16 v17 : word,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v10 (wz n) (wz FIX) (wz (n + 7)) (wz STO) (wz (dl_As L)) v16 v17
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1864c) fc None mm (seg_rom usegs))) end.
  { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      let bs := eval vm_compute in (option.default [] (image_bytes usegs 0x106e8 8)) in
      assert (MASK : ro_cells usegs mm 0x106e8 [CB (length bs) bs])
        by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
    cbn [length] in MASK.
    destruct (p3_st _ PT) as [E|[E|E]]; unfold INIT_STATE, BUSY_STATE, FINISH_STATE in E; rewrite E in GA.
    - zstep. zstep. zstep. zstep. if_true. zstep. zstep. if_true. apply evt_done. do 3 eexists. sat_zero_ltb. reflexivity.
    - zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. if_false. apply evt_done. do 3 eexists. sat_zero_ltb. reflexivity.
    - zstep. zstep. zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_false. zstep. apply evt_done. do 3 eexists. sat_zero_ltb. reflexivity. }
  intros ms' (v10 & v16 & v17 & ->).
  (* 1.4 UBSan: wraplen is built in a6 (0 / 6 / 10) and the join is 0x186d4 *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (evt_cut usegs (fun ms' => exists v10' v17' : word,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v10' (wz n) (wz FIX) (wz (n + 7)) (wz STO) (wz (dl_As L)) (wz (wraplen_of (ds_wrap sa) (ds_strstart sa))) v17'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x18734) fc None mm (seg_rom usegs))) end.
  { unfold wraplen_of.
    destruct (p3_wrap _ PT) as [E|[E _]]; rewrite E in GA |- *.
    - (* wrap = 1: lw; bgez taken (abs skipped); sext.w; beqz falls; the wrap == 2 / 1 tests; strstart *)
      zstep. rewrite ?sx32_wz by lia. zstep. try br_taken. zstep. rewrite ?sx32_wz by lia. zstep. try br_fall.
      zstep. zstep. try br_fall. zstep. zstep. try br_fall.
      zstep. rewrite ?sx32_wz by lia. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
      + zstep. zstep. apply evt_done. do 2 eexists. replace (ds_strstart sa =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
      + zstep. zstep. apply evt_done. do 2 eexists. replace (ds_strstart sa =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    - (* wrap = -1 (finished): lw; bgez falls; neg / negw / mv and the abs-overflow test (bne) falls; then as wrap = 1 *)
      zstep. rewrite ?sx32_wz by lia. zstep. try br_fall. zstep. zstep. zstep. zstep. try br_fall.
      zstep. rewrite ?sx32_wz by lia. zstep. try br_fall.
      zstep. zstep. try br_fall. zstep. zstep. try br_fall.
      zstep. rewrite ?sx32_wz by lia. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
      + zstep. zstep. apply evt_done. do 2 eexists. replace (ds_strstart sa =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
      + zstep. zstep. apply evt_done. do 2 eexists. replace (ds_strstart sa =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  }
  intros ms'' (v10' & v17' & ->).
  set (WL := wraplen_of (ds_wrap sa) (ds_strstart sa)) in *.
  assert (RWL : 0 <= WL <= 18) by (subst WL; unfold wraplen_of; destruct (Z.abs (ds_wrap sa) =? 0); [lia|]; destruct (Z.abs (ds_wrap sa) =? 1); [destruct (ds_strstart sa =? 0); cbn; lia|]; lia).
  unfold deflateBound_postD. rewrite MODEL.
  zstep. rewrite ?sx32_wz by lia. zstep.
  zstep. if_cases KW; zify_cond KW; rewrite ?unsigned_lit in KW by lia.
  -
    replace (negb (ds_w_bits sa =? 15)) with true by (symmetry; rewrite (proj2 (Z.eqb_neq _ _)) by lia; reflexivity). cbn [orb].
    zstep. rewrite ?sx32_wz by lia. zstep. if_cases KH; zify_cond KH; rewrite ?unsigned_lit in KH by lia.
    +
      replace (ds_w_bits sa <=? ds_hash_bits sa) with false by (symmetry; apply Z.leb_gt; lia). cbn [andb].
      zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done. do 15 eexists. split; [reflexivity|].
      sat_zero_ltb. apply Z_to_bv_eqm. unfold wrap64. change 18446744073709551615 with (Z.ones 64). try change (0 + - Z.b2z false) with 0. rewrite ?Z.mod_0_l by lia. rewrite ?Z.lor_0_l. rewrite ?Z.land_ones by lia. try (symmetry; apply Z.mod_small; lia).
    + replace (ds_w_bits sa <=? ds_hash_bits sa) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
      zstep. rewrite ?sx32_wz by lia. zstep. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia; [| exfalso; lia].
      replace (negb (ds_level sa =? 0)) with true by (symmetry; rewrite (proj2 (Z.eqb_neq _ _)) by lia; reflexivity).
      zstep. zstep. zstep. zstep. zstep. apply evt_done. do 15 eexists. split; [reflexivity|].
      sat_zero_ltb. apply Z_to_bv_eqm. unfold wrap64. change 18446744073709551615 with (Z.ones 64). try change (0 + - Z.b2z false) with 0. rewrite ?Z.mod_0_l by lia. rewrite ?Z.lor_0_l. rewrite ?Z.land_ones by lia. try (symmetry; apply Z.mod_small; lia).
  -
    replace (ds_w_bits sa =? 15) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb orb].
    zstep. rewrite ?sx32_wz by lia. zstep. if_cases KH; zify_cond KH; rewrite ?unsigned_lit in KH by lia.
    +
      replace (negb (ds_hash_bits sa =? 15)) with true by (symmetry; rewrite (proj2 (Z.eqb_neq _ _)) by lia; reflexivity).
      zstep. rewrite ?sx32_wz by lia. zstep. if_cases KH2; zify_cond KH2; rewrite ?unsigned_lit in KH2 by lia.
      * replace (ds_w_bits sa <=? ds_hash_bits sa) with false by (symmetry; apply Z.leb_gt; lia). cbn [andb].
        zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done. do 15 eexists. split; [reflexivity|].
        sat_zero_ltb. apply Z_to_bv_eqm. unfold wrap64. change 18446744073709551615 with (Z.ones 64). try change (0 + - Z.b2z false) with 0. rewrite ?Z.mod_0_l by lia. rewrite ?Z.lor_0_l. rewrite ?Z.land_ones by lia. try (symmetry; apply Z.mod_small; lia).
      * replace (ds_w_bits sa <=? ds_hash_bits sa) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
        zstep. rewrite ?sx32_wz by lia. zstep. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia; [| exfalso; lia].
        replace (negb (ds_level sa =? 0)) with true by (symmetry; rewrite (proj2 (Z.eqb_neq _ _)) by lia; reflexivity).
        zstep. zstep. zstep. zstep. zstep. apply evt_done. do 15 eexists. split; [reflexivity|].
        sat_zero_ltb. apply Z_to_bv_eqm. unfold wrap64. change 18446744073709551615 with (Z.ones 64). try change (0 + - Z.b2z false) with 0. rewrite ?Z.mod_0_l by lia. rewrite ?Z.lor_0_l. rewrite ?Z.land_ones by lia. try (symmetry; apply Z.mod_small; lia).
    +
      replace (ds_hash_bits sa =? 15) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
      do 11 zstep. apply evt_done. do 15 eexists. split; [reflexivity|].
      sat_zero_ltb. apply Z_to_bv_eqm. unfold wrap64. change 18446744073709551615 with (Z.ones 64). try change (0 + - Z.b2z false) with 0. rewrite ?Z.mod_0_l by lia. rewrite ?Z.lor_0_l. rewrite ?Z.land_ones by lia. try (symmetry; apply Z.mod_small; lia).
Qed.
End WithCeiling0.
