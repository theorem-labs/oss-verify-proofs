(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the shared stream postcondition. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Framework Require Spatial.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Private Segment.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.Arr asan_agrees_alloc_forced_only.Lib.Frame
  asan_agrees_alloc_forced_only.Lib.Mem asan_agrees_alloc_forced_only.Lib.MState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Startup_glue
  asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Z_dview Zp_drep Zp_dkit Zp_zrd Zp_defl_iface Zgp_defl_iface Zgp_defl_path3 Zgp_defl_pathi3 Zgp_defl_iface3 Zp_dinit_kit Zd_zrd Zd_h_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe RefDeflateRel RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4 BoundFw BoundCall.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZApiInst ZApiInstD
  ZTaint ZTaintD ZTaintDD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflPatD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wq := (Z_to_bv 64).

Lemma upd_nat_appD : forall (pre post : list Z) x b, upd_nat (pre ++ x :: post) (length pre) b = pre ++ b :: post.
Proof. induction pre as [|a pre IH]; intros post x b; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma zstore_splitD : forall (bs pre post : list Z), (length bs <= length post)%nat ->
  zstore (pre ++ post) (Z.of_nat (length pre)) bs = pre ++ bs ++ skipn (length bs) post.
Proof.
  induction bs as [|b bs IH]; intros pre post HL; cbn; [reflexivity|].
  destruct post as [|x post]; [cbn in HL; lia|]. cbn in HL.
  unfold zupd. replace (Z.of_nat (length pre) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite Nat2Z.id, upd_nat_appD.
  replace (pre ++ b :: post) with ((pre ++ [b]) ++ post) by (rewrite <- app_assoc; reflexivity).
  replace (Z.of_nat (length pre) + 1) with (Z.of_nat (length (pre ++ [b]))) by (rewrite length_app; cbn; lia).
  rewrite IH by lia. rewrite <- app_assoc. reflexivity.
Qed.

Lemma zstore_atD : forall out o bs, 0 <= o -> (Z.to_nat o + length bs <= length out)%nat ->
  zstore out o bs = firstn (Z.to_nat o) out ++ bs ++ skipn (length bs) (skipn (Z.to_nat o) out).
Proof.
  intros out o bs Ho HL.
  pose proof (zstore_splitD bs (firstn (Z.to_nat o) out) (skipn (Z.to_nat o) out) ltac:(rewrite length_skipn; lia)) as E.
  rewrite firstn_skipn, length_firstn, Nat.min_l, Z2Nat.id in E by lia. exact E.
Qed.

Lemma to_bytes_appD : forall l1 l2, to_bytes (l1 ++ l2) = to_bytes l1 ++ to_bytes l2.
Proof. intros. unfold to_bytes. apply map_app. Qed.
Lemma to_bytes_firstnD : forall n l, to_bytes (firstn n l) = firstn n (to_bytes l).
Proof. intros. unfold to_bytes. symmetry. apply firstn_map. Qed.
Lemma to_bytes_skipnD : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros. unfold to_bytes. symmetry. apply skipn_map. Qed.
Lemma to_bytes_lengthD : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Lemma nth_error_outv_tailD : forall rest0 c i, (length (cs_out_rev c) <= length rest0)%nat -> (length (cs_out_rev c) <= i)%nat ->
  nth_error (outv rest0 c) i = nth_error rest0 i.
Proof.
  intros rest0 c i HL Hi. unfold outv.
  assert (L1 : length (zb8 (rev (cs_out_rev c))) = length (cs_out_rev c)) by (rewrite zb8_length, length_rev; reflexivity).
  rewrite nth_error_app2 by lia. rewrite L1, nth_error_skipn. f_equal. lia.
Qed.

Definition dl_ioD (L : dlay) (ni no : Z) : dlay := mkDL (dl_S L) (dl_As L) (dl_Aw L) (dl_Ap L) (dl_Ah L) (dl_Ab L) ni no (dl_ws L) (dl_hs L) (dl_lb L).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma DST_ioD : forall m L s ni no, DST m L s -> DST m (dl_ioD L ni no) s.
Proof.
  intros m L s ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay]. destruct L. unfold dl_ioD. cbn.
  constructor; cbn; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| |].
  - destruct Hlens; constructor; cbn in *; assumption.
  - destruct Hlay; constructor; cbn in *; assumption.
Qed.
Lemma DST_ioD_back : forall m L s ni no, DST m (dl_ioD L ni no) s -> DST m L s.
Proof.
  intros m L s ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay]. destruct L. unfold dl_ioD in *. cbn in *.
  constructor; cbn; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| |].
  - destruct Hlens; constructor; cbn in *; assumption.
  - destruct Hlay; constructor; cbn in *; assumption.
Qed.

Lemma munch_shrinkD : forall W W' (m m' : mem), munch W m m' -> (forall x : word, outside W' (bv_unsigned x) -> outside W (bv_unsigned x) \/ m' x = m x) -> munch W' m m'.
Proof. intros W W' m m' MU H x Hx. destruct (H x Hx) as [O|E]; [exact (MU x O)| exact E]. Qed.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].
Local Transparent the_zapi the_zapiD.

Lemma dd_deflate_eq : @dd_deflate the_zapiD = zdd_deflate. Proof. reflexivity. Qed.

Section CLOSE.
  Hypothesis HDEFL : deflate_in_stmtg3.

  Theorem deflate_proofD : forall R : zreps, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zlib_iface.zr_d R = zr_dD -> deflate_stmtD R.
  Proof.
    intros R RD. unfold deflate_stmtD. intros until B.
    intros ZP ZR PB PF PNI PNI2 CO CL CNO CNO2 HIL HAO T1 T2 T3 T4 HFL GUARD SEPO SEPI CIMG SBO SBI SIO ZLS SIF STK CEIL GLO LOSP SP16 SPB B63 MI -> ->.
    rewrite RD in ZR. unfold deflate_postD.
    cbv beta iota delta [Segment.push Spatial.holds Private.direct Private.shadow]. rewrite RD. rewrite dd_deflate_eq in GUARD |- *. clear GUARD.
    unfold dsd_tin, dsd_tout in *. change (DSD the_zapiD) with dstream in *.
    unfold Prelim.zlength, ZIface.zlength in *.
    destruct (zr_dD_facts _ _ _ _ ZR) as (L & sa & b & ELB & ES & DQ & DR & PT & DCL & ZOK & _ & _ & _ & _ & _ & WS & HS & LBSZ & _). subst LBz.
    assert (HIL' : ZIface.zlength inp < 2 ^ 31) by (unfold ZIface.zlength; exact HIL).
    pose proof (zdd_call_facts L sa inp ds ao flush DR PT ZOK WS HS LBSZ HIL' HAO PF HFL) as FACTS.
    pose proof (czcD_path L sa inp ds ao flush DR PT ZOK WS HS LBSZ HIL' HAO PF HFL) as PATH.
    cbv zeta in FACTS. unfold ZIface.zlength in FACTS.
    destruct (zdd_deflate inp ds ao flush) as [[[x' consumed] bs] rc].
    remember (fst (deflate_core (cd0D sa inp ds ao) flush)) as sF eqn:EsF.
    remember (snd (deflate_core (cd0D sa inp ds ao) flush)) as rcF eqn:ErcF.
    destruct FACTS as (DR' & PT' & ZOK' & Erc & Ebs & Etin' & Etout' & Emsg' & Edt' & Ead' & RNI & AI & Eco & AOU & LBS & ROOM & BSB).

    set (tin := zs_total_in (dz_z ds)) in *. set (tout := zs_total_out (dz_z ds)) in *.
    pose proof ZOK as (Rti & Rto & _). fold tin in Rti. fold tout in Rto.
    assert (LOUT : length (to_bytes oldc) = length oldc) by apply to_bytes_lengthD.

    remember (dl_ioD L NI NO) as L' eqn:EL'.
    pose proof (st_lay _ _ _ _ (proj2 DQ)) as LAY. pose proof LAY as [Lws Lhs Llb Lal _ _ _ _ _ _].
    destruct b as [[[[psp pw] pp] ph] pb]. unfold zd_blocks in SBO, SBI. unfold zd_blocks.
    assert (INb : forall y, In y [(pb, dl_Ab L, dl_lb L * 4); (ph, dl_Ah L, 2 * dl_hs L); (pp, dl_Ap L, 2 * dl_ws L); (pw, dl_Aw L, 2 * dl_ws L); (psp, dl_As L, 5968)] ->
                  (blk_addr y + blk_size y <= NO \/ NO + ao <= blk_addr y) /\ (blk_addr y + blk_size y <= NI \/ NI + Z.of_nat (length inp) <= blk_addr y))
      by (intros y Hy; split; [exact (SBO y Hy)| exact (SBI y Hy)]).
    pose proof (INb _ ltac:(left; reflexivity)) as Yb. pose proof (INb _ ltac:(right; left; reflexivity)) as Yh.
    pose proof (INb _ ltac:(do 2 right; left; reflexivity)) as Yp. pose proof (INb _ ltac:(do 3 right; left; reflexivity)) as Yw.
    pose proof (INb _ ltac:(do 4 right; left; reflexivity)) as Ys. clear INb SBO SBI. cbn [blk_addr blk_size fst snd] in Yb, Yh, Yp, Yw, Ys.

    apply box in Yb. apply box in Yh. apply box in Yp. apply box in Yw. apply box in Ys. apply box in CIMG. apply box in SIO.
    unfold dlay_ceil in DCL. unfold strm_in_frame, ZS_SIZEOF in SIF. unfold Z_DEFLATE_STACK in LOSP. unfold OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Layout.GLOBALS_TOP in GLO.

    remember (to_bytes oldc) as rest0 eqn:Erest0.
    assert (LR0 : Z.of_nat (length rest0) = ao) by (clear - LOUT CL; lia).

    assert (DREP0 : DREP m L' (cd0D sa inp ds ao)).
    { split.
      - destruct (proj1 DQ) as (p3 & resv & ZQ). exists p1, p2, p3, resv.
        assert (ZS : rw_cells usegs m S (zs_pub NI (Z.of_nat (length inp)) tin NO ao tout p1 p2 ++ zs_priv_cells L (zs_msg (dz_z ds)) (zs_data_type (dz_z ds)) (zs_adler (dz_z ds)) p3 resv)).
        { apply (proj2 (Startup_glue.rw_cells_app usegs m S _ _)). split; [exact ZP|]. rewrite ES in ZQ.
          lazymatch goal with |- rw_cells _ _ (_ + Z.of_nat ?n) _ => replace (Z.of_nat n) with 48 by reflexivity end. exact ZQ. }
        subst L'. unfold dl_ioD, zs_call_cells, zs_priv_cells, cd0D, czcD. cbn [dl_S dl_As dl_NI dl_NO ds_strm set_strm cstrm_of_call zc_input zc_avail_out zc_strm
          cs_next_in cs_avail_in cs_total_in cs_out_rev cs_avail_out cs_total_out cs_msg cs_data_type cs_adler length Z.of_nat app].
        rewrite ES. unfold zs_pub, zs_priv_cells in ZS. cbn [app] in ZS.
        fold tin. fold tout. unfold ZIface.zlength.
        close_cells ZS.
      - subst L'. apply DST_ioD. apply DST_set_strm; [intros H; exact H| exact (proj2 DQ)]. }

    assert (DIN0 : din m L' inp).
    { subst L'. unfold din, dl_ioD. cbn [dl_NI]. exact PB. }
    assert (DOUT0 : dout m L' rest0 (ds_strm (cd0D sa inp ds ao))).
    { subst L'. unfold dout, outv, dl_ioD, cd0D, czcD. cbn [dl_NO ds_strm set_strm cstrm_of_call cs_out_rev rev zb8 map length skipn app]. subst rest0. exact CO. }
    pose proof (relro_clean_of_zl _ ZLS) as RC.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (BEL : dlay_below L' lo (bv_unsigned sp)).
    { subst L'. unfold dlay_below, dl_ioD. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_ws dl_hs dl_lb]. rewrite ES. clear - DCL CEIL GLO SIF. lia. }
    assert (IO : dio_sep L' (ZIface.zlength (zc_input (czcD inp ds ao))) (Z.of_nat (length rest0)) lo).
    { unfold czcD, ZIface.zlength. cbn [zc_input]. rewrite LR0. subst L'. unfold dl_ioD.
      pose proof (unbox _ Yb) as Xb. pose proof (unbox _ Yh) as Xh. pose proof (unbox _ Yp) as Xp. pose proof (unbox _ Yw) as Xw. pose proof (unbox _ Ys) as Xs.
      pose proof (unbox _ CIMG) as XI. pose proof (unbox _ SIO) as XIO.
      constructor; cbn [dl_NI dl_NO dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_ws dl_hs dl_lb]; unfold apart.
      - clear - PNI SEPI. lia.
      - clear - CNO HAO SEPO. lia.
      - clear - XI. lia.
      - clear - XIO. lia.
      - clear - Xs. lia. - clear - Xw. lia. - clear - Xp. lia. - clear - Xh. lia. - clear - Xb. lia.
      - clear - Xs. lia. - clear - Xw. lia. - clear - Xp. lia. - clear - Xh. lia. - clear - Xb. lia. }
    assert (ROOM' : (length (cs_out_rev (ds_strm (fst (deflate_core (cd0D sa inp ds ao) flush)))) <= length rest0)%nat).
    { rewrite <- EsF. clear - ROOM LR0. lia. }
    eapply evt_mono.
    { eapply (HDEFL L' (cd0D sa inp ds ao) flush inp rest0 lo);
        [ exact DREP0 | exact DIN0 | exact DOUT0 | exact MI | exact RC | exact STK
        | unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK; clear - LOSP; lia | exact SP16 | exact BEL | exact IO
        | exact (HFL3D flush HFL) | subst L'; exact PATH | exact ROOM'
        | subst L'; unfold dl_ioD; cbn [dl_S]; rewrite ES; reflexivity | reflexivity ]. }
    intros ms' POST. cbv beta.
    destruct POST as (u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK' & DREP' & DIN' & DOUT').
    rewrite <- EsF, <- ErcF in *.
    destruct DREP' as [ZS' ST']. destruct ZS' as (q1 & q2 & q3 & qr & ZS').
    subst L'. unfold zs_call_cells, zs_priv_cells, dl_ioD in ZS'. cbn [dl_S dl_NI dl_NO dl_As app] in ZS'. rewrite ES in ZS'.
    lazymatch type of ZS' with rw_cells _ _ _ ?cs =>
      let a := eval cbv beta iota delta [firstn] in (firstn 8 cs) in let b' := eval cbv beta iota delta [skipn] in (skipn 8 cs) in
      change (rw_cells usegs m' S (a ++ b')) in ZS' end.
    apply Startup_glue.rw_cells_app in ZS'. destruct ZS' as [ZP' ZQ'].
    lazymatch type of ZQ' with rw_cells _ _ (_ + Z.of_nat ?n) _ => replace (Z.of_nat n) with 48 in ZQ' by reflexivity end.
    unfold dout, dl_ioD in DOUT'. cbn [dl_NO] in DOUT'.
    do 15 eexists. exists m', q1, q2.
    split; [reflexivity|].
    split.
    {
      pose proof (unbox _ CIMG) as XI.
      apply (munch_shrinkD _ _ _ _ MU). intros y OUT. cbn [map app blk_addr blk_size fst snd outside dl_ioD dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NO dl_ws dl_hs dl_lb] in OUT |- *.
      rewrite ES. unfold ZS_SIZEOF in OUT. pose proof (bv_unsigned_in_range 64 y) as Ry. unfold bv_modulus in Ry. cbn in Ry.
      destruct (Z.le_gt_cases (NO + Z.of_nat (length bs)) (bv_unsigned y)) as [H1|H1]; [destruct (Z.lt_ge_cases (bv_unsigned y) (NO + ao)) as [H2|H2]|].
      - right.
        set (i := Z.to_nat (bv_unsigned y - NO)).
        assert (Ei : wa (NO + Z.of_nat i) = y) by (subst i; apply bv_eq; rewrite wa_unsigned by (clear - H1 H2 Ry LBS CNO; lia); clear - H1 H2 Ry LBS CNO; lia).
        pose proof CO as OREST.
        destruct OREST as [(_ & _ & B1) _]. destruct DOUT' as [(_ & _ & B2) _].
        assert (Li : (i < length rest0)%nat) by (subst i; clear - H1 H2 LR0 LBS; lia).
        pose proof (B1 i Li) as Q1. pose proof (B2 i ltac:(rewrite outv_length; [exact Li| exact ROOM'])) as Q2.
        rewrite (nth_error_outv_tailD rest0 _ i ROOM') in Q2 by (subst i; clear - H1 LBS CNO; lia).
        rewrite Ei in Q1, Q2.
        assert (ROM : seg_rom usegs y = None) by (apply OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.ref_seg_rom_none; clear - XI H1 H2 CNO LBS; lia).
        unfold mrd in Q1, Q2. rewrite ROM in Q1, Q2. rewrite <- Q1 in Q2. destruct (m y), (m' y); congruence.
      - left. clear - OUT H1 H2 LR0 LBS ROOM Lws Lhs Llb. lia.
      - left. clear - OUT H1 LR0 LBS ROOM Lws Lhs Llb. lia. }
    split; [exact WM|]. split; [exact MI'|]. split; [exact STK'|].
    split; [rewrite Erc; unfold wint, MallocRep.wz; reflexivity|].
    split.
    { unfold zs_pub. rewrite Etin', Etout', Eco, LBS. rewrite AI, AOU in ZP'. close_cells ZP'. }
    split.
    { rewrite <- ES. apply (zr_dD_intro m' L sF (psp, pw, pp, ph, pb) x').
      - split; [| exact (DST_ioD_back _ _ _ _ _ ST')]. exists q3, qr. rewrite Emsg', Edt', Ead'. unfold zs_priv_cells. rewrite ES. exact ZQ'.
      - exact DR'.
      - exact PT'.
      - exact DCL.
      - exact ZOK'. }

    replace (to_bytes (zstore oldc 0 bs)) with (outv rest0 (ds_strm sF)); [exact DOUT'|].
    rewrite zstore_atD by (clear - CL ROOM LBS LOUT; lia).
    rewrite to_bytes_appD, to_bytes_appD, to_bytes_firstnD, to_bytes_skipnD, to_bytes_skipnD. cbn [Z.to_nat firstn skipn].
    unfold outv. subst rest0. rewrite Ebs. unfold zb8, to_bytes. rewrite length_rev. reflexivity.
  Qed.
End CLOSE.
End WithCeiling0.
