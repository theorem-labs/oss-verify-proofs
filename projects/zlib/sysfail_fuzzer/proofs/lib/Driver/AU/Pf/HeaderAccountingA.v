(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderFiledA HeaderPreparedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA LibRepAP A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import HeaderStoredTableAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateTableFrameA DeflateDictionarySlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlib DslZlibS.
Import ListNotations. Local Open Scope Z_scope.
Section File.
Context {rc:runConstT}.
Lemma finish (d:DS) HA' hid hs pe pn pcm g :
 0<hid -> HA' hid=Some hs ->
 hd_lookup (zt_heads (d_t d)) hid=g -> In hid (map fst (zt_heads (d_t d))) ->
 (exists views, zt_ibufs(d_t d)=ib_update views hid (HeaderPreparedA.view_of g)) ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.obuf_ptrA HA' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.hkeyA hid 1) (gzh_extra g) pe ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.obuf_ptrA HA' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.hkeyA hid 2) (gzh_name g) pn ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.obuf_ptrA HA' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.hkeyA hid 3) (gzh_comment g) pcm ->
 (forall l,gzh_extra g=Some l -> Z.of_nat (length l)=gzh_extra_max g) -> (forall l,gzh_name g=Some l -> Z.of_nat (length l)=gzh_name_max g) -> (forall l,gzh_comment g=Some l -> Z.of_nat (length l)=gzh_comm_max g) ->
 HeaderFiledA.complete (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH HA') d hs pe pn pcm (gzh_extra_max g) (gzh_name_max g) (gzh_comm_max g) hid.
Proof.
 intros HIDP HAH HLK HIN (views & Eib) OPE OPN OPC MXE MXN MXC.
 intros m1 m2 d1 ps1 LA LBL' LXp Eh1 Et1 Eb1 Ea1 HB1 RW MU WM.
 pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.rep_lawsA_full as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
 exists HA'.
      destruct HB1 as (L1 & RNG1 & S1 & LB1 & FK1 & HP1).
      pose proof LXp as (ST1 & (TR1' & SL1) & LR1 & PM1 & AP1 & HL1 & H161 & P161 & DW1 & ZI1 & BT1).
      assert (HNI : forall b x, In b (LA ++ LBL') ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b ->
                    ~ ihdr_rangeA x /\ ~ ihdr_rangeA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of x)).
      { intros b x Hb R. apply (heap_not_ihdrR AI L1 RNG1 S1 _ m1 b x HP1); [| exact R].
        apply in_or_app. left. apply in_map. apply in_or_app. right. exact Hb. }
      assert (KX : forall x, 0 <= x < 2^64 -> ~ ihdr_rangeA x ->
                   m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)).
      { intros x Hx0 NI. apply MU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by exact Hx0.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [| exact I]. unfold ihdr_rangeA in NI. exact NI. }
      assert (HV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.hviewA
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid) hid
                   = {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_extra := gzh_extra g; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_name := gzh_name g;
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_comm := gzh_comment g |}).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.hviewA.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid))
          with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (d_t d1)).
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid))
          with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (d_t d1)).
        rewrite Et1, Eib, ib_lookup_update_sameR, HLK. unfold HeaderPreparedA.view_of. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_sync.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_extra OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_name OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_comm].
        destruct (gzh_extra g), (gzh_name g), (gzh_comment g); reflexivity. }
      assert (IHR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.ihdr_repA m2
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid) HA').
      { exists hs, pe, pn, pcm, (gzh_extra_max g), (gzh_name_max g), (gzh_comm_max g),
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0))).
        split.
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.rw_cells_resplitA; [exact RW| | reflexivity| reflexivity].
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_wf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell_wf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes].
          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.length_le4. repeat split. }
        split; [cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes]; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.length_le4 _)|].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid)) with hid.
        replace (hid =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota zeta.
        rewrite HV.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid))
          with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (d_t d1)).
        rewrite Et1, HLK.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_extra OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_name OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_comm].
        split; [exact HIN|]. split; [exact HAH|].
        split; [exact OPE|]. split; [exact OPN|]. split; [exact OPC|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact MXE|]. split; [exact MXN| exact MXC]. }
      assert (AGT : forall x, 0 <= x < 2^64 ->
                    (exists b, In b (lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) ->
                    m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)).
      { intros x Hx0 (b & Hb & Rb). apply KX; [exact Hx0|].
        apply (proj1 (HNI b x ltac:(apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateTableFrameA.lib_arenaA_subR; exact Hb) Rb)). }
      pose proof (trep_set_ihdrR m1 m2 (d_t d1) LA HA' hid TR1' IHR AGT) as TR'.
      assert (Hib1 : In hid (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (d_t d1))))
        by (rewrite Et1, Eib; apply ib_update_has_keyR).
      pose proof (ztinvA_set_ihdrR d1 hid ZI1 Hib1) as ZI1'.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH,librepAx. cbn [d_t d_h d_blocks sd_t].
      split.
      { assert (K : forall Y cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m1 Y cs ->
                      (forall a, Y <= a < Y + Z.of_nat (cells_size cs) -> statics_rngA a \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready + 1)) ->
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m2 Y cs).
        { intros Y cs RW0 IN. eapply rw_cells_keepA; [exact RW0|]. intros a Ha0 Ha1. apply KX; [exact Ha0|].
          unfold ihdr_rangeA. destruct (IN a Ha1) as [Hs|Hs]; [unfold statics_rngA in Hs|]; lia. }
        destruct ST1 as [((armed & Har & RA) & (w1 & R1) & (w2 & R2) & (w3 & R3) & (w4 & R4)) FA].
        split; [split; [exists armed; split; [exact Har|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
          (apply K; [assumption|]); intros a Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
          first [left; unfold statics_rngA; lia| right; lia]. }
      split; [split; [exact TR'|]|].
      { intros j Hj. assert (S1j := SL1 j Hj).
        assert (K1 : keepsA m1 m2 (slot_fpA (bmapA (d_blocks d1) LBL') (nth j ps1 0) (nth j (d_h d1) h_empty))).
        { apply (munch_ihdr_keepR m1 m2 _ MU WM). intros a Ha.
          destruct (slot_fp_heapR _ _ _ _ _ m1 (d_blocks d1) LBL' HA' LA _ _ a S1j Ha) as (b & x & Hb & Rb & [->| ->]).
          - exact (proj1 (HNI b x Hb Rb)).
          - exact (proj2 (HNI b x Hb Rb)). }
        eapply slot_repA_frame; eassumption. }
      split; [exact LR1|]. split; [exact PM1|]. split; [exact AP1|].
      split; [exact HL1| split; [exact H161| split; [exact P161| split; [exact DW1| split; [exact ZI1'| exact BT1]]]]].
  Qed.
End File.
