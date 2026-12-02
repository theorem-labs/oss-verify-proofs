(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Cells Frame Mem Step MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame LayoutA RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_zallocA LibRepA ArmFrameKitSA AFpZoneSAU KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require CurrentStringSiteA StringOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfFillMemoryAU GzipPrintfFillAU GzipPrintfStringAU GzipPrintfPrefixAU GzipPrintfNoteAU SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Region := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module P := GzipPrintfPrefixAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation invariant := KeepDefsSAU.astr_okSAU.
Local Notation state := GzipPrintfNoteAU.state.
Local Notation frame FB lo mid sv := (CB 96 lo :: C8 (wz FB) :: CB 16 mid :: map C8 sv).

Local Notation aptrA := AsanCtrl.aptr.
Section Restoration.
  Context {rc:runConstT}.
  Lemma client : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s
      (m m' : mem) c (W : Z -> Prop) sp k,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch [(sp - k, sp); (AddrAUS.d_sc_astr, AddrAUS.d_sc_astr + 40001)] m m' -> wmono psegsAUS m m' ->
    presFA AI F W m m'.
  Proof.
    intros F RNG d s m m' c W sp k AOK MIc K0 KLO KSP MU WM.
    apply MemInvAc_iff in MIc. destruct MIc as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (AS1 : AddrAUS.d_sc_astr + 40001 <= AddrAUS.img_hi) by (intro X; vm_compute in X; discriminate X).
    assert (SHI : AddrAUS.img_hi <= SHB) by (unfold SHB; intro X; vm_compute in X; discriminate X).
    assert (DS0 : A_DSLC_LO <= AddrAUS.d_sc_astr) by (unfold A_DSLC_LO; intro X; vm_compute in X; discriminate X).
    assert (DS1 : AddrAUS.d_sc_astr + 40001 <= A_DSLC_HI) by (unfold A_DSLC_HI; intro X; vm_compute in X; discriminate X).
    assert (FZ : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ)
      by (apply Z.ltb_lt; vm_compute; reflexivity).
    destruct (GzipPrintfFillMemoryAU.ablk_above_imgA _ _ FKR) as (FK1 & FK2).
    assert (IMGT : AddrAUS.img_hi <= ATOP) by lia.
    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia.
    cbn [outside].
    unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NV)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - unfold ARM_STACK_A in *. split; [lia|]. split; [lia| exact I].
    - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3).
      destruct (GzipPrintfFillMemoryAU.ablk_above_imgA _ _ R1) as (B1 & B2).
      unfold ARM_STACK_A in *. split; [lia|]. split; [lia| exact I].
    - pose proof (FKA _ Hb) as FKb.
      destruct (GzipPrintfFillMemoryAU.ablk_above_imgA _ _ FKb) as (B1 & B2).
      unfold ARM_STACK_A in *. split; [lia|]. split; [lia| exact I].
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI1.
      unfold alib_w in NA.
      unfold ARM_STACK_A in *. split; [lia|]. split; [| exact I].
      intros (X1 & X2). apply NA. left. lia.
    - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div in *.
      assert (A'R : 0 <= a' < 2^47).
      { destruct Ha' as [H1|(b & Hb & Hr)]; [lia|].
        pose proof (FKA _ Hb) as FKb.
        destruct (GzipPrintfFillMemoryAU.ablk_above_imgA _ _ FKb) as (B1 & B2).
        assert (0 <= AddrAUS.img_hi) by (intro X; vm_compute in X; discriminate X). lia. }
      unfold SHB in *. unfold ARM_STACK_A in *.
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia| exact I].
  Qed.

  Lemma restore F FB R d s m mx c lo mid sv raw ptr :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> Region.ablk FB (FB+1024) ->
    state F FB R d s m c lo mid sv -> GzipPrintfStringAU.data (Some raw) d c m ptr ->
    GzipPrintfStringAU.apart (Some raw) F ptr ->
    munch (GzipPrintfFillAU.writes F) m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    stk psegsAUS mx (ac_lo F) (ac_s1 F) ->
    rw_cells psegsAUS mx AddrAUS.d_sc_astr [CB 40001 (repeat (Z_to_bv 8 65) (Z.to_nat 40000) ++ [Z_to_bv 8 0])] ->
    state F FB R d s mx c lo mid sv /\ GzipPrintfStringAU.data (Some raw) d c mx ptr /\
    invariant mx /\ rw_cells psegsAUS mx AddrAUS.d_sc_astr [C1 (Z_to_bv 8 65)] /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx.
  Proof.
    intros ok sp block (fp & mc & df & dk) (bound & arena & ledger & cells & chars & nul & size)
      (above & below & _) mu wm mi stack fill.
    pose proof ok as (_ & floor & room & _).
    pose proof (@ATOP_lo rc) as low. unfold ATOP_MIN,ARM_STACK_A,SAU_DS_FRAME in *.
    pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok block)) as site.
    assert (lim:ac_lo (arm_ctxA F FB)+4096<=ac_s1 F-2224) by (change (ac_lo (arm_ctxA F FB)) with (ac_lo F);lia).
    assert (spmax:ac_s1 F<=ac_sp (arm_ctxA F FB)) by (change (ac_sp (arm_ctxA F FB)) with (ac_sp F);lia).
    assert (pr:forall W,presFA AI (arm_ctxA F FB) W m mx)
      by (intro W; exact (client (arm_ctxA F FB) R d s m mx c W (ac_s1 F) 2224 site mc ltac:(lia) lim spmax mu wm)).
    split.
    { split;[exact fp|]. split.
      - eapply (GzipPrintfFillMemoryAU.minvc_astr_storeA librep hp AI
          (LibRepA.ll_frame_sA _ _ LibRepFullA.lib_lawsA_full) ltac:(operation_frame) ltac:(operation_cell)
          (arm_ctxA F FB) R d s m mx c (ac_s1 F) 2224); eassumption || lia.
      - split.
        + eapply rw_cells_transport;[exact df|exact mu|exact wm|].
          cbn [GzipPrintfFillAU.writes disjoint_from]. repeat split; try exact Logic.I; lia.
        + eapply (SAU_A54_cl.dfk_client54 librep hp AI F FB R d s m mx c);eauto. }
    split.
    { split;[exact bound|]. split;[exact arena|]. split;[exact ledger|]. split;[|exact (conj chars (conj nul size))].
      eapply rw_cells_transport;[exact cells|exact mu|exact wm|]. cbn [GzipPrintfFillAU.writes disjoint_from cells_size csize].
      rewrite Nat.add_0_r. unfold zlength in below. repeat split;try exact Logic.I;lia. }
    split; [eexists; exact (conj fill AstrOk.astr_ok_fill)|]. split;[|apply pr].
    pose proof (proj1 (proj1 fill)) as wf.
    destruct (GzipPrintfFillAU.first psegsAUS mx AddrAUS.d_sc_astr 40001 _ ltac:(apply Nat.ltb_lt;reflexivity) fill) as (v & _ & head).
    pose proof (proj2 (proj1 head)) as byte.
    pose proof (proj2 (proj1 fill)) as src.
    cbn [cells_bytes cbytes] in byte,src. rewrite !app_nil_r in byte,src.
    pose proof (proj2 (proj2 byte) 0%nat ltac:(cbn;lia)) as h.
    pose proof (proj2 (proj2 src) 0%nat ltac:(rewrite length_app,repeat_length;cbn [length];lia)) as hd.
    change (mrd psegsAUS mx (wa (AddrAUS.d_sc_astr+0))=Some (Z_to_bv 8 65)) in hd.
    change (mrd psegsAUS mx (wa (AddrAUS.d_sc_astr+0))=Some (Z_to_bv 8 v)) in h.
    assert (eq:Z_to_bv 8 v = Z_to_bv 8 65) by congruence. now rewrite <-eq.
  Qed.
End Restoration.
