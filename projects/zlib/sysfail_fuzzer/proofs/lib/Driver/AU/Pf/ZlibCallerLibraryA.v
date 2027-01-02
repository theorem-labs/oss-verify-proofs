(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ZlibCallerBytesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts DslZlibS.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Bytes Arr InitMem SysStep MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA StackA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtSAE.
Import ListNotations.
Local Open Scope Z_scope.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation mem := (word -> option byte).
Module Keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.
Module Bytes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ZlibCallerBytesA.
Section Preserve.
  Context {rc : runConstT}.
  #[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
  #[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
  #[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation AHEAPa := (Alloc.AHEAP AI).
  #[local] Abbreviation CI := (Alloc.aci AI).
  Lemma library : forall (F : actxA) fb RNG RNG' (s s' : PStateA) (m m' : mem) (d d' : DS) ps LA LBL
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen dlc slc : Z),
    Block.ablk fb (fb+1024) -> actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa (arm_ctxA F fb) LA LBL) m ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa (arm_ctxA F fb) LA LBL) m' ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (fb+32 <= dlc /\ dlc+8 <= fb+864) -> ((fb+32 <= slc /\ slc+8 <= fb+864) \/ slc = 0) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa (arm_ctxA F fb) LA LBL) (ac_s1 F) a ->
       ~ C.zcXA (A2 + 16) dlen dlc slc a -> Bytes.kept m m' a) ->
    LR m d ps LA LBL -> arena_blocks_ofA d LA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    LR m' d' ps LA LBL.
  Proof.
    intros F fb RNG RNG' s s' m m' d d' ps LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen dlc slc fake AOK ESP HP HP' ELA DLR DLCZ SLCZ ZP rep AR
           Eh Et Eb Ea.
    destruct (Bytes.regions F fb RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen dlc slc fake AOK ESP HP ELA DLR DLCZ SLCZ ZP)
      as (_ & _ & _ & KI & KB & _).
    assert (TL2 : In (p2, A2, 16400) (scr_tailA LA)).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia. cbn. tauto. }
    assert (NB : forall b, In b (lib_arenaA LA ++ LBL) -> to_ablock b <> to_ablock (p2, A2, 16400)).
    { intros b Hb E. apply (scr_neqA AI _ _ _ (arm_ctxA F fb) LA LBL m (p2, A2, 16400) (to_ablock b) HP TL2).
      - apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb.
      - symmetry. exact E. }
    assert (INB : forall b, In b (lib_arenaA LA ++ LBL) -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app; right. apply in_app_or in Hb as [Hb|Hb].
      - apply in_or_app; left. exact (In_lib_arenaA b LA Hb).
      - apply in_or_app; right. exact Hb. }
    eapply (LibRepA.ll_vmA _ _ LibRepFullA.lib_lawsA_full); [| exact Eh| exact Et| exact Eb| exact Ea].
    eapply (LibRepA.ll_frame_sA _ _ LibRepFullA.lib_lawsA_full); [exact rep| | exact AR].
    intros a Ha [(b & Hb & Hr)|[(b & Hb & Hr)|[Hs|[Hs|(a' & [(b & Hb & Hr)|(b & Hb & Hr)] & ->)]]]].
    - exact (KB b a (INB b (in_or_app _ _ _ (or_intror Hb))) (NB b (in_or_app _ _ _ (or_intror Hb))) Hr).
    - exact (KB b a (INB b (in_or_app _ _ _ (or_introl Hb))) (NB b (in_or_app _ _ _ (or_introl Hb))) Hr).
    - apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia].
    - apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia].
    - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A k) (LBa (arm_ctxA F fb) LA LBL))
        by (apply (In_LBa_l (arm_ctxA F fb) LA LBL (p, A, k)); exact (INB _ (in_or_app _ _ _ (or_intror Hb)))).
      destruct (Keep.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HP' IN Hr) as [E W].
      split; [exact E| intros _; exact W].
    - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A k) (LBa (arm_ctxA F fb) LA LBL))
        by (apply (In_LBa_l (arm_ctxA F fb) LA LBL (p, A, k)); exact (INB _ (in_or_app _ _ _ (or_introl Hb)))).
      destruct (Keep.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HP' IN Hr) as [E W].
      split; [exact E| intros _; exact W].
  Qed.


  Lemma tick_errno m d ticked log ps la lbl :
    LR m d ps la lbl -> ticked = sd_alloc_n d (d_alloc_n ticked) ->
    LR m (ZHooksSFacts.zc_errno_fix log ticked) ps la lbl.
  Proof.
    intros initial shape.
    assert (base : LR m ticked ps la lbl).
    { eapply (LibRepA.ll_vmA _ _ LibRepFullA.lib_lawsA_full); [exact initial| | | |]; rewrite shape; reflexivity. }
    unfold ZHooksSFacts.zc_errno_fix. destruct (ZHooksS.has_deny log); [|exact base].
    pose proof (LibLawsStateA.LR_TSYS_lawA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
      GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA LibRepFullA.rep_lawsA_full) as sys.
    eapply (sys m m ticked _ ps la lbl (DslZlibS.zt_sys (d_t ticked)) DslZlibS.ENOMEM); [exact base| | | | | |];
      first [reflexivity | unfold DslZlibS.ENOMEM;lia | intros a h; split; [reflexivity|auto] |
             cbn; f_equal; destruct (d_t ticked);reflexivity].
  Qed.
End Preserve.
