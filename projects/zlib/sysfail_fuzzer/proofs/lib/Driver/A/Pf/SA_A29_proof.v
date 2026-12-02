(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDSA SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA StackA StdioFilesA TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_u16f AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LawsGlueA ShzArithA A_hsiteS A_hsiteSA ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ASpKitSA ASpCloseSA DsFrameSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A29_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A29_join SA_A29_fcell SA_A29_hget SA_A29_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_A29.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.

 
Lemma sd_pc_same29A : forall (d : dstate aptrA zt zobj), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.

Lemma choice_state29A : forall (dd : dstate aptrA zt zobj) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd ->
  snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA dd)
  = sd_pc dd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c').
Proof.
  intros dd c' E3 E5. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe dd) (d_pc dd)); destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); try lia; cbn [snd];
    first [reflexivity | (rewrite sd_pc_same29A; reflexivity)].
Qed.

Lemma choice_pc29A : forall (dd : dstate aptrA zt zobj) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf dd ->
  d_op_off dd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c' <= d_fe dd
  /\ d_pc dd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c'.
Proof.
  intros dd c' E3 E5 WF. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_cur _ WF) as CUR.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc. rewrite E3, E5.
  destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); lia.
Qed.

Lemma vm_rel_sd_pc29A : forall hp' PAY CFG (d : dstate aptrA zt zobj) c x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel hp' PAY CFG d c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel hp' PAY CFG (sd_pc d x) (set_pc c x).
Proof.
  intros hp' PAY CFG d c x R. destruct d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel in *. cbn in *. tauto.
Qed.

Lemma vm_wf_sd_pc29A : forall (d : dstate aptrA zt zobj) x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d ->
  d_op_off d <= x <= d_fe d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.

 
Lemma mf_sd_pc29 : forall k (d : dstate aptrA zt zobj) x, 0 <= k -> d_pc d <= x <= d_fe d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d (sd_pc d x).
Proof. intros k d x Hk Hx. destruct d. constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

 
Lemma mod4_cases29 : forall z, z mod 4 = 0 \/ z mod 4 = 1 \/ z mod 4 = 2 \/ z mod 4 = 3.
Proof.
  intros z. generalize (Z.mod_pos_bound z 4 ltac:(lia)). generalize (z mod 4). intros r Hr. lia.
Qed.

 
Local Ltac img_below29 :=
  match goal with
  | VIM : AddrAS.img_hi <= V_A ?F |- ?a + ?n <= V_A ?F =>
      assert (a + n <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity); lia
  end.

Section Arm29SA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Variable librep : (word -> option byte) -> dstate aptrA zt zobj -> list Z ->
    list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : (word -> option byte) -> Prop.

  Hypothesis Z29SA : zstepS 29%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysArmsS.op_file_set psa_so set_so_psa.

   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
        \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
                        \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= AddrAS.d___stdout_FILE /\ AddrAS.d___stdout_FILE + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= (addr! (AddrAS.d_stdout__buf + 0x8))
                                  /\ (addr! (AddrAS.d_stdout__buf + 0x8)) + 1024 <= snd iv.

  

  Hypothesis FSET29 : FSET29_stmt librep hp AI.
  Hypothesis DIG29 : DIG29_stmt librep hp AI.
  Hypothesis NOTE29 : NOTE29_stmt librep hp AI.
  Hypothesis TAKE29 : TAKE29_stmt librep hp AI.
  Hypothesis HGET29 : HGET29_stmt librep hp AI.
  Hypothesis BND29 : BND29_stmt librep hp AI.
  Hypothesis SCFILE29 : SCFILE29_stmt librep hp AI.
  Hypothesis FILLMINV29 : FILLMINV29_stmt librep hp AI.

   
  Lemma v_below29 : forall G, actx_siteA G -> V_A G + SA_V_SIZE <= ac_lo G.
  Proof.
    intros G AOK.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia.
  Qed.

  

  Lemma u8_frame29 : forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (d : dstate aptrA zt zobj) s (m m' : word -> option byte) c (lo mid : list byte) (sv : list word),
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    length sv = 13%nat -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Proof.
    intros F FB RNG d s m m' c lo mid sv AOK ESP BK LSV MC DF DK MU WM.
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK BK).
    pose proof MC as MC0. apply MemInvAc_iff in MC0. destruct MC0 as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (v_below29 _ ASITE) as VLO.
    change (V_A (arm_ctxA F FB) + SA_V_SIZE <= ac_lo (arm_ctxA F FB)) with (V_A F + SA_V_SIZE <= ac_lo F) in VLO.
    pose proof ASITE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RVA & _).
    change (amem_rng (V_A (arm_ctxA F FB)) SA_V_SIZE) with (amem_rng (V_A F) SA_V_SIZE) in RVA.
    assert (HW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs (arm_ctxA F FB) (ac_sp (arm_ctxA F FB))
                   [(V_A F + 16, V_A F + 24)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
      apply Forall_cons; [left; cbn [fst snd]; change (V_A (arm_ctxA F FB)) with (V_A F); unfold SA_V_SIZE; lia
                         | apply Forall_nil]. }
    assert (L4 : ac_lo (arm_ctxA F FB) + 4096 <= ac_sp (arm_ctxA F FB)).
    { change (ac_lo (arm_ctxA F FB)) with (ac_lo F). change (ac_sp (arm_ctxA F FB)) with (ac_sp F).
      unfold ARM_STACK_A in ALS. lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA _ _ _ HW L4) as WA.
    assert (SI : scr_ivsA LA []) by (intros iv []).
    split; [|split].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.dframeA_keepSA; [exact LSV| exact DF| exact MU| exact WM|].
      apply disj1_29. unfold SA_DS_FRAME in ESP. unfold ARM_STACK_A in ALS. unfold SA_V_SIZE in VLO. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.dfkA_keepSA; [exact DK| exact MU| exact WM| |].
      + destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB RNG d s m c
                    LA LBL errv AOK MO) as (_ & FBV).
        apply disj1_29. unfold SA_V_SIZE in *. lia.
      + apply disj1_29. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.div8_bounds FB).
        replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in BK
          by (vm_compute; reflexivity).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
        unfold amem_rng, SA_V_SIZE, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA;
        [| exact (presF_armA AI (arm_ctxA F FB) RNG s LA LBL m m' _ _ HP ASITE MU WM WA SI)].
      intros a H. unfold winArmSA. right. exact H.
  Qed.

   
  Lemma implMDA_prefix29 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG
      (fun ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c s Q ms') ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.

   
  Lemma prog_rng29A : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (mv_prog c) (mv_prog_len c)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).
  Proof.
    intros F RNG d s m c AOK MIc PLP.
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG Ab nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG BSRNG)))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in IB2, IB3, E2, PLP.
    split.
    - rewrite E1, E2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia].
    - rewrite E1, E2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact BSRNG|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  

  Lemma minv_u8_step29A : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj)
      s m m' c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    VAT psegsAS m' (V_A F) (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) ->
    MemInvAc librep hp AI F RNG (sd_pc d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) s m'
      (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)).
  Proof.
    intros F RNG d s m m' c AOK MIc PLP MU WM MI' V'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI F RNG d s m c AOK MIc PLP)
      as (WFC & PRE & RO & SHB0 & SZV0 & SZP0 & RV & RP & VIM & PLP').
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & ASTR).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    assert (VLO : V_A F + SA_V_SIZE <= ac_lo F) by (unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia).
    destruct (choice_pc29A d c E3 E5 WF) as (XR & XP).
    set (x := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c) in *.
    assert (ET : d_t (sd_pc d x) = d_t d) by (destruct d; reflexivity).
    assert (HW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs F (ac_sp F) [(V_A F + 16, V_A F + 24)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
      apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia| apply Forall_nil]. }
    assert (WA : warmA F [(V_A F + 16, V_A F + 24)] [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact HW| unfold ARM_STACK_A in *; lia]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem [(V_A F + 16, V_A F + 24)]).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs_amem;
        [exact HW| exact RVA| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *; unfold ARM_STACK_A in *; lia
        | unfold ARM_STACK_A in *; lia]. }
    assert (DJI : forall A n, A + n <= V_A F -> disjoint_from [(V_A F + 16, V_A F + 24)] A n).
    { intros A n H1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs;
        [exact HW| left; exact H1| left; unfold SA_V_SIZE in VLO; unfold ARM_STACK_A in *; lia]. }
    assert (STK' : stk psegsAS m' (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsAS); [exact STK| exact MU| exact WM|].
      cbn [disjoint_from]. split; [right; unfold SA_V_SIZE in VLO; lia| exact I]. }
    assert (SO' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StdioFilesA.stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI];
        first [ (unfold V_A, SA_V_OFF; lia) | img_below29 ]. }
    assert (SZ0' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band; [exact SZ0| exact MU| exact HA| | |];
        unfold ARM_STACK_A in *; lia. }
    assert (SCR' : scratch_okA m' (sd_pc d x) LA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.scratch_okA_munchD;
        [exact SCR| exact ET| exact MU| apply DJI; first [ (unfold V_A, SA_V_OFF; lia) | img_below29 ]..|].
      intros b Hb. assert (HbL2 : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL2) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL2) as (_ & _ & BR).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs; [exact HW| lia| left; unfold ARM_STACK_A in *; lia]. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t (sd_pc d x)))).
    { rewrite ET. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_imgSA; [exact SYSC| exact MU|].
      apply DJI. lia. }
    assert (SB' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_img; [exact SBUF| exact MU|]. apply DJI. lia. }
    refine (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d (sd_pc d x) s s m m'
              [(V_A F + 16, V_A F + 24)] [] c (set_pc c x)
              LA LBL errv MO AOK MU WM WA SI MI' STK' SO' eq_refl SZ0' SCR' V'
              (vm_rel_sd_pc29A hp (ac_pay F) (ac_cfg F) d c x REL) (vm_wf_sd_pc29A d x WF XR)
              _ _ _ _ _ _ _ _ _ _ SYS' SB' _).
    all: first [ reflexivity | (destruct c; reflexivity) | (destruct d; reflexivity)
               | (intros i0 g0 Hi Hg; exact (GZB i0 g0 Hi Hg)) ].
  Qed.

   
  Lemma sa29A_core : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg.SA_A29.SA_A29_stmt
      RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg.SA_A29.SA_A29_stmt, arm_stmtSAx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
      AOK SPEQ ABLK FP MI LSV DFR DFK DI AR NB RSV GPE TPE FC FS GZR XK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
    cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    replace ((28 <=? 29)%N) with true by reflexivity.
     
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG _
             (fun d0 : dstate aptrA zt zobj => (d_t d0, d0)));
      [intros s0; reflexivity|].
    cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (proj1 (FS ltac:(lia)))).
    rewrite Z29SA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysArmsS.op_file_set.
    destruct MI as [c MC].
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK ABLK).
     
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG _
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 4));
      [intros s0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.dsl_choice_runAg|].
     
    rewrite <- sa29_entry_arm.
    pose proof (proj2 AR) as PLP.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI (arm_ctxA F FB) RNG d s m c
                  ASITE MC PLP) as (WFC & PRE & RO & SHB0 & SZV0 & SZP0 & RV & RP & VIM & PLP').
    pose proof MC as MCo. apply MemInvAc_iff in MCo. destruct MCo as (LA & LBL & errv & MO).
    pose proof MO as (V0 & REL & WF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    destruct (prog_rng29A (arm_ctxA F FB) RNG d s m c ASITE MC PLP) as (RPR & RPS).
    apply implMDA_prefix29.
    unfold arm_regsSA.
    eapply (sa29_s0 _ RNG (V_A F) c (to_bytes (d_prog d)) m);
      [ exact V0 | exact RO | exact MEMI | exact PRE | exact PLP' | exact SZV0 | exact SZP0 | exact RV | exact RP
      | exact FP6 | exact FP7 | exact RPR | exact RPS | ].
    intros m2 y10 y11 y12 y13 y21 y22 V2 RO2 MI2 SZV2 SZP2 MU2 WM2 SRCR.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
     
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.u8_simA hp (ac_pay (arm_ctxA F FB)) (ac_cfg (arm_ctxA F FB))
                d c REL WF) as (UV0 & _ & _ & _).
     
    match type of UV0 with ?l = _ =>
      assert (UV : l = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c (to_bytes (d_prog d))) by exact UV0 end.
    assert (CH1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 4 d
                  = ((Z.to_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c (to_bytes (d_prog d))) mod 4)%N,
                     sd_pc d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c))).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA. rewrite <- (choice_state29A d c E3 E5).
      rewrite <- UV. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d) as [b0 d2]. reflexivity. }
    rewrite CH1. cbn [fst snd].
    assert (MC2 : MemInvAc librep hp AI (arm_ctxA F FB) RNG (sd_pc d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c))
                    s m2 (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c))).
    { eapply (minv_u8_step29A (arm_ctxA F FB) RNG d s m m2 c ASITE MC PLP); [exact MU2 | exact WM2 | exact MI2 | exact V2]. }
    set (b0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c (to_bytes (d_prog d))) in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range c (to_bytes (d_prog d))) as BR0.
    fold b0 in BR0.
    assert (SRC4 : (Z.to_N b0 mod 4)%N = Z.to_N (b0 mod 4)).
    { rewrite Z2N.inj_mod by lia. reflexivity. }
    rewrite SRC4.
    pose proof (mod4_cases29 b0) as B4.
     
    subst gp tp.
    set (x := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c) in *.
    assert (CTX : ctx29 F FB sv) by exact (conj AOK (conj SPEQ (conj ABLK LSV))).
    destruct (u8_frame29 F FB RNG d s m m2 c lo mid sv AOK SPEQ ABLK LSV MC DFR DFK MU2 WM2) as (DF2 & DK2 & PR2).
    assert (S2 : st29c librep hp AI F FB RNG (sd_pc d x) s m2 (set_pc c x) sv).
    { split; [exact FP| split; [exact MC2| split; [exists lo, mid; exact DF2| exact DK2]]]. }
    destruct (choice_pc29A d c E3 E5 WF) as (XR & XP). fold x in XR, XP.
    assert (RM2 : room29 d 0 (sd_pc d x)).
    { split; [exact AR| split; [exact GZR| apply mf_sd_pc29; lia]]. }
    assert (DI2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (sd_pc d x)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A28_proof.dinv_sd_pc28A;assumption).
    destruct B4 as [B4|[B4|[B4|B4]]]; rewrite B4 in *; cbn [Z.to_N N.eqb Pos.eqb].
    -  
      rewrite sa29_target0;
               eapply (take29 librep hp AI FSET29 DIG29 NOTE29 TAKE29 F FB RNG RNG d (sd_pc d x) s m m2 (set_pc c x) sv
                         y21 ra t0 t1 t2 y10 y11 y12 y13 a4 a5 a6 a7 y22 s7 s8 s9 s10 (Z_to_bv 64 SHB) t3 t4 t5 t6 FR fc);
               [ exact CTX | exact S2 | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl _ _)
               | exact RM2 | exact FC | exact PR2 ].
    -  
      destruct SRCR as (SR1 & _); destruct (SR1 eq_refl) as (E21 & E22); subst y21 y22;
               rewrite sa29_target1;
               eapply (fill29 librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF FSET29 DIG29 NOTE29 BND29 SCFILE29
                         FILLMINV29 F FB RNG RNG d (sd_pc d x) s m m2 (set_pc c x) sv
                         ra t0 t1 t2 y10 y11 y12 y13 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc);
               [ exact CTX | exact S2 | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl _ _)
               | exact RM2 | exact FC | exact PR2 ].
    -  
      destruct SRCR as (_ & SR2); destruct (SR2 ltac:(lia)) as (E21 & E22); subst y21 y22;
               rewrite (sa29_target23 2 ltac:(lia) ltac:(lia));
               eapply (hget29 librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF FSET29 DIG29 NOTE29 HGET29
                         F FB RNG RNG d (sd_pc d x) s m m2 (set_pc c x) sv 2%N
                         ra t0 t1 t2 y10 y11 y12 y13 a4 a5 a6 a7 s7 s8 s9 s10 (Z_to_bv 64 SHB) t3 t4 t5 t6 FR fc);
               [ exact CTX | exact S2 | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl _ _)
               | exact RM2 | exact DI2 | exact FC | exact PR2 | left; reflexivity ].
    -  
      destruct SRCR as (_ & SR3); destruct (SR3 ltac:(lia)) as (E21 & E22); subst y21 y22;
               rewrite (sa29_target23 3 ltac:(lia) ltac:(lia));
               eapply (hget29 librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF FSET29 DIG29 NOTE29 HGET29
                         F FB RNG RNG d (sd_pc d x) s m m2 (set_pc c x) sv 3%N
                         ra t0 t1 t2 y10 y11 y12 y13 a4 a5 a6 a7 s7 s8 s9 s10 (Z_to_bv 64 SHB) t3 t4 t5 t6 FR fc);
               [ exact CTX | exact S2 | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl _ _)
               | exact RM2 | exact DI2 | exact FC | exact PR2 | right; reflexivity ].
  Qed.
End Arm29SA.
