(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section ArmFrameKitSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma arm_site_ofSA : forall (F : actxA) (FB : Z),
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    actx_siteA (arm_ctxA F FB)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L (arm_ctxA F FB)) (ac_fk (arm_ctxA F FB)) 0
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L (arm_ctxA F FB)) (ac_fk (arm_ctxA F FB)) 3
    /\ In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB)).
  Proof using Type.
    intros F FB AOK FBK.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & ATP & FAKE & FKA & VFK & SMF4 & U2 & U1 & VR & VIM
                       & VAB & SMF0 & SMF3 & AT).
    split; [exact (actx_site_pushA F FB AOK FBK)|].
    split; [exact (push_sm_free_neqA F FB 0 SAU_DS_FKC ltac:(unfold SAU_DS_FKC; lia) SMF0)|].
    split.
    { destruct SMF3 as (p31 & p32 & P31 & _ & _ & N31 & _).
      exact (push_sm_free_neqA F FB 3 SAU_DS_FKC ltac:(unfold SAU_DS_FKC; lia) (ex_intro _ p31 (conj P31 N31))). }
    unfold arm_ctxA, push_fkA. cbn [ac_fk]. left. reflexivity.
  Qed.

   
  Lemma arm_fb_apartSA : forall (F : actxA) (FB : Z) RNG (d : DS) s m c LA LBL errv,
    actx_okA F -> MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    FB <> ac_fr F /\ (FB + 1024 <= V_A F \/ V_A F + SAU_V_SIZE <= FB).
  Proof using Type.
    intros F FB RNG d s m c LA LBL errv AOK MO.
    pose proof MO as (_ & _ & _ & _ & _ & HA' & _).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & ATP & FAKE & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ).
    unfold arm_ctxA, push_fkA in HA'. cbn [ac_L ac_lb ac_fk] in HA'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA') as ND.
    apply NoDup_remove_2 in ND.
    assert (NE : ds_fkblkA FB
                 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cf) (ac_fr F)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf))
      by (intro E; apply ND; apply in_or_app; right; rewrite E; exact INF).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA'
                  ltac:(apply in_or_app; right; left; reflexivity)
                  ltac:(apply in_or_app; right; right; exact INF) NE) as D.
    unfold ds_fkblkA in D.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D.
    replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in D
      by (vm_compute; reflexivity).
    unfold V_A. unfold SAU_V_OFF, SAU_V_SIZE in *. split; lia.
  Qed.

   
  Lemma presFA_weakenSA : forall (F : actxA) (W W' : Z -> Prop) (m m' : mem),
    (forall a, W a -> W' a) -> presFA AI F W m m' -> presFA AI F W' m m'.
  Proof using Type.
    intros F W W' m m' HW P a Ha C. apply P; [exact Ha|].
    unfold aclientA in *.
    destruct C as [[C N]|[C|[(b & Hb & C & N)|[C|(a' & C & N & E)]]]].
    - left. split; [exact C| intro X; exact (N (HW _ X))].
    - right; left; exact C.
    - right; right; left. exists b. split; [exact Hb|]. split; [exact C| intro X; exact (N (HW _ X))].
    - right; right; right; left; exact C.
    - right; right; right; right. exists a'. split; [exact C|]. split; [intro X; exact (N (HW _ X))| exact E].
  Qed.

   
  Lemma arm_exitSA : forall (F : actxA) (FB : Z) (k : N) (d d4 : DS) (m m' : mem) (sv : list word) (gp tp : word)
      (rc0 : Z) (s' : PStateA) (RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (lo' mid' : list byte)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rc0 <= 2 ->
    MemInvA librep hp AI (arm_ctxA F FB) RNG' d4 s' m' ->
    dframeA F FB lo' mid' sv m' -> dfkA FB m' ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' -> arm_frame d d4 ->
    arm_postSAU librep hp AI F FB k d m sv gp tp (rc0, d4) s' RNG'
      (MS (arm_regsSAU F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR' (wz SAU_DEPI) fc' None m' (seg_rom psegsAUS)).
  Proof using Type.
    intros until fc'. intros FC RC MI DF DK PR AF.
    unfold arm_postSAU. cbv beta iota zeta.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m', lo', mid'.
    split; [reflexivity|]. split; [exact FC|]. split; [exact RC|]. split; [exact MI|]. split; [exact DF|].
    split; [exact DK|]. split; [exact PR| exact AF].
  Qed.
   
   
   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

   
  Local Ltac dj_size :=
    lazymatch goal with |- disjoint_from _ _ ?n => let v := eval vm_compute in n in change n with v end.

   
  Lemma dframeA_keepSA : forall (F : actxA) (FB : Z) (lo mid : list byte) (sv : list word) (m m' : mem) W,
    length sv = 13%nat -> dframeA F FB lo mid sv m -> munch W m m' -> wmono psegsAUS m m' ->
    disjoint_from W (ac_s1 F) 224 -> dframeA F FB lo mid sv m'.
  Proof using Type.
    intros F FB lo mid sv m m' W LSV FRM MU WM DFR. unfold dframeA in *.
    do 13 (destruct sv as [|? sv]; [discriminate LSV|]). destruct sv; [| discriminate LSV].
    eapply rw_cells_transport; [exact FRM| exact MU| exact WM|].
    dj_size. exact DFR.
  Qed.

  

  Lemma dfkA_keepSA : forall (FB : Z) (m m' : mem) W,
    dfkA FB m -> munch W m m' -> wmono psegsAUS m m' ->
    disjoint_from W FB 864 -> disjoint_from W (shadow_of FB) 108 -> dfkA FB m'.
  Proof using Type.
    intros FB m m' W (H1 & (bs & H2) & H3) MU WM DFB DSH. unfold dfkA. split; [| split].
    - eapply rw_cells_transport; [exact H1| exact MU| exact WM|]. dj_size.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.disjoint_from_subA W FB 864); [exact DFB| lia| lia| lia].
    - exists bs. eapply rw_cells_transport; [exact H2| exact MU| exact WM|]. dj_size. unfold SAU_DS_LOC.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.disjoint_from_subA W FB 864); [exact DFB| lia| lia| lia].
    - eapply rw_cells_transport; [exact H3| exact MU| exact WM|]. dj_size.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.disjoint_from_subA W (shadow_of FB) 108); [exact DSH| lia| lia| lia].
  Qed.

  

  Lemma arm_close_warmSA : forall (F : actxA) (FB : Z) RNG (d d' : DS) s s' (m m' : mem) W S (c c' : vmc) LA LBL errv
      (lo mid : list byte) (sv : list word),
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    munch W m m' -> wmono psegsAUS m m' -> warmA (arm_ctxA F FB) W S -> scr_ivsA LA S ->
    disjoint_from W (ac_s1 F) 224 -> disjoint_from W FB 864 -> disjoint_from W (shadow_of FB) 108 ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s' m' c'
    /\ dframeA F FB lo mid sv m' /\ dfkA FB m'
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d d' s s' m m' W S c c' LA LBL errv lo mid sv AOK FBK MO LSV FRM DFK MU WM WA SI DFR DFB DSH
           MI' ST' SO' HEQ SZ' SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN SYS' SBUF' GZ'.
    destruct (arm_site_ofSA F FB AOK FBK) as (AOKs & _).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    split.
    { exact (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF (arm_ctxA F FB) RNG d d' s s' m m'
               W S c c' LA LBL errv MO AOKs MU WM WA SI MI' ST' SO' HEQ SZ' SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN
               SYS' SBUF' GZ'). }
    split; [exact (dframeA_keepSA F FB lo mid sv m m' W LSV FRM MU WM DFR)|].
    split; [exact (dfkA_keepSA FB m m' W DFK MU WM DFB DSH)|].
    eapply presFA_weakenSA; [| exact (presF_armA AI (arm_ctxA F FB) RNG s LA LBL m m' W S HP AOKs MU WM WA SI)].
    intros a H. unfold winArmSAU. right. exact H.
  Qed.

  

  Lemma arm_close_locSA : forall (F : actxA) (FB : Z) RNG (d d' : DS) s s' (m m' : mem) W S (c c' : vmc) LA LBL errv
      (lo mid : list byte) (sv : list word),
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 ->
    MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    length sv = 13%nat -> dframeA F FB lo mid sv m ->
    rw_cells psegsAUS m FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)] ->
    munch W m m' -> wmono psegsAUS m m' -> warmLA (arm_ctxA F FB) FB W S -> scr_ivsA LA S ->
    disjoint_from W (ac_s1 F) 224 -> disjoint_from W FB 24 ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s' m' c'
    /\ dframeA F FB lo mid sv m'
    /\ rw_cells psegsAUS m' FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)]
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d d' s s' m m' W S c c' LA LBL errv lo mid sv AOK FBK FB64 MO LSV FRM HDR MU WM WA SI DFR DFB
           MI' ST' SO' HEQ SZ' SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN SYS' SBUF' GZ'.
    destruct (arm_site_ofSA F FB AOK FBK) as (AOKs & _ & _ & FBI).
    destruct (arm_fb_apartSA F FB RNG d s m c LA LBL errv AOK MO) as (FBN & _).
    assert (FB32 : FB mod 32 = 0) by (clear - FB64; Z.div_mod_to_equations; lia).
    assert (FBN' : FB <> ac_fr (arm_ctxA F FB)) by exact FBN.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    split.
    { exact (minvc_close_armLA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF (arm_ctxA F FB) FB RNG d d' s s' m m'
               W S c c' LA LBL errv MO AOKs FBI FB32 FBN' MU WM WA SI MI' ST' SO' HEQ SZ' SCR' V' REL' WF' EAR EHV EA EH ET EB
               EP EC ES EN SYS' SBUF' GZ'). }
    split; [exact (dframeA_keepSA F FB lo mid sv m m' W LSV FRM MU WM DFR)|].
    split.
    { eapply rw_cells_transport; [exact HDR| exact MU| exact WM|]. dj_size. exact DFB. }
    exact (presF_armLA AI (arm_ctxA F FB) FB RNG s LA LBL m m' W S HP AOKs FBI FB32 FBN' MU WM WA SI).
  Qed.
   
   
   
  

  Lemma statics_keepSA : forall (m m' : mem) W ss,
    munch W m m' -> wmono psegsAUS m m' ->
    (forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI -> outside W x) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m ss -> sbufs_cellsA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' ss /\ sbufs_cellsA m'.
  Proof using Type.
    intros m m' W ss MU WM OUT SYS SB.
    assert (KP : forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m m' x).
    { intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep.
      assert (E : m' (Mem.wa x) = m (Mem.wa x)).
      { apply MU. rewrite Mem.wa_unsigned
          by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Hx; lia).
        exact (OUT x Hx). }
      split; [unfold mrd; rewrite E; reflexivity| intros X; exact (WM _ X)]. }
    split.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.sys_cells_keepSAU; [exact SYS| exact KP].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.sbufs_cellsA_keepSAU; [exact SB| exact KP].
  Qed.

   
  Lemma arm_close_warm_imgSA : forall (F : actxA) (FB : Z) RNG (d d' : DS) s s' (m m' : mem) W S (c c' : vmc) LA LBL errv
      (lo mid : list byte) (sv : list word),
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    munch W m m' -> wmono psegsAUS m m' -> warmA (arm_ctxA F FB) W S -> scr_ivsA LA S ->
    disjoint_from W (ac_s1 F) 224 -> disjoint_from W FB 864 -> disjoint_from W (shadow_of FB) 108 ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    (forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI -> outside W x) ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s' m' c'
    /\ dframeA F FB lo mid sv m' /\ dfkA FB m'
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d d' s s' m m' W S c c' LA LBL errv lo mid sv AOK FBK MO LSV FRM DFK MU WM WA SI DFR DFB DSH
           MI' ST' SO' HEQ SZ' SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN OUT GZ'.
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                      & _ & SYS & SB & _).
    destruct (statics_keepSA m m' W _ MU WM OUT SYS SB) as (SYS' & SBUF').
    assert (SYSd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d')))
      by (rewrite ET; exact SYS').
    exact (arm_close_warmSA F FB RNG d d' s s' m m' W S c c' LA LBL errv lo mid sv AOK FBK MO LSV FRM DFK MU WM WA SI DFR
             DFB DSH MI' ST' SO' HEQ SZ' SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN SYSd SBUF' GZ').
  Qed.

   
  Lemma arm_close_loc_imgSA : forall (F : actxA) (FB : Z) RNG (d d' : DS) s s' (m m' : mem) W S (c c' : vmc) LA LBL errv
      (lo mid : list byte) (sv : list word),
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 ->
    MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    length sv = 13%nat -> dframeA F FB lo mid sv m ->
    rw_cells psegsAUS m FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)] ->
    munch W m m' -> wmono psegsAUS m m' -> warmLA (arm_ctxA F FB) FB W S -> scr_ivsA LA S ->
    disjoint_from W (ac_s1 F) 224 -> disjoint_from W FB 24 ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    (forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI -> outside W x) ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s' m' c'
    /\ dframeA F FB lo mid sv m'
    /\ rw_cells psegsAUS m' FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)]
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d d' s s' m m' W S c c' LA LBL errv lo mid sv AOK FBK FB64 MO LSV FRM HDR MU WM WA SI DFR DFB
           MI' ST' SO' HEQ SZ' SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN OUT GZ'.
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                      & _ & SYS & SB & _).
    destruct (statics_keepSA m m' W _ MU WM OUT SYS SB) as (SYS' & SBUF').
    assert (SYSd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d')))
      by (rewrite ET; exact SYS').
    exact (arm_close_locSA F FB RNG d d' s s' m m' W S c c' LA LBL errv lo mid sv AOK FBK FB64 MO LSV FRM HDR MU WM WA SI
             DFR DFB MI' ST' SO' HEQ SZ' SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN SYSd SBUF' GZ').
  Qed.
End ArmFrameKitSA.
