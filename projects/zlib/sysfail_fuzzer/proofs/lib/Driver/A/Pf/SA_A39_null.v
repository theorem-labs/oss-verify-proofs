(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16 H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ASpKitSA ASpCloseSA DsFrameSA ShzArithA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA ArmKitSimSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A39_walk SA_A39_reads SA_A39_model SA_A39_pre.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation MDA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section Null39.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis LR_HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.

   
  Lemma sa39_hv : forall (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d ->
    match rd39_w d with
    | Some (slot, e) => exists p, hget_p (hget_res c (to_bytes (d_prog d)) 5) = p /\ hp (h_p e) p /\ 0 <= p < 2^64
    | None => hget_p (hget_res c (to_bytes (d_prog d)) 5) = 0
    end.
  Proof using Type.
    intros PAY CFG d c R W.
    destruct (rd39_sim hp PAY CFG d c R W) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HG).
    assert (EK : K_GZ = 5) by reflexivity. rewrite EK in HG.
    destruct (rd39_w d) as [[slot e]|].
    - destruct HG as (_ & _ & _ & p & HR & HPp & PR & _). exists p. rewrite HR.
      split; [first [ reflexivity | dbg39 "HGETP" ]|]. split; assumption.
    - rewrite HG. first [ reflexivity | dbg39 "HGETP0" ].
  Qed.

   
  Lemma sa39_entry_gen : forall (KM : option (N * handle zobj) -> N -> bool -> MDA Z)
      (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (lo mid : list byte) (sv : list word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem) (c : vmc),
    (forall b k, KM None b k = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.retD DSL_SKIP) ->
    (forall slot e b k, h_p e = None -> KM (Some (slot, e)) b k = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.retD DSL_SKIP) ->
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    0 < zlength (d_prog d) -> frm0 fc ->
     
    (forall (link t0' b3 b4 b5 b6 b7 : word) (m4 : mem),
       MemInvAc librep hp AI (arm_ctxA F FB) RNG (rd39_d4 d) s m4 (rd39_c3 c (to_bytes (d_prog d))) ->
       dframeA F FB lo mid sv m4 -> dfkA FB m4 ->
       presFA AI (arm_ctxA F FB) (winArmSA F FB) m m4 ->
       0 <= u16_val (rd39_c1 c) (to_bytes (d_prog d)) < 2^16 ->
       hget_p (hget_res c (to_bytes (d_prog d)) 5) <> 0 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG
         (fun ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
                       (KM (rd39_w d) (rd39_b d) (rd39_k d) (rd39_d4 d)) s
                       (fun r s' RNG' ms'' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                              /\ arm_postSA librep hp AI F FB 39%N d m sv gp tp r s' RNG' ms'') ms')
         (MS (mkR (wz SA39_RET_READ) (wz (ac_s1 F)) gp tp t0' t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
                  (wz (hget_p (hget_res c (to_bytes (d_prog d)) 5))) (wz SA39_SCIO)
                  (wz (u16_val (rd39_c1 c) (to_bytes (d_prog d)) mod SA39_LENMOD)) b3 b4 b5 b6 b7
                  (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2)
                  (wz (flag_val (rd39_c2 c (to_bytes (d_prog d))) (to_bytes (d_prog d))))
                  (wz (hget_p (hget_res c (to_bytes (d_prog d)) 5)))
                  (wz (u16_val (rd39_c1 c) (to_bytes (d_prog d)) mod SA39_LENMOD)) (wz (FB + 272)) s10 (wz SHB)
                  t3 t4 t5 t6)
             FR (wz AddrAS.f_gzread) fc None m4 (seg_rom psegsAS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget Lz K_GZ : MDA _)
         (fun w => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded Lz SC_IO : MDA N)
                     (fun b => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag : MDA bool)
                                 (fun k => KM w b k))) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                            /\ arm_postSA librep hp AI F FB 39%N d m sv gp tp r s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz (SA_ARM_ENTRY 39%N)) fc None m (seg_rom psegsAS)).
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF LR_HP_NZ.
    intros KM F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m c
           SKIP1 SKIP2 AOK SPEQ ABLK FP MC LSV DFR DFK PLP FC KF.
     
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG _
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.hgetDA K_GZ)); [intros s0; apply rd39_run_hget|].
    cbv beta.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG _
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.boundedDA SC_IO)); [intros s0; apply rd39_run_bounded|].
    cbv beta.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG _
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitSimSA.flagDA); [intros s0; apply rd39_run_flag|].
    cbv beta.
     
    eapply (sa39_pre librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF _ _ F FB RNG d s lo mid sv
              ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m c AOK SPEQ ABLK FP MC LSV DFR DFK PLP).
    intros link t0' b1 b2 b3 b4 b5 b6 b7 m4 MC4 DFR4 DFK4 PARM BND.
    pose proof MC as MC0. apply MemInvAc_iff in MC0. destruct MC0 as (LA & LBL & errv & MO).
    pose proof MO as (_ & REL & WF & _).
    pose proof (sa39_hv _ _ d c REL WF) as HVE.
    assert (LE : d_pc d <= d_fe d) by (pose proof (vw_cur _ WF) as CUR; lia).
    pose proof (mf0_arm_frame39A d (rd39_d4 d) (rd39_mf d LE)) as AFR.
    set (P := to_bytes (d_prog d)) in *.
    set (hv := hget_p (hget_res c P 5)) in *.
    assert (HVR : 0 <= hv < 2^64).
    { destruct (rd39_w d) as [[slot e]|]; [destruct HVE as (p & EP & _ & PR); lia| lia]. }
    unfold arm_regsSA.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    eapply (sa39_s3 _ RNG hv (u16_val (rd39_c1 c) P) FB (wz (flag_val (rd39_c2 c P) P)) m4 FR fc);
      [ exact HVR | exact BND | | ].
    -  
      intros HZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
      assert (SK : KM (rd39_w d) (rd39_b d) (rd39_k d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.retD DSL_SKIP).
      { destruct (rd39_w d) as [[slot e]|]; [| apply SKIP1].
        destruct HVE as (p & EP & HPp & PR).
        destruct (h_p e) as [o|] eqn:EHP; [| apply SKIP2; exact EHP].
        exfalso. pose proof (LR_HP_NZ _ _ HPp). lia. }
      unfold rd39_k, rd39_b, rd39_w, rd39_d3, rd39_d2 in SK.
      first [ rewrite SK | dbg39 "NULLSHAPE" ].
      first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_retD'
            | (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG _
                        (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|])
            | dbg39 "SKIPRET" ].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
      split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|].
      unfold arm_postSA. cbv beta iota zeta.
      do 27 eexists.
      split; [first [ reflexivity | (unfold arm_regsSA; reflexivity) | dbg39 "SKIPREGS" ]|].
      split; [exact FC|].
      split; [first [ (unfold DSL_SKIP; lia) | (cbn; lia) | dbg39 "SKIPRC" ]|].
      split; [exists (rd39_c3 c P); exact MC4|].
      split; [exact DFR4|]. split; [exact DFK4|]. split; [exact PARM| exact AFR].
    -  
      intros HNZ.
      first [ exact (KF link t0' b3 b4 b5 b6 b7 m4 MC4 DFR4 DFK4 PARM BND HNZ) | dbg39 "FOUNDSHAPE" ].
  Qed.
End Null39.
