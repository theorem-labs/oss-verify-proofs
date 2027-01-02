(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A05_walk SA_A05_proof_0 SA_A05_proof_1 SA_A05_proof_2 SA_A05_proof_3 SA_A05_proof_4 SA_A05_proof_5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V3_SUB1_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_A05.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflateTune_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS ASpPresSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
Local Notation wz z := (Z_to_bv 64 z).

Section DefTuneArm.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  Hypothesis WD05 : want_def_with RESV librep hp AI (fun m => kill_stmtSA.LOCALE_OK_SA m /\ exit_kitA m).
  Hypothesis Z5S : zstepS 5%N = ZArmsGen.op_def_tune (ModelA.amallocD RESV) ModelA.afreeD psa_so set_so_psa.
  Hypothesis DTUNE : deflateTune_siteSA.deflateTune_siteSA_stmt librep hp AI.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt librep hp AI.
  Hypothesis XKKEEP05 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC05 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m.
Hypothesis LR_FRAME05 : forall m m' d ps LA LBL, librep m d ps LA LBL ->
  (forall a, 0 <= a < 2^64 ->
     ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
      \/ (exists b, In b (A_minvA.lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
      \/ A_DSLC_LO <= a < A_DSLC_HI
      \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
                      \/ (exists b, In b (A_minvA.lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b))
                     /\ a = shadow_of a')) ->
     m' (Mem.wa a) = m (Mem.wa a) /\
     (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
  A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
Hypothesis LR_VM05 : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
  d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
Hypothesis GS_FRAME05 : forall m m', glob_shzSA m ->
  (forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
    m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)) /\
    (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) -> glob_shzSA m'.
Hypothesis ACI_FILE05 : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
Hypothesis ACI_BUF05 : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Theorem SA_A05_proof : SA_A05.SA_A05_stmt RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA.
  Proof.
    unfold SA_A05.SA_A05_stmt, arm_stmtSAx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FP MI LSV DF DK DI ROOM NB RSV -> -> FC _ GZR XK.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
            zkill_gz zser_def zser_inf zser_gz zser_fd) 5%N d) with (zstepS 5%N d).
    rewrite Z5S. unfold ZArmsGen.op_def_tune.
    assert (CX : ctx05 RESV F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    destruct MI as [c MC].
    assert (ST : state05 librep hp AI F FB RNG d s m c sv) by
      (split; [exact FP|split; [exact MC|split; [now exists lo,mid|exact DK]]]).
    assert (RM : room05 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
    eapply (sa5_enter RESV librep hp AI exit_kitA WD05 XKLOC05) with (c:=c);
      [exact CX|exact ST|exact RM|exact NB|exact XK|exact FC|].
    intros w d2 s2 RNG2 ms2 (FK & pv & fc2 & m2 & c2 & RT & FC2 & ST2 & PR & RM2 & HW).
    set (k5 := fun g l n b : N => tune_tail05 w (Z.of_N g) (Z.of_N l) (Z.of_N n) (1 + Z.of_N b)).
    lazymatch goal with |- ImplA.implMDA _ ?stage _ ?Q _ =>
      assert (Eroute : stage = reads05 k5 d2) by (unfold reads05, k5, tune_tail05; reflexivity);
      rewrite Eroute; clear Eroute end.
    apply SA_V3_SUB1_proof.implMDA_prefixv.
    eapply (cursor05 RESV librep hp AI LR_FRAME05 LR_VM05 GS_FRAME05 ACI_FILE05 ACI_BUF05
      F FB RNG2 d 21 d2 s2 m2 c2 sv w pv (wz FB) s7 s8 s9 s10 fc2 ms2); [exact CX|exact ST2|exact RM2|exact HW|exact RT|].
    intros g dG l dL n dN b dx G L Nn B RG RL RN RB mx cx msx J STx RMx HWx PRx.
    destruct J as (ra' & u0 & u1 & u2 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FRx & ->).
    apply ExecF.evtF_done. unfold ImplA.implMDA.
    rewrite (eval_reads05 k5 _ _ _ _ _ _ _ _ _ _ G L Nn B). unfold k5.
    rewrite !N2Z.inj_mod, !Z2N.id by lia.
    eapply (sa5_suffix05 RESV librep hp AI DTUNE NOTE F FB RNG RNG2 d dx s2 m mx cx sv w pv g l n b);
      [exact CX|exact STx|exact RMx|exact HWx|exact FC2|exact RG|exact RL|exact RN|exact RB| |exact FK].
    eapply ASpPresSA.presFA_trans; [exact PR|exact PRx].
  Qed.
End DefTuneArm.
