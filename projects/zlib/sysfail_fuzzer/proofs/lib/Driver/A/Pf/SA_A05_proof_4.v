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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A05_walk_0 SA_A05_proof_0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V3_SUB1_proof.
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

Section WantDef.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.

  Definition want_def_with (entry_context : mem -> Prop) : Prop :=
    forall (F : actxA) FB RNG (d : DS) s m c sv
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word) FR fc,
    ctx05 RESV F FB sv -> state05 librep hp AI F FB RNG d s m c sv -> room05 d 0 d ->
    d_nbits d = 0 -> entry_context m -> frm0 fc ->
    implMDA RNG (mWD05 RESV d) s
      (fun r s' RNG' ms' => wd_post05 librep hp AI F FB RNG d m sv (wz FB) s7 s8 s9 s10 (wz SHB)
         (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA5_RET_WD) (wz (ac_gp F)) (wz RATP_A)
             t0 t1 t2 (wz (V_A F)) (wz 0) a2 a3 a4 a5 a6 a7 (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_want_def) fc None m (seg_rom psegsAS)).

  Definition want_def05_at_call := want_def_with kill_stmtSA.LOCALE_OK_SA.

  Hypothesis WD05 : want_def_with (fun m => kill_stmtSA.LOCALE_OK_SA m /\ exit_kitA m).
  Hypothesis XKKEEP05 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC05 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m.

  Lemma sa5_enter : forall {B} (rest : option ZArmsGen.defh -> MDA B) Q
    F FB RNG (d : DS) s m c sv
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word) FR fc,
    ctx05 RESV F FB sv -> state05 librep hp AI F FB RNG d s m c sv -> room05 d 0 d ->
    d_nbits d = 0 -> exit_kitA m -> frm0 fc ->
    (forall w d' s' RNG' ms',
       wd_post05 librep hp AI F FB RNG d m sv (wz FB) s7 s8 s9 s10 (wz SHB) w d' s' RNG' ms' ->
       implMDA RNG' (rest w d') s' Q ms') ->
    implMDA RNG (bindD (mWD05 RESV) rest d) s Q
      (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
           (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6) FR (wz (SA_ARM_ENTRY 5)) fc None m (seg_rom psegsAS)).
  Proof.
    intros until fc. intros CX ST RM NB XK FC K.
    rewrite <- sa5_entry_arm. apply SA_V3_SUB1_proof.implMDA_prefixv. unfold arm_regsSA.
    eapply sa5_s0. apply ExecF.evtF_done. eapply SA_V3_SUB1_proof.implMDA_bindDv.
    - exact (WD05 F FB RNG d s m c sv t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc
        CX ST RM NB (conj (XKLOC05 m XK) XK) FC).
    - intros w d' s' RNG' ms' H. exact (K w d' s' RNG' ms' H).
  Qed.
End WantDef.
