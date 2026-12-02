(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.                                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BudLift.             
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section ArmBudKSU.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation ASTX := (arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp).
  #[local] Abbreviation ASTB := (arm_stmtSUxB zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp).
  #[local] Abbreviation BK := (bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation BKK := (blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

                                                                                                        
  Definition arm_stmtSUxK (k : N) : Prop :=
    forall (F : actxSU) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (sv : list word) (loc : list byte) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      suactx_ok F -> MemInvSU librep hp F d s m -> dinv d -> arm_room d -> d_nbits d = 0 ->
      length sv = 13%nat -> rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc] ->
      gp = wz (ac_gp F) -> tp = wz RATP -> frm0 fc ->
      ((28 <= k)%N -> SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX
                      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (d_t d))) ->
      gz_roomSU d ->
      ExitKitUS.exit_kitSU m -> BlkDef.dblk d ->
      implM psegsUS (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k d) s
            (arm_postSU librep hp F k d m sv gp tp)
            (MS (mkR ra (wz (ac_sp F - SU_DS_FRAME)) gp tp t0 t1 t2 (wz (ac_sp F + SU_V_OFF)) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz (SU_ARM_ENTRY k)) fc None m (seg_rom psegsUS)).

  Lemma arm_stmtSUxK_of : forall k, ASTX k -> arm_stmtSUxK k.
  Proof using Type. intros k H. unfold arm_stmtSUxK. intros. eapply H; eassumption. Qed.

  Theorem arm_stmtSUxB_ofK : forall (PS : DS -> Prop) k,
    (forall F d s m, MemInvSU librep hp F d s m -> PS d) -> arm_stmtSUxK k -> BK PS k -> BKK PS k -> ASTB k.
  Proof using Type.
    intros PS k MPS AX BKk BKKk. unfold arm_stmtSUxB.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SV LOC Egp Etp FC FCAP GR XK BPRE.
    pose proof BPRE as [S1 [BP KP]].
    eapply implM_mono.
    - eapply (implM_tall_and psegsUS _ _ _
                (fun p : (Z * DS) * PState => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                              /\ dblk (snd (fst p)))).
      + eapply AX; eassumption.
      + eapply tall_and2.
        * apply (BKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP].
        * apply (BKKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP| exact KP].
    - intros r s' ms' [PO [BD KD]]. split; [exact PO|].
      pose proof (arm_postSU_frame _ _ _ _ _ _ _ _ _ _ _ _ PO) as AF.
      unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|].
      pose proof (af_steps _ _ AF) as ES. lia.
  Qed.

  Theorem arm_stmtSUxB_ofK0 : forall k, arm_stmtSUxK k -> BK (fun _ => True) k -> BKK (fun _ => True) k -> ASTB k.
  Proof using Type. intros k AX BKk BKKk. exact (arm_stmtSUxB_ofK (fun _ => True) k (fun _ _ _ _ _ => I) AX BKk BKKk). Qed.
End ArmBudKSU.
