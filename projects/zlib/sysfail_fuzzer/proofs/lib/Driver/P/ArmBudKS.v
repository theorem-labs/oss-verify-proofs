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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BudLift.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section ArmBudKS.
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
  #[local] Abbreviation ASTX := (arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp).
  #[local] Abbreviation ASTB := (arm_stmtSxB zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp).
  #[local] Abbreviation BK := (bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation BKK := (blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

   
  Definition arm_stmtSxK (k : N) : Prop :=
    forall (F : actxS) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (sv : list word) (loc : list byte) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      sactx_ok F -> MemInvS librep hp F d s m -> dinv d -> arm_room d -> d_nbits d = 0 ->
      length sv = 13%nat -> rw_cells psegsS m (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsS m (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
      gp = wz (ac_gp F) -> tp = wz RATP -> frm0 fc ->
      ((28 <= k)%N -> SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (d_t d))) ->
      gz_roomS d ->
      ExitKitP.exit_kitP m -> BlkDef.dblk d ->
      implM psegsS (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k d) s
            (arm_postS librep hp F k d m sv gp tp)
            (MS (mkR ra (wz (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 (wz (ac_sp F + S_V_OFF)) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz (S_ARM_ENTRY k)) fc None m (seg_rom psegsS)).

  Lemma arm_stmtSxK_of : forall k, ASTX k -> arm_stmtSxK k.
  Proof using Type. intros k H. unfold arm_stmtSxK. intros. eapply H; eassumption. Qed.

  Theorem arm_stmtSxB_ofK : forall (PS : DS -> Prop) k,
    (forall F d s m, MemInvS librep hp F d s m -> PS d) -> arm_stmtSxK k -> BK PS k -> BKK PS k -> ASTB k.
  Proof using Type.
    intros PS k MPS AX BKk BKKk. unfold arm_stmtSxB.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SVC LOC Egp Etp FC FS GR XK BPRE.
    pose proof BPRE as [S1 [BP KP]].
    eapply implM_mono.
    - eapply (implM_tall_and psegsS _ _ _
                (fun p : (Z * DS) * PState => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                                 /\ dblk (snd (fst p)))).
      + eapply AX; eassumption.
      + eapply tall_and2.
        * apply (BKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP].
        * apply (BKKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP| exact KP].
    - intros [rcv d'] s' ms' [PO [BD KD]]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      pose proof (af_steps _ _ (arm_postS_frame _ _ _ _ _ _ _ _ _ _ _ _ _ PO)) as ES.
      unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|]. rewrite ES. unfold BUD_W, BUD_F. lia.
  Qed.

  Theorem arm_stmtSxB_ofK0 : forall k, arm_stmtSxK k -> BK (fun _ => True) k -> BKK (fun _ => True) k -> ASTB k.
  Proof using Type. intros k AX BKk BKKk. exact (arm_stmtSxB_ofK (fun _ => True) k (fun _ _ _ _ _ => I) AX BKk BKKk). Qed.
End ArmBudKS.
