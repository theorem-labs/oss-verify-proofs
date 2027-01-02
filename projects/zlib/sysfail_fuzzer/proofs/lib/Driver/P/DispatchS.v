(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section DispatchS.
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
  #[local] Abbreviation STEP k d := (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k d).
  #[local] Abbreviation MIS := (MemInvS librep hp).

   
  Definition dsl_savesS (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list word :=
    [s11; s10; s9; s8; s7; s6; s5; s4; s3; s2; s1; s0; ra].

   
  Definition winDFS (F : actxS) (a : Z) : Prop := ac_sp F - S_DS_FRAME <= a < ac_sp F.

   
  Definition dsl_entry_msS (F : actxS) (k : N) (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
    MS (mkR (wz S_DRET) (wz (ac_sp F)) gp tp t0 t1 t2 s0 s1 (wz (ac_sp F + S_V_OFF)) (wz (Z.of_N k)) a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       FR (wz S_DENTRY) fc None m (seg_rom psegsS).

   
  Definition dsl_call_preS (F : actxS) (k : N) (d : DS) (s : PState) (gp tp : word) (fc : bv 32) (m : mem) : Prop :=
    (k < 59)%N /\ sactx_ok F /\ MIS F d s m /\ dinv d /\ arm_room d /\ d_nbits d = 0
    /\ (exists fr : list byte, rw_cells psegsS m (ac_sp F - S_DS_FRAME) [CB 336 fr])
    /\ gp = wz (ac_gp F) /\ tp = wz RATP /\ frm0 fc /\ ExitKitP.exit_kitP m /\ bud_pre d.

  

  Definition D_HEAD_stmtS (k : N) : Prop :=
    forall (F : actxS) (d : DS) (s : PState)
           (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      dsl_call_preS F k d s gp tp fc m ->
      ( ((k < 28)%N \/ SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX) ->
        evt psegsS (fun ms' => exists (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                                      (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (loc : list byte),
                      ms' = MS (mkR ra' (wz (ac_sp F - S_DS_FRAME)) gp tp t0' t1' t2' (wz (ac_sp F + S_V_OFF)) (wz 2)
                                    a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                               FR' (wz (S_ARM_ENTRY k)) fc' None m' (seg_rom psegsS)
                      /\ frm0 fc' /\ MIS F d s m' /\ ExitKitP.exit_kitP m'
                      /\ rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF)
                                  (map C8 (dsl_savesS (wz S_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
                      /\ rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc]
                      /\ presS F (fun a => ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF <= a < ac_sp F) m m')
                   (dsl_entry_msS F k gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m) )
      /\ ( (28 <= k)%N -> SysState.FILE_MAX < SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) ->
         
        implM psegsS (STEP k d) s
              (fun r s' ms' => exists m1 : mem,
                 presS F (fun a => ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF <= a < ac_sp F) m m1
                 /\ arm_postS librep hp F k d m1 (dsl_savesS (wz S_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) gp tp r s' ms'
                 /\ bud_post (snd r))
              (dsl_entry_msS F k gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m) ).

  

  Definition D_EPI_stmtS : Prop :=
    forall (F : actxS) (rcv : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      0 <= rcv < 2^64 ->
      rw_cells psegsS m (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF)
               (map C8 (dsl_savesS r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27)) ->
      

      bv_and r1 (bv_not (Z_to_bv 64 1)) = r1 ->
      evt psegsS (fun ms' => ms' = MS (mkR r1 (wz (ac_sp F)) gp tp t0 t1 t2 r8 r9 (wz rcv) a1 a2 a3 a4 a5 a6 a7
                                           r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 t3 t4 t5 t6)
                                      FR r1 fc None m (seg_rom psegsS))
          (MS (mkR ra (wz (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 s0 (wz rcv) a0 a1 a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz S_DEPI) fc None m (seg_rom psegsS)).

  

  Definition dsl_step_call_stmtS (k : N) : Prop :=
    forall (F : actxS) (d : DS) (s : PState)
           (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      dsl_call_preS F k d s gp tp fc m ->
      gz_roomS d ->
      SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (d_t d)) ->
      implM psegsS (STEP k d) s
            (fun r s' ms' => let '(rcv, d4) := r in
               exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                      (fr : list byte),
                 ms' = MS (mkR (wz S_DRET) (wz (ac_sp F)) gp tp t0' t1' t2' s0 s1 (wz rcv) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          FR' (wz S_DRET) fc' None m' (seg_rom psegsS)
                 /\ frm0 fc' /\ 0 <= rcv <= 2
                 /\ MIS F d4 s' m'
                 /\ rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 336 fr]
                 /\ presS F (fun a => winVS F a \/ winDFS F a) m m'
                 /\ arm_frame d d4 /\ bud_post d4)
            (dsl_entry_msS F k gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

  

  Definition D_DISPATCH_stmtS : Prop :=
    (forall k, (k < 59)%N -> D_HEAD_stmtS k) -> D_EPI_stmtS ->
    (forall k, (k < 59)%N -> k <> 27%N ->
       arm_stmtSxB zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp k) ->
    arm_stmtSxB zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 27%N ->
    forall k, (k < 59)%N -> dsl_step_call_stmtS k.
End DispatchS.
