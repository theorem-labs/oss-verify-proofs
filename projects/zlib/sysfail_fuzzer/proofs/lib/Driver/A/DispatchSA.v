(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ablk3 := (aptrA * Z * Z)%type.

Section DispatchSA.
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
  Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Local Notation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
  Local Notation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
  Local Notation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
  Local Notation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk.
  Local Notation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
  Local Notation fk_fsize := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize.
  Local Notation aresv_ok := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok.
  Local Notation STEP k d :=
    (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
                 zser_def zser_inf zser_gz zser_fd) k d).
  Local Notation MIA := (MemInvA librep hp AI).
  Local Notation PRES := (presFA AI).

   
  Definition dsl_savesA (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list word :=
    [s11; s10; s9; s8; s7; s6; s5; s4; s3; s2; s1; s0; ra].

  

  Definition dsl_entry_msA (F : actxA) (k : N)
      (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
    MS (mkR (wz SA_DRET) (wz (ac_sp F)) gp tp t0 t1 t2 s0 s1 (wz (V_A F)) (wz (Z.of_N k)) a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       FR (wz SA_DENTRY) fc None m (seg_rom psegsAS).

  

  Definition dsl_call_preA (F : actxA) (RNG : footprint) (k : N) (d : DS) (s : PStateA) (gp tp : word) (fc : bv 32)
      (m : mem) : Prop :=
    (k < 59)%N /\ actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME /\ fpA F RNG /\ MIA F RNG d s m
    /\ dinv d /\ arm_roomA d /\ d_nbits d = 0 /\ aresv_ok (ac_L F) RESV
    /\ (exists fr : list byte, rw_cells psegsAS m (ac_s1 F) [CB 224 fr])
    /\ gp = wz (ac_gp F) /\ tp = wz RATP_A /\ frm0 fc /\ exit_kitA m /\ gz_roomSA d
    /\ ac_sp F <= al_top (ac_L F).

  

  Definition dfk_tailA (F : actxA) (FB : Z) (m : mem) : Prop :=
    rw_cells psegsAS m (FB + (fk_fsize SA_DS_FKC - 8))
      [C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fflag (ac_L F) SA_DS_FKC FB))].

  

  Definition EXIT_KIT_KEEP_lawA : Prop :=
    forall (F : actxA) (W : Z -> Prop) (m m' : mem), exit_kitA m -> PRES F W m m' -> glob_shzSA m' -> exit_kitA m'.

  

  Definition D_HEAD_stmtSA (k : N) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
           (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      dsl_call_preA F RNG k d s gp tp fc m ->
      ( ((k < 28)%N \/ SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX) ->
        evtF psegsAS RNG
          (fun ms' => exists (FB : Z) (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s7' s8' s9' s10' t3' t4' t5' t6' : word)
                             (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (lo mid : list byte),
             ms' = MS (arm_regsSA F FB (wz 2) ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7'
                                  (wz FB) s7' s8' s9' s10' (wz SHB) t3' t4' t5' t6')
                      FR' (wz (SA_ARM_ENTRY k)) fc' None m' (seg_rom psegsAS)
             /\ frm0 fc' /\ ablk FB (FB + fk_fsize SA_DS_FKC)
             /\ MIA (arm_ctxA F FB) RNG d s m' /\ dfk_tailA F FB m'
             /\ dframeA F FB lo mid (dsl_savesA (wz SA_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) m' /\ dfkA FB m'
             /\ PRES F (fun _ => False) m m')
          (dsl_entry_msA F k gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m) )
      /\ ( (28 <= k)%N -> SysState.FILE_MAX < SysState.sysm_file_size (zt_sys (d_t d)) ->
        implMDA RNG (STEP k d) s
          (fun r s' RNG' ms' => fpk (ac_L F) RNG RNG'
             /\ exists (FB : Z) (m1 : mem),
                  ablk FB (FB + fk_fsize SA_DS_FKC) /\ PRES F (fun _ => False) m m1 /\ dfk_tailA F FB m1
                  /\ arm_postSA librep hp AI F FB k d m1
                       (dsl_savesA (wz SA_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) gp tp r s' RNG' ms')
          (dsl_entry_msA F k gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m) ).

  

  Definition D_EPI_stmtSA : Prop :=
    forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (rcv : Z)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 : word) (lo mid : list byte)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      0 <= rcv < 2^64 ->
      actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> ablk FB (FB + fk_fsize SA_DS_FKC) -> fpA F RNG ->
      MIA (arm_ctxA F FB) RNG d s m ->
      dframeA F FB lo mid (dsl_savesA r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27) m -> dfkA FB m ->
      dfk_tailA F FB m ->
      bv_and r1 (bv_not (Z_to_bv 64 1)) = r1 ->
      ac_sp F <= al_top (ac_L F) ->
      evtF psegsAS RNG
        (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (fr : list byte),
           ms' = MS (mkR r1 (wz (ac_sp F)) gp tp t0' t1' t2' r8 r9 (wz rcv) a1' a2' a3' a4' a5' a6' a7'
                         r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 t3' t4' t5' t6')
                    FR r1 fc None m' (seg_rom psegsAS)
           /\ MIA F RNG d s m'
           /\ rw_cells psegsAS m' (ac_s1 F) [CB 224 fr]
           /\ PRES F (fun _ => False) m m')
        (MS (arm_regsSA F FB (wz rcv) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz SA_DEPI) fc None m (seg_rom psegsAS)).

  

  Definition dsl_step_call_stmtSA_for (ready : actxA -> word -> mem -> DS -> Prop) (k : N) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
           (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      dsl_call_preA F RNG k d s gp tp fc m ->
      ready F s0 m d ->
      implMDA RNG (STEP k d) s
        (fun r s' RNG' ms' => let '(rcv, d4) := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (fr : list byte),
             ms' = MS (mkR (wz SA_DRET) (wz (ac_sp F)) gp tp t0' t1' t2' s0 s1 (wz rcv) a1' a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (wz SA_DRET) fc' None m' (seg_rom psegsAS)
             /\ frm0 fc' /\ 0 <= rcv <= 2
             /\ fpk (ac_L F) RNG RNG'
             /\ MIA F RNG' d4 s' m'
             /\ rw_cells psegsAS m' (ac_s1 F) [CB 224 fr]
             /\ PRES F (winVA F) m m'
             /\ arm_frame d d4)
        (dsl_entry_msA F k gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

  Definition dsl_step_call_stmtSA := Eval cbv beta delta [dsl_step_call_stmtSA_for] in dsl_step_call_stmtSA_for (fun _ _ _ d => SysAbsentOk.sys_absent_ok (zt_sys (d_t d))).

  

  Definition D_DISPATCH_stmtSA : Prop :=
    EXIT_KIT_KEEP_lawA ->
    (forall k, (k < 59)%N -> D_HEAD_stmtSA k) -> D_EPI_stmtSA ->
    (forall k, (k < 59)%N ->
       arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI
                   exit_kitA k) ->
    forall k, (k < 59)%N -> dsl_step_call_stmtSA k.
End DispatchSA.
