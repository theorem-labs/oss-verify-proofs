(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require PSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ArmStmtA.    
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).
Local Notation psegsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs.
Local Notation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

 
Definition A_TAIL_CLAMP : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_target_run + 0x35e4)).    
Definition A_TAIL_RC2 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_target_run + 0x35ec)).      
Definition A_TAIL_GENERIC : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_target_run + 0x35f0)).  
Definition A_CNT_OK : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_target_run + 0x361c)).
Definition A_CNT_LIBERR : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_target_run + 0x3624)).
Definition A_CNT_SKIP : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_target_run + 0x3638)).

 
Definition tail_fpA (F : actxA) : list (Z * Z) :=
  [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)].

Section TailA.
  Context {rcT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.    



Definition tail_ctxA (F : actxA) (RNG : footprint) (m : mem) : Prop :=
  actx_okA F /\ ac_s1 F = ac_sp F /\ ac_s1 F + 536 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)
  /\ fpA F RNG /\ pslotsA F m.



Definition tailKA (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32)
    (m : mem) (op rc : Z) (ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) : Prop :=
  forall (m' : mem) (y10 y11 y12 : word),
    VAT psegsA m' (V_A F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpFrame.acct_vmc v op rc) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (tail_fpA F) m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsA m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsA m' ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 y10 y11 y12 a3 a4 a5 a6 a7 s2 s3 (wz rc) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_ARM_EXIT) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsA)).

 
Local Notation SDR v op rc := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpFrame.set_digest_rc v
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpFrame.acct_digest (mv_digest v) op rc) rc).

 
Definition cnt_ok_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (m0 : mem),
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) (SDR v op 0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (tail_fpA F) m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsA m0 m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m0 op 0 ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 0) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_CNT_OK) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsA)).

 
Definition cnt_liberr_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op : Z) (ra gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (m0 : mem),
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) (SDR v op 1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (tail_fpA F) m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsA m0 m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m0 op 1 ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 (wz 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 1) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_CNT_LIBERR) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsA)).

Definition cnt_skip_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (m0 : mem),
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) (SDR v op 2) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (tail_fpA F) m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsA m0 m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m0 op 2 ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 2) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_CNT_SKIP) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsA)).

 
Definition tail_generic_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op rc : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    0 <= op < 256 -> 0 <= rc <= 2 ->
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m op rc ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rc) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_TAIL_GENERIC) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsA)).

 
Definition tail_rc2_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s9 t3 t4 t5 t6 : word),
    0 <= op < 256 ->
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m op 2 ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_TAIL_RC2) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsA)).

 
Definition tail_clamp_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op rc : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    0 <= op < 256 -> 0 <= rc < 2 ^ 64 ->
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m op (Z.min rc 2) ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rc) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_TAIL_CLAMP) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsA)).
End TailA.
