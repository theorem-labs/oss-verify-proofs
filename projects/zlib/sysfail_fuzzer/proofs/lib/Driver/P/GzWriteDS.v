(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdEndWalk1P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_snprintf.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition GZINIT_FRAME_P : Z := 16.
Definition GZCOMP_FRAME_P : Z := 96.
Definition GZZERO_FRAME_P : Z := 48.
Definition GZWRITE_FRAME_P : Z := 64.
Definition GZWRITEF_FRAME_P : Z := 32.
Definition GZERROR_FRAME_P : Z := 48.
Definition GZCLOSEW_FRAME_P : Z := 32.

 
Definition DEFL_DEPTH_P : Z := ZdStmtDP.ZD_STACK_P.
Definition DEND_DEPTH_P : Z := ZdEndWalk1P.DE_STACK_P.
Definition TMALLOC_DEPTH_P : Z := RMalloc_iface.RMALLOC_STACK.
Definition FREE_DEPTH_P : Z := RMalloc_iface.RFREE_STACK.
Definition TSWRITE_DEPTH_P : Z := TrampSysStmt.WRITE_DEPTH.
Definition TSCLOSE_DEPTH_P : Z := 16.
Definition SNPRINTF_DEPTH_P : Z := F_snprintf.SNP_DEPTH.
Definition LEAF_DEPTH : Z := 0.

 
Definition GZERROR_DEPTH_P : Z :=
  Z.max (GZERROR_FRAME_P + Z.max TMALLOC_DEPTH_P (Z.max FREE_DEPTH_P LEAF_DEPTH)) SNPRINTF_DEPTH_P.
Definition GZINIT_DEPTH_P : Z :=
  GZINIT_FRAME_P + Z.max (Z.max TMALLOC_DEPTH_P FREE_DEPTH_P) (Z.max GZERROR_DEPTH_P DEFL_DEPTH_P).
Definition GZCOMP_CALLEES_P : Z :=
  Z.max (Z.max GZINIT_DEPTH_P TSWRITE_DEPTH_P) (Z.max DEFL_DEPTH_P (Z.max GZERROR_DEPTH_P LEAF_DEPTH)).
Definition GZCOMP_NOREC_DEPTH_P : Z := GZCOMP_FRAME_P + GZCOMP_CALLEES_P.
Definition GZCOMP_DEPTH_P : Z := GZCOMP_FRAME_P + Z.max GZCOMP_NOREC_DEPTH_P GZCOMP_CALLEES_P.
Definition GZZERO_DEPTH_P : Z := GZZERO_FRAME_P + Z.max (Z.max GZINIT_DEPTH_P GZCOMP_DEPTH_P) LEAF_DEPTH.
Definition GZWRITE_DEPTH_P : Z :=
  GZWRITE_FRAME_P + Z.max (Z.max GZINIT_DEPTH_P GZZERO_DEPTH_P) (Z.max LEAF_DEPTH GZCOMP_DEPTH_P).
Definition GZWRITEF_DEPTH_P : Z := GZWRITEF_FRAME_P + Z.max GZERROR_DEPTH_P GZWRITE_DEPTH_P.
Definition GZCLOSEW_DEPTH_P : Z :=
  GZCLOSEW_FRAME_P + Z.max (Z.max GZZERO_DEPTH_P GZCOMP_DEPTH_P)
                           (Z.max (Z.max DEND_DEPTH_P FREE_DEPTH_P) (Z.max GZERROR_DEPTH_P TSCLOSE_DEPTH_P)).

 
Lemma depths_values_P :
  GZERROR_DEPTH_P = 8240 /\ GZINIT_DEPTH_P = 16400 /\ GZCOMP_NOREC_DEPTH_P = 16496 /\ GZCOMP_DEPTH_P = 16592
  /\ GZZERO_DEPTH_P = 16640 /\ GZWRITE_DEPTH_P = 16704 /\ GZWRITEF_DEPTH_P = 16736 /\ GZCLOSEW_DEPTH_P = 16672.
Proof.
  unfold GZERROR_DEPTH_P, GZINIT_DEPTH_P, GZCOMP_NOREC_DEPTH_P, GZCOMP_DEPTH_P, GZCOMP_CALLEES_P, GZZERO_DEPTH_P,
    GZWRITE_DEPTH_P, GZWRITEF_DEPTH_P, GZCLOSEW_DEPTH_P, GZERROR_FRAME_P, GZINIT_FRAME_P, GZCOMP_FRAME_P, GZZERO_FRAME_P,
    GZWRITE_FRAME_P, GZWRITEF_FRAME_P, GZCLOSEW_FRAME_P, DEFL_DEPTH_P, DEND_DEPTH_P, TMALLOC_DEPTH_P, FREE_DEPTH_P,
    TSWRITE_DEPTH_P, TSCLOSE_DEPTH_P, SNPRINTF_DEPTH_P, LEAF_DEPTH.
  unfold ZdStmtDP.ZD_STACK_P, ZdEndWalk1P.DE_STACK_P, RMalloc_iface.RMALLOC_STACK, RMalloc_iface.RFREE_STACK,
    TrampSysStmt.WRITE_DEPTH, F_snprintf.SNP_DEPTH.
  repeat split; reflexivity.
Qed.

 
Definition dec_atP (a : Z) : option (instr * Z) :=
  match fetch_word DPSImg.psegsS (Z_to_bv 64 a) with Some w => decode_any w | None => None end.
Definition frame_atP (a fr : Z) : Prop :=
  dec_atP a = Some (OpImm ALU_ADD (Z_to_bv 5 2) (Z_to_bv 5 2) (Z_to_bv 12 (- fr)), 4).
Definition tail_atP (a target : Z) : Prop := dec_atP a = Some (Jal (Z_to_bv 5 0) (Z_to_bv 21 (target - a)), 4).

Local Ltac vm_refl := unfold frame_atP, tail_atP, dec_atP;
  lazymatch goal with |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true) end.

Lemma gz_init_frame_P : frame_atP AddrPS.f_gz_init GZINIT_FRAME_P. Proof. vm_refl. Qed.
Lemma gz_comp_frame_P : frame_atP AddrPS.f_gz_comp GZCOMP_FRAME_P. Proof. vm_refl. Qed.
Lemma gz_zero_frame_P : frame_atP AddrPS.f_gz_zero GZZERO_FRAME_P. Proof. vm_refl. Qed.
Lemma gz_write_frame_P : frame_atP AddrPS.f_gz_write GZWRITE_FRAME_P. Proof. vm_refl. Qed.
Lemma gzwrite_frame_P : frame_atP (AddrPS.f_gzwrite + 36) GZWRITEF_FRAME_P. Proof. vm_refl. Qed.
Lemma gz_error_frame_P : frame_atP AddrPS.f_gz_error GZERROR_FRAME_P. Proof. vm_refl. Qed.
Lemma gz_error_tail_P : tail_atP (AddrPS.f_gz_error + 212) AddrPS.f_snprintf. Proof. vm_refl. Qed.
Lemma gzclose_w_frame_P : frame_atP AddrPS.f_gzclose_w GZCLOSEW_FRAME_P. Proof. vm_refl. Qed.



Definition GZINIT_TICKS_D : Z := 8.
Definition GZCOMP_TICKS_D : Z := 8.
Definition GZ_RUN_TICKS_D : Z := 8.
Definition GZZERO_TICKS_D : Z := GZ_RUN_TICKS_D + Z.max GZINIT_TICKS_D GZCOMP_TICKS_D.
Definition GZWRITE_TICKS_D : Z := GZ_RUN_TICKS_D + Z.max GZINIT_TICKS_D (Z.max GZZERO_TICKS_D GZCOMP_TICKS_D).
Definition GZWRITEF_TICKS_D : Z := GZ_RUN_TICKS_D + GZWRITE_TICKS_D.

Lemma ticks_values_D : GZZERO_TICKS_D = 16 /\ GZWRITE_TICKS_D = 24 /\ GZWRITEF_TICKS_D = 32.
Proof.
  unfold GZZERO_TICKS_D, GZWRITE_TICKS_D, GZWRITEF_TICKS_D, GZ_RUN_TICKS_D, GZINIT_TICKS_D, GZCOMP_TICKS_D.
  repeat split; reflexivity.
Qed.



Section GzWriteD.
  Context {rc : runConstT}.

  Variable psegsS : list Segment.
  Variable SYS_B : Z.

  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Notation whandle := (GzWriteS.gz_whandle psegsS bmapS gz_defrep gz_infrep).
  #[local] Notation w_post := (GzWriteS.gz_w_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS).

  Definition gz_init_stmtD : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> whandle m d LBL p g -> gz_size g = 0 ->
      gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZINIT_DEPTH_P GZINIT_TICKS_D
        m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzWriteS.gz_init_z g d) st
        (w_post whandle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_init) fc None m (seg_rom psegsS)).

  Definition gz_zero_stmtD : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> whandle m d LBL p g -> 0 < gz_skip g ->
      gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZZERO_DEPTH_P GZZERO_TICKS_D
        m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzWriteS.gz_zero_z g d) st
        (w_post whandle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_zero) fc None m (seg_rom psegsS)).
End GzWriteD.
