(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzRunFacts GzErrorRun GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP AddrPS GzOpenS ZliftSKitP ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation wz z := (Z_to_bv 64 z).

About GzOpenS.gz_error_spec_s_stmtD.
About GzOpenS.msg_slack.
About GzOpenS.kept_ro.
About GzOpenS.msg_avoids_x.
About GzOpenS.gz_error_postC.

Section PutCallErrDD.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis HERRD : @GzOpenS.gz_error_spec_s_stmtD rc DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.

  Lemma call_err_dD : forall (A2 : Type) (m2 : gzst -> GH -> ZIface.SM ZHooksS.zgS A2)
      (n2 j2 : Z) (own2 : list N) (R2 : A2 -> list N -> Prop) (Q : A2 * DS -> PState -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (err : Z) (msg : option (list Z)) (lo B : Z),
    0 <= p < 2^64 -> bv_signed a1 = err -> gz_s32 err ->
    match msg with
    | None => bv_unsigned a2 = 0
    | Some s => GzOpenS.cstr DPSImg.psegsS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2
                /\ Z.of_nat (length s) <= 40
                /\ exists slack : list byte, GzOpenS.msg_slack DPSImg.psegsS m (bv_unsigned a2) s slack
                     /\ GzOpenS.kept_ro DPSImg.psegsS AddrPS.d_fabsent sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ GzOpenS.msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47
    end ->
    (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
    GzPathS.gz_path_ok g ->
    (forall s, msg = Some s -> forall b,
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s))) ->
    gzrep DPSImg.psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
    (forall alloc, GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (m2 (gz_error_m g err msg alloc)) own2 R2) ->
    (forall alloc, GzRunFacts.gz_lfr ZHooksD.G0 (m2 (gz_error_m g err msg alloc))) ->
    (forall (alloc : option N) (d1 : DS) (st1 : PState) (ms1 : machine_state) (F1 : bvmap 5 word) (fc1 : bv 32),
       (forall k, bv_unsigned k <> 10 ->
          LinuxProcessSemantics.Riscv.Sem.reg_get F1 k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
       GzOpenS.gz_error_postC DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
         gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F1 fc1 LB LBL lo B p g
         (bmapS (DState.d_blocks d) LBL) m d (gz_error_m g err msg alloc, d1) st1 ms1 ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 1 ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (gz_error_m g err msg alloc)) d1) st1 Q
         ms1) ->
    implM DPSImg.psegsS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun a => m2 a hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz AddrPS.f_gz_error) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until B. intros PR A1 S32 HMSG HMEM HPATH HREQ Hrep Hheap Hpre RUN2 LFR2 K.
    assert (SW : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))).
    { destruct Hpre as ((_ & _ & _ & _ & _ & (HSC & _) & _) & _). exact (sys_cells_wf _ _ _ _ HSC). }
    assert (HAL : 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31).
    { destruct Hpre as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAL0 & HALT & _)). exact (conj HAL0 HALT). }
    unfold GzOpenS.GZERROR_TICKS in HAL.
    destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g err msg (gz_blks g) HMEM (Permutation_refl _) HREQ (ZHooksS.gs0 d) SW)
      as (a1' & gh1 & es1 & E1 & LOG1 & SCH1 & CFG1 & _ & TK1 & NT1 & _ & _ & SW1 & (_ & alloc & A1')).
    subst a1'.
    destruct gh1 as [tk1 sc1 cf1 sy1 er1 lg1]. cbn in SCH1, CFG1, SW1, TK1.
    subst sc1 cf1.
    destruct (RUN2 alloc (ZHooksS.mkGS tk1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []) SW1)
      as (a2' & gh2 & es2 & E2 & LOG2 & SCH2 & CFG2 & _).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn in SCH2, CFG2.
    subst sc2 cf2.
    assert (TKB : DState.d_alloc_n d <= tk1 <= DState.d_alloc_n d + 1).
    { rewrite TK1. unfold GzRunFacts.gz_tick_end.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    refine (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free DPSImg.psegsS _ _ ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g err msg) m2 d (gz_error_m g err msg alloc) tk1 sy1 er1 lg1
              a2' tk2 sy2 er2 lg2 st _ Q _ E1 _ _ _).
    - intros l. exact (LFR2 alloc _ _ _ E2 l).
    - eapply HERRD; [apply unsigned_lit; lia | exact A1 | exact S32 | exact HMSG | exact HPATH | exact Hrep | exact Hheap | exact Hpre].
    - intros d1 st1 ms1 HP AN SC CF _ _. destruct HP as (F1 & fc1 & HF1 & HP).
      apply (K alloc d1 st1 ms1 F1 fc1 HF1 HP); [rewrite AN; exact TKB | exact SC | exact CF].
  Qed.
End PutCallErrDD.
