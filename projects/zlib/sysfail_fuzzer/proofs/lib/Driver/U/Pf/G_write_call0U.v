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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzRunFacts StrError GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzPutRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzWriteDS ZliftSKitP ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzWriteSUc GzHandleSU GzWriteDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation wz z := (Z_to_bv 64 z).

Section PutCallWrite0.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis HWR : @GzWriteSUc.gz_write_stmtU rc RHEAP rpresS lbl_relS bmapS sched_rep
    sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep.

  #[local] Notation WH := (GzWriteS.gz_whandle DUSImg.psegsUS bmapS gz_defrep gz_infrep).

  Lemma call_write_d0 : forall (A2 : Type) (m2 : Z * gzst -> GH -> ZIface.SM ZHooksS.zgS A2)
      (n2 j2 : Z) (own2 : list N) (R2 : A2 -> list N -> Prop) (Q : A2 * DS -> PState -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (buf : Z) (src : list Z) (lo B : Z),
    0 <= p < 2^64 -> GzHandleSU.gz_ptrU p -> 0 <= buf < 2^64 -> src = [] ->
    WH m d LBL p g -> gz_pos g + gz_skip g + gz_have g + 0 <= GZ_OFF_MAX ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      GzWriteDSU.GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m st d LB LBL ra sp tp fc lo B ->
    GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (m2 (0, g)) own2 R2 -> GzRunFacts.gz_lfr ZHooksD.G0 (m2 (0, g)) ->
    (forall (d1 : DS) (st1 : PState) (ms1 : machine_state),
       GzWriteS.gz_w_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS WH
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((0, g), d1) st1 ms1 ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (0, g)) d1) st1 Q ms1) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g buf src 0)
                      (fun a => m2 a hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz buf) (wz 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz AddrUS.f_gz_write) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros until B. intros PR PTR BR ES HWH HPOS Hpre RUN2 LFR2 K. subst src.
    assert (SW : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))).
    { destruct Hpre as ((_ & _ & _ & _ & _ & (HSC & _) & _) & _). exact (sys_cells_wf _ _ _ _ HSC). }
    assert (RUN0 : GzRunFacts.gz_runL 0 0 ZHooksD.G0
                     (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g buf [] 0)
                     (gz_blks g) (fun r _ => r = (0, g))).
    { apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity]. }
    destruct (RUN0 (ZHooksS.gs0 d) SW)
      as (r1 & gh1 & es1 & E1 & LOG1 & SCH1 & CFG1 & _ & TK1 & NT1 & _ & _ & SW1 & HR1).
    subst r1.
    destruct gh1 as [tk1 sc1 cf1 sy1 er1 lg1]. cbn in SCH1, CFG1, SW1, TK1.
    subst sc1 cf1.
    destruct (RUN2 (ZHooksS.mkGS tk1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []) SW1)
      as (a2' & gh2 & es2 & E2 & LOG2 & SCH2 & CFG2 & _).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn in SCH2, CFG2.
    subst sc2 cf2.
    assert (TKB : DState.d_alloc_n d <= tk1 <= DState.d_alloc_n d).
    { rewrite TK1. unfold GzRunFacts.gz_tick_end.
      pose proof Hpre as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAL0 & HALT & _)).
      assert (T24 : GzWriteDS.GZWRITE_TICKS_D = 24) by reflexivity. rewrite T24 in HALT.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    refine (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free DUSImg.psegsUS _ _ ZHooksD.G0
              (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g buf [] 0) m2 d
              (0, g) tk1 sy1 er1 lg1 a2' tk2 sy2 er2 lg2 st _ Q _ E1 _ _ _).
    - intros l. exact (LFR2 _ _ _ E2 l).
    - eapply HWR.
      all: try exact PTR.
      all: try (apply unsigned_lit; lia).
      all: try lia.
      all: try exact HWH; try exact HPOS; try exact Hpre.
      all: try (apply bytes_at_nil; lia).
      all: try (intros x Hx; cbn [length Z.of_nat] in Hx; lia).
      all: try (intros Hl; lia).
      all: try reflexivity.
      all: try constructor.
    - intros d1 st1 ms1 HP AN SC CF _ _.
      apply (K d1 st1 ms1 HP); [rewrite AN; exact TKB | exact SC | exact CF].
  Qed.
End PutCallWrite0.
