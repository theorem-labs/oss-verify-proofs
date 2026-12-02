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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation wz z := (Z_to_bv 64 z).

Section PutCallWrite.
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
  Hypothesis HWRUN : GzWriteRun.gz_write_run_pb_stmt.
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.

  #[local] Notation WH := (GzWriteS.gz_whandle DUSImg.psegsUS bmapS gz_defrep gz_infrep).

  Lemma call_write_d : forall (A2 : Type) (m2 : Z * gzst -> GH -> ZIface.SM ZHooksS.zgS A2)
      (n2 j2 : Z) (own2 : list N) (R2 : A2 -> list N -> Prop) (Q : A2 * DS -> PState -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (buf len : Z) (src : list Z) (lo B : Z),
    0 <= p < 2^64 -> GzHandleSU.gz_ptrU p -> 0 <= buf < 2^64 -> 0 < len < 2^31 -> 0 < buf -> buf + len < 2 ^ 63 ->
    WH m d LBL p g -> GzBoundS.gz_lowU g -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX -> GzWriteRun.gz_wokw g ->
    bytes_at DUSImg.psegsUS m buf (zbytes src) -> len <= Z.of_nat (length src) -> Forall (fun b => 0 <= b < 256) src ->
    GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB sp tp buf (Z.of_nat (length src)) ->
    (forall x, buf <= x < buf + Z.of_nat (length src) -> ~ gzfp (bmapS (DState.d_blocks d) LBL) p g x) ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      GzWriteDSU.GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m st d LB LBL ra sp tp fc lo B ->
    (forall r, 0 <= fst r <= len -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (m2 r) own2 R2) ->
    (forall r, GzRunFacts.gz_lfr ZHooksD.G0 (m2 r)) ->
    (forall (r : Z * gzst) (d1 : DS) (st1 : PState) (ms1 : machine_state),
       (exists kept, GzWriteRun.wrel g r kept) -> 0 <= fst r <= len -> GzPutRunPf.wpb g len r ->
       GzWriteS.gz_w_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS WH
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d (r, d1) st1 ms1 ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 8 ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 r) d1) st1 Q ms1) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g buf src len)
                      (fun a => m2 a hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz AddrUS.f_gz_write) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros until B. intros PR PTR BR LR BP BEND HWH LOW HPOS W HBA HLEN HBY HKEPT HFP Hpre RUN2 LFR2 K.
    assert (SW : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))).
    { destruct Hpre as ((_ & _ & _ & _ & _ & (HSC & _) & _) & _). exact (sys_cells_wf _ _ _ _ HSC). }
    assert (HAL : 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + GzWriteDS.GZWRITE_TICKS_D < 2^31).
    { destruct Hpre as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAL0 & HALT & _)). exact (conj HAL0 HALT). }
    assert (T24 : GzWriteDS.GZWRITE_TICKS_D = 24) by reflexivity.
    rewrite T24 in HAL.
    assert (ZL : len <= GzWrite_m.zlen src) by (unfold GzWrite_m.zlen; lia).
    destruct (GzPutRunPf.write_runL HWRUN HLFR g buf src len W LR ZL HBY (ZHooksS.gs0 d) SW)
      as (r1 & gh1 & es1 & E1 & LOG1 & SCH1 & CFG1 & _ & TK1 & NT1 & _ & _ & SW1 & (WR1 & FR1 & PB1)).
    destruct gh1 as [tk1 sc1 cf1 sy1 er1 lg1]. cbn in SCH1, CFG1, SW1, TK1.
    subst sc1 cf1.
    destruct (RUN2 r1 FR1 (ZHooksS.mkGS tk1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []) SW1)
      as (a2' & gh2 & es2 & E2 & LOG2 & SCH2 & CFG2 & _).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn in SCH2, CFG2.
    subst sc2 cf2.
    assert (TKB : DState.d_alloc_n d <= tk1 <= DState.d_alloc_n d + 8).
    { rewrite TK1. unfold GzRunFacts.gz_tick_end.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    refine (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free DUSImg.psegsUS _ _ ZHooksD.G0
              (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g buf src len) m2 d
              r1 tk1 sy1 er1 lg1 a2' tk2 sy2 er2 lg2 st _ Q _ E1 _ _ _).
    - intros l. exact (LFR2 r1 _ _ _ E2 l).
    - eapply HWR; [apply unsigned_lit; lia | exact PTR | apply unsigned_lit; lia | apply unsigned_lit; lia | lia
                  | exact HWH | intros _; exact LOW | intros _; exact HPOS
                  | intros _; exact (conj BP BEND)
                  | exact HBA | exact HLEN | exact HBY
                  | intros x Hx; apply HKEPT; lia | intros x Hx; apply HFP; lia | exact Hpre].
    - intros d1 st1 ms1 HP AN SC CF _ _.
      apply (K r1 d1 st1 ms1 (ex_intro _ _ WR1) FR1 PB1 HP); [rewrite AN; exact TKB | exact SC | exact CF].
  Qed.
End PutCallWrite.
