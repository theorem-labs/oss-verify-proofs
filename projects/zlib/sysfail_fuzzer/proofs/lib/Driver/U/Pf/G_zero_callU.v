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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzCompRunPf GzBoundS GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS ZliftSKitP ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_zero_skip.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma zk_granted_ge : forall es t gr own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own gr es -> In b (GzRunS.gz_granted es) -> t <= Z.of_N b.
Proof.
  induction es as [|e es IH]; intros t gr own b Ht Hb EV Hin; [cbn in Hin; contradiction|].
  destruct e as [b' n'|i|b']; cbn [GzRunS.gz_granted GzRunS.gz_events_ok GzRunS.gz_ntick] in Hb, EV, Hin.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [Eb EV]. rewrite E1 in EV. destruct Hin as [Hin|Hin].
    + subst b b'. rewrite Z2N.id by lia. lia.
    + pose proof (IH (t + Z.of_nat 1) (b' :: gr) own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [_ EV]. rewrite E1 in EV. pose proof (IH (t + Z.of_nat 1) gr own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - destruct EV as [_ EV]. exact (IH t gr own b Ht ltac:(lia) EV Hin).
Qed.

 
Lemma zk_kept_fresh : forall es t own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own [] es -> In b (GzRunS.gz_kept own es) -> In b own \/ t <= Z.of_N b.
Proof.
  intros es t own b Ht Hb EV Hin.
  destruct (GzRunFacts.gz_kept_incl es own b Hin) as [H|H]; [left; exact H|].
  right. exact (zk_granted_ge es t [] own b Ht Hb EV H).
Qed.

Section PutCallZero.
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

  #[local] Notation WH := (GzWriteS.gz_whandle DUSImg.psegsUS bmapS gz_defrep gz_infrep).

   
  Definition gz_zero_at (Dz Tz : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> WH m d LBL p g -> 0 < gz_skip g ->
      @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S Dz Tz
        m st d LB LBL ra sp tp fc lo B ->
      implM DUSImg.psegsUS (GzWriteS.gz_zero_z g d) st
        (GzWriteS.gz_w_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS WH
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_zero) fc None m (seg_rom DUSImg.psegsUS)).

  Variables (Dz Tz : Z).
  Hypothesis HZR : gz_zero_at Dz Tz.
  Hypothesis NFF : GzCompRunPf.DLOOP_FUEL.
  Hypothesis TZ8 : 8 <= Tz.

  Lemma call_zero_d : forall (A2 : Type) (m2 : Z * gzst -> GH -> ZIface.SM ZHooksS.zgS A2)
      (n2 j2 : Z) (R2 : A2 -> list N -> Prop) (Q : A2 * DS -> PState -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (lo B : Z),
    0 <= p < 2^64 -> WH m d LBL p g -> 0 < gz_skip g -> GzWriteRun.gz_wokw g ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S Dz Tz
      m st d LB LBL ra sp tp fc lo B ->
    (forall r, (exists kept, GzWriteRun.wrel g r kept) -> exists own2, GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (m2 r) own2 R2) ->
    (forall r, GzRunFacts.gz_lfr ZHooksD.G0 (m2 r)) ->
    (forall (r : Z * gzst) (d1 : DS) (st1 : PState) (ms1 : machine_state),
       (exists kept, GzWriteRun.wrel g r kept) -> (fst r = 0 \/ fst r = -1) -> (fst r <> -1 -> gz_skip (snd r) = 0) ->
       (gz_posbound g -> gz_u32 (gz_have g) -> gz_posbound (snd r)) ->
       (gz_posbound g -> gz_u32 (gz_have g) -> GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g) ->
       gz_have (snd r) = gz_have g ->
       (forall b, In b (gz_blks (snd r)) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
       GzWriteS.gz_w_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS WH
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d (r, d1) st1 ms1 ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 8 ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 r) d1) st1 Q ms1) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
                      (fun a => m2 a hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz AddrUS.f_gz_zero) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros until B. intros PR HWH SKP W Hpre RUN2 LFR2 K.
    assert (SW : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))).
    { destruct Hpre as ((_ & _ & _ & _ & _ & (HSC & _) & _) & _). exact (sys_cells_wf _ _ _ _ HSC). }
    assert (HAL : 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + Tz < 2^31).
    { destruct Hpre as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAL0 & HALT & _)). exact (conj HAL0 HALT). }
    destruct (GzCompRunPf.gz_zero_run_fine_pb g W SKP (ZHooksS.gs0 d) SW)
      as (r1 & gh1 & es1 & E1 & LOG1 & SCH1 & CFG1 & EV1 & TK1 & NT1 & _ & _ & SW1 & (WR1 & PB1 & SM1 & HV1)).
    pose proof (G_zero_skip.gz_zero_skip0_at NFF g (ZHooksS.gs0 d) r1 gh1 W SKP SW E1) as (RR1 & SK1).
    assert (NT8 : Z.of_nat (GzRunS.gz_ntick es1) <= 8) by (destruct (gz_size (snd r1) =? 0); lia).
    assert (KF : forall b, In b (gz_blks (snd r1)) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
    { intros b Hb. pose proof WR1 as (_ & PW & _). apply (Permutation_in _ PW) in Hb.
      cbn [ZHooksS.gs0 ZHooksS.gs_tick] in EV1.
      exact (zk_kept_fresh es1 (DState.d_alloc_n d) (gz_blks g) b ltac:(lia) ltac:(lia) EV1 Hb). }
    destruct gh1 as [tk1 sc1 cf1 sy1 er1 lg1]. cbn in SCH1, CFG1, SW1, TK1.
    subst sc1 cf1.
    destruct (RUN2 r1 (ex_intro _ _ WR1)) as (own2 & RUN2r).
    destruct (RUN2r (ZHooksS.mkGS tk1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []) SW1)
      as (a2' & gh2 & es2 & E2 & LOG2 & SCH2 & CFG2 & _).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn in SCH2, CFG2.
    subst sc2 cf2.
    assert (TKB : DState.d_alloc_n d <= tk1 <= DState.d_alloc_n d + 8).
    { rewrite TK1. unfold GzRunFacts.gz_tick_end. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    refine (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free DUSImg.psegsUS _ _ ZHooksD.G0
              (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) m2 d
              r1 tk1 sy1 er1 lg1 a2' tk2 sy2 er2 lg2 st _ Q _ E1 _ _ _).
    - intros l. exact (LFR2 r1 _ _ _ E2 l).
    - eapply HZR; [apply unsigned_lit; lia | exact HWH | exact SKP | exact Hpre].
    - intros d1 st1 ms1 HP AN SC CF _ _.
      apply (K r1 d1 st1 ms1 (ex_intro _ _ WR1) RR1 SK1 PB1 SM1 HV1 KF HP); [rewrite AN; exact TKB | exact SC | exact CF].
  Qed.
End PutCallZero.
