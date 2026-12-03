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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzPut_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzRunFacts GzErrorRun GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzOpenS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section PutCall.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Hypothesis L1 : GzCallP.GZ_RHEAP_FRAME DUSImg.psegsUS RHEAP.
  Hypothesis L4 : GzCallP.GZ_RAUXV_FRAME DUSImg.psegsUS rauxv_okS.
  Hypothesis L5 : GzCallP.GZ_SCHED_FRAME DUSImg.psegsUS sched_rep sched_fp.
  Hypothesis L6 : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis PRF : GzCallP.GZ_PRELRO_FRAME DUSImg.psegsUS prelro0S.
  Hypothesis LOC_FRAME : forall m m' : mem,
    GzCallP.gz_locale_ok DUSImg.psegsUS m (wz RATPS) -> Frame.wmono DUSImg.psegsUS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> m' x = m x) -> GzCallP.gz_locale_ok DUSImg.psegsUS m' (wz RATPS).

  Lemma pre_push : forall (D TICKS D' TICKS' : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' tp : word) (fc : bv 32) (SP q lo B : Z),
    @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra (wz SP) tp fc lo B ->
    0 <= SP < 2^64 -> 0 <= D' -> SP - D <= q - D' -> q <= SP -> lo <= q -> (SP - q) mod 16 = 0 -> TICKS' <= TICKS ->
    bv_unsigned ra' mod 2 = 0 ->
    Frame.munch [(q, SP)] m m1 -> Frame.wmono DUSImg.psegsUS m m1 -> mem_inv DUSImg.psegsUS m1 -> stk DUSImg.psegsUS m1 lo q ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D' TICKS' m1 st
      d LB LBL ra' (wz q) tp fc lo B.
  Proof.
    intros until B. intros Hpre SPR D0 DQ QS LOQ AL TK RA MU WM MI ST.
    destruct Hpre as (Hd & Hx).
    destruct Hd as (HR & HL & HND & HAUX & HSB & (HSC & HSTK & HLO & HMI & HSYS & HTP) & (HE & HEW & HES) & HSCH & HATOP
                    & HBRK).
    destruct Hx as (HTPR & HSPA & HRA & HFRM & HB47 & HPR & HLOC & HS32 & HAL0 & HALT & HCFG & HIDS).
    assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
    assert (ATOP0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc) as A0; lia).
    assert (UQ : bv_unsigned (wz q) = q) by (apply unsigned_lit; lia).
    rewrite USP in HSB, HSTK, HLO, HSYS, HEW, HSPA.
    assert (BELOW : forall x : word, bv_unsigned x < ATOP -> m1 x = m x).
    { intros x Hx. apply MU. cbn [Frame.outside]. split; [lia | exact I]. }
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre.
    rewrite !UQ.
    split; [split |].
    - exact (L1 st (LB ++ LBL) m m1 HR WM BELOW).
    - split; [exact HL |]. split; [exact HND |].
      split.
      { apply (L4 m m1 B HAUX WM). intros x [Hx | Hx]; [apply BELOW; exact Hx |].
        apply MU. cbn [Frame.outside]. split; [lia | exact I]. }
      split; [lia |].
      split.
      { split.
        { eapply sys_cells_magree; [eapply magree_of_munch; [exact MU | exact WM] | | exact HSC].
          intros a Ha. cbn [Frame.outside]. split; [lia | exact I]. }
        split; [exact ST |]. split; [lia |]. split; [exact MI |]. split; [lia | exact HTP]. }
      split.
      { split; [| split; [lia | exact HES]].
        eapply Frame.rw_cells_transport; [exact HE | exact MU | exact WM |].
        cbn [Frame.disjoint_from cells_size csize]. split; [lia | exact I]. }
      split.
      { apply (L5 m m1 d HSCH WM). intros x Hx. apply BELOW. destruct (L6 _ Hx). lia. }
      split; [exact HATOP | exact HBRK].
    - split; [exact HTPR |].
      split.
      { replace q with (SP - (SP - q)) by lia. rewrite Zminus_mod, HSPA, AL. reflexivity. }
      split; [exact RA |]. split; [exact HFRM |]. split; [exact HB47 |].
      split; [exact (PRF m m1 HPR WM BELOW) |].
      split; [subst tp; exact (LOC_FRAME m m1 HLOC WM BELOW) |].
      split; [exact HS32 |]. split; [exact HAL0 |]. split; [lia |]. split; [exact HCFG | exact HIDS].
  Qed.
End PutCall.

Section PutCallErr.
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
  Hypothesis HERRD : @GzOpenSU.gz_error_spec_sU_stmtD rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.

  Lemma call_err0 : forall (A2 : Type) (m2 : gzst -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A2)
      (n2 j2 : Z) (own2 : list N) (R2 : A2 -> list N -> Prop) (Q : A2 * DS -> PState -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (lo B : Z),
    0 <= p < 2^64 -> (0 < p /\ p mod 8 = 0) ->
    (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
    GzPathS.gz_path_ok g ->
    gzrep DUSImg.psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
    GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (m2 (gz_error_m g Z_OK None None)) own2 R2 ->
    GzRunFacts.gz_lfr ZHooksD.G0 (m2 (gz_error_m g Z_OK None None)) ->
    (forall (d1 : DS) (st1 : PState) (ms1 : machine_state) (F1 : bvmap 5 word) (fc1 : bv 32),
       (forall k, bv_unsigned k <> 10 ->
          LinuxProcessSemantics.Riscv.Sem.reg_get F1 k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
       GzOpenS.gz_error_postC DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
         gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F1 fc1 LB LBL lo B p g
         (bmapS (DState.d_blocks d) LBL) m d (gz_error_m g Z_OK None None, d1) st1 ms1 ->
       implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (gz_error_m g Z_OK None None)) d1) st1 Q
         ms1) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun a => m2 a hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz 0) (wz 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz AddrUS.f_gz_error) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros until B. intros PR PAL HMEM HPATH Hrep Hheap Hpre RUN2 LFR2 K.
    assert (SW : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))).
    { destruct Hpre as ((_ & _ & _ & _ & _ & (HSC & _) & _) & _). exact (sys_cells_wf _ _ _ _ HSC). }
    destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g Z_OK (gz_blks g) HMEM (Permutation_refl _) (ZHooksS.gs0 d) SW)
      as (a1 & gh1 & es1 & E1 & LOG1 & SCH1 & CFG1 & _ & _ & _ & _ & _ & SW1 & (_ & A1)).
    subst a1.
    destruct gh1 as [tk1 sc1 cf1 sy1 er1 lg1]. cbn in SCH1, CFG1, SW1.
    subst sc1 cf1.
    destruct (RUN2 (ZHooksS.mkGS tk1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []) SW1)
      as (a2 & gh2 & es2 & E2 & LOG2 & SCH2 & CFG2 & _).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn in SCH2, CFG2.
    subst sc2 cf2.
    refine (ZliftSKitP.zliftS_seq raw_malloc raw_free DUSImg.psegsUS _ _ ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g Z_OK None) m2 d (gz_error_m g Z_OK None None) tk1 sy1 er1 lg1
              a2 tk2 sy2 er2 lg2 st _ Q _ E1 _ _ _).
    - intros l. exact (LFR2 _ _ _ E2 l).
    - eapply HERRD.
      + apply unsigned_lit. lia.
      + exact PAL.
      + reflexivity.
      + unfold gz_s32. try unfold Z_OK. lia.
      + reflexivity.
      + exact HPATH.
      + exact Hrep.
      + exact Hheap.
      + exact Hpre.
    - intros d1 st1 ms1 HP. destruct HP as (F1 & fc1 & HF1 & HP). exact (K d1 st1 ms1 F1 fc1 HF1 HP).
  Qed.
End PutCallErr.
