(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzRunFacts GzReadRunPd GzReadDecompB GzReadLfrS GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInvU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation LOOPM f fuel lenl acc g :=
  (fun hk => GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
               fuel f lenl acc g).

 
Definition TAIL (len : Z) (r : list Z * gzst) : GH -> SMG (list Z * gzst) :=
  fun hk => let '(bytes, g1) := r in
    let got := Z.of_nat (length bytes) in
    let g2 := if (negb (len - got =? 0)) && (negb (gz_eof g1 =? 0)) then gz_set_past 1 g1 else g1 in
    ZIface.sret (bytes, g2).

 
Definition KSK (f : nat) (len : Z) (r0 : Z * gzst) : GH -> SMG (list Z * gzst) :=
  fun hk => let '(rc0, g1) := r0 in
    if rc0 =? -1 then ZIface.sret ([], g1) else ZIface.sbind (LOOPM f f len [] g1 hk) (fun r => TAIL len r hk).

Section ModelFactsU.
  Context {rc : runConstT}.
  

  Variable Dr : Z.
  Variables (d0 : DS) (LB LBL0 : list block) (sp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z).
  Variable f : nat.

  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
   
  Hypothesis H_DUL : GzReadDecompB.gz_decomp_user_runPdL_stmtB.
  Hypothesis H_DUS : GzReadDecompB.gz_decomp_user_runPdS_stmtB.

   
  Lemma rmfU_looprun : forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runL 7 7 ZHooksD.G0 (LOOPM f f len [] g) (gz_blks g) (fun _ _ => True).
  Proof using H_DUL H_DUS.
    intros g LP HI.
    apply (GzRunFacts.gz_runL_weaken (GzReadReadW.Lr g) (GzReadReadW.Lr g) 7 7 ZHooksD.G0 _ (gz_blks g)
             (GzReadRun.rrelI GzReadSkipW.INVW g) (fun _ _ => True) (GzReadReadW.rdl_Lr_le7 g)
             (GzReadReadW.rdl_Lr_le7 g) (fun _ _ _ => I)).
    exact (GzReadReadW.gz_read_loop_runW GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS H_DUL H_DUS
             f f len [] g LP HI).
  Qed.

   
  Lemma rmfU_ltrun : forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runL 7 7 ZHooksD.G0
      (fun hk => ZIface.sbind (LOOPM f f len [] g hk) (fun r => TAIL len r hk)) (gz_blks g) (fun _ _ => True).
  Proof using H_DUL H_DUS.
    intros g LP HI.
    refine (GzRunFacts.gz_runL_weaken (7 + 0) (7 + 0) 7 7 ZHooksD.G0 _ (gz_blks g) (fun _ _ => True) (fun _ _ => True)
              ltac:(lia) ltac:(lia) (fun _ _ H => H) _).
    apply (GzRunFacts.gz_runL_bind 7 7 0 0 ZHooksD.G0 (LOOPM f f len [] g) (TAIL len) (gz_blks g)
             (fun _ _ => True) (fun _ _ => True) ltac:(lia) (rmfU_looprun g LP HI)).
    intros [bytes g1] kept _. unfold TAIL. cbv beta iota zeta.
    apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  Qed.

   
  Lemma rmfU_ltlfr : forall g : gzst,
    GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => ZIface.sbind (LOOPM f f len [] g hk) (fun r => TAIL len r hk)).
  Proof using Type.
    intros g.
    apply (GzRunFacts.gz_lfr_bind ZHooksD.G0 (LOOPM f f len [] g) (TAIL len)).
    - exact (GzReadLfrS.gz_read_loop_lfr_rd strerr f ZHooksD.G0 f f len [] g).
    - intros [bytes g1]. unfold TAIL. cbv beta iota zeta. apply GzRunFacts.gz_lfr_ret.
  Qed.

   
  Lemma rmfU_fueli : forall (m : mem) (d : DS) (LBL : list block) (g : gzst),
    GzReadLoopInvU.RHND LB p m d LBL g -> GzReadLoopInvU.FUELR f len g d.
  Proof using H_ENTRY.
    intros m d LBL g (_ & _ & HRE & HRW & HCP & HF2 & _).
    destruct HF2 as (HF2a & SW & _).
    pose proof H_ENTRY as HEN.
    destruct HEN as (_ & _ & _ & _ & _ & _ & E7 & _ & _ & _ & _ & _ & _ & _ & E15 & _).
    assert (FJ : GzReadFuelSPf.fj g (ZHooksS.gs0 d)).
    { apply GzReadFuelSPf.fj_intro; [exact HRE | exact HRW | exact SW | exact HCP | exact HF2a]. }
    split; [exact FJ|].
    destruct (GzReadFuelSPf.rphi_lt_fuel len g (ZHooksS.gs0 d) FJ E7) as (_ & HLT).
    apply (Z.lt_le_trans _ _ _ HLT). apply (proj1 (Nat2Z.inj_le _ _)). exact E15.
  Qed.
End ModelFactsU.
