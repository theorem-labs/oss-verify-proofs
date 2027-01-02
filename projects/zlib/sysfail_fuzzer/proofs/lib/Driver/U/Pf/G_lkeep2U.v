(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzKeepSeqP GzLkeepSeqP GzBmapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From stdpp Require base.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).

Lemma lkeep_wrap : forall (A : Type) (M : GH -> ZIface.SM ZHooksS.zgS A) (n j : Z) (own : list N)
    (R : A -> list N -> Prop) (d : DS) (st : PState) (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  GzRunFacts.gz_runL n j ZHooksD.G0 M own R ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  stdpp.base.NoDup own -> incl own (map fst (DState.d_blocks d)) -> List.NoDup (map fst (DState.d_blocks d)) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + n <= 2^32 ->
  implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 M d) st
    (fun r s ms' => GzKeepSeqP.gz_oldkeep d (snd r) -> Q r s ms') ms ->
  implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 M d) st Q ms.
Proof.
  intros A M n j own R d st Q ms RUN SW ND INC NDB IDS A0 AR H.
  eapply implM_mono.
  - exact (GzKeepSeqP.zliftS_oldkeep_runLd raw_malloc raw_free DUSImg.psegsUS A ZHooksD.G0 M (fun _ => n) j d own R n st
             _ ms (GzRunFacts.gz_runLd_of_runL n j ZHooksD.G0 M own R RUN) SW (fun _ => Z.le_refl n)
             (proj1 (stdpp.base.NoDup_ListNoDup _) ND) INC NDB IDS
             A0 AR H).
  - intros r s ms' (HQ & OK). exact (HQ OK).
Qed.

Section LkeepComp.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.

  Lemma lkeep_comp : forall (d d1 d3 : DS) (LBL LBL1 LBL3 LB1 : list block) (st1 : PState) (m1 : mem),
    lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks d1) LBL1 -> RHEAP st1 (LB1 ++ LBL1) m1 ->
    GzCallP.gz_lkeep bmapS d d1 LBL LBL1 -> GzCallP.gz_lkeep bmapS d1 d3 LBL1 LBL3 ->
    GzKeepSeqP.gz_oldkeep d1 d3 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 ->
    GzCallP.gz_lkeep bmapS d d3 LBL LBL3.
  Proof using BKEEP NODUP.
    intros d d1 d3 LBL LBL1 LBL3 LB1 st1 m1 R0 R1 HR K1 K3 OK IDS AN.
    apply (GzLkeepSeqP.gz_lkeep_trans RHEAP lbl_relS bmapS BKEEP NODUP d d1 d3 LB1 LBL LBL1 LBL3 st1 m1 R0 R1 HR K1 K3).
    intros x e L0 L3.
    apply (OK x e); [| exact L3].
    pose proof (proj1 (Forall_forall _ _) IDS (x, e) (GzKeepSeqP.lookup_some_mem_k _ x e L0)) as XL. cbn [fst] in XL.
    lia.
  Qed.
End LkeepComp.
