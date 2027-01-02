(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Permutation Lia.
From stdpp Require base.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzCloseRunS GzReadM GzWriteRun GzStateBlkA SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA OIdef LibInvD DinvLiftA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU DAUSImg GzStateAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA GzInHeapSA LblNoDupA.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Section DpreA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Definition GZ_RHINV_MODEL_A : Prop :=
    forall m L p g, gz_rhinvA m L p g ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.gz_rhinv g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g.
  Hypothesis GZRM_A : GZ_RHINV_MODEL_A.
  Lemma GZOK_A : forall m L p g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrepA gz_infrepA gz_rhinvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS) m L p g ->
    List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g.
  Proof.
    intros m L p g (R & HR & HW) ND.
    destruct R as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                   & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & MSG & _ & _) & BUF & MODE & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok. split; [exact ND|]. split; [|split].
    - destruct MODE as [E|E].
      + left. split; [exact E| exact (proj1 (GZRM_A _ _ _ _ (HR E)))].
      + right. split; [exact E| exact (proj1 (proj2 (HW E)))].
    - intros Z0. apply BUF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_bufs. rewrite Z0. reflexivity.
    - intros EM. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.msg_okA in MSG.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_msg g) as [|b s]; [reflexivity|].
      destruct MSG as (NE & _). exfalso. apply NE. rewrite EM. reflexivity.
  Qed.
  Lemma GZWQ_A : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrepA gz_infrepA gz_rhinvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS) m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g.
  Proof.
    intros m L p g (_ & HR & _) E. exact (proj1 (proj2 (GZRM_A _ _ _ _ (HR E)))).
  Qed.
  Lemma GZUI_A : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrepA gz_infrepA gz_rhinvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS) m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g.
  Proof.
    intros m L p g (_ & HR & _) E. exact (proj1 (proj2 (proj2 (GZRM_A _ _ _ _ (HR E))))).
  Qed.
  Lemma GZWB_A : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrepA gz_infrepA gz_rhinvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS) m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g.
  Proof.
    intros m L p g (_ & HR & _) E. exact (proj2 (proj2 (proj2 (GZRM_A _ _ _ _ (HR E))))).
  Qed.
  Lemma dpre_of_minvSA : forall F RNG (d : DS) st m,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.MemInvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AI F RNG d st m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d.
  Proof.
    intros F RNG d st m (c & LA & LBL & errv & V & REL & WF & CH & SCR & AH & LR
      & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS & _) DI.
    destruct LR as (HA & LX).
    destruct LX as (_ & (_ & SLOTS) & LBLR & PERM & _ & _ & HLEN & _ & _ & _ & _).
     
    assert (GZS : forall i g,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
      (i < 16)%N /\ exists L p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrepA gz_infrepA gz_rhinvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS) m L p g).
    { intros i g Hg.
      assert (Hi : (i < 16)%N).
      { destruct (N.lt_ge_cases i 16) as [H|H]; [exact H|]. exfalso.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth, nth_overflow in Hg by (rewrite HLEN; lia). discriminate. }
      split; [exact Hi|].
      pose proof (SLOTS (N.to_nat i) ltac:(lia)) as (_ & _ & R).
      rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty), Hg in R.
      do 2 eexists. exact (proj1 R). }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_intro.
    - exact PERM.
    -  
      intros i g Hg. destruct (GZS i g Hg) as (Hi & L & p & HINV).
      apply (GZOK_A _ _ _ _ HINV).
      assert (NDL : List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL)).
      { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.lbl_ptr_nodupA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_lb F) LA LBL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_fk F)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ AH)). }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzInHeapSA.gz_in_heap_slotSA d LBL i g Hg
                    (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_ids _ DI)) PERM LBLR NDL) as (ND & _).
      exact (proj1 (stdpp.base.NoDup_ListNoDup _) ND).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SysCellsP.sys_cells_wf _ _ _ _ SYS).
    - intros i g Hg E. destruct (GZS i g Hg) as (_ & L & p & HINV). exact (GZWQ_A _ _ _ _ HINV E).
    - intros i g Hg E. destruct (GZS i g Hg) as (_ & L & p & HINV). exact (GZUI_A _ _ _ _ HINV E).
    - intros i g Hg E. destruct (GZS i g Hg) as (_ & L & p & HINV). exact (GZWB_A _ _ _ _ HINV E).
  Qed.
End DpreA.
