(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokCapsSA MokTickSA MokTickKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
#[local] Abbreviation Lz := DslZlib.Lz.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


#[local] Abbreviation ZOBJ := DslZlibS.zobj.
#[local] Abbreviation DS := (dstate aptr DslZlibS.zt ZOBJ).
#[local] Abbreviation CAPS := MokCapsSA.CAPS.
Section TeardownState.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Variable LOGOK : list (aptr * Z) -> DS -> list ZHooksD.zev -> Prop.
  #[local] Abbreviation flaws := (MokPrimSA.flaws REQOK LOGOK).
  Hypothesis FL : forall Xdrv, flaws Xdrv (CAPS Xdrv).
  Lemma Forall_nthN : forall {A} (P : A -> Prop) l i dflt, Forall P l -> P dflt -> P (nthN i l dflt).
  Proof.
    intros A P l. induction l as [|x t IH]; intros i dflt HF Hd; cbn [nthN]; [exact Hd|].
    inversion HF as [|? ? Hx Ht]; subst. destruct (i =? 0)%N; [exact Hx| apply IH; assumption].
  Qed.
  Definition noblk (e : handle ZOBJ) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e) = [].
  Lemma noblk_set : forall l i v j, noblk v -> noblk (nthN j l h_empty) -> noblk (nthN j (set_nthN i l v) h_empty).
  Proof.
    induction l as [|x t IH]; intros i v j Hv Hj; cbn [set_nthN]; [exact Hj|].
    revert Hj. cbn [nthN]. destruct (i =? 0)%N; cbn [nthN]; destruct (j =? 0)%N; intros Hj;
      first [exact Hv| exact Hj| apply IH; assumption].
  Qed.
  Lemma slots_nil : forall h, (forall j, (j < N.of_nat (length h))%N -> noblk (nthN j h h_empty)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks h = [].
  Proof.
    induction h as [|e t IH]; intros Hj; [reflexivity|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in *. cbn [flat_map].
    assert (E0 : noblk e).
    { specialize (Hj 0%N). cbn [nthN N.eqb] in Hj. apply Hj. cbn [length]. lia. }
    unfold noblk in E0. rewrite E0. cbn [app]. apply IH. intros j Hjl.
    specialize (Hj (N.succ j)). cbn [nthN] in Hj.
    replace ((N.succ j =? 0)%N) with false in Hj by (symmetry; apply N.eqb_neq; lia).
    rewrite N.pred_succ in Hj. apply Hj. cbn [length]. lia.
  Qed.
  Lemma flaws_conj : forall Xdrv F (G : DS -> Prop), flaws Xdrv F -> MokPrimSA.vstable G ->
    (forall n p d, G d -> G (MokPrimSA.zpush Lz n p d)) ->
    (forall d i e, G d -> MokPrimSA.libp (h_p e) = false -> G (sd_h d (set_nthN i (d_h d) e))) ->
    (forall d log ps t, G d -> G (MokPrimSA.rplay d log ps t)) ->
    (forall d log ps gh, G d -> G (MokPrimSA.zliftS_post d log ps gh)) ->
    flaws Xdrv (fun d => F d /\ G d).
  Proof.
    intros Xdrv F G HF HGv HGz HGs HGr HGg. destruct HF as [Fv Fa Fc Fp Fkd Fki Fgz Fkg]. constructor.
    - intros d d' [H1 H2] Hv. split; [exact (Fv _ _ H1 Hv)| exact (HGv _ _ H2 Hv)].
    - intros n p d X [H1 H2] HX Hn Hl. destruct (Fa n p d X H1 HX Hn Hl) as [HR HF'].
      split; [exact HR| split; [exact HF'| exact (HGz _ _ _ H2)]].
    - intros d i [H1 H2] Hl. split; [exact (Fc d i H1 Hl)| exact (HGs d i h_empty H2 eq_refl)].
    - intros d i e [H1 H2] Hk Hl He Hb. split; [exact (Fp d i e H1 Hk Hl He Hb)| exact (HGs d i e H2 Hl)].
    - intros d i z ds a g [H1 H2] Hp Hr. destruct (Fkd d i z ds a g H1 Hp Hr) as [HL HF'].
      split; [exact HL|]. intros ps Hlen. split; [exact (HF' ps Hlen)| apply HGr; exact (HGs d i h_empty H2 eq_refl)].
    - intros d i z st a g [H1 H2] Hp Hr. destruct (Fki d i z st a g H1 Hp Hr) as [HL HF'].
      split; [exact HL|]. intros ps Hlen. split; [exact (HF' ps Hlen)| apply HGr; exact (HGs d i h_empty H2 eq_refl)].
    - intros d i g [H1 H2] Hp. exact (Fgz d i g H1 Hp).
    - intros d i g a gh [H1 H2] Hn Hl Hp Hr.
      destruct (Fkg d i g a gh H1 Hn Hl Hp Hr) as [HL HF'].
      split; [exact HL|]. intros ps Hlen. split; [exact (HF' ps Hlen)| apply HGg; exact (HGs d i h_empty H2 eq_refl)].
  Qed.
  Definition cleared_before (i : N) (d : DS) : Prop := forall j, (j < i)%N -> noblk (nthN j (d_h d) h_empty).
  Definition slots_ok (Xdrv : list (aptr * Z)) (i : N) (d : DS) : Prop := CAPS Xdrv d /\ cleared_before i d.
  Lemma GC_vm : forall i, MokPrimSA.vstable (cleared_before i).
  Proof. intros i d d' HG (_ & _ & _ & Hh & _) j Hj. rewrite Hh. exact (HG j Hj). Qed.
  Lemma GC_set : forall i d k e, cleared_before i d -> MokPrimSA.libp (h_p e) = false -> cleared_before i (sd_h d (set_nthN k (d_h d) e)).
  Proof.
    intros i d k e HG Hl j Hj. cbn [d_h sd_h]. apply noblk_set; [| exact (HG j Hj)].
    unfold noblk. destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; cbn in Hl |- *; try reflexivity; discriminate Hl.
  Qed.
  Lemma flaws_FC : forall Xdrv i, flaws Xdrv (slots_ok Xdrv i).
  Proof.
    intros Xdrv i. unfold slots_ok. apply flaws_conj; [exact (FL Xdrv)| apply GC_vm| | | |].
    - intros n p d HG. exact HG.
    - intros d k e HG Hl. exact (GC_set i d k e HG Hl).
    - intros d log ps t HG. exact HG.
    - intros d log ps gh HG. exact HG.
  Qed.
  Lemma FC_vm : forall Xdrv i, MokPrimSA.vstable (slots_ok Xdrv i).
  Proof. intros Xdrv i. destruct (flaws_FC Xdrv i) as [Hv _ _ _ _ _]. exact Hv. Qed.
  Lemma GC_succ : forall Xdrv i d, CAPS Xdrv d -> cleared_before i d -> h_kind (nthN i (d_h d) h_empty) = 0 -> cleared_before (N.succ i) d.
  Proof.
    intros Xdrv i d C HG Hk j Hj. destruct (N.lt_ge_cases j i) as [Hl|Hge]; [exact (HG j Hl)|].
    assert (j = i) as -> by lia.
    destruct C as [_ _ _ _ _ _ [_ HF] _ _].
    pose proof (Forall_nthN _ (d_h d) i h_empty HF (fun _ => eq_refl)) as E. cbv beta in E.
    unfold noblk. rewrite (E Hk). reflexivity.
  Qed.
  Lemma GC_blocks : forall Xdrv d, CAPS Xdrv d -> cleared_before 16 d -> d_blocks d = [].
  Proof.
    intros Xdrv d C HG. destruct C as [S _ _ _ _ _ [H16 _] _ _].
    assert (E : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d) = []).
    { apply slots_nil. rewrite H16. exact HG. }
    rewrite E in S. cbn [app] in S. apply Permutation_sym, Permutation_nil in S. apply map_eq_nil in S. exact S.
  Qed.
End TeardownState.
