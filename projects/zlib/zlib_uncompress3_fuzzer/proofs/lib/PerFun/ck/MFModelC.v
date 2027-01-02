(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/TargetSafe.v (lines 16-21, 25-28, 31-62),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelInv.v (lines 17-26, 35-53, 55-58,
   72-136, 141-182, 190-223, 252-257, 262-266, 273-286, 310-350, 357-385, 390-475, 490-491, 502-522) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelOK.v (lines 17-39 and 41-51:
   prog_model_ok and its two plain instances, here prog_model_ok_mf and prog_model_ok_plain_mf, at every budget and
   without the bounds only never_forced read), all at theorem-labs/oss-verify-proofs@07c9dc0b0c67: the program's model
   invariant over the may-fail node relation, each name with the suffix _mf, mspecP and its rules read as mspec_mf,
   TargetSafe's M written Monad.M, and nstep_exit_none given its arguments in exit_model_spec_mf; prog_model_ok_fo is
   new; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof
   using lines that clear unused section variables on 8 section lemmas; it now imports
   asan_agrees_alloc_forced_only/Spec/KStep.v (for splits), which holds the kept copy; the Requires of MFNodes and
   MFSafe removed, as other Requires of this file already load them (the Imports of MFNodes and MFSafe kept);
   Spec/TargetSafe left out of the Require lines (Spec/TargetSafe.v is deleted). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: in prog_with_GI_mf each premise of the main-model lemma gets its own tactic, in
   order, instead of a search over all of them. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/PTotal.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its Require of Spec/RSim made one of ck/PATot (RSim's tglob and
   STOT, word for word), so that it does not load Spec/RSim; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 17
   section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivPA.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: lines 97-98, 108-115, 156-157, 264-268, 280-281, 305-316, 319-327,
   334-339, 422-427, 430-433, 439 and 442-459, some renamed (PasA, AIP, P_malloc, P_free, treeA here PasM, AIM,
   M_malloc, M_free, progM) and some changed (tglob_prog, AIM_init and the Start section over any image with img_ok, at
   every budget from 2 GiB); the other lemmas are new; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 2 section
   lemmas; a duplicate definition deleted (one copy is kept in asan_agrees_alloc_forced_only/Spec/LB_Raw.v); it now
   imports asan_agrees_alloc_forced_only/Spec/LB_Raw.v (for GT), which holds the kept copy. *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; comments that gave
   a merged file's path give its new place; lines that got too long are broken; 9 comments are reworded in the modules
   MFModel (5), PTotal (2), PAMusl (2); a new comment says what the modules hold; the proofs are the sources' own; the
   sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/MFModel.v,
   sha256 75dd18729b579a294f007bffba92b75561516c0d7d98a8f899157d6f3f4e19f8;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PTotal.v,
   sha256 ab0753945ef4244ba9a37edc0ecc2b519ed3989c8136a7b8976f61172e9a1c57;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PAMusl.v,
   sha256 a6ed292178e8a030123e4e726d65b771f45cd9f542a7a36433b80822f19a19de. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/ck/ModelMayFailSafetyAndMallocngTraces.v, SHA-256
   7395ee4d0d0573d010d064b8fe0f66d90d0020dc322971f5e2741f67cb08731d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/CLogic.v, SHA-256
   794ce967512552c492668a436fcb43d78bbfe88d886c9c4f91348c7e05ddcf24 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/TargetSafeC.v, SHA-256
   f56181156c34289f11376d607c49b7851b6a6c10dfc3e574ea067351e0eeafe8 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelInvC.v, SHA-256
   7b79d6c4eb6e20d0e150d4947cd8740db9a458ca37c5fce8ef17f9c520f8b0e5; the model's safety when the kernel may refuse
   memory, with the program's choice left open: rules and lemmas of the four sources, renamed; lemmas name the section
   variables that they use; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/MFModelC.v, SHA-256
   ccdd2a03784ff2a12e83d808c506e45d4404364b99e35315b9cfef8c53051383; with the module paths of this target. *)
(** * ck/MFModelC: the program's model is safe whatever the kernel refuses

    [ck/MayFailSetting] has the program model's step where every memory call may be refused, [nstep_mf], and the program
    logic over it, [mspec_mf].  Here the program's model with its choice left open ([Spec/CRSimAnd7More.ProgC]) is safe
    over that
      step:
    [prog_model_ok_mf_D], for either branch at every choice.
    - The driver's reading loop and its output: the lemmas with the ending [_mf] over an ownership invariant, and [GI]
      of
      [Spec/LB_WNtfAnd7More.ModelInv] as that invariant.
    - The choice: [cspec_mf], which asks [mspec_mf] of every way to close the choices. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  RegsEquivAnd2More InitMem CTree.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    RegsEquivAnd2More.Image
  InitMem CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require KStepAnd2More
  Prelim
  StdioAnd5More RSimAnd8More STree MallocAnd3More ClientAndClientDecide Harness CRSimAnd7More AsanProgDepsAnd2More
  Prog KInv KEv LB_WNtfAnd7More ModelInvCAndLB_Proph_data ImgFacts.
Import KStepAnd2More.KStep Prelim StdioAnd5More.Monad StdioAnd5More.MSafe RSimAnd8More.CMonad RSimAnd8More.CLogic
  STree MallocAnd3More.Malloc StdioAnd5More.Stdio KStepAnd2More.PState ClientAndClientDecide.Client
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
    CRSimAnd7More.HarnessC
  AsanProgDepsAnd2More.Adapter CRSimAnd7More.AdapterC StdioAnd5More.Driver CRSimAnd7More.DriverC
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog CRSimAnd7More.ProgC
    KInv
  RSimAnd8More.KLink KEv LB_WNtfAnd7More.ModelInv ModelInvCAndLB_Proph_data.ModelInvC ImgFacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require Import
  ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require MayFailSetting MFKEv.
Import MayFailSetting.MFNodes MayFailSetting.MFSafe MFKEv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Abbreviation M := StdioAnd5More.Monad.M.

(** ** The driver's reading loop, over any ownership invariant *)

Section DriverSpec.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> StdioAnd5More.Monad.M St (option ptr).
Variable drv_free : ptr -> StdioAnd5More.Monad.M St unit.
Variable read_stage : Z.
Variable own : list ptr -> assn St.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspec_mf (own X) (drv_malloc n) (fun r s mo => match r with Some p => own (p :: X) s mo /\ n < 2^63 | None => own X s
    mo end).
Hypothesis Hdf : forall X p, mspec_mf (own (p :: X)) (drv_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hdiag : forall X d, diag_ok d -> mspec_mf (own X) (io_diag io d) (fun _ => own X).
Hypothesis Hexit : forall X, mspec_mf (own X) (io_exit io) (fun _ => own X).
Hypothesis Hown_minv : forall X s mo, own X s mo -> minv mo /\ m_halted mo = None.
Hypothesis Hown_fds : forall X s mo mo', own X s mo ->
  m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> own X s mo'.

Lemma own_after_node_mf : forall X s mo n rsp mo' evs,
  own X s mo -> nstep_mf n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> own X s mo'.
Proof using St ptr own Hown_minv Hown_fds. ltac2:(PinC.pin_clear [@St; @ptr; @own; @Hown_minv; @Hown_fds]).
  intros X s mo n rsp mo' evs Ho Hst Hvm. destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved_mf n mo rsp mo' evs Hmi Hh Hst) as [Hh' Hmi']. eapply Hown_fds; eauto.
Qed.

Definition rd_inv (X : list ptr) (st : rd_st) : assn St := fun s mo =>
  own (rd_buf st :: X) s mo
  /\ zlength (rd_content st) <= rd_cap st
  /\ (exists k, (k <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat k)).

Lemma read_loop_body_spec_mf : forall X fd path st,
  zlength path <= ARG_MAX_LEN -> 0 <= fd ->
  mspec_mf (rd_inv X st) (read_loop_body io drv_malloc drv_free read_stage fd path st)
        (fun r s mo => match r with
                       | inl st' => rd_inv X st' s mo /\ (rd_meas st' < rd_meas st)%nat
                       | inr RdExit => exists X', own X' s mo
                       | inr (RdDone buf content) => own (buf :: X) s mo /\ zlength content <= MAX_INPUT
                       end).
Proof using St ptr io drv_malloc drv_free read_stage own Hdm Hdf Hperm Hdiag Hown_minv Hown_fds. ltac2:(PinC.pin_clear
  [@St; @ptr; @io; @drv_malloc; @drv_free; @read_stage; @own; @Hdm; @Hdf; @Hperm; @Hdiag; @Hown_minv; @Hown_fds; @p]).
  intros X fd path st Hpath Hfd. unfold read_loop_body.
  eapply mspec_bind_mf with
    (Q1 := fun g s mo => match g with
                         | None => exists X', own X' s mo
                         | Some st1 => rd_inv X st1 s mo /\ rd_content st1 = rd_content st /\ zlength (rd_content st) <
                           rd_cap st1
                         end).
  { apply mspec_if_pre_mf.
    - apply mspec_if_pre_mf.
      + eapply mspec_seq_mf; [eapply mspec_pre_mf; [apply Hdiag; exact I|]|].
        { intros s mo [[[Ho _] _] _]. exact Ho. }
        intros _. apply mspec_ret_mf. intros s mo Ho. exists (rd_buf st :: X). exact Ho.
      + apply mspec_pointwise_mf. intros s0 mo0 [[(Ho0 & Hlen & k & Hk & Hcap) Heq] Hlt].
        apply Z.eqb_eq in Heq. apply Z.leb_gt in Hlt.
        pose proof (pow2_le_1024 k Hk) as Hp.
        eapply mspec_bind_mf. { eapply mspec_pre_mf; [apply Hdm; lia|]. intros s mo [-> ->]. exact Ho0. }
        intros [nb|]; cbn beta iota.
        * apply mspec_pure_mf. intros _. eapply mspec_seq_mf.
          { eapply mspec_pre_mf; [apply (Hdf (nb :: X) (rd_buf st))|].
            intros s mo Ho. eapply Hperm; [apply perm_swap| exact Ho]. }
          intros _. apply mspec_ret_mf. intros s mo Ho. cbn. unfold rd_inv. cbn. splits; auto; try lia.
          exists (S k). split; [unfold MAX_INPUT in Hlt; assert (k <> 10)%nat by (intros ->; cbn in Hcap; lia); lia|].
          rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
        * eapply mspec_seq_mf; [apply Hdiag; exact I|]. intros _. apply mspec_ret_mf. intros s mo Ho. exists (rd_buf st
          :: X). exact Ho.
    - apply mspec_ret_mf. intros s mo [[Ho [Hlen Hk]] Hne]. apply Z.eqb_neq in Hne. split; [|split; [reflexivity|lia]].
      split; [exact Ho|]. auto. }
  intros [st1|]; cbn beta iota.
  2:{ apply mspec_ret_mf. intros s mo H. exact H. }
  apply mspec_pointwise_mf. intros s1 mo1 ((Ho & Hlen & k & Hk & Hcap) & Hct & Hlt).
  pose proof (pow2_le_1024 k Hk) as Hp.
  set (want0 := rd_cap st1 - zlength (rd_content st)).
  set (want := if 65536 <? want0 then 65536 else want0).
  assert (Hwant : 0 < want <= want0 /\ want <= 65536).
  { subst want want0. destruct (Z.ltb_spec 65536 (rd_cap st1 - zlength (rd_content st))); lia. }
  apply mspec_bind_mf with (Q1 := fun a s mo => s = s1 /\ own (rd_buf st1 :: X) s mo /\
                       match a with RdErr _ => True | RdData bs => zlength bs <= want end).
  { apply mspec_sys_mf. intros s mo [-> ->]. split; [exact I|].
    intros rsp mo' evs Hst.
    pose proof (nstep_dec_read fd _ want mo1 rsp mo' evs ltac:(unfold MAX_INPUT, zlength in *; lia) Hst) as (_ & a &
      Hdec & Ha).
    exists a. split; [exact Hdec|].
    cbn beta. split; [reflexivity|].
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
    { destruct a as [e|bs]; [destruct Ha as [-> _]; reflexivity|].
      destruct Ha as (p & off & data & _ & _ & _ & ->). reflexivity. }
    split; [eapply own_after_node_mf; eauto|].
    destruct a as [e|bs]; [exact I|]. destruct Ha as (p & off & data & _ & _ & -> & _).
    unfold zlength. pose proof (length_file_read_le_count data off want ltac:(unfold zlength, MAX_INPUT in *; lia)).
      lia. }
  intros [e|bs]; cbn beta iota.
  - eapply mspec_seq_mf. { eapply mspec_pre_mf; [apply Hdiag; exact Hpath|]. intros s mo (_ & Ho' & _). exact Ho'. }
    intros _. apply mspec_ret_mf. intros s mo Ho'. exists (rd_buf st1 :: X). exact Ho'.
  - apply mspec_if_mf; intros C.
    + apply mspec_ret_mf. intros s mo (-> & Ho' & _). split; [exact Ho'|]. rewrite Hct. unfold MAX_INPUT in *. lia.
    + apply mspec_ret_mf. intros s mo (-> & Ho' & Hbs). apply Nat.eqb_neq in C.
      assert (1 <= zlength bs) by (unfold zlength in *; destruct bs; cbn in *; [congruence|lia]).
      split.
      * unfold rd_inv. cbn. split; [exact Ho'|]. rewrite zlength_app, zlength_u8s, Hct. split; [lia|]. exists k. auto.
      * unfold rd_meas. cbn. rewrite zlength_app, zlength_u8s, Hct. unfold MAX_INPUT in *. lia.
Qed.

Lemma read_all_spec_mf : forall X path, zlength path <= ARG_MAX_LEN ->
  mspec_mf (own X) (read_all io drv_malloc drv_free read_stage path)
        (fun r s mo => match r with
                       | RdExit => exists X', own X' s mo
                       | RdDone buf content => own (buf :: X) s mo /\ zlength content <= MAX_INPUT
                       end).
Proof using St ptr io drv_malloc drv_free read_stage own Hdm Hdf Hperm Hdiag Hown_minv Hown_fds. ltac2:(PinC.pin_clear
  [@St; @ptr; @io; @drv_malloc; @drv_free; @read_stage; @own; @Hdm; @Hdf; @Hperm; @Hdiag; @Hown_minv; @Hown_fds]).
  intros X path Hpath. unfold read_all.
  apply mspec_bind_mf with (Q1 := fun r s mo => own X s mo /\ match r with SVal fd => 0 <= fd | SErr _ => True end).
  { apply mspec_sys_mf. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
    destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
    pose proof (nstep_dec_open _ mo rsp mo' evs Hmi Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|]. cbn beta.
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo).
    { destruct a as [e|fd]; [destruct Ha as [-> _]; reflexivity|]. destruct Ha as (_ & _ & _ & ent & _ & ->).
      reflexivity. }
    split; [eapply own_after_node_mf; eauto|]. destruct a as [e|fd]; [exact I|]. lia. }
  intros [e|fd]; cbn beta iota.
  - apply mspec_pure_mf. intros _. eapply mspec_seq_mf; [apply Hdiag; exact Hpath|]. intros _. apply mspec_ret_mf.
    intros s mo Ho. exists X. exact Ho.
  - apply mspec_pure_mf. intros Hfd. eapply mspec_bind_mf; [apply Hdm; lia|]. intros [buf|]; cbn beta iota.
    2:{ eapply mspec_seq_mf; [apply Hdiag; exact I|]. intros _. apply mspec_ret_mf. intros s mo Ho. exists X. exact Ho.
      }
    apply mspec_pure_mf. intros _.
    eapply mspec_bind_mf.
    + eapply mspec_pre_mf.
      * apply (mspec_loop_mf (read_loop_body io drv_malloc drv_free read_stage fd path) (rd_inv X)
                 (fun r s mo => match r with RdExit => exists X', own X' s mo
                                | RdDone buf content => own (buf :: X) s mo /\ zlength content <= MAX_INPUT end)
                 rd_meas).
        { intros st. eapply mspec_post_mf; [apply read_loop_body_spec_mf; [exact Hpath| exact Hfd]|].
          intros [st'|[|b c]] s mo H; exact H. }
        unfold rd_meas, READ_FUEL. cbn [rd_content]. unfold zlength. cbn [length Z.of_nat]. unfold MAX_INPUT. lia.
      * intros s mo Ho. unfold rd_inv. cbn. split; [exact Ho|]. split; [unfold zlength; cbn; lia|]. exists 0%nat. split;
        [lia|reflexivity].
    + intros [|buf' content]; cbn beta iota; [apply mspec_ret_mf; intros s mo H; exact H|].
      apply mspec_pointwise_mf. intros s1 mo1 [Ho1 Hlen].
      eapply mspec_bind_mf with (Q1 := fun _ s mo => own (buf' :: X) s mo).
      * apply mspec_sys_mf. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
        pose proof (nstep_dec_close fd mo1 rsp mo' evs Hst) as (_ & a & Hdec & Ha).
        exists a. split; [exact Hdec|]. cbn beta.
        assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
        { destruct a as [e|v]; [destruct Ha as (_ & -> & _); reflexivity|]. destruct Ha as (_ & _ & ->). reflexivity. }
        eapply own_after_node_mf; eauto.
      * intros _. apply mspec_ret_mf. intros s mo Ho. split; [exact Ho| exact Hlen].
Qed.

Lemma exit_model_spec_mf : forall code,
  mspec_mf (fun s mo => exists X, own X s mo) (StdioAnd5More.Driver.exit_model io code) (fun _ _ _ => False).
Proof using St ptr io own Hexit. ltac2:(PinC.pin_clear [@St; @ptr; @io; @own; @Hexit]).
  intros code. unfold StdioAnd5More.Driver.exit_model. eapply mspec_seq_mf with (R := fun s mo => exists X, own X s mo).
  - apply mspec_exI_mf. intros X. eapply mspec_post_mf; [apply Hexit|]. intros a s mo Ho. exists X. exact Ho.
  - intros _. apply mspec_sys_mf. intros s mo _. split; [exact I|]. intros rsp mo' evs Hst. destruct (nstep_exit_none
    code mo rsp mo' evs Hst).
Qed.
End DriverSpec.

(** ** The output and the allocator, with [GI] as the invariant *)

Lemma GI_after_node_mf : forall X s mo n rsp mo' evs,
  GI X s mo -> nstep_mf n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> GI X s mo'.
Proof.
  intros X s mo n rsp mo' evs Ho Hst Hvm. destruct (GI_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved_mf n mo rsp mo' evs Hmi Hh Hst) as [Hh' Hmi']. eapply GI_fds; eauto.
Qed.

Lemma raw_malloc_GI_mf : forall X n, 0 <= n ->
  mspec_mf (GI X) (raw_malloc n) (fun r s mo => match r with Some p => GI (p :: X) s mo /\ n < 2^63 | None => GI X s mo
    end).
Proof. intros. apply raw_malloc_spec_mf; [apply frame_ok_Gso| assumption]. Qed.
Lemma raw_free_GI_mf : forall X p, mspec_mf (GI (p :: X)) (raw_free p) (fun _ => GI X).
Proof. intros. apply raw_free_spec_mf. apply frame_ok_Gso. Qed.

Lemma alloc_init_GI_mf : forall X bm, mspec_mf (GI X) (alloc_init bm) (fun _ => GI X).
Proof. intros X bm. unfold alloc_init, target_alloc_init. apply mspec_ret_mf. intros s mo H; exact
  H. Qed.
Lemma alloc_count_GI_mf : forall X, mspec_mf (GI X) alloc_count (fun _ => GI X).
Proof. intros X. unfold alloc_count, target_alloc_count. apply mspec_ret_mf. intros s mo H; exact
  H. Qed.

Lemma startup_GI_mf : forall X, mspec_mf (GI X) startup (fun _ => GI X).
Proof.
  intros X. unfold startup. eapply mspec_seq_mf; [|intros _; apply mspec_ret_mf; intros s mo H; exact H].
  apply mspec_sys_mf. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
  destruct (GI_minv _ _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  exists t. split; [exact Hdec|]. eapply GI_after_node_mf; [exact Ho| exact Hst|].
  destruct Hmo as [[_ ->]|[_ ->]]; reflexivity.
Qed.

Lemma stdio_write_loop_GI_mf : forall X fd fuel iov,
  (length (concat iov) < fuel)%nat -> Z.of_nat (length (concat iov)) < 2^63 ->
  mspec_mf (GI X) (stdio_write_loop fuel fd iov) (fun _ => GI X).
Proof.
  intros X fd fuel. induction fuel as [|fuel IH]; intros iov Hf Hb; [lia|].
  cbn [stdio_write_loop].
  eapply mspec_bind_mf with (Q1 := fun cnt s mo => GI X s mo /\
     ((length (concat iov) = 0%nat /\ cnt = 0) \/ 1 <= cnt <= Z.of_nat (length (concat iov)))).
  - apply mspec_sys_mf. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
    pose proof (nstep_dec_writev fd (map to_bytes iov) mo rsp mo' evs ltac:(rewrite length_concat_to_bytes; lia) Hst) as
      (k & Hdec & Hk & -> & _).
    rewrite length_concat_to_bytes in Hdec, Hk. exists k. rewrite iov_total_eq. split; [exact Hdec|]. split; [exact Ho|
      exact Hk].
  - intros cnt. apply mspec_if_pre_mf.
    + apply mspec_ret_mf. intros s mo [[H _] _]. exact H.
    + apply mspec_pointwise_mf. intros s0 mo0 [[Ho Hk] Hne]. rewrite iov_total_eq in Hne. apply Z.eqb_neq in Hne.
      assert (1 <= cnt /\ (0 < length (concat iov))%nat) as [H1 H2] by (destruct Hk as [[? ?]|?]; lia).
      pose proof (iov_advance_shrinks iov cnt H1 H2).
      eapply mspec_pre_mf; [apply IH; lia|]. intros s mo [-> ->]. exact Ho.
Qed.

Lemma stdio_write_GI_mf : forall X fd buf s, zlength buf + zlength s <= WRITE_MAX ->
  mspec_mf (GI X) (stdio_write fd buf s) (fun _ => GI X).
Proof.
  intros X fd buf s Hlen. unfold stdio_write.
  destruct (Z.ltb_spec WRITE_MAX (zlength buf + zlength s)); [lia|].
  assert (E : length (concat (match buf with [] => [s] | _ :: _ => [buf; s] end)) = (length buf + length s)%nat).
  { destruct buf; cbn; rewrite ?app_nil_r, ?length_app; cbn; lia. }
  apply stdio_write_loop_GI_mf; rewrite E; unfold zlength, WRITE_MAX in *; lia.
Qed.

Lemma upd_so_GI_mf : forall X f,
  mspec_mf (fun s mo => GI X s mo /\ so_ok (f (ps_so s))) (upd_so ps_so set_so_ps f)
        (fun _ s mo => GI X s mo /\ exists so0, ps_so s = f so0).
Proof.
  intros X f. unfold upd_so. apply mspec_upd_mf'. intros s mo [Ho Hok]. split; [apply GI_set_so; [exact Ho| exact
    Hok]|]. cbn. eauto.
Qed.

Lemma rd_so_GI_mf : forall (X : list bptr) (P : assn PState), mspec_mf P (rd_so ps_so) (fun so s mo => P s mo /\ so =
  ps_so s).
Proof.
  intros X P. unfold rd_so. eapply mspec_bind_mf; [apply mspec_get_mf|]. intros s0. apply mspec_ret_mf.
  intros s mo [-> Ho]. split; [exact Ho| reflexivity].
Qed.

Lemma stdout_stdio_write_GI_mf : forall X s, zlength s <= PIECE_MAX ->
  mspec_mf (GI X) (stdout_stdio_write ps_so set_so_ps s) (fun _ s mo => GI X s mo /\ so_buf (ps_so s) = []).
Proof.
  intros X s Hs. unfold stdout_stdio_write. eapply mspec_bind_mf; [apply (rd_so_GI_mf X)|]. intros so.
  apply mspec_pointwise_mf. intros s1 mo1 [Ho ->]. pose proof (GI_so_ok _ _ _ Ho) as Hok. unfold so_ok, STDOUT_BUFSIZ in
    Hok.
  eapply mspec_seq_mf. { eapply mspec_pre_mf; [apply stdio_write_GI_mf; unfold PIECE_MAX, WRITE_MAX in *; lia|]. intros
    s' mo' [-> ->]; exact Ho. }
  intros _. eapply mspec_conseq_mf; [apply upd_so_GI_mf| |].
  - intros s' mo' Ho'. split; [exact Ho'|]. unfold so_ok, zlength, STDOUT_BUFSIZ; cbn; lia.
  - intros [] s' mo' [Ho' [so0 ->]]. split; [exact Ho'| reflexivity].
Qed.

Lemma stdout_writefn_GI_mf : forall X s, zlength s <= PIECE_MAX ->
  mspec_mf (GI X) (stdout_writefn ps_so set_so_ps s) (fun _ s mo => GI X s mo /\ so_buf (ps_so s) = []).
Proof.
  intros X s Hs. unfold stdout_writefn. eapply mspec_bind_mf; [apply (rd_so_GI_mf X)|]. intros so.
  apply mspec_pointwise_mf. intros s1 mo1 [Ho ->].
  eapply mspec_seq_mf with (R := GI X).
  - destruct (so_first (ps_so s1)).
    + eapply mspec_seq_mf.
      { eapply mspec_conseq_mf; [apply upd_so_GI_mf| |]; [intros s' mo' [-> ->]; split; [exact Ho| exact (GI_so_ok _ _ _
        Ho)]| intros [] s' mo' [H _]; exact H]. }
      intros _. eapply mspec_bind_mf with (Q1 := fun r s mo => GI X s mo /\ match r with SErr _ => True | SVal _ =>
        False end).
      * apply mspec_sys_mf. intros s' mo' Ho'. split; [exact I|]. intros rsp mo'' evs Hst.
        pose proof (nstep_dec_ioctl 1 TIOCGWINSZ mo' rsp mo'' evs Hst) as (Hdec & -> & _).
        eexists. split; [exact Hdec|]. split; [exact Ho'| exact I].
      * intros [e|v]; [| intros s' mo' [_ []]].
        eapply mspec_conseq_mf; [apply upd_so_GI_mf| |]; [intros s' mo' [H _]; split; [exact H| exact (GI_so_ok _ _ _
          H)]| intros [] s' mo' [H _]; exact H].
    + apply mspec_ret_mf. intros s' mo' [-> ->]; exact Ho.
  - intros _. apply stdout_stdio_write_GI_mf. exact Hs.
Qed.

Lemma stdout_towrite_GI_mf : forall X, mspec_mf (GI X) (stdout_towrite ps_so set_so_ps) (fun _ => GI X).
Proof.
  intros X. unfold stdout_towrite. eapply mspec_conseq_mf; [apply upd_so_GI_mf| |].
  - intros s mo Ho. split; [exact Ho|]. pose proof (GI_so_ok _ _ _ Ho) as Hok. destruct (so_active (ps_so s)); [exact
    Hok|].
    unfold so_ok, zlength, STDOUT_BUFSIZ; cbn; lia.
  - intros [] s mo [H _]; exact H.
Qed.

Lemma stdout_fwritex_GI_mf : forall X s, zlength s <= PIECE_MAX ->
  mspec_mf (GI X) (stdout_fwritex ps_so set_so_ps s) (fun _ => GI X).
Proof.
  intros X s Hs. unfold stdout_fwritex.
  eapply mspec_seq_mf; [apply stdout_towrite_GI_mf|]. intros _.
  eapply mspec_bind_mf; [apply (rd_so_GI_mf X)|]. intros so.
  apply mspec_pointwise_mf. intros s1 mo1 [Ho ->]. pose proof (GI_so_ok _ _ _ Ho) as Hok. unfold so_ok, STDOUT_BUFSIZ in
    Hok.
  apply mspec_if_mf; intros C1.
  { eapply mspec_conseq_mf; [apply stdout_writefn_GI_mf; exact Hs| intros s' mo' [-> ->]; exact Ho| intros [] s' mo' [H
    _]; exact H]. }
  apply Z.ltb_ge in C1.
  destruct (so_lbf_nl (ps_so s1)).
  - set (i := after_last_nl s).
    eapply mspec_seq_mf with (R := fun s' mo => GI X s' mo /\ zlength (so_buf (ps_so s')) + zlength (skipn (Z.to_nat i)
      s) <= STDOUT_BUFSIZ).
    + destruct (0 <? i).
      * eapply mspec_conseq_mf; [apply stdout_writefn_GI_mf; pose proof (zlength_firstn_le' (Z.to_nat i) s); lia| intros
        s' mo' [-> ->]; exact Ho|].
        intros [] s' mo' [H Hb]. split; [exact H|]. rewrite Hb. pose proof (zlength_skipn_le (Z.to_nat i) s). unfold
          zlength, STDOUT_BUFSIZ in *; cbn; lia.
      * apply mspec_ret_mf. intros s' mo' [-> ->]. split; [exact Ho|]. pose proof (zlength_skipn_le (Z.to_nat i) s).
        unfold STDOUT_BUFSIZ in *; lia.
    + intros _. eapply mspec_conseq_mf; [apply upd_so_GI_mf| |]; [| intros [] s' mo' [H _]; exact H].
      intros s' mo' [H Hb]. split; [exact H|]. unfold so_ok. cbn. rewrite zlength_app. exact Hb.
  - eapply mspec_conseq_mf; [apply upd_so_GI_mf| |]; [| intros [] s' mo' [H _]; exact H].
    intros s' mo' [-> ->]. split; [exact Ho|]. unfold so_ok. cbn. rewrite zlength_app. unfold STDOUT_BUFSIZ in *; lia.
Qed.

Lemma out_pieces_GI_mf : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec_mf (GI X) (out_pieces ps_so set_so_ps ps) (fun _ => GI X).
Proof.
  intros X ps Hps. induction Hps as [|p ps Hp Hps IH]; cbn [out_pieces].
  - apply mspec_ret_mf. intros s mo H; exact H.
  - eapply mspec_seq_mf; [apply stdout_fwritex_GI_mf; exact Hp|]. intros _. exact IH.
Qed.

Lemma stdout_vprintf_GI_mf : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec_mf (GI X) (stdout_vprintf ps_so set_so_ps ps) (fun _ => GI X).
Proof.
  intros X ps Hps. unfold stdout_vprintf. eapply mspec_seq_mf; [apply stdout_towrite_GI_mf|]. intros _. apply
    out_pieces_GI_mf. exact Hps.
Qed.

Lemma stdout_exit_flush_GI_mf : forall X, mspec_mf (GI X) (stdout_exit_flush ps_so set_so_ps) (fun _ => GI X).
Proof.
  intros X. unfold stdout_exit_flush. eapply mspec_bind_mf; [apply (rd_so_GI_mf X)|]. intros so.
  apply mspec_pointwise_mf. intros s1 mo1 [Ho ->]. destruct (0 <? _).
  - eapply mspec_conseq_mf; [apply stdout_writefn_GI_mf; unfold zlength, PIECE_MAX; cbn; lia| intros s' mo' [-> ->];
    exact Ho| intros [] s' mo' [H _]; exact H].
  - apply mspec_ret_mf. intros s' mo' [-> ->]; exact Ho.
Qed.

Lemma stderr_pieces_GI_mf : forall X ps buf, zlength buf <= INTERNAL_BUFSIZ -> Forall (fun p => zlength p <= PIECE_MAX)
  ps ->
  mspec_mf (GI X) (stderr_pieces buf ps) (fun buf' s mo => GI X s mo /\ zlength buf' <= INTERNAL_BUFSIZ).
Proof.
  intros X ps. induction ps as [|p ps IH]; intros buf Hbuf Hps; cbn [stderr_pieces].
  - apply mspec_ret_mf. intros s mo H. auto.
  - inversion Hps; subst. unfold INTERNAL_BUFSIZ, PIECE_MAX in *. apply mspec_if_mf; intros C.
    + eapply mspec_seq_mf; [apply stdio_write_GI_mf; unfold zlength, WRITE_MAX in *; lia|]. intros _. apply IH; [unfold
      zlength; cbn; lia| assumption].
    + apply Z.ltb_ge in C. apply IH; [rewrite zlength_app; lia| assumption].
Qed.

Lemma stderr_fprintf_GI_mf : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec_mf (GI X) (stderr_fprintf ps) (fun _ => GI X).
Proof.
  intros X ps Hps. unfold stderr_fprintf. eapply mspec_bind_mf; [apply stderr_pieces_GI_mf; [unfold zlength,
    INTERNAL_BUFSIZ; cbn; lia| exact Hps]|].
  intros buf. apply mspec_pointwise_mf. intros s1 mo1 [Ho Hb]. unfold INTERNAL_BUFSIZ in Hb.
  eapply mspec_pre_mf; [apply stdio_write_GI_mf; unfold zlength, WRITE_MAX in *; cbn; lia|]. intros s mo [-> ->]; exact
    Ho.
Qed.

Lemma stderr_fwrite_GI_mf : forall X s, zlength s <= PIECE_MAX -> mspec_mf (GI X) (stderr_fwrite s) (fun _ => GI X).
Proof.
  intros X s Hs. unfold stderr_fwrite. apply mspec_if_mf; intros _; [|apply mspec_ret_mf; intros s0 mo H; exact H].
  apply stdio_write_GI_mf. unfold zlength, PIECE_MAX, WRITE_MAX in *; cbn; lia.
Qed.

Lemma s_diag_GI_mf : forall X d, diag_ok d -> mspec_mf (GI X) (s_diag d) (fun _ => GI X).
Proof.
  intros X d Hd. unfold s_diag. destruct d; cbn in Hd; unfold ARG_MAX_LEN in *.
  all: try (apply stderr_fprintf_GI_mf; repeat constructor; unfold zlength, PIECE_MAX in *; cbn; lia).
  all: apply stderr_fwrite_GI_mf; unfold zlength, PIECE_MAX; cbn; lia.
Qed.

Lemma s_emit_GI_mf : forall X v, mspec_mf (GI X) (s_emit ps_so set_so_ps v) (fun _ => GI X).
Proof. intros X v. unfold s_emit. apply stdout_vprintf_GI_mf. apply pieces_pct_d_short. Qed.

(** ** The rules for an open choice *)

Lemma twf_hmap_mf : forall {R R'} (g : R -> hist -> R') (t : itree node R) h mo (P' : R' -> Model -> Prop),
  twf_mf t mo (fun r mo1 => forall h', P' (g r h') mo1) -> twf_mf (hmap g t h) mo P'.
Proof.
  intros R R' g t. induction t as [r|n k IH]; intros h mo P' H; cbn in *.
  - apply H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH. eapply Hk; eauto.
Qed.

Section CSpecP.
Context {St : Type}.
Local Notation assn := (assn St).

Lemma mspec_mtag_mf {A} (P : assn) (m : M St A) (Q : A -> assn) h :
  mspec_mf P m Q -> mspec_mf P (mtag m h) (fun ah => Q (fst ah)).
Proof using . ltac2:(PinC.pin_clear []).
  intros H s mo HP. unfold mtag, etwf_mf. apply twf_hmap_mf. eapply twf_mono_mf; [exact (H s mo HP)|].
  intros [|[a s1]] mo1 H1 h'; cbn in *; exact H1.
Qed.

Definition cspec_mf {A} (P : assn) (mc : MC St A) (Q : A -> assn) : Prop :=
  forall D h, mspec_mf P (RESX D h mc) (fun ah => Q (fst ah)).

Lemma cspec_lift_mf {A} (P : assn) (m : M St A) (Q : A -> assn) : mspec_mf P m Q -> cspec_mf P (clift m) Q.
Proof using . ltac2:(PinC.pin_clear []). intros H D h. rewrite RESX_lift. apply mspec_mtag_mf. exact H. Qed.

Lemma cspec_ret_mf {A} (a : A) (P : assn) (Q : A -> assn) : (forall s mo, P s mo -> Q a s mo) -> cspec_mf P (cmret a) Q.
Proof using . ltac2:(PinC.pin_clear []). intros H D h. rewrite RESX_ret. apply mspec_ret_mf. exact H. Qed.

Lemma cspec_bind_mf {A B} (mc : MC St A) (fc : A -> MC St B) (P : assn) (Q1 : A -> assn) (Q : B -> assn) :
  cspec_mf P mc Q1 -> (forall a, cspec_mf (Q1 a) (fc a) Q) -> cspec_mf P (cmbind mc fc) Q.
Proof using . ltac2:(PinC.pin_clear []).
  intros H1 H2 D h. rewrite RESX_bind. eapply mspec_bind_mf; [apply H1|]. intros ah. apply H2. Qed.

Lemma cspec_seq_mf {A B} (mc : MC St A) (fc : A -> MC St B) (P R : assn) (Q : B -> assn) :
  cspec_mf P mc (fun _ => R) -> (forall a, cspec_mf R (fc a) Q) -> cspec_mf P (cmbind mc fc) Q.
Proof using . ltac2:(PinC.pin_clear []). intros H1 H2. eapply cspec_bind_mf; [exact H1| exact H2]. Qed.

Lemma cspec_choice_mf {A} (a b : MC St A) (P : assn) (Q : A -> assn) : cspec_mf P a Q -> cspec_mf P b Q -> cspec_mf P
  (cchoice a b) Q.
Proof using . ltac2:(PinC.pin_clear []).
  intros Ha Hb D h. rewrite RESX_choice. destruct (D h); [apply Ha| apply Hb]. Qed.

Lemma cspec_if_mf {A} (b : bool) (m1 m2 : MC St A) (P : assn) Q :
  (b = true -> cspec_mf P m1 Q) -> (b = false -> cspec_mf P m2 Q) -> cspec_mf P (if b then m1 else m2) Q.
Proof using . ltac2:(PinC.pin_clear []). intros H1 H2. destruct b; [apply H1| apply H2]; reflexivity. Qed.

Lemma cspec_pure_mf {A} (P : assn) (phi : Prop) (mc : MC St A) (Q : A -> assn) :
  (phi -> cspec_mf P mc Q) -> cspec_mf (fun s mo => P s mo /\ phi) mc Q.
Proof using . ltac2:(PinC.pin_clear []). intros H D h. apply mspec_pure_mf. intros Hphi. apply (H Hphi). Qed.

Lemma cspec_RES_mf {A} (P : assn) (mc : MC St A) (Q : A -> assn) : cspec_mf P mc Q -> forall D h, mspec_mf P (RES D h
  mc) Q.
Proof using . ltac2:(PinC.pin_clear []).
  intros H D h. rewrite RES_RESX. eapply mspec_bind_mf; [apply H|]. intros ah. apply mspec_ret_mf. intros s mo HQ. exact
    HQ.
Qed.
End CSpecP.


Section TargetSafeC.
Context {St ptr : Type}.
Variable raw_malloc : Z -> M St (option ptr).
Variable raw_free : ptr -> M St unit.
Variable emit : Z -> M St unit.
Variable own : list ptr -> assn St.
Variables pre opt : list Z.

Hypothesis Hm : forall X n, 0 <= n ->
  mspec_mf (own X) (raw_malloc n) (fun r s mo => match r with Some p => own (p :: X) s mo /\ n < 2^63 | None => own X s
    mo end).
Hypothesis Hf : forall X p, mspec_mf (own (p :: X)) (raw_free p) (fun _ => own X).
Hypothesis Hemit : forall X v, mspec_mf (own X) (emit v) (fun _ => own X).

Lemma alloc_all_spec_mf : forall ns acc X, Forall (fun n => 0 <= n) ns ->
  mspec_mf (own (acc ++ X)) (alloc_all raw_malloc ns acc) (fun ps => own (ps ++ X)).
Proof using Hm. ltac2:(PinC.pin_clear [@Hm]).
  induction ns as [|n ns IH]; intros acc X Hns; cbn [alloc_all].
  - apply mspec_ret_mf. intros s mo H; exact H.
  - inversion Hns as [|n' ns' Hn Hns' E]; subst.
    eapply mspec_bind_mf; [apply Hm; exact Hn|].
    intros [p|]; cbn beta iota.
    + apply mspec_pure_mf. intros _. apply (IH (p :: acc) X Hns').
    + apply mspec_ret_mf. intros s mo H; exact H.
Qed.

Lemma free_all_spec_mf : forall ps X, mspec_mf (own (ps ++ X)) (free_all raw_free ps) (fun _ => own X).
Proof using Hf. ltac2:(PinC.pin_clear [@Hf]).
  induction ps as [|p ps IH]; intros X; cbn [free_all app].
  - apply mspec_ret_mf. intros s mo H; exact H.
  - eapply mspec_seq_mf; [apply Hf|]. intros _. apply IH.
Qed.

Lemma fuzz_without_spec_mf : forall ps X, mspec_mf (own (ps ++ X)) (fuzz_without raw_free ps) (fun _ => own X).
Proof using Hf. ltac2:(PinC.pin_clear [@Hf]).
  intros ps X. unfold fuzz_without. eapply mspec_seq_mf; [apply free_all_spec_mf|]. intros _. apply mspec_ret_mf. intros
    s mo H; exact H.
Qed.

Lemma fuzz_with_spec_mf : forall ps X, Forall (fun n => 0 <= n) opt ->
  mspec_mf (own (ps ++ X)) (fuzz_with raw_malloc raw_free opt ps) (fun _ => own X).
Proof using Hf Hm. ltac2:(PinC.pin_clear [@Hf; @Hm]).
  intros ps X Hopt. unfold fuzz_with. eapply mspec_bind_mf; [apply (alloc_all_spec_mf opt ps X Hopt)|]. intros ps'.
  eapply mspec_seq_mf; [apply free_all_spec_mf|]. intros _. apply mspec_ret_mf. intros s mo H; exact H.
Qed.

Hypothesis Hpre : Forall (fun n => 0 <= n) pre.
Hypothesis Hopt : Forall (fun n => 0 <= n) opt.
Local Notation fuzz_one := (CRSimAnd7More.HarnessC.fuzz_one raw_malloc raw_free pre opt).

Lemma fuzz_one_spec_mf : forall X data, cspec_mf (own X) (fuzz_one data) (fun _ => own X).
Proof using Hf Hm Hopt Hpre. ltac2:(PinC.pin_clear [@Hf; @Hm; @Hopt; @Hpre]).
  intros X data. unfold CRSimAnd7More.HarnessC.fuzz_one.
  eapply cspec_bind_mf; [apply cspec_lift_mf; apply (alloc_all_spec_mf pre [] X Hpre)|]. intros ps.
  apply cspec_if_mf; intros _.
  - apply cspec_lift_mf. apply fuzz_without_spec_mf.
  - apply cspec_choice_mf; apply cspec_lift_mf; [apply fuzz_with_spec_mf; exact Hopt| apply fuzz_without_spec_mf].
Qed.

Lemma run_calls_spec_mf : forall X n payload rc,
  cspec_mf (own X) (CRSimAnd7More.AdapterC.run_calls fuzz_one emit n payload rc) (fun _ => own X).
Proof using Hemit Hf Hm Hopt Hpre. ltac2:(PinC.pin_clear [@Hemit; @Hf; @Hm; @Hopt; @Hpre]).
  intros X n. induction n as [|n IH]; intros payload rc; cbn [CRSimAnd7More.AdapterC.run_calls].
  - apply cspec_ret_mf. intros s mo H; exact H.
  - eapply cspec_seq_mf; [apply fuzz_one_spec_mf|]. intros rc'.
    eapply cspec_seq_mf; [apply cspec_lift_mf; apply Hemit|]. intros _. apply IH.
Qed.

Lemma payload_copy_spec_mf : forall X payload,
  mspec_mf (own X) (CRSimAnd7More.AdapterC.payload_copy raw_malloc payload)
        (fun a s mo => match a with
                       | None => own X s mo
                       | Some None => own X s mo
                       | Some (Some p) => own (p :: X) s mo
                       end).
Proof using Hm. ltac2:(PinC.pin_clear [@Hm]).
  intros X payload. unfold CRSimAnd7More.AdapterC.payload_copy.
  apply mspec_if_mf; intros _; [apply mspec_ret_mf; intros s mo H; exact H|].
  eapply mspec_bind_mf; [apply Hm; unfold zlength; lia|].
  intros [p|]; apply mspec_ret_mf; cbn; [intros s mo [H _]; exact H| intros s mo H; exact H].
Qed.

Theorem target_run_spec_mf : forall X cfg payload,
  cspec_mf (own X) (CRSimAnd7More.AdapterC.target_run raw_malloc raw_free fuzz_one emit cfg payload) (fun _ => own X).
Proof using Hemit Hf Hm Hopt Hpre. ltac2:(PinC.pin_clear [@Hemit; @Hf; @Hm; @Hopt; @Hpre]).
  intros X cfg payload. unfold CRSimAnd7More.AdapterC.target_run.
  eapply cspec_bind_mf; [apply cspec_lift_mf; apply payload_copy_spec_mf|].
  intros [[p|]|]; cbn beta iota.
  - eapply cspec_seq_mf; [apply run_calls_spec_mf|]. intros rc.
    eapply cspec_seq_mf; [apply cspec_lift_mf; apply Hf|]. intros _. apply cspec_ret_mf. intros s mo H; exact H.
  - eapply cspec_seq_mf; [apply run_calls_spec_mf|]. intros rc.
    eapply cspec_seq_mf; [apply cspec_lift_mf; apply mspec_ret_mf; intros s mo H; exact H|]. intros _.
    apply cspec_ret_mf. intros s mo H; exact H.
  - apply cspec_ret_mf. intros s mo H; exact H.
Qed.

End TargetSafeC.

Section DriverSpecC.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> StdioAnd5More.Monad.M St (option ptr).
Variable drv_free : ptr -> StdioAnd5More.Monad.M St unit.
Variable read_stage : Z.
Variable alloc_init : Z -> StdioAnd5More.Monad.M St unit.
Variable run : Z -> list Z -> MC St Z.
Variable alloc_count : StdioAnd5More.Monad.M St Z.
Variable own : list ptr -> assn St.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspec_mf (own X) (drv_malloc n) (fun r s mo => match r with Some p => own (p :: X) s mo /\ n < 2^63 | None => own X s
    mo end).
Hypothesis Hdf : forall X p, mspec_mf (own (p :: X)) (drv_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hdiag : forall X d, diag_ok d -> mspec_mf (own X) (io_diag io d) (fun _ => own X).
Hypothesis Hexit : forall X, mspec_mf (own X) (io_exit io) (fun _ => own X).
Hypothesis Hinit : forall X bm, mspec_mf (own X) (alloc_init bm) (fun _ => own X).
Hypothesis Hcount : forall X, mspec_mf (own X) alloc_count (fun _ => own X).
Hypothesis Hrun : forall X cfg payload, zlength payload <= MAX_INPUT -> cspec_mf (own X) (run cfg payload) (fun _ => own
  X).
Hypothesis Hown_minv : forall X s mo, own X s mo -> minv mo /\ m_halted mo = None.
Hypothesis Hown_fds : forall X s mo mo', own X s mo ->
  m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> own X s mo'.

Local Ltac liftP := apply cspec_lift_mf.

Lemma main_model_specC_mf : forall X argv,
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv ->
  cspec_mf (own X) (CRSimAnd7More.DriverC.main_model io drv_malloc drv_free read_stage alloc_init run alloc_count argv)
         (fun _ s mo => exists X', own X' s mo).
Proof using Hcount Hdf Hdiag Hdm Hinit Hown_fds Hown_minv Hperm Hrun.
  ltac2:(PinC.pin_clear [@Hcount; @Hdf; @Hdiag; @Hdm; @Hinit; @Hown_fds; @Hown_minv; @Hperm; @Hrun]).
  intros X argv Hargv. unfold CRSimAnd7More.DriverC.main_model.
  assert (Hnth : forall i, zlength (nth i argv []) <= ARG_MAX_LEN).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength, ARG_MAX_LEN; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply cspec_if_mf; intros _.
  { liftP. eapply mspec_seq_mf; [apply Hdiag; cbn; apply Hnth|]. intros _. apply mspec_ret_mf. intros s mo Ho. exists X;
    exact Ho. }
  eapply cspec_bind_mf; [liftP; eapply (read_all_spec_mf io drv_malloc drv_free read_stage own); eauto|].
  intros [|buf content]; cbn beta iota; [apply cspec_ret_mf; intros s mo H; exact H|].
  apply cspec_pure_mf. intros Hlen.
  apply cspec_if_mf; intros _.
  { liftP. eapply mspec_seq_mf; [apply Hdiag; exact I|]. intros _. eapply mspec_seq_mf; [apply Hdf|]. intros _. apply
    mspec_ret_mf. intros s mo Ho; exists X; exact Ho. }
  apply cspec_if_mf; intros _.
  { liftP. eapply mspec_seq_mf; [apply Hdiag; exact I|]. intros _. eapply mspec_seq_mf; [apply Hdf|]. intros _. apply
    mspec_ret_mf. intros s mo Ho; exists X; exact Ho. }
  eapply cspec_seq_mf; [liftP; apply Hinit|]. intros _.
  eapply cspec_seq_mf; [apply Hrun; pose proof (zlength_skipn_le (Z.to_nat (6 + Z.land (le16 content) 0x7fff)) content);
    lia|]. intros status.
  eapply cspec_seq_mf with (R := own (buf :: X)).
  { liftP. destruct (Z.testbit _ 15); [|apply mspec_ret_mf; intros s mo H; exact H].
    eapply mspec_seq_mf; [apply Hcount|]. intros n. apply mspec_ret_mf. intros s mo H; exact H. }
  intros status'. eapply cspec_seq_mf; [liftP; apply Hdf|]. intros _. apply cspec_ret_mf. intros s mo Ho. exists X.
    exact Ho.
Qed.

Lemma exit_model_specC_mf : forall code,
  cspec_mf (fun s mo => exists X, own X s mo) (CRSimAnd7More.DriverC.exit_model io code) (fun _ _ _ => False).
Proof using Hexit. ltac2:(PinC.pin_clear [@Hexit]).
  intros code. unfold CRSimAnd7More.DriverC.exit_model. apply cspec_lift_mf.
  eapply (exit_model_spec_mf io own); eauto.
Qed.
End DriverSpecC.



Lemma runC_GI_mf : forall X cfg payload, cspec_mf (GI X) (runC cfg payload) (fun _ => GI X).
Proof.
  intros X cfg payload. unfold runC, fuzz_oneC.
  apply (target_run_spec_mf raw_malloc raw_free (io_emit io) GI ClientAndClientDecide.Client.CLIENT_PRE
    ClientAndClientDecide.Client.CLIENT_OPT).
  - apply raw_malloc_GI_mf. - apply raw_free_GI_mf.
  - intros X' v. apply s_emit_GI_mf.
  - exact client_pre_nonneg. - exact client_opt_nonneg.
Qed.

Theorem prog_withC_GIP_mf : forall rs argv,
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv ->
  cspec_mf (GI []) (prog_withC rs argv) (fun _ _ _ => False).
Proof.
  intros rs argv Hargv. unfold prog_withC.
  eapply cspec_seq_mf; [apply cspec_lift_mf; apply startup_GI_mf|]. intros _.
  eapply cspec_bind_mf.
  - eapply (main_model_specC_mf io raw_malloc raw_free rs alloc_init runC alloc_count GI);
      first [ exact Hargv | apply raw_malloc_GI_mf | apply raw_free_GI_mf | apply GI_perm
            | (intros; apply s_diag_GI_mf; assumption) | apply stdout_exit_flush_GI_mf
            | apply alloc_init_GI_mf | apply alloc_count_GI_mf | (intros; apply runC_GI_mf) | apply GI_minv | apply
              GI_fds ].
  - intros code. eapply (exit_model_specC_mf io GI); first [apply stdout_exit_flush_GI_mf | apply GI_minv | apply
    GI_fds].
Qed.

Corollary prog_withD_GIP_mf : forall D rs argv,
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv ->
  mspec_mf (GI []) (prog_withD D rs argv) (fun _ _ _ => False).
Proof. intros D rs argv Hargv. unfold prog_withD. apply cspec_RES_mf. apply prog_withC_GIP_mf. exact Hargv. Qed.

(** ** The program tree

    At every budget; the bounds on the image's reserved segments are those of [Spec/LB_WNtfAnd7More.ModelInv.GI_init].
    *)
Theorem prog_model_ok_mf_D : forall D segs rs pc ph lim en inp,
  0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  leaves_unreachable_m nstep_mf (progD D segs rs inp en) (mo0 segs lim en inp)
  /\ tsafe nstep_mf nsafe (progD D segs rs inp en) (mo0 segs lim en inp).
Proof.
  intros D segs rs pc ph lim en inp Hpos Hceil Hlow Hen Hinp.
  assert (Hrd : in_channel_reader inp = true)
    by (destruct Hinp as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
  destruct en as [sp brk0 mbase dr]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hinp) in Hen.
  destruct Hen as ((HspL & HspH & _) & Hbrk & (Hmb & _) & _). destruct Hinp as (Hargv & _ & _ & _).
  unfold progD, progD_itree, mo0, entry_atop. cbn [en_brk en_mmap_base en_sp].
  apply (mspec_program_mf (GI []) (prog_withD D rs (argv_Z (in_argv inp)))).
  - apply prog_withD_GIP_mf. apply argv_Z_short. exact Hargv.
  - eapply GI_init; [exact Hbrk| exact Hpos| split; [exact HspL| exact HspH]| reflexivity| exact Hceil| exact Hlow|
    exact Hmb| exact Hrd].
Qed.
