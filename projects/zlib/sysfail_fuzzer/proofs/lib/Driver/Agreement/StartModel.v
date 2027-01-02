(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanCtrlProps KLink Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ModelX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA OwnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require AFreeK AFreeKT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA RunDSA.
Import ListNotations.
Open Scope Z_scope.

Definition demat (mo : Model) := with_vm_backing (m_vm_lazy mo) [] mo.
Definition start_state sb pa := mkPSA (ainit sb pa) stdout_init.
Definition start_fds := [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
                        (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))].

Lemma stripped_minv mo inp : valid_input_either inp -> m_fds mo = start_fds -> m_fs mo = in_fs inp ->
    m_cwd mo = in_cwd inp -> m_channel_reader mo = in_channel_reader inp -> minv (ModelX.strip (demat mo)).
Proof.
  intros HVI FD FS CW CR.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.NodesEvs.vie_image _ HVI)
    as (_ & _ & Hcwd & _ & _ & _ & _ & _ & Hcap & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.NodesEvs.vie_reader _ HVI) as Hrd.
  unfold minv.
  change (m_fds (ModelX.strip (demat mo))) with (m_fds mo).
  change (m_tid (ModelX.strip (demat mo))) with (Some (Z_to_bv 64 1)).
  change (m_fs (ModelX.strip (demat mo))) with (m_fs mo).
  change (m_cwd (ModelX.strip (demat mo))) with (m_cwd mo).
  change (m_channel_reader (ModelX.strip (demat mo))) with (m_channel_reader mo).
  rewrite FD, FS, CW, CR. unfold start_fds.
  repeat split; try reflexivity; try exact Hcwd; try exact Hcap; try exact Hrd.
  all: first
    [ match goal with H : Some _ = Some _ |- _ => injection H as <- end;
      rewrite unsigned_lit by lia; unfold PID_MAX_ENVELOPE; lia
    | intros k c Hk; cbn [fd_lookup] in Hk;
      repeat (destruct (bv_eqb _ k) eqn:E in Hk;
              [apply bv_eqb_eq in E; subst k; rewrite unsigned_lit by lia; lia| clear E]); discriminate
    | intros k; intros * Hk; cbn [fd_lookup] in Hk;
      repeat (destruct (bv_eqb _ k) eqn:E in Hk; [discriminate| clear E]); discriminate ].
Qed.

Lemma initial_owner {rc : runConstT} resv sb pa mo :
    0 < sb -> sb + 33 * K_REGION < TWO64 - 4096 -> 0 < pa ->
    pa + K_PTRARR_RESERVE < TWO64 - 4096 -> pa mod PG = 0 ->
    AFreeK.AKLw resv (demat mo) -> minv (ModelX.strip (demat mo)) -> m_halted mo = None ->
    OWN_A resv PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A [] (start_state sb pa) (demat mo).
Proof.
  intros S1 S2 P1 P2 P3 AK MI HR.
  assert (ACH : achunks (ainit sb pa) = []) by
    (unfold achunks, ainit; cbn [a_live a_qloc a_qglob app flat_map]; rewrite map_to_list_empty; reflexivity).
  unfold OWN_A, start_state. cbn [psa_m].
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
        [| split; [| split]]]]]]]]]]]].
  - now apply AsanQTotM.akeep_init.
  - apply AsanQTot.qshape_init.
  - rewrite ACH. constructor.
  - intros c Hc. unfold get_cls, ainit. cbn [a_cls]. rewrite lookup_empty.
    cbn [default aclass0 c_allocated_user c_mapped_user]. unfold ALLOC_CAP_A, UWIN, K_USER_MAP. lia.
  - unfold ainit. cbn [a_nres]. vm_compute; discriminate.
  - exact (proj1 caps_ok_AJ).
  - unfold asec_ranges. rewrite ACH. cbn [flat_map]. rewrite app_nil_r. exact AK.
  - unfold AFreeKT.sec_ok, asec_ranges. rewrite ACH. cbn [flat_map]. split; [constructor|]. split; constructor.
  - exact MI.
  - exact HR.
  - intros p n [].
  - intros p ch Hp. unfold ainit in Hp. cbn [a_live] in Hp. rewrite lookup_empty in Hp. discriminate.
  - constructor.
  - constructor.
Qed.

Lemma io_agreement Pseg Plim en inp mo : m_fds mo = start_fds -> m_fs mo = in_fs inp ->
    m_cwd mo = in_cwd inp ->
    m_fds (mo0 Pseg Plim en inp) = m_fds (demat mo) /\ m_fsys (mo0 Pseg Plim en inp) = m_fsys (demat mo).
Proof.
  intros FD FS CW. split; [exact (eq_sym FD)|].
  change (m_fsys (demat mo)) with (m_fsys mo). transitivity (mkFsState (m_fs mo) (m_cwd mo)).
  - rewrite FS, CW. reflexivity.
  - unfold m_fs, m_cwd. destruct (m_fsys mo). reflexivity.
Qed.
