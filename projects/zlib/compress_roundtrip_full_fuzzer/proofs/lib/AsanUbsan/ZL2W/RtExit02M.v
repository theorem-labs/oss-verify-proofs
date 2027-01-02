(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtExit02M (unit-d,           ; route (A),           s1). NEW.
    [14] rt14 twin of          's text (          s2): the machine half is               
    ZL2W/RtWire14's machine half at ANY allowed-exit list containing 0 and 2 (the graded halts_plain row's
    ZlibCompressRoundtripFullFuzzerHaltsPlainExits.codes = [0; 2], render-98kb-rw): the node safety is
    strengthened at the exit node only ([nsafe02] = nsafe_rt and RtExit02I.P02), so [exits_ok] holds at the list;
    its tsafe on rt_whole is ZL2W.RtWire14's tsafe at nsafe_rt with RtExit02I.tsafe_rt_whole_P02. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.RegsEquiv ubsan_halts.Lib.Image ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITreeFO
  Core.Lib.RegsEquivFO Core.Lib.MustExitTree Core.Lib.MustExitTreeFO Core.Lib.NodesRt.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtWire14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtExit02I.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.


Local Notation psegs := RtImage.rt_psegs.
Local Notation PC := Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc.
Local Notation PH := Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs.

(** node safety, strengthened at the exit node: its status is 0 or 2 *)
Definition nsafe02 (n : node) (mo : Model) : Prop := nsafe_rt n mo /\ AsanUbsan.ZL2W.RtExit02I.P02 n.

Lemma nodes_sound02 : forall segs,
  node_sound_cfg alloc_forced_cfg node segs (at_node segs) nstep_rt nexit minv nsafe02.
Proof.
  intros segs. destruct (nodes_sound_fo_rt segs) as [L Pd C Sd Ex Pr]. constructor.
  - exact L.
  - exact Pd.
  - intros n ms mo evs X Ha Hh Hm [Hs _] Hst. exact (C n ms mo evs X Ha Hh Hm Hs Hst).
  - intros n ms mo rsp mo' evs Ha Hh Hm [Hs _] Hst. exact (Sd n ms mo rsp mo' evs Ha Hh Hm Hs Hst).
  - intros n ms mo code mo' Ha Hh Hm [Hs _] Hx. exact (Ex n ms mo code mo' Ha Hh Hm Hs Hx).
  - intros n ms mo Ha Hh Hm [Hs _]. exact (Pr n ms mo Ha Hh Hm Hs).
Qed.

Lemma mask0 : bv_and (Z_to_bv 64 0) (Z_to_bv 64 255) = Z_to_bv 64 0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma mask2 : bv_and (Z_to_bv 64 2) (Z_to_bv 64 255) = Z_to_bv 64 2.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(** every exit node the tree reaches exits with an allowed status and is not killed *)
Lemma rt_nodes_exits_ok02 : forall segs (S : list word), In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  @exits_ok node (at_node segs) nexit minv nsafe02 S.
Proof.
  intros segs S H0 H2 n ms mo code mo' _ Hh _ [_ Hp] Hex.
  destruct n; cbn [nexit] in Hex; try contradiction.
  destruct Hex as [-> ->]. split; [| apply m_killed_with_halted].
  cbn [AsanUbsan.ZL2W.RtExit02I.P02] in Hp. destruct Hp as [-> | ->]; [rewrite mask0; exact H0| rewrite mask2; exact
    H2].
Qed.

(** ZL2W.RtWire14.must_exit_rt at the list *)
Theorem must_exit_rt02 : forall (S : list word), In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  forall (fuel : nat) (lim : Z) (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage psegs PC PH) en inp -> valid_input inp ->
  leaves_unreachable_m nstep_rt
    (@AsanUbsan.ZL2W.RtWire14.rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init (reservedZ
      psegs)))
    (mo0 psegs lim en inp) ->
  tsafe nstep_rt nsafe02
    (@AsanUbsan.ZL2W.RtWire14.rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init (reservedZ
      psegs)))
    (mo0 psegs lim en inp) ->
  must_exit_in_scfg alloc_forced_cfg S (mkImage psegs PC PH) lim en inp.
Proof.
  intros S H0 H2 fuel lim en inp VE VI Hleaves Hsafe.
  pose proof (AsanUbsan.ZL2W.RtWire14.impl_rt_from_main fuel en inp VE VI) as Himpl.
  destruct VI as (_ & _ & VIMG & _ & _ & _ & _ & _ & _ & _ & _ & RDR & _).
  destruct en as [sp brk mb rnd].
  (* the run reads the image's list followed by the vDSO pair (TopLevel's transfer) *)
  set (V := vdso_segments (in_kernel inp) sp mb).
  pose proof (impl_lift psegs V _ _ (ms0 psegs PC PH (mkEntry sp brk mb rnd) inp) (vdso_nonexec _ _ _) Himpl)
    as Himpl'.
  rewrite set_rom_ms0 in Himpl'. cbn [en_sp en_brk en_mmap_base en_draw] in Himpl', Hleaves, Hsafe.
  cbn [must_exit_in_scfg]. cbv zeta.
  pose proof (init_config_run_eq psegs PC PH lim (mkEntry sp brk mb rnd) inp) as E.
  cbn [en_sp en_brk en_mmap_base en_draw] in E. rewrite E.
  apply must_exit_in_at_cfg_init_ms.
  change (run_segments psegs inp sp mb) with (psegs ++ V).
  exact (tree_at_must_exit_in_cfg alloc_forced_cfg node (psegs ++ V) (at_node (psegs ++ V)) nstep_rt nexit minv
           nsafe02 (nodes_sound02 (psegs ++ V)) S (rt_nodes_exits_ok02 (psegs ++ V) S H0 H2) _ _ _ _ _
           (conj Himpl' (conj Hleaves (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ RDR VIMG) Hsafe))))).
Qed.

(** ZL2W.RtWire14.rt_halts_core_of_model at the list: ZL2W.RtWire14's premise, and nothing more *)
Theorem rt_halts_core_of_model02 : forall (S : list word), In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  forall lim : Z,
  (forall en inp, valid_entry (mkImage psegs PC PH) en inp -> valid_input inp ->
     exists fuel,
       leaves_unreachable_m nstep_rt
         (@AsanUbsan.ZL2W.RtWire14.rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init
           (reservedZ psegs)))
         (mo0 psegs lim en inp)
       /\ tsafe nstep_rt nsafe_rt
         (@AsanUbsan.ZL2W.RtWire14.rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init
           (reservedZ psegs)))
         (mo0 psegs lim en inp)) ->
  halts_core forced_only_cfg lim S (mkImage psegs PC PH).
Proof.
  intros S H0 H2 lim H. apply (halts_core_mono forced_only_cfg alloc_forced_cfg); [apply forced_only_cfg_least|].
  intros en inp Hve Hvi. destruct (H en inp Hve Hvi) as (fuel & HL & HS).
  apply (must_exit_rt02 S H0 H2 fuel lim en inp Hve Hvi HL).
  exact (AsanUbsan.ZL2W.RtExit02I.tsafe_and nstep_rt nsafe_rt (fun n _ => AsanUbsan.ZL2W.RtExit02I.P02 n) _ _ HS
    (@AsanUbsan.ZL2W.RtExit02I.tsafe_rt_whole_P02 (ceiling_of_sp (bv_unsigned (en_sp en))) _ _ _ _)).
Qed.
