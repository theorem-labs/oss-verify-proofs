(* SPDX-License-Identifier: MIT *)
(** * plain_halts.HaltsFOOkr: example_small_fuzzer plain halts with status 0 or 2, over the filtered run

    [plain_halts_any_exit.HaltsFO.halts_plain_core] with the exit set [Exits.ok_or_refused] in place of
    [AnyExit.codes].  The same tree, the same three tree facts.  The node relations are strengthened by [ExitsOk.Pok]
    (an exit node's masked status is 0 or 2): [nsafe_ok] adds it to [nsafe], [nexit_ok] adds it to [nexit].
    [nodes_sound_fo_ok] moves [Nodes.nodes_sound_fo] onto them; [ExitsOk.tsafe_and_tgood] with [ExitsOk.tgood_prog]
    gives the tree's [tsafe] over [nsafe_ok]; and every [nexit_ok] code is in [Exits.ok_or_refused] by [Pok]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib Require asan_halts_any_exit.Lib.MState asan_halts_any_exit.Lib.Frame
  asan_halts_any_exit.Lib.Exec asan_halts_any_exit.Lib.ITree asan_halts_any_exit.Lib.Nodes
  asan_halts_any_exit.Lib.RegsEquiv asan_halts_any_exit.Lib.Image asan_halts_any_exit.Lib.Ceiling
  asan_halts_any_exit.Lib.ITreeFO asan_halts_any_exit.Lib.RegsEquivFO.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.MState.PropExec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.MState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Frame OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Exec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ITree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Nodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.RegsEquiv OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Image OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Ceiling OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ITreeFO OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.RegsEquivFO.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prog ModelInv.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import
  Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Zlib_iface Zlib_closed Impl_closed.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts Require Import ExitsOk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Notation OKR := OSSVerify.Core.Shapes.Exits.ok_or_refused.

Definition nsafe_ok (n : node) (mo : Model) : Prop := nsafe n mo /\ Pok n.
Definition nexit_ok (n : node) (mo : Model) (code : word) (mo' : Model) : Prop := nexit n mo code mo' /\ Pok n.

Lemma nodes_sound_fo_ok : forall segs,
  node_sound_cfg alloc_forced_cfg node segs (at_node segs) nstep nexit_ok minv nsafe_ok.
Proof.
  intros segs. destruct (nodes_sound_fo segs) as [H1 H2 H3 H4 H5 H6]. constructor.
  - exact H1.
  - exact H2.
  - intros n ms mo evs X Hat Hh Hm [Hs Hp] Hst.
    destruct (H3 n ms mo evs X Hat Hh Hm Hs Hst) as [L|(code & mo' & E & Hx & Ev)]; [left; exact L|].
    right. exists code, mo'. split; [exact E|]. split; [split; [exact Hx | exact Hp] | exact Ev].
  - intros n ms mo rsp mo' evs Hat Hh Hm [Hs _] Hst. exact (H4 n ms mo rsp mo' evs Hat Hh Hm Hs Hst).
  - intros n ms mo code mo' Hat Hh Hm [Hs _] [Hx _]. exact (H5 n ms mo code mo' Hat Hh Hm Hs Hx).
  - intros n ms mo Hat Hh Hm [Hs Hp].
    destruct (H6 n ms mo Hat Hh Hm Hs) as [L|(code & mo' & Hx)]; [left; exact L|].
    right. exists code, mo'. split; [exact Hx | exact Hp].
Qed.

(** Every [nexit_ok] status is in [Exits.ok_or_refused]. *)
Lemma nexit_ok_okr : forall n mo1 code mo2, nexit_ok n mo1 code mo2 -> In code OKR.
Proof.
  intros n mo1 code mo2 [H Hp]. destruct n; cbn [nexit] in H; try contradiction.
  destruct H as [-> _]. exact Hp.
Qed.

(** [HaltsFO.must_exit_in_scfg_of_tree] with the exit set [Exits.ok_or_refused], for a tree every node of which
    satisfies [Pok]. *)
Theorem must_exit_in_scfg_of_tree_okr : forall {R} segs pc ph lim (t : itree node R)
    (Q : R -> machine_state -> Prop) (Qr : R -> Prop) en inp,
  in_channel_reader inp = true ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep t (mo0 segs lim en inp) ->
  tsafe nstep nsafe t (mo0 segs lim en inp) ->
  tgood Pok Qr t ->
  must_exit_in_scfg alloc_forced_cfg OKR (mkImage segs pc ph) lim en inp.
Proof.
  intros R segs pc ph lim t Q Qr en inp Hrdr Himpl Hleaves Hsafe Hgood.
  destruct en as [sp brk mb rnd]. cbn [must_exit_in_scfg]. cbv zeta.
  pose proof (init_config_run_eq segs pc ph lim (mkEntry sp brk mb rnd) inp) as EC.
  cbn [en_sp en_brk en_mmap_base en_draw] in EC. rewrite EC. clear EC.
  unfold run_segments.
  apply must_exit_in_at_cfg_init_ms.
  pose proof (impl_lift segs (vdso_segments (in_kernel inp) sp mb) t Q (ms0 segs pc ph (mkEntry sp brk mb rnd) inp)
                (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'. cbn [en_sp en_mmap_base en_draw] in Himpl'.
  exact (impl_run_must_exit2_cfg alloc_forced_cfg node (segs ++ vdso_segments (in_kernel inp) sp mb)
           (at_node (segs ++ vdso_segments (in_kernel inp) sp mb)) nstep nexit_ok minv nsafe_ok
           (nodes_sound_fo_ok (segs ++ vdso_segments (in_kernel inp) sp mb)) OKR t _ _ _ Himpl' Hleaves
           (mo0_not_halted _ _ _ _) (mo0_minv _ _ _ _ Hrdr) (tsafe_and_tgood nsafe Qr t _ Hsafe Hgood) nexit_ok_okr).
Qed.

(** The core claim for the plain build with status 0 or 2: halting under the forced-only configuration at the
    shipped budget, no budget premise. *)
Theorem halts_plain_okr_core :
  halts_core alloc_forced_cfg source_alloc_limit OKR
    (mkImage Src_zlib_example_small_fuzzer_repro.M.loaded_segments
             Src_zlib_example_small_fuzzer_repro.M.init_pc
             Src_zlib_example_small_fuzzer_repro.M.phdrs).
Proof.
  intros en inp He Hi.
  pose proof (valid_input_va_size _ Hi) as Hsv48.
  pose proof (P.Impl_closed.impl_P_of_zlib (fun CE => @P.Zlib_closed.zR CE) P.Zlib_closed.zlib_closed_all
                en inp He Hi) as Himpl.
  assert (Htop : (bv_unsigned (en_sp en) - stack_max_size)%Z
                 = @alloc_ceiling (ceiling_of_sp (bv_unsigned (en_sp en)))).
  { rewrite <- (mo0_alloc_top psegs source_alloc_limit en inp).
    exact (mo0_alloc_top_ceiling psegs _ _ source_alloc_limit en inp Hsv48 He). }
  destruct (prog_model_ok (CE__ := ceiling_of_sp (bv_unsigned (en_sp en))) psegs pstage _ _
              source_alloc_limit en inp segs_ok_psegs He (valid_input_either_of_valid_input _ Hi) Htop)
    as [Hl Hs].
  exact (must_exit_in_scfg_of_tree_okr psegs _ _ source_alloc_limit _ _ (fun _ => True) en inp
           (valid_input_channel_reader _ Hi) Himpl Hl Hs
           (tgood_prog (CE__ := ceiling_of_sp (bv_unsigned (en_sp en))) psegs pstage (in_argv inp))).
Qed.
