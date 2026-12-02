(** * ZL2W.RtExitU02M (                  , remade): the UBSan twin of                in its current (lps         )
    form.  ZL2W/RtWireU's machine half at ANY allowed-exit list containing 0 and 2 (the graded halts rows' [0; 2]),
    with RtWireU's one premise ZTOPU carried as this file's Section hypothesis, word for word.  The tsafe on rtu_whole
    is ZL2W/RtExitU02I.tsafe_rtu_whole_P02. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
From stdpp Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import PropExec MState Exec ITree Nodes Decode RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import ITreeFO RegsEquivFO MustExitTree MustExitTreeFO NodesRt.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Malloc Monad Stdio Driver Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtMainUStmt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtExitU02I.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtExit02I.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Module W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireU.
Module EU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtExitU02I.
Module EI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtExit02I.

Local Notation psegs := RtImageU.rtu_psegs.
Local Notation PC := Tgt_compress_roundtrip_full_fuzzer_ubsan.M.init_pc.
Local Notation PH := Tgt_compress_roundtrip_full_fuzzer_ubsan.M.phdrs.

(** node safety, strengthened at the exit node: its status is 0 or 2 *)
Definition nsafe02U (n : node) (mo : Model) : Prop := nsafe_rt n mo /\ EI.P02 n.

Lemma nodes_sound02U : forall segs,
  node_sound_cfg alloc_forced_cfg node segs (at_node segs) nstep_rt nexit minv nsafe02U.
Proof.
  intros segs. destruct (nodes_sound_fo_rt segs) as [L Pd C Sd Ex Pr]. constructor.
  - exact L.
  - exact Pd.
  - intros n ms mo evs X Ha Hh Hm [Hs _] Hst. exact (C n ms mo evs X Ha Hh Hm Hs Hst).
  - intros n ms mo rsp mo' evs Ha Hh Hm [Hs _] Hst. exact (Sd n ms mo rsp mo' evs Ha Hh Hm Hs Hst).
  - intros n ms mo code mo' Ha Hh Hm [Hs _] Hx. exact (Ex n ms mo code mo' Ha Hh Hm Hs Hx).
  - intros n ms mo Ha Hh Hm [Hs _]. exact (Pr n ms mo Ha Hh Hm Hs).
Qed.

Lemma mask0U : bv_and (Z_to_bv 64 0) (Z_to_bv 64 255) = Z_to_bv 64 0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma mask2U : bv_and (Z_to_bv 64 2) (Z_to_bv 64 255) = Z_to_bv 64 2.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(** every exit node the tree reaches exits with an allowed status and is not killed *)
Lemma rtu_nodes_exits_ok02 : forall segs (S : list word), In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  @exits_ok node (at_node segs) nexit minv nsafe02U S.
Proof.
  intros segs S H0 H2 n ms mo code mo' _ Hh _ [_ Hp] Hex.
  destruct n; cbn [nexit] in Hex; try contradiction.
  destruct Hex as [-> ->]. split; [| apply m_killed_with_halted].
  cbn [EI.P02] in Hp. destruct Hp as [-> | ->]; [rewrite mask0U; exact H0| rewrite mask2U; exact H2].
Qed.

Section WireU02.
(** RtWireU's one premise, word for word *)
Hypothesis ZTOPU : forall (CE : Ceiling) (RN : RunRnd) (fuel : nat),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtMainUStmt.rmain_stmtU CE RN (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireU.rtu_run (CE__ := CE) fuel).

(** RtWireU.must_exit_rtu at the list *)
Theorem must_exit_rtu02 : forall (S : list word), In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  forall (fuel : nat) (lim : Z) (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage psegs PC PH) en inp -> valid_input inp ->
  leaves_unreachable_m nstep_rt
    (@W.rtu_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init (reservedZ psegs)))
    (mo0 psegs lim en inp) ->
  tsafe nstep_rt nsafe02U
    (@W.rtu_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init (reservedZ psegs)))
    (mo0 psegs lim en inp) ->
  must_exit_in_scfg alloc_forced_cfg S (mkImage psegs PC PH) lim en inp.
Proof.
  intros S H0 H2 fuel lim en inp VE VI Hleaves Hsafe.
  pose proof (W.impl_rtu_from_main ZTOPU fuel en inp VE VI) as Himpl.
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
           nsafe02U (nodes_sound02U (psegs ++ V)) S (rtu_nodes_exits_ok02 (psegs ++ V) S H0 H2) _ _ _ _ _
           (conj Himpl' (conj Hleaves (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ RDR VIMG) Hsafe))))).
Qed.

(** RtWire131.rt_halts_core_of_model at the list: RtWire131's premise, and nothing more *)
Theorem rtu_halts_core_of_model02 : forall (S : list word), In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  forall lim : Z,
  (forall en inp, valid_entry (mkImage psegs PC PH) en inp -> valid_input inp ->
     exists fuel,
       leaves_unreachable_m nstep_rt
         (@W.rtu_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init (reservedZ psegs)))
         (mo0 psegs lim en inp)
       /\ tsafe nstep_rt nsafe_rt
         (@W.rtu_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init (reservedZ psegs)))
         (mo0 psegs lim en inp)) ->
  halts_core forced_only_cfg lim S (mkImage psegs PC PH).
Proof using ZTOPU.
  intros S H0 H2 lim H. apply (halts_core_mono forced_only_cfg alloc_forced_cfg); [apply forced_only_cfg_least|].
  intros en inp Hve Hvi. destruct (H en inp Hve Hvi) as (fuel & HL & HS).
  apply (must_exit_rtu02 S H0 H2 fuel lim en inp Hve Hvi HL).
  exact (EI.tsafe_and nstep_rt nsafe_rt (fun n _ => EI.P02 n) _ _ HS (@EU.tsafe_rtu_whole_P02 (ceiling_of_sp (bv_unsigned (en_sp en))) _ _ _ _)).
Qed.

End WireU02.
