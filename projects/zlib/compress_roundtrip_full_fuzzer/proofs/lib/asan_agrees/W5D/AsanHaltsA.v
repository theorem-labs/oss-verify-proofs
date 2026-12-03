(*         (               )             lps          port: must_exit_in_scfg reads the run's segment list
   (Run.run_segments: the image's segments and the vDSO pair), so SRZ is stated over that list, in the
   srealizes and in init_config; asan_must_exit_target applies srealizes_must_exit there. *)
(** * W5D.AsanHaltsA —                   (the ASan halts row's core, H4:               /       ;                  (a)).
    NEW.  The ASan round-trip image's halts row from the start-up's realization:
    - [SRZ]: the start-up's conclusion at SanitizerBudgets.lim_target, a srealizes of the initial configuration for
      every valid entry and input (       's W5A/A/StartupRtAH.startup_rtAH_target_tid gives it from MAIN at RTA, with
      Ti inp = the union over tid_ok t of T inp t; [good_union] moves TGOOD across that union);
    - [TGOOD]: the trace sets show no kill and exit codes only in S (W5D/TsemGoodA.tsem_good_P_knil at the endgame's
      T, through A4EAw's t_eq);
    then H1 (W5D/RzMustExitA.srealizes_must_exit) at the initial configuration gives the configured must-exit at
    rz_cfg = alloc_forced_cfg ([asan_must_exit_target]); must_exit_in_scfg_mono moves it to forced_only_cfg; and
    LM/LimTableI.halts_row_mono_inv (LimMono route (a)) moves it down to any L1 <= lim_target ([asan_halts_row]), in
    particular the graded row's ShippedBudgets.lim_source ([asan_halts_row_shipped]). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.FO Require Import FOCore.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.FO.RzCfg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.SpinAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.LM.LimTableI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RzMustExitA.
Import ListNotations.
Open Scope Z_scope.
(* kitfix4 alias stage: Module SA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg expanded *)
(* kitfix4 alias stage: Module SPA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.SpinAlg expanded *)
(* kitfix4 alias stage: Module TG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_asan expanded *)
Local Notation asegs := RtImageA.rta_psegs.

Definition asan_img : Image := mkImage OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.phdrs.

(** every spurious family is off in forced_only_cfg *)
Lemma cfg_le_fo_af : cfg_le forced_only_cfg alloc_forced_cfg.
Proof. intros f H. destruct f; cbn in H; discriminate H. Qed.

Lemma lim_source_le_target : ShippedBudgets.lim_source <= SanitizerBudgets.lim_target.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Section HaltsAsan.
Variable S : list word.

(** a union of good trace sets is good (the start-up's per-tid union) *)
Lemma good_union : forall {I : Type} (P : I -> Prop) (T : I -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.TSet),
  (forall i, no_kill (T i) /\ codes_in S (T i)) ->
  no_kill (fun tr => exists i, P i /\ T i tr) /\ codes_in S (fun tr => exists i, P i /\ T i tr).
Proof.
  intros I P T H. split.
  - intros tr (i & _ & Ht). exact (proj1 (H i) tr Ht).
  - intros tr (i & _ & Ht). exact (proj2 (H i) tr Ht).
Qed.

Variable Ti : ProcInput -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.TSet.
Hypothesis SRZ : forall en inp, valid_entry asan_img en inp -> valid_input inp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.SpinAlg.srealizes (run_segments OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en))
    (init_config (run_segments OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)
       SanitizerBudgets.lim_target inp)
    (Ti inp).
Hypothesis TGOOD : forall inp, no_kill (Ti inp) /\ codes_in S (Ti inp).

Theorem asan_must_exit_target : forall en inp, valid_entry asan_img en inp -> valid_input inp ->
  must_exit_in_scfg alloc_forced_cfg S asan_img SanitizerBudgets.lim_target en inp.
Proof.
  intros en inp Hve Hvi. pose proof (SRZ en inp Hve Hvi) as H.
  destruct (TGOOD inp) as (NK & CI).
  destruct en as [sp brk0 mbase rnd]. unfold asan_img, must_exit_in_scfg. cbn [en_sp en_brk en_mmap_base en_draw] in H.
  apply (srealizes_must_exit (run_segments OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments inp sp mbase) S _ _ H NK CI).
  apply halt_ok_running. reflexivity.
Qed.

Theorem asan_halts_row : forall L1, L1 <= SanitizerBudgets.lim_target ->
  halts_allowed_T_scfg_budgets forced_only_cfg L1 S asan_img.
Proof.
  intros L1 HL. apply (halts_row_mono_inv forced_only_cfg S asan_img L1 SanitizerBudgets.lim_target HL).
  intros en inp Hve Hvi _.
  apply (must_exit_in_scfg_mono forced_only_cfg alloc_forced_cfg S asan_img _ en inp cfg_le_fo_af
           (run_decided_classic _ _ _ _ _)).
  exact (asan_must_exit_target en inp Hve Hvi).
Qed.

Corollary asan_halts_row_shipped : halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source S asan_img.
Proof. exact (asan_halts_row _ lim_source_le_target). Qed.
End HaltsAsan.
