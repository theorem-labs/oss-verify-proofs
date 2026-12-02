(** * W5E.Row1EndA — the B twin of       's               the combined (both image) round-trip row's back half
      (       ,           ;           s2: the combined round-trip row, DEV; ruling (a): the source side is shared).
      NEW.  No Module alias: every name is a full path.
    The combined round-trip slot (render Proof.v l.438-444: [strong_universal_error_free_T_scfg_budgets SpuriousCfgM.cfg
    SanitizerBudgets.lim_source SanitizerBudgets.lim_target <plain Src image> <both Tgt image>], SpuriousCfgM.cfg being
    FO/FOCore's [alloc_forced_cfg] by conversion), composed from:
    - the TARGET:        's step-4 W5E/A5EndA.a5_end_srz (its one premise FUZZ, at W5E/RtStkA's stacks) through
      [srealizes_run_bridgeB] (W5D/JBehaviorA's srealizes_run_bridge restated here word for word: it is generic in the
      segments and reads only            and         , so the target side needs no JBehavior twin);
    - the SOURCE: [PLAIN] := [plain_row_source_stmt], stated with        's        RtPlainTopB.Tdef;              
      discharges it by the SHARED source proof ZL2W/RtPlainRow.plain_row_source (stated with RtPlainTop.Tdef; the two
      Tdefs are convertible:        's       tdef1,       );
    - unit-d's ZL2W/RtPlainPair.Tdef_ceiling (a shared source text) between the two stack tops' ceilings.
    [row1_end] is the row at alloc_forced_cfg, generic in FUZZJ's address map [addr]. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.FO Require Import FOCore RzCfg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5EndA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImageB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_both.
Open Scope Z_scope.

(** the row's two images, as Proof.v writes them *)
Definition src_img : Image :=
  mkImage OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs.
Definition tgt_img : Image :=
  mkImage OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs.

(** W5D/JBehaviorA.srealizes_run_bridge, word for word (Section variable segs made a binder);          JBA1's
             form, over the run's segments (lps 7706 run_segments, W5E/A5EndA.a5_end_srz's form) *)
Theorem srealizes_run_bridgeB : forall (segs : list Segment) pc ph lim en inp (T : TSet),
  srealizes (run_segments segs inp (en_sp en) (en_mmap_base en))
    (init_config (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_brk en) (en_mmap_base en)
       (en_draw en) lim inp) T ->
  (forall tr, bh_traces (run_scfg rz_cfg (mkImage segs pc ph) lim en inp) tr <-> T tr)
  /\ ~ bh_errors (run_scfg rz_cfg (mkImage segs pc ph) lim en inp)
  /\ ~ bh_unmodeled (run_scfg rz_cfg (mkImage segs pc ph) lim en inp).
Proof.
  intros segs pc ph lim [sp brk mb rnd] inp T H. cbn [en_sp en_brk en_mmap_base en_draw] in H.
  cbn [run_scfg bh_traces bh_errors bh_unmodeled].
  split; [exact (srealizes_obs_iff _ _ T H)|].
  split; [exact (srealizes_no_error _ _ T H)|].
  intros HU. apply (srealizes_no_error _ _ T H). exact (reaches_unmodeled_cfg_reaches_error_cfg _ rz_cfg _ HU).
Qed.

(** the source side's statement (W5D/Row1EndA's, at RtPlainTopB.Tdef) *)
Definition plain_row_source_stmt : Prop :=
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry src_img en inp -> valid_input inp ->
    ~ run_scfg_budget_refused alloc_forced_cfg src_img SanitizerBudgets.lim_source en inp ->
    ~ bh_errors (run_scfg alloc_forced_cfg src_img SanitizerBudgets.lim_source en inp)
    /\ forall tr, bh_traces (run_scfg alloc_forced_cfg src_img SanitizerBudgets.lim_source en inp) tr <->
         exists t : word, (0 < bv_unsigned t < 2 ^ 22)
                          /\ @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.Tdef (ceiling_of_sp (bv_unsigned (en_sp en)))
                               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec
                               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp t tr.

Section Row1.
Variable addr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr -> Z.
Hypothesis FUZZ : forall (CE : Ceiling) (AR : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes)
  (LAY : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.layoutA),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5EndA.fuzz_slot CE AR LAY addr
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.hstkA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fsstkA.
Hypothesis PLAIN : plain_row_source_stmt.

(** the target's behaviour at the row's budget: the B a5_end_srz through the bridge *)
Lemma tgt_behavior : forall (en : ExecEntry) (inp : ProcInput),
  valid_entry tgt_img en inp -> valid_input inp ->
  ~ bh_errors (run_scfg alloc_forced_cfg tgt_img SanitizerBudgets.lim_target en inp)
  /\ forall tr, bh_traces (run_scfg alloc_forced_cfg tgt_img SanitizerBudgets.lim_target en inp) tr <->
       exists t : word, (0 < bv_unsigned t < 2 ^ 22)
                        /\ @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.Tdef (ceiling_of_sp (bv_unsigned (en_sp en)))
                             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec
                             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp t tr.
Proof.
  intros en inp Hve Hvi.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5EndA.a5_end_srz (run_rnd_of inp (en_sp en) (en_mmap_base en) (en_draw en)) addr FUZZ
                en inp Hve Hvi) as Hsrz.
  destruct (srealizes_run_bridgeB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImageB.rtb_psegs
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs
              SanitizerBudgets.lim_target en inp _ Hsrz)
    as (Htr & Her & _).
  split; [exact Her|].
  intros tr. split.
  - intros H. destruct (proj1 (Htr tr) H) as (t & Ht & HT). exists t. split; [exact Ht| exact HT].
  - intros (t & Ht & HT). apply (proj2 (Htr tr)). exists t. split; [exact Ht| exact HT].
Qed.

(** THE COMBINED ROUND-TRIP ROW at alloc_forced_cfg (= Proof.v's SpuriousCfgM.cfg) *)
Theorem row1_end : strong_universal_error_free_T_scfg_budgets alloc_forced_cfg
  SanitizerBudgets.lim_source SanitizerBudgets.lim_target src_img tgt_img.
Proof using addr FUZZ PLAIN.
  intros en_s en_t inp Hs Ht Hv Hb.
  unfold strong_equiv_error_free_budgets_scfg, error_free, trace_equiv.
  destruct (PLAIN en_s inp Hs Hv Hb) as (Hse & Hstr).
  destruct (tgt_behavior en_t inp Ht Hv) as (Hte & Httr).
  split; [exact Hse|]. split; [exact Hte|].
  intros tr. split.
  - intros H. apply (proj2 (Httr tr)). destruct (proj1 (Hstr tr) H) as (t & Hb' & HT).
    exists t. split; [exact Hb'|].
    exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.Tdef_ceiling
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec _ _ inp t Hb' (valid_input_channel_reader inp Hv) (valid_input_image inp Hv) tr) HT).
  - intros H. apply (proj2 (Hstr tr)). destruct (proj1 (Httr tr) H) as (t & Hb' & HT).
    exists t. split; [exact Hb'|].
    exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.Tdef_ceiling
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec _ _ inp t Hb' (valid_input_channel_reader inp Hv) (valid_input_image inp Hv) tr) HT).
Qed.
End Row1.
