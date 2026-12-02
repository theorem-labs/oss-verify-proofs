(** * LM.LimMrRev —                   (LimMono route (a), piece (iii): the mremap REVERSE under Inv).  NEW.
    ArmOK's second conjunct at table index 82 (mremap, sys 216) is false in general (LM/ZzMrCex2.armok_79_false: an
    entry ending past 2^64).  Under LimInvDefs.Inv it holds:
    - [limFdI_82]: DOWN to any limit at which the request is not refused, as LM/LimMmap.limFd_84 does for mmap.  The
      mark (Mremap.mremap_budget_refused_b), read at the target model, gives both gates of a grow: the in-place
      post-state's directly, and the move's charge, which bounds every fresh destination's post-state by
      LM/LimMrUse.post_le_charge;
    - [armok82_revI]: the reverse in ArmOK's form, from limFdI_82 at the input's own limit, then LimArmP03.limP_82.
                       (lps         ): the table gained four arms (sys 34 / 99 / 114 / 287), so mremap (sys 216) moved from table index 79 to 82; every index of this file (statements and names) follows it. (LM/ZzMrCex2.armok_79_false keeps its own name.)  fresh_down gives LM/LimMrUse.post_le_charge its 7706 premise, the destination free in the ledger with the source RANGE cut, by lps's region_free_subtract_fits and Inv. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mremap.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimUnf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimTac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimComm.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimTac2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimBrk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimMm.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimMr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimTableDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimArmP03.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimInvDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimMrUse.
Import ListNotations.
Open Scope Z_scope.

(** ** small facts (lps's Checks/BudgetPremise has the same; restated here so LM needs no Checks text) *)
Lemma rf_app_r : forall l1 l2 lo n, region_free (l1 ++ l2) lo n = true -> region_free l2 lo n = true.
Proof.
  intros l1 l2 lo n H. apply region_free_intro. intros a sz Hin.
  exact (region_free_In _ _ _ _ _ H (in_or_app _ _ _ (or_intror Hin))).
Qed.

Lemma rf_map_remove : forall maps old lo n,
  region_free maps lo n = true -> region_free (map_remove maps old) lo n = true.
Proof.
  intros maps old lo n H. apply region_free_intro. intros a sz Hin.
  unfold map_remove in Hin. apply List.filter_In in Hin as [Hin _].
  exact (region_free_In _ _ _ _ _ H Hin).
Qed.

Lemma pru_mod : forall z, page_round_up_Z z mod page_size = 0.
Proof. intro z. unfold page_round_up_Z. apply Z_mod_mult. Qed.

Lemma pru_ge : forall z, 0 <= z -> z <= page_round_up_Z z.
Proof.
  intros z Hz. unfold page_round_up_Z, page_size.
  pose proof (Z_div_mod_eq_full (z + 4096 - 1) 4096). pose proof (Z.mod_pos_bound (z + 4096 - 1) 4096 ltac:(lia)).
  lia.
Qed.

Lemma pa0_facts : forall len, page_align_is0_b len = false ->
  bv_unsigned (Z_to_bv 64 (page_round_up_Z (bv_unsigned len))) = page_round_up_Z (bv_unsigned len)
  /\ 0 < page_round_up_Z (bv_unsigned len).
Proof.
  intros len H. unfold page_align_is0_b in H. apply orb_false_iff in H as [H0 H].
  apply Z.leb_gt in H. pose proof (w_is0_false_pos len H0) as Hp.
  pose proof (pru_ge (bv_unsigned len) ltac:(lia)) as Hg.
  split; [apply mremap_u64; lia | lia].
Qed.

(** ** the two gates at the target model *)
Lemma inplace_down : forall L M old old_n new_n a b,
  mremap_final_budget_b (setlim L M) old old_n old new_n = true ->
  mremap_inplace_grow_b M old old_n new_n a b = true -> mremap_inplace_grow_b (setlim L M) old old_n new_n a b = true.
Proof.
  intros L M old old_n new_n a b Hf H. unfold mremap_inplace_grow_b in *. cbv zeta in *.
  apply andb_true_iff in H as [H _]. apply andb_true_iff. split; [exact H | exact Hf].
Qed.

Lemma fresh_down : forall L M a ns old on dst, Inv M -> page_align_is0_b ns = false ->
  mremap_move_budget_b (setlim L M) old on (Z_to_bv 64 (page_round_up_Z (bv_unsigned ns))) = true ->
  mremap_fresh_b M a (page_round_up_Z (bv_unsigned ns)) old on dst (Z_to_bv 64 (page_round_up_Z (bv_unsigned ns)))
    = true ->
  mremap_fresh_b (setlim L M) a (page_round_up_Z (bv_unsigned ns)) old on dst
    (Z_to_bv 64 (page_round_up_Z (bv_unsigned ns))) = true.
Proof.
  intros L M a ns old on dst HI Hpa Hm H.
  destruct (pa0_facts ns Hpa) as (Hw & Hpos).
  pose proof (pru_mod (bv_unsigned ns)) as Hmod.
  set (nZ := page_round_up_Z (bv_unsigned ns)) in *.
  set (nn := Z_to_bv 64 nZ) in *.
  unfold mremap_fresh_b in *. cbv zeta in *.
  apply andb_true_iff in H as [H Hfin]. apply andb_true_iff. split; [exact H|].
  apply andb_true_iff in H as [H Hrf]. apply andb_true_iff in H as [H Htop].
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ Hal].
  apply Z.leb_le in Htop. apply Z.eqb_eq in Hal.
  rewrite mr_final_setlim. rewrite mr_move_setlim in Hm. apply Z.leb_le in Hm. apply Z.leb_le.
  pose proof (alloc_top_lt (m_vmmaps M)) as Hat.
  assert (Hle : vm_backing_used (mremap_model_next M old on dst nn) <= mremap_move_charge M old on nn).
  { apply post_le_charge; [exact HI | exact Hal | rewrite Hw; exact Hmod | rewrite Hw; lia | rewrite Hw; lia |].
    exact (region_free_subtract_fits _ _ _ _ _ HI (rf_app_r _ _ _ _ Hrf)). }
  lia.
Qed.

(**         (lps         ): a move's destination is [mremap_dst_ok] (lps's [linux_place], read on the maps only, so
    it holds at [setlim L M] by conversion, and [mremap_fresh_b], by [fresh_down]) *)
Lemma dst_down : forall L M a ns old on dst, Inv M -> page_align_is0_b ns = false ->
  mremap_move_budget_b (setlim L M) old on (Z_to_bv 64 (page_round_up_Z (bv_unsigned ns))) = true ->
  mremap_dst_ok M a (page_round_up_Z (bv_unsigned ns)) old on dst (Z_to_bv 64 (page_round_up_Z (bv_unsigned ns))) ->
  mremap_dst_ok (setlim L M) a (page_round_up_Z (bv_unsigned ns)) old on dst
    (Z_to_bv 64 (page_round_up_Z (bv_unsigned ns))).
Proof.
  intros L M a ns old on dst HI Hpa Hm [Hp Hf]. split; [exact Hp|].
  exact (fresh_down L M a ns old on dst HI Hpa Hm Hf).
Qed.

(** ** DOWN, under Inv at the source model *)
Definition LimFdI82 : Prop :=
  forall L i M o, Inv M -> alloc_budget_refused_b i (setlim L M) = false -> bv_unsigned (in_sysno i) = 216 ->
    sa_spec (nth 82 spec_table (mkSpecArm 0%Z unmodeled)) i M o ->
    sa_spec (nth 82 spec_table (mkSpecArm 0%Z unmodeled)) i (setlim L M) (setlim_o L o).

Ltac mr_gates_d :=
  repeat match goal with
  | HR : mremap_final_budget_b (setlim ?L ?M) ?o ?on ?o ?nn && mremap_move_budget_b (setlim ?L ?M) ?o ?on ?nn = true |- _ =>
      apply andb_true_iff in HR; destruct HR as [?HRf ?HRm]
  | Hf : mremap_final_budget_b (setlim ?L ?M) ?o ?on ?o ?nn = true,
    H : mremap_inplace_grow_b ?M ?o ?on ?nn ?a ?b = true |- _ =>
      let H' := fresh "Hg" in pose proof (inplace_down L M o on nn a b Hf H) as H'; clear H
  | HI : Inv ?M, Hm : mremap_move_budget_b (setlim ?L ?M) ?o ?on _ = true,
    H : mremap_fresh_b ?M ?a (page_round_up_Z (bv_unsigned ?ns)) ?o ?on ?d _ = true |- _ =>
      let H' := fresh "Hf" in pose proof (fresh_down L M a ns o on d HI ltac:(assumption) Hm H) as H'; clear H
  | HI : Inv ?M, Hm : mremap_move_budget_b (setlim ?L ?M) ?o ?on _ = true,
    H : mremap_dst_ok ?M ?a (page_round_up_Z (bv_unsigned ?ns)) ?o ?on ?d _ |- _ =>
      let H' := fresh "Hd" in pose proof (dst_down L M a ns o on d HI ltac:(assumption) Hm H) as H'; clear H
  end.

(** a branch whose cased comparisons contradict one another (the mark and the spec case the same sizes) *)
Ltac mr_zfacts :=
  repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  end.

Ltac mr_close_d :=
  mr_gates_d;
  first
    [ solve [exfalso; mr_zfacts; lia]
    | solve [lim_fin3 | lim_fin2 | lim_fin | left; lim_fin | right; lim_fin]
    | lazymatch goal with HI : Inv ?M, Hno : _ = 216 |- context [setlim ?L ?M] =>
        exists (setlim L M), (setlim L M), (@nil event), (@nil event); split; [reflexivity|];
        split; [|reflexivity];
        rewrite ?mr_src_setlim, ?mr_unif_setlim; lim_follow; right;
        first
          [ solve [lim_fin3]
          | match goal with |- context [mremap_inplace_grow_b (setlim L M) ?a ?b ?c ?d ?e] =>
              destruct (mremap_inplace_grow_b (setlim L M) a b c d e) eqn:?; cbv beta iota;
              [right | ]; solve [lim_fin3] end ]
      end ].

Lemma limFdI_82 : LimFdI82.
Proof.
  unfold LimFdI82, spec_table; cbn [nth sa_spec].
  intros L i M o HI HR Hno H.
  unfold alloc_budget_refused_b in HR. rewrite Hno in HR. cbn [Z.eqb Pos.eqb] in HR.
  unfold mremap_budget_refused_b in HR.
  cbn [sa_spec] in *; lim_unf_all; lim_head;
  cbv beta iota zeta delta [bind get_model input] in *;
  destruct o; cbn [setlim_o]; revert HR H; lim_proj; try lim_scrut; lim_case; intros HR H;
  repeat progress (lim_dest2; lim_hcase);
  try apply Bool.negb_false_iff in HR;
  lim_comm;
  try solve [lim_fin3 | lim_fin2 | lim_fin | left; lim_fin | right; lim_fin].
  all: mr_close_d.
  Unshelve. all: exact tt.
Qed.

(** ** the reverse, ArmOK's form, under Inv *)
Lemma armok82_revI : forall L i m o2, Inv m -> vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  bv_unsigned (in_sysno i) = 216 ->
  sa_spec (nth 82 spec_table dflt_arm) i (setlim L m) o2 ->
  exists o1, sa_spec (nth 82 spec_table dflt_arm) i m o1 /\ o2 = setlim_o L o1.
Proof.
  intros L i m o2 HI HL HR Hno H.
  set (L0 := vm_limit (m_vmmaps m)).
  assert (HR' : alloc_budget_refused_b i (setlim L0 (setlim L m)) = false).
  { rewrite setlim_setlim. rewrite (setlim_eta L0 m eq_refl). exact HR. }
  assert (HI' : Inv (setlim L m)) by exact HI.
  pose proof (limFdI_82 L0 i (setlim L m) o2 HI' HR' Hno H) as H1.
  rewrite setlim_setlim, (setlim_eta L0 m eq_refl) in H1.
  exists (setlim_o L0 o2). split; [exact H1|].
  destruct o2 as [x m2 evs|]; [|reflexivity]. cbn [setlim_o]. rewrite setlim_setlim.
  rewrite (setlim_eta L m2); [reflexivity|]. rewrite (limP_82 i (setlim L m) x m2 evs H). reflexivity.
Qed.
