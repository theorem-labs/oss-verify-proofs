(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/cgif/cgif_file_fuzzer/proofs/lib/YO01.v: its tset_const04, unchanged; its run_stops_sound follows sym_run_toF_sound of Reusable/FStep.v, for a run that stops at a list of addresses; the driver's proof, drive_sound, is new. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation drive_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.drive_ok native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation free_site_hw := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.free_site_hw native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation pm_site := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.pm_site native_image_ctx) (only parsing).
Local Notation run_stops := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.run_stops native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok native_image_ctx) (only parsing).
(* Soundness of the driver: drive_ok lbl c ss k gb = true, with the invariant at ss, gives realizes (Tl lbl), by
   induction on the certificate.  Tl, the leaf check and the leaf obligation are parameters. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

(* Copied from cgif's proofs/lib/YO01.v (tset_const04), proof unchanged: a granted-paths-only constant tset. *)
Lemma tset_const04 {fx : FPState} {A} : forall (t : itree astate A) (K : A -> TSet) (T : TSet),
safe t -> (forall tr a, cpath04 t tr a -> t_eq (K a) T) -> t_eq (tset t K) T.
Proof.
induction t as [a | q s k IH | f]; intros K T Hs HK; cbn in *.
- apply (HK []). reflexivity.
- assert (STEP : forall z, canswer04 q z -> answer_ok q z -> t_eq (tset (k z) K) T).
{ intros z Hz Hok. apply IH; [apply Hs; exact Hok|]. intros tr a Hp. apply (HK ((q, z) :: tr)). cbn. split; [reflexivity|]. split; [exact Hz | exact Hp]. }
destruct (fallible q) eqn:Hf; [destruct (spurious q) eqn:Hsp|].
+ eapply t_eq_trans; [| apply t_alt2_idem]. apply t_alt2_congr; apply STEP;
try (apply answer_ok_kernel; exact Hf);
destruct q; cbn in Hf, Hsp |- *; try discriminate; unfold canswer04; cbn; auto.
+ apply STEP; [| apply answer_ok_kernel; exact Hf].
destruct q; cbn in Hf, Hsp |- *; try discriminate; unfold canswer04; cbn; auto.
+ apply STEP; [| apply canon_answer_ok].
destruct q; cbn in Hf |- *; try discriminate; unfold canswer04; cbn; try reflexivity.
apply Z.mod_pos_bound. lia.
- destruct Hs.
Qed.

(* the trace set at a posix_memalign site: granted paths return a block, so it is the Some continuation's *)
Lemma pm_collapse {fx : FPState} : forall n A (T T0 : TSet), WF A -> 0 <= n -> size_overflows n = false ->
t_eq (tset (malloc n A) (fun r => match fst r with Some _ => T | None => T0 end)) T.
Proof.
intros n A T T0 HW Hn Ho. apply tset_const04; [apply malloc_safe; assumption|].
intros tr a Hp. destruct (malloc_cpath04_some n A tr a Ho Hp) as (p & Hp'). rewrite Hp'. apply t_eq_refl.
Qed.

Section r. Context {fx : FPState}.
Theorem run_stops_sound : forall fuel stops E ss ss' st ms,
st_okF zsegs E ss ms -> run_stops fuel stops ss = (ss', st) ->
exists ms', msteps zsegs ms ms' /\
match st with
| RS_ecall => st_okF_ecall zsegs E ss' ms'
| _ => st_okF zsegs E ss' ms'
end /\ skeleton (ss_mem ss') = skeleton (ss_mem ss) /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
induction fuel as [|fuel IH]; intros stops E ss ss' st ms HS H; cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.run_stops] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
- destruct (existsb (Z.eqb (ss_pc ss)) stops).
{ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl]. }
destruct (sym_stepX zsegs ztbl ss) as [ss1|ss1|why] eqn:Hs.
+ destruct (sym_stepX_sound zsegs ztbl ztbl_ok E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hfr1).
pose proof (sym_stepX_skeleton zsegs ztbl ss ss1 Hs) as Hsk1.
destruct (IH stops E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS' & Hsk & Hfr).
exists ms'. split.
{ eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS'|]. split; [congruence|].
eapply frame_of_trans; [symmetry; exact Hsk1 | exact Hfr1 | exact Hfr].
+ injection H as <- <-.
destruct (sym_stepX_ecall zsegs ztbl ztbl_ok E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hm & Hsk).
exists ms1. split.
{ eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS1|]. split; [exact Hsk|]. rewrite Hm. apply frame_of_refl.
+ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS| split; [reflexivity| apply frame_of_refl]].
Qed.
End r.

Lemma nzl_eqb_eq : forall l l', nzl_eqb l l' = true -> l = l'.
Proof.
induction l as [|[a b] l IH]; intros [|[a' b'] l'] H; cbn in H; try discriminate; [reflexivity|].
apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2. subst. f_equal. apply IH. exact H3.
Qed.
Lemma anch_eqb_sound {rc : RunCeil} : forall E G G', anch_eqb G G' = true -> stack_anchored E G -> stack_anchored E G'.
Proof. intros E G G' H HA. unfold anch_eqb in H. apply nzl_eqb_eq in H. unfold stack_anchored in *. rewrite <- H. exact HA. Qed.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
(* posix_memalign(res, 16, n) meets its contract at PM_ENTRY: PmGlue.src0_pm16 for MR = MRx *)
Hypothesis PMR : forall fx' : FPState, @pm16_realizes fx' rc B MR PM_ENTRY REPL.

Definition Inv (E : env) (ss : sstate) (ms : machine_state) (md : Model) (L : layout) (A : astate)
  (gb : list (nat * Z)) (k : nat) : Prop :=
st_okF zsegs E ss ms /\ stack_anchored E (ss_facts ss) /\ MR L A (ms_mem ms) md /\ WF A /\ bounded A /\
HeapInv E L A gb k.

(* resources, explicit: RI m A says A has room for m more allocations *)
Variable RI : nat -> astate -> Prop.
Hypothesis RI_pm : forall m A n, RI (S m) A -> 0 < n < MMAP_THRESHOLD ->
  gtree mgrant (malloc n A) /\ st_init_done A = true.
Hypothesis RI_pm_post : forall m A n tr r A', RI (S m) A -> cpath (malloc n A) tr (r, A') -> RI m A'.
Hypothesis RI_free_post : forall m A p tr A', RI m A -> cpath (free (Some p) A) tr (tt, A') -> RI m A'.

(* the leaves *)
Variable Tl : nat -> TSet.
Variable leaf_chk : nat -> nat -> list (nat * Z) -> sstate -> bool.
Hypothesis LEAF : forall l k gb ss E ms md L A, leaf_chk l k gb ss = true -> Inv E ss ms md L A gb k ->
  realizes zsegs (mkCfg ms md) (Tl l).

(* REMAINING GOALS, stated as hypotheses (see the report) *)
Hypothesis COAL : forall E m rs, mem_ok zsegs E m rs -> mem_ok zsegs E m (coalesce rs).
Hypothesis MR_RUN : forall E G gb k L A m m' md rs rs', HeapInv E L A gb k -> MR L A m md ->
  facts_ok E G -> stack_anchored E G -> wr_checkb G DKEEP gb rs = true -> frame_of E rs m m' ->
  skeleton rs' = skeleton rs -> mem_ok zsegs E m' rs' -> MR L A m' md.
Hypothesis PM_SOME : forall E s1 ms md L A gb k pi q A' L' ms' md' g,
  Inv E s1 ms md L A gb k -> pm_hints s1 k = Some pi -> pm_check s1 pi k gb = true ->
  @st_ok zsegs (fp_of ms) (pm_env E k (ms_regs ms') g (ptr_addr L' q))
    (post_state s1 (pi_ra pi) k (slot_region (pi_slot pi) (k + 17) :: pi_rs2 pi)) ms' ->
  stack_anchored (pm_env E k (ms_regs ms') g (ptr_addr L' q)) (ss_facts s1) ->
  MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
  (forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
  getr (ms_regs ms') 10%bv = Z_to_bv 64 0 -> ptr_addr L' q <> 0 ->
  (exists b1 b2, user_blocks A' = b1 ++ (q, pi_n pi) :: b2 /\ user_blocks A = b1 ++ b2) ->
  Inv (pm_env E k (ms_regs ms') g (ptr_addr L' q)) (pm_some_state s1 pi k) ms' md' L' A'
    (((k + 17)%nat, pi_n pi) :: gb) (k + KSTEP).
Hypothesis PM_NONE : forall E s1 ms md L A gb k pi A' L' ms' md' g,
  Inv E s1 ms md L A gb k -> pm_hints s1 k = Some pi -> pm_check s1 pi k gb = true ->
  @st_ok zsegs (fp_of ms) (post_env E k (ms_regs ms') g) (post_state s1 (pi_ra pi) k (pi_rs0 pi)) ms' ->
  stack_anchored (post_env E k (ms_regs ms') g) (ss_facts s1) ->
  MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
  (forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
  user_blocks A' = user_blocks A ->
  Inv (post_env E k (ms_regs ms') g) (pm_none_state s1 pi k) ms' md' L' A' gb (k + KSTEP).
Hypothesis FREE_POST : forall E s1 ms md L A gb k fi p n A' L' ms' md' g,
  Inv E s1 ms md L A gb k -> free_hints s1 k = Some fi -> free_check s1 fi k gb = true ->
  blk_size gb (fi_kb fi) = Some n -> In (p, n) (user_blocks A) -> ptr_addr L p = bv_unsigned (ew E (fi_kb fi)) ->
  @st_ok zsegs (fp_of ms) (post_env E k (ms_regs ms') g) (post_state s1 (fi_ra fi) k (fi_rs2 fi)) ms' ->
  stack_anchored (post_env E k (ms_regs ms') g) (ss_facts s1) ->
  MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
  (exists b1 b2, user_blocks A = b1 ++ (p, n) :: b2 /\ user_blocks A' = b1 ++ b2) ->
  (forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks A') /\ ptr_addr L' q = ptr_addr L q) ->
  Inv (post_env E k (ms_regs ms') g) (free_state s1 fi k) ms' md' L' A' (drop_gb (fi_kb fi) gb) (k + KSTEP).
Hypothesis FNULL : forall E s1 ms md L A gb k ra,
  Inv E s1 ms md L A gb k -> fnull_check s1 = true -> sr_get (ss_regs s1) 1%bv = SLit ra ->
  Inv E (fnull_state s1) (@mkst (fp_of ms) (ms_regs ms) (Z_to_bv 64 ra) (ms_mem ms) (seg_rom zsegs)) md L A gb k.

Lemma Inv_coalesce : forall E ss ms md L A gb k, Inv E ss ms md L A gb k -> Inv E (coalesce_ss ss) ms md L A gb k.
Proof.
intros E ss ms md L A gb k (HS & HSA & R). split; [| exact (conj HSA R)].
destruct HS as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
unfold st_okF, coalesce_ss, with_mem; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
repeat (split; [assumption|]). split; [apply COAL; exact H8 | exact H9].
Qed.

Lemma Inv_run : forall E ss ms md L A gb k s1 st,
Inv E ss ms md L A gb k -> wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) = true ->
anch_eqb (ss_facts ss) (ss_facts s1) = true -> run_stops FUEL STOPS ss = (s1, st) -> st <> RS_ecall ->
exists ms1, msteps zsegs ms ms1 /\ Inv E s1 ms1 md L A gb k.
Proof.
intros E ss ms md L A gb k s1 st (HS & HSA & HMR & HW & HB & HH) Hwr Han Hrun Hne.
destruct (run_stops_sound FUEL STOPS E ss s1 st ms HS Hrun) as (ms1 & Hms & HS1 & Hsk & Hfr).
assert (HS1' : st_okF zsegs E s1 ms1) by (destruct st; [exact HS1 | exfalso; apply Hne; reflexivity | exact HS1]).
exists ms1. split; [exact Hms|]. split; [exact HS1'|]. split; [exact (anch_eqb_sound E _ _ Han HSA)|].
split; [| exact (conj HW (conj HB HH))].
destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG). destruct HS1' as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
exact (MR_RUN E (ss_facts ss) gb k L A (ms_mem ms) (ms_mem ms1) md (ss_mem ss) (ss_mem s1) HH HMR HG HSA Hwr Hfr Hsk HM1).
Qed.

Lemma node_run : forall E ss ms md L A gb k s1 st T,
Inv E ss ms md L A gb k -> wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) = true ->
anch_eqb (ss_facts ss) (ss_facts s1) = true -> run_stops FUEL STOPS ss = (s1, st) -> st <> RS_ecall ->
(forall ms1, Inv E s1 ms1 md L A gb k -> realizes zsegs (mkCfg ms1 md) T) -> realizes zsegs (mkCfg ms md) T.
Proof.
intros E ss ms md L A gb k s1 st T HI Hwr Han Hrun Hne HK.
destruct (Inv_run E ss ms md L A gb k s1 st HI Hwr Han Hrun Hne) as (ms1 & Hms & HI1).
destruct HI as (_ & _ & HMR & _). destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & _).
exact (rz_msteps zsegs ms ms1 md T Hh Hlz Hms (HK ms1 HI1)).
Qed.

Lemma Inv_add_cond : forall E ss ms md L A gb k c,
Inv E ss ms md L A gb k -> st_okF zsegs E (add_cond ss c) ms -> Inv E (add_cond ss c) ms md L A gb k.
Proof. intros E ss ms md L A gb k c (_ & HSA & R) HS. split; [exact HS|]. split; [exact HSA | exact R]. Qed.

Lemma lit_of_some : forall v z, lit_of v = Some z -> v = SLit z.
Proof. intros v z H. destruct v; try discriminate. injection H as ->. reflexivity. Qed.

Lemma pm_hints_spec : forall s k pi, pm_hints s k = Some pi ->
sr_get (ss_regs s) 12 = SLit (pi_n pi) /\
drv_add_statics B (map snd (pi_l0 pi)) (k + 16) = Some (pi_rs0 pi) /\
drv_add_statics B (map snd (pi_l1 pi)) (k + 16) = Some (pi_rs2 pi).
Proof.
intros s k pi H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints in H.
destruct (lit_of (sr_get (ss_regs s) 1)) as [ra|]; [|discriminate].
destruct (sp_of (sr_get (ss_regs s) 2)) as [sp|]; [|discriminate].
destruct (sp_of (sr_get (ss_regs s) 10)) as [slot|]; [|discriminate].
destruct (lit_of (sr_get (ss_regs s) 12)) as [n|] eqn:Hn; [|discriminate]. apply lit_of_some in Hn.
destruct (drv_add_statics _ _ _) as [rs0|] eqn:H0; [|discriminate].
destruct (drv_add_statics B (map snd (flat_map _ _)) _) as [rs2|] eqn:H2; [|discriminate].
destruct (add_tabs rs0); [|discriminate]. destruct (add_tabs rs2); [|discriminate].
injection H as <-. cbn. rewrite Hn. auto.
Qed.

Lemma free_hints_spec : forall s k fi, free_hints s k = Some fi ->
fold_bytes (ss_facts s) (sr_get (ss_regs s) 10) = SOff (fi_kb fi) 0 /\
drv_add_statics B (map snd (fi_l1 fi)) (k + 16) = Some (fi_rs2 fi).
Proof.
intros s k fi H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints in H.
destruct (lit_of (sr_get (ss_regs s) 1)) as [ra|]; [|discriminate].
destruct (sp_of (sr_get (ss_regs s) 2)) as [sp|]; [|discriminate].
destruct (fold_bytes (ss_facts s) (sr_get (ss_regs s) 10)) eqn:Hf; try discriminate.
match type of Hf with _ = SOff _ ?o => destruct o; try discriminate end.
destruct (drv_add_statics _ _ _) as [rs2|] eqn:H2; [|discriminate].
destruct (add_tabs rs2); [|discriminate]. injection H as <-. cbn. auto.
Qed.

Lemma denot_off0 : forall E n, sv_denot E (SOff n 0) = ew E n.
Proof. intros E n. cbn [sv_denot]. rewrite Z.add_0_r. apply lit_of_unsigned. Qed.

Theorem drive_sound : forall c lbl ss0 k gb E ms md L A m,
drive_ok leaf_chk lbl c ss0 k gb = true -> Inv E ss0 ms md L A gb k ->
(cert_allocs c <= m)%nat -> RI m A ->
realizes zsegs (mkCfg ms md) (Tl lbl).
Proof.
induction c as [l | t IHt f IHf | ln cs IHs cn IHn | c' IH | c' IH];
intros lbl ss0 k gb E ms md L A m Hd HI0 Hm HR; cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.drive_ok cert_allocs] in Hd, Hm;
pose proof (Inv_coalesce E ss0 ms md L A gb k HI0) as HI;
revert Hd; destruct (run_stops FUEL STOPS (coalesce_ss ss0)) as [s1 st] eqn:Hrun; intros Hd;
apply andb_prop in Hd as [Hd Hc]; apply andb_prop in Hd as [Hwr Han];
(destruct st as [| |why]; [| cbv beta iota in Hc; discriminate Hc | destruct why]); try (cbv beta iota in Hc; discriminate Hc).
- (* leaf *)
apply andb_prop in Hc as [Hl Hlc]. apply Nat.eqb_eq in Hl. subst l.
apply (node_run E _ ms md L A gb k s1 _ _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. exact (LEAF lbl k gb s1 E ms1 md L A Hlc HI1).
- (* branch *)
apply andb_prop in Hc as [Ht Hf].
apply (node_run E _ ms md L A gb k s1 _ _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as (HS1 & _).
apply (st_okF_branch zsegs E s1 ms1 _ c a b HS1); intros _ HSc.
+ apply (IHt lbl _ k gb E ms1 md L A m Ht (Inv_add_cond E s1 ms1 md L A gb k _ HI1 HSc)); [lia | exact HR].
+ apply (IHf lbl _ k gb E ms1 md L A m Hf (Inv_add_cond E s1 ms1 md L A gb k _ HI1 HSc)); [lia | exact HR].
- (* posix_memalign *)
destruct (pm_hints s1 k) as [pi|] eqn:Hpi; [|discriminate Hc].
apply andb_prop in Hc as [Hc Hn]. apply andb_prop in Hc as [Hpc Hs].
destruct m as [|m]; [lia|].
apply (node_run E _ ms md L A gb k s1 _ _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as (HS1 & HSA1 & HMR1 & HW & HB & HH).
destruct (pm_hints_spec s1 k pi Hpi) as (H12 & Hst0 & Hst2).
pose proof Hpc as Hpc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check in Hpc'.
repeat match type of Hpc' with (_ && _) = true => apply andb_prop in Hpc' as [Hpc' ?] end.
rename Hpc' into Hck.
match goal with H : (pi_n pi <? MMAP_THRESHOLD) = true |- _ => apply Z.ltb_lt in H; rename H into Hn1 end.
match goal with H : (0 <? pi_n pi) = true |- _ => apply Z.ltb_lt in H; rename H into Hn0 end.
match goal with H : zero_check _ _ _ _ = true |- _ => rename H into Hz end.
match goal with H : ss_atoms_lt _ (post_state _ _ _ _) = true |- _ => rename H into Hat end.
destruct (RI_pm m A (pi_n pi) HR (conj Hn0 Hn1)) as (Hg & Hid).
set (K := fun r : option sptr * astate => match fst r with Some _ => Tl lbl | None => Tl ln end).
apply (rz_conseq zsegs _ (tset (malloc (pi_n pi) A) K)); [| apply pm_collapse; [exact HW | lia | unfold size_overflows, MMAP_THRESHOLD in *; apply Z.leb_gt; lia]].
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.pm_site native_image_ctx) (fp_of ms1) rc B MR LAWS AX PM_ENTRY REPL (PMR (fp_of ms1)) E s1 ms1 md L A (pi_n pi) (pi_sp pi)
  (pi_slot pi) DKEEP gb k (pi_l0 pi) (pi_l1 pi) (pi_rs0 pi) (pi_rs2 pi) (pi_ra pi) K HL1 HSA1 Hck Hst0 Hst2 Hat
  HMR1 HW HB).
+ intros Hf. rewrite Hid in Hf. discriminate.
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 12%bv). change (sr_get (ss_regs s1) 12%bv) with (sr_get (ss_regs s1) 12).
  rewrite H12. reflexivity.
+ exact (conj Hn0 Hn1).
+ intros i Hi. destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & HM & _).
  pose proof (zero_check_sound src0segs E (ms_mem ms1) (ss_mem s1) (SLit REPL) 4 HM Hz i ltac:(lia)) as Hb.
  cbn [sv_denot] in Hb. rewrite u64_id in Hb by (unfold REPL; lia). exact Hb.
+ intros kb sz Hin. destruct HH as (HH1 & _). destruct (HH1 kb sz Hin) as (_ & _ & p & Hp & Ha). exists p. auto.
+ apply (jinv_malloc_nonesome K A (pi_n pi) (Tl ln) (Tl lbl) HW ltac:(lia)); intros; apply t_eq_refl.
+ exact Hg.
+ intros q A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hkeep _ _ Ha0 Hnz Hsplit _. cbn [K fst].
  eapply (IHs lbl _ _ _ _ ms' md' L' A' m Hs).
  * exact (PM_SOME E s1 ms1 md L A gb k pi q A' L' ms' md' g HI1 Hpi Hpc HS' HSA' HMR' HW' HB' Hkeep Ha0 Hnz Hsplit).
  * lia.
  * exact (RI_pm_post m A (pi_n pi) tr _ A' HR Hpath).
+ intros A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hkeep _ _ Hub. cbn [K fst].
  eapply (IHn ln _ _ _ _ ms' md' L' A' m Hn).
  * exact (PM_NONE E s1 ms1 md L A gb k pi A' L' ms' md' g HI1 Hpi Hpc HS' HSA' HMR' HW' HB' Hkeep Hub).
  * lia.
  * exact (RI_pm_post m A (pi_n pi) tr _ A' HR Hpath).
- (* free(p) *)
destruct (free_hints s1 k) as [fi|] eqn:Hfi; [|discriminate Hc].
apply andb_prop in Hc as [Hfc Hc].
apply (node_run E _ ms md L A gb k s1 _ _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as (HS1 & HSA1 & HMR1 & HW & HB & HH).
destruct (free_hints_spec s1 k fi Hfi) as (Hfold & Hst2).
pose proof Hfc as Hfc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check in Hfc'.
apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hbs Hck].
destruct (blk_size gb (fi_kb fi)) as [n|] eqn:Hbsz; [|discriminate Hbs].
destruct HH as (HH1 & HND & HDA).
destruct (HH1 (fi_kb fi) n (blk_size_In _ _ _ Hbsz)) as (_ & _ & p & Hp & Hpa).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.free_site_hw native_image_ctx) (fp_of ms1) rc B API AX E s1 ms1 md L A p n (fi_sp fi) DKEEP (drop_gb (fi_kb fi) gb) k (fi_l1 fi)
  (fi_rs2 fi) (fi_ra fi) (Tl lbl) HL1 HSA1 Hck Hst2 HMR1 HW HB (init_done_of_block A (p, n) HW Hp) Hp).
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Hfold, denot_off0, Hpa. symmetry. apply lit_of_unsigned.
+ intros kb' sz Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
  apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
  destruct (HH1 kb' sz Hin) as (_ & _ & q & Hq & Hqa). exists q. split; [exact Hq|]. split; [exact Hqa|].
  intros ->. apply (HDA kb' sz (fi_kb fi) n Hin (blk_size_In _ _ _ Hbsz) Hne). rewrite <- Hqa, <- Hpa. reflexivity.
+ intros A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hsplit Hkeep _ _.
  eapply (IH lbl _ _ _ _ ms' md' L' A' m Hc).
  * exact (FREE_POST E s1 ms1 md L A gb k fi p n A' L' ms' md' g HI1 Hfi Hfc Hbsz Hp Hpa HS' HSA' HMR' HW' HB' Hsplit Hkeep).
  * lia.
  * exact (RI_free_post m A p tr A' HR Hpath).
- (* free(NULL) *)
apply andb_prop in Hc as [Hfn Hc].
apply (node_run E _ ms md L A gb k s1 _ _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as (HS1 & HSA1 & HMR1 & HW & HB & HH).
pose proof Hfn as Hfn'. unfold fnull_check in Hfn'.
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|rewrite andb_false_r in Hfn'; discriminate].
assert (Hra' : sr_get (ss_regs s1) 1 = SLit ra) by (destruct (sr_get (ss_regs s1) 1); try discriminate; injection Hra as ->; reflexivity).
apply andb_prop in Hfn' as [Hfn' Hj]. apply andb_prop in Hj as [Hj Hra2]. apply andb_prop in Hj as [Hj Hra1].
apply andb_prop in Hfn' as [Hfn' Hrv]. apply andb_prop in Hfn' as [Hpc Ha0].
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Ha0.
destruct (mr_model B MR LAWS _ _ _ _ HMR1) as (Hh & Hlz & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 0).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Ha0. reflexivity. }
assert (G1 : getr (ms_regs ms1) 1%bv = Z_to_bv 64 ra).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 1%bv). change (sr_get (ss_regs s1) 1%bv) with (sr_get (ss_regs s1) 1).
  rewrite Hra'. reflexivity. }
assert (Gr : Hoare.ret_ok (Z_to_bv 64 ra)) by (unfold Hoare.ret_ok; apply bv_eqb_eq; exact Hj).
apply (SR_realizes zsegs _ _ _ (@jfree_null (fp_of ms1) B (@aa_free_null _ _ API (fp_of ms1)) E s1 ms1 md (Z_to_bv 64 ra) HL1
  ltac:(rewrite Hpc; reflexivity) ltac:(destruct (ss_resv s1); [discriminate | reflexivity]) Hh Hlz G10 G1 Gr)).
intros c ->. apply (IH lbl _ k gb E _ md L A m Hc (FNULL E s1 ms1 md L A gb k ra HI1 Hfn Hra') Hm HR).
Qed.
End m.
Print Assumptions drive_sound.

End NativeWorldImage.
