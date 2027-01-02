(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/cgif/cgif_file_fuzzer/proofs/lib/UI1y.v: its u64_range', a lemma of one line, renamed u64r. *)
(* Modified by Trevor Hansen, 2026-11: copied from CfgSnd.v (the contributor's ANULL proof, not in this repository) for VNULL's kit, in VNULL's namespace. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CfgDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).


(* CfgSnd: soundness of the config view used by CfgRun.
   - end_facts_ok: the entry's atom 60 (end = in + size) satisfies end_fact and the alias in + size |-> SOff 60 0.
   - cfg_drop_ok: dropping regions (here, those on atom 60) keeps st_okF.
   - cfg_insert_ok: at any state of the run, the region rcfg (bytes [-1024, 0) of atom 60, data stream 1) may be added,
     given the payload block (p, sz) is a user block at atom 10 with end = p + sz, sz >= 1024, the other regions pass
     block_sep_check against the other ghost blocks, and the block's last 1024 bytes in the current memory are
     ed E 1 (the payload-block frame; at the entry, ed E 1 := the payload's last 1024 bytes).
   - heapinv_wo: the driver's HeapInv gives cfg_insert_ok's premise on the other blocks. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmPre DrvDefs CfgDefs.
Import ListNotations.
Open Scope Z_scope.

Section s. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Lemma u64r : forall w : word, 0 <= bv_unsigned w < 2 ^ 64.
Proof. intros w. pose proof (bv_unsigned_in_range 64 w) as H. change (bv_modulus 64) with (2 ^ 64) in H. lia. Qed.

(* ---------- the entry's facts on atom 60 ---------- *)
Lemma end_facts_ok : forall E,
  bv_unsigned (ew E A_END) = bv_unsigned (ew E A_IN) + bv_unsigned (ew E A_SZ) ->
  4096 + 1025 <= bv_unsigned (ew E A_END) <= CEIL_MAX ->
  alias_ok E [(end_key, SOff A_END 0)] /\ afact_ok E A_END end_fact.
Proof.
intros E He Hr. split.
- cbn [alias_ok]. split; [|exact I]. unfold end_key. cbn [sv_denot].
  rewrite zalu64_sound. unfold zalu64. cbn [zalu_raw]. try rewrite Z_to_bv64_canon.
  apply Z_to_bv64_eq_mod. rewrite !Z.add_0_r, He. unfold zcanon, M64. rewrite <- Zplus_mod. reflexivity.
- unfold afact_ok, end_fact; cbn [af_lo af_hi af_al2]. split; [lia|]. split; [|lia].
  rewrite Z.pow_0_r. apply Z.mod_1_r.
Qed.

(* ---------- dropping regions ---------- *)
Lemma rwf_filter : forall (f : YP09.region -> bool) rs, regions_wf rs = true -> regions_wf (List.filter f rs) = true.
Proof.
intros f rs. induction rs as [|r rs IH]; cbn; [reflexivity|]. intros H. apply andb_prop in H as [H1 H2].
destruct (f r); cbn; [rewrite H1|]; apply IH; exact H2.
Qed.
Lemma ad_filter : forall E f r rs, all_disjoint E r rs -> all_disjoint E r (List.filter f rs).
Proof.
intros E f r rs. induction rs as [|x rs IH]; cbn; [tauto|]. intros [H1 H2].
destruct (f x); cbn; [split; [exact H1|]|]; apply IH; exact H2.
Qed.
Lemma pd_filter : forall E f rs, pairwise_disjoint E rs -> pairwise_disjoint E (List.filter f rs).
Proof.
intros E f rs. induction rs as [|r rs IH]; cbn; [tauto|]. intros [H1 H2].
destruct (f r); cbn; [split; [apply ad_filter; exact H1|]|]; apply IH; exact H2.
Qed.
Lemma mem_ok_filter : forall segs E m f rs, mem_ok segs E m rs -> mem_ok segs E m (List.filter f rs).
Proof.
intros segs E m f rs (H1 & H2 & H3). split; [apply rwf_filter; exact H1|]. split.
- rewrite Forall_forall in H2 |- *. intros r Hr. apply filter_In in Hr. apply H2. exact (proj1 Hr).
- apply pd_filter. exact H3.
Qed.
Lemma st_okF_mem : forall segs E s ms rs, st_okF segs E s ms -> mem_ok segs E (ms_mem ms) rs ->
  st_okF segs E (with_mem s rs) ms.
Proof.
intros segs E s ms rs (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) Hm.
unfold with_mem, st_okF; cbn [ss_pc ss_regs ss_fregs ss_mem ss_resv ss_facts]. tauto.
Qed.
Theorem cfg_drop_ok : forall segs E s ms, st_okF segs E s ms -> st_okF segs E (cfg_drop s) ms.
Proof.
intros segs E s ms HS. unfold cfg_drop. apply st_okF_mem; [exact HS|].
apply mem_ok_filter. destruct HS as (_ & _ & _ & _ & _ & _ & _ & HM & _). exact HM.
Qed.

(* ---------- the view as a sub-range of the payload block ---------- *)
Lemma rcfg_sub : forall segs E m rs sz,
  mem_ok segs E m (block_region A_IN sz [] :: rs) ->
  bv_unsigned (ew E A_END) = bv_unsigned (ew E A_IN) + sz -> 1024 <= sz ->
  (forall i, 0 <= i < 1024 -> exists b, nth_error (ed E D_CFG) (Z.to_nat i) = Some b /\
     mbyte segs m (bv_unsigned (ew E A_END) + -1024 + i) = Some b) ->
  mem_ok segs E m (rcfg :: rs).
Proof.
intros segs E m rs sz (Hwf & Hok & Hpd) He Hsz Hb.
cbn [regions_wf] in Hwf. apply andb_prop in Hwf as [_ Hwf].
inversion Hok as [|r0 rs0 Hr0 Hrs]; subst.
destruct Hr0 as (R1 & R2 & _ & _). unfold block_region in R1, R2; cbn [r_base r_lo r_hi base_val] in R1, R2.
split; [cbn [regions_wf]; rewrite Hwf; vm_compute; reflexivity|]. split.
- constructor; [|exact Hrs]. unfold region_ok, rcfg; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
  split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
  constructor; [|constructor]. intros i Hi. unfold c_len, cv_len in Hi; cbn [c_val c_off] in Hi |- *.
  destruct (Hb i Hi) as (b & B1 & B2). exists b. split; [|exact B2].
  cbn [cbyte]. rewrite Z.add_0_l. exact B1.
- destruct Hpd as [Had Hpd]. split; [|exact Hpd].
  clear -Had He Hsz. induction rs as [|r rs IH]; cbn in *; [exact I|]. destruct Had as [Hd Had].
  split; [|apply IH; exact Had].
  unfold extent_disjoint in *. unfold block_region, rcfg in *; cbn [r_base r_lo r_hi base_val] in *. lia.
Qed.

Variable MR : MR_t.
Hypothesis LAWS : MR_laws B MR.
Hypothesis AX : AllocExtra B MR.

Theorem cfg_insert_ok : forall E s ms L A md p sz blks,
  st_okF zsegs E s ms -> stack_anchored E (ss_facts s) -> MR L A (ms_mem ms) md ->
  In (p, sz) (user_blocks A) -> bv_unsigned (ew E A_IN) = ptr_addr L p ->
  bv_unsigned (ew E A_END) = ptr_addr L p + sz -> 1024 <= sz ->
  block_sep_check B (ss_facts s) blks (ss_mem s) = true ->
  (forall k sz', In (k, sz') blks -> exists q, In (q, sz') (user_blocks A) /\ ptr_addr L q = bv_unsigned (ew E k) /\ q <> p) ->
  (forall i, 0 <= i < 1024 -> mbyte zsegs (ms_mem ms) (ptr_addr L p + sz - 1024 + i) = nth_error (ed E D_CFG) (Z.to_nat i)) ->
  st_okF zsegs E (cfg_ins s) ms.
Proof.
intros E s ms L A md p sz blks HS HSA HMR Hin Hp He Hsz Hsep Hblks Hby.
unfold cfg_ins. apply st_okF_mem; [exact HS|].
destruct HS as (_ & _ & _ & _ & _ & _ & _ & HM & HG).
assert (HM2 : mem_ok zsegs E (ms_mem ms) (block_region A_IN sz [] :: ss_mem s)).
{ apply (mem_ok_add_block B MR LAWS AX E (ms_mem ms) (ss_mem s) (ss_facts s) L A md p sz A_IN blks []);
    try assumption; try lia.
  - discriminate.
  - constructor.
  - reflexivity. }
apply (rcfg_sub zsegs E (ms_mem ms) (ss_mem s) sz HM2); [lia|lia|].
intros i Hi. destruct (proj1 (mr_blocks B MR LAWS L A (ms_mem ms) md p sz (sz - 1024 + i) HMR Hin ltac:(lia))) as [b Hbm].
exists b. rewrite <- Hby by exact Hi. replace (bv_unsigned (ew E A_END) + -1024 + i) with (ptr_addr L p + sz - 1024 + i) by lia.
split; [|]; unfold mbyte; replace (ptr_addr L p + sz - 1024 + i) with (ptr_addr L p + (sz - 1024 + i)) by lia; rewrite Hbm; reflexivity.
Qed.

(* the driver's ghost-heap invariant gives the premise on the other blocks *)
Lemma heapinv_wo : forall E L A gb k a sz p,
  HeapInv E L A gb k -> In (a, sz) gb -> In (p, sz) (user_blocks A) -> ptr_addr L p = bv_unsigned (ew E a) ->
  forall k' sz', In (k', sz') (gb_wo a gb) ->
  exists q, In (q, sz') (user_blocks A) /\ ptr_addr L q = bv_unsigned (ew E k') /\ q <> p.
Proof.
intros E L A gb k a sz p (H1 & H2 & H3) Ha Hp Hpa k' sz' Hk'.
unfold gb_wo in Hk'. apply filter_In in Hk' as [Hk' Hne]. cbn [fst] in Hne.
destruct (Nat.eqb_spec k' a) as [->|Hne']; [discriminate|].
destruct (H1 k' sz' Hk') as (_ & _ & q & Hq & Hqa). exists q. split; [exact Hq|]. split; [exact Hqa|].
intros ->. apply (H3 k' sz' a sz Hk' Ha Hne'). lia.
Qed.
End s.

Print Assumptions cfg_insert_ok.
Print Assumptions cfg_drop_ok.
Print Assumptions end_facts_ok.
Print Assumptions heapinv_wo.

End NativeWorldImage.
