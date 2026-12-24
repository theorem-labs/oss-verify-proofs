(* Experiment 10: the av_image_fill_linesizes call of fuzz_get_buffer2 and the engine segment after it, proved with
   BOTH infrastructure lemmas: FnInv.FI_call (call_site_k + ReEntry.reentry) then FnInv.FI_seg.  The function-level
   invariant FI replaces Exp9's per-leaf continuation facts.  This is the per-call cost measurement of RESULT.md. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame EngBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2Eng2 Gb2Refuse Gb2Help Gb2Ok.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Variables (ALstk : Z) (ALpre : hstate -> Z -> Prop).
Hypothesis ALstk0 : 0 <= ALstk.
Hypothesis AL : s_holds API (S_align_dims2 ALstk ALpre) ALIGN_DIMS.
Variables (FLstk MSstk FPstk stk : Z).
Hypothesis FLstk0 : 0 <= FLstk. Hypothesis MSstk0 : 0 <= MSstk. Hypothesis FPstk0 : 0 <= FPstk.
Hypothesis Hstk : 176 + ALstk <= stk /\ 176 + FLstk <= stk /\ 176 + MSstk <= stk /\ 176 + FPstk <= stk.
Hypothesis FL : s_holds API (S_fill_linesizes FLstk) FILL_LINESIZES.
Hypothesis MS : s_holds API (S_memset0 MSstk) MEMSET.
Hypothesis FP : s_holds API (S_fill_plane_sizes FPstk) FILL_PLANE_SIZES.
Hypothesis AL_local : forall h h' c, ALpre h c -> h_L h' = h_L h -> h_A h' = h_A h -> h_md h' = h_md h ->
  (forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) -> ALpre h' c.

Variables (s0 : fstate) (ctx frame cod cid w ht alloc maxp : Z) (E0 : env) (k0 : nat).
Hypothesis Habi : abi_pre API s0 stk [ctx; frame].
Hypothesis Hpo : fgb2_pre_ok ALpre (hs s0) (ctx, frame, cod, cid, w, ht, alloc, maxp).
Hypothesis Hfp2 : forall x, g_cells2 ctx frame cod x -> ~ scratch_k B stk (s_regs s0) x.
Hypothesis Hk0 : (k0 <= 200)%nat.
Variable Ex : layout -> astate -> Z -> Prop.
Hypothesis Ex_cells : forall a, g_cells2 ctx frame cod a -> ~ Ex (s_L s0) (s_A s0) a.

(* the function's write set besides its stack: the frame's data/linesize/extended_data and buf[] cells, alloc_pixels *)
Definition Wg (a : Z) : Prop := (frame <= a < frame + 104) \/ (frame + 184 <= a < frame + 216) \/ (ALLOC_PIXELS_G <= a < ALLOC_PIXELS_G + 8).
Lemma Wg_dec : forall a, Wg a \/ ~ Wg a. Proof. intros a. unfold Wg. lia. Qed.
Lemma Wg_range : forall a, scratch_k B stk (s_regs s0) a \/ Wg a -> 0 <= a < 2 ^ 64.
Proof.
intros a H. destruct Habi as (_ & _ & Hcp). destruct Hcp as (_ & _ & _ & _ & _ & Hceil & Hsp63 & _).
destruct Hpo as (_ & _ & _ & Hfra & Hfrb & _). pose proof YM05.alloc_ceiling_val as ACV.
unfold Wg, scratch_k, ALLOC_PIXELS_G in *. pose proof (bv_unsigned_in_range 64 (getr (s_regs s0) 2)) as R. change (bv_modulus 64) with (2 ^ 64) in R.
unfold spZ in *. destruct ERRNO_LOW. lia.
Qed.
Let FIg := FI API s0 E0 k0 stk Wg Ex (s_L s0) (s_A s0) (s_md s0).

Theorem fill_step3 : forall E ms Q,
  FIg E Lcont ms ->
  bv_unsigned (ew E 22) = spZ (s_regs s0) - 176 -> bv_unsigned (ew E 28) = frame -> bv_unsigned (ew E 29) = ctx ->
  bv_unsigned (ew E 71) = aw w -> ew E 24 = getr (s_regs s0) 4 ->
  (forall E' ms', FIg E' M1 ms' -> (forall n, (n < 200)%nat -> ew E' n = ew E n) ->
     bv_unsigned (ew E' 232) = ls0 w -> bv_unsigned (ew E' 233) = ls12 w -> ew E' 234 = Z_to_bv 64 cid ->
     SR zsegs (mkCfg ms' (s_md s0)) Q) ->
  SR zsegs (mkCfg ms (s_md s0)) Q.
Proof.
intros E ms Q HFI H22 H28 H29 H71 H24 K.
destruct Habi as (Hfrm0 & Harg0 & Hcp). pose proof Hpo as (Hpc & Hok). hnf in Hpc.
destruct Hpc as (Ht12 & Hcod & Hcid & Hpf & Hcap & Hw4 & Hh4 & Hal & Hmx & Hw & Hh & Ra & Rm & Rc & Rcod & Rx0 & Rx1 & Rf0 & Rf1
  & Wal & Nal & Hinit & D1 & D2 & D3 & D4 & D5 & D6 & Hapre).
destruct Hok as (Hbud & Hcid34 & Hfra & Hfrb & Hctx47 & Wfr & Wfb & Nfr & DF1 & DF2 & DF3).
destruct Hcp as (HMR0 & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
cbn [h_mem h_A h_L hs] in *.
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ (s_regs s0)) in *.
pose proof HFI as (HS & Hag & HMR & Hout & Hscr & HW & Hfrm & Hfr).
pose proof HS as ((HF & _) & _). pose proof (st_okF_regs_ok zsegs E _ ms HF) as R.
assert (RL : forall (r : reg) v, sr_get (ss_regs (bss Lcont)) r = v -> getr (ms_regs ms) r = sv_denot E v) by (intros r v Hv; rewrite (R r); f_equal; exact Hv).
pose proof (aw_facts w Hw) as AW. pose proof (ah_facts ht Hh) as AH. pose proof (aw_ge16 w ltac:(lia)) as AW16.
pose proof (bv_unsigned_in_range 64 (getr (s_regs s0) 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ (s_regs s0)) sp in Rsp.
assert (U22 : sv_denot E (SOff 22 0) = Z_to_bv 64 (sp - 176)) by (rewrite denot_off0; rewrite <- (Z_to_bv_bv_unsigned 64 (ew E 22)); f_equal; exact H22).
assert (G1 : getr (ms_regs ms) 1%bv = Z_to_bv 64 CA_fgb2_p0e4) by (rewrite (RL 1%bv (SLit CA_fgb2_p0e4)) by (vm_compute; reflexivity); reflexivity).
assert (G2 : getr (ms_regs ms) 2%bv = Z_to_bv 64 (sp - 176)) by (rewrite (RL 2%bv (SOff 22 0)) by (vm_compute; reflexivity); exact U22).
assert (Hspm : spZ (ms_regs ms) = sp - 176) by (unfold spZ; rewrite G2; apply U64g; lia).
assert (S2 : frame + 216 <= sp - 176 \/ sp <= frame).
{ destruct (Z_le_gt_dec (frame + 216) (sp - 176)) as [|Gq]; [left; lia|]. right.
  destruct (Z_le_gt_dec sp frame) as [|Gq2]; [lia|]. exfalso.
  apply (Hfp2 (Z.max frame (sp - 176)) ltac:(unfold g_cells2; lia)). unfold scratch_k. left. fold sp. lia. }
assert (S1 : ctx + 140 <= sp - 176 \/ sp <= ctx + 24).
{ destruct (Z_le_gt_dec (ctx + 140) (sp - 176)) as [|Gq]; [left; lia|]. right.
  destruct (Z_le_gt_dec sp (ctx + 24)) as [|Gq2]; [lia|]. exfalso.
  apply (Hfp2 (Z.max (ctx + 24) (sp - 176)) ltac:(unfold g_cells2; lia)). unfold scratch_k. left. fold sp. lia. }
assert (NSC : forall a0, g_cells2 ctx frame cod a0 -> ~ scratch_k B FLstk (ms_regs ms) a0).
{ intros a0 Ha. pose proof (Hfp2 a0 Ha) as Hn. unfold scratch_k in Hn |- *. rewrite Hspm. fold sp in Hn. lia. }
apply (FI_call API s0 E0 k0 stk Wg Ex Wg_range (S_fill_linesizes FLstk) FILL_LINESIZES (frame + 64, 47, aw w)
  (s_L s0) (s_A s0) (s_md s0) E Lcont ms CA_fgb2_p0e4 K1 cs1 nr1 nfa1 Q FL); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_fill_linesizes].
- intros ? ? ? [].
- exact HFI.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- exact P1_atoms.
- unfold K1. lia.
- vm_compute. reflexivity.
- exact P1_wf.
- exact G1.
- unfold call_pre_k. rewrite Hspm.
  refine (conj HMR (conj HWF (conj Hbd (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
    [rewrite G1; vm_compute; reflexivity | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
  + intros x Hx. apply Hscr. unfold scratch_k. fold sp. lia.
  + rewrite (RL 4%bv (SOff 24 0)) by (vm_compute; reflexivity). rewrite denot_off0, H24. exact Htp.
  + intros x Hx. apply Hscr. unfold scratch_k. right. exact Hx.
  + intros Hf. congruence.
- intros i v Hn Hi. destruct i as [|[|[|i]]]; cbn [nth_error] in Hn; try (destruct i; discriminate); injection Hn as <-.
  + replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity).
    rewrite (RL 10%bv (SOff 28 64)) by (vm_compute; reflexivity). cbn [sv_denot]. f_equal. rewrite H28. reflexivity.
  + replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity).
    rewrite (RL 11%bv (SLit 47)) by (vm_compute; reflexivity). reflexivity.
  + replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) by (apply bv_eq; reflexivity).
    rewrite (RL 12%bv (SOff 71 0)) by (vm_compute; reflexivity). rewrite denot_off0, <- H71. symmetry. apply Z_to_bv_bv_unsigned.
- split; [reflexivity|]. split; [lia|]. split; [lia|]. intros i Hi. cbn [h_mem]. apply HW. unfold Wg. lia.
- intros x Hx. apply NSC. unfold g_cells2. lia.
- intros x Hx. unfold scratch_k in Hx |- *. rewrite Hspm in Hx. fold sp. lia.
- intros L2 A2 regs2 mem2 md2 h' HMR2 OL OA Omd Om Hrt.
  destruct Hrt as (Hr4 & (SL & SA & Smd & Smem) & L0 & L1 & L2' & L3 & W4). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
  assert (T4m : forall a0, 0 <= a0 < 2 ^ 64 -> ~ scratch_k B FLstk (ms_regs ms) a0 -> ~ (frame + 64 <= a0 < frame + 80) ->
    mbyte zsegs mem2 a0 = mbyte zsegs (ms_mem ms) a0 /\ (writable_at zsegs (ms_mem ms) a0 <-> writable_at zsegs mem2 a0)).
  { intros a0 Ha Hn Hc. destruct (Om a0 Ha Hn) as [O1 O2]. destruct (Smem a0 Ha ltac:(lia)) as [S3 S4].
    split; [congruence|]. rewrite S4. exact O2. }
  set (xv := fun j : nat => Z_to_bv 64 (match j with 0%nat => ls0 w | 1%nat => ls12 w | _ => cid end)).
  exists xv. split; [|split; [|split]].
  + intros x Hx Hn Hw' Hex. split; [replace (s_L s0) with L2 by congruence; replace (s_A s0) with A2 by congruence; exact Hex|].
    destruct (Smem x Hx ltac:(unfold Wg in Hw'; lia)) as [Q1 Q2]. split; [exact Q1 | exact (proj2 (Q2 _) ∘ id) ] || (split; [exact Q1 | rewrite Q2; tauto]).
  + intros x Hx Hn. assert (Hr : 0 <= x < 2 ^ 64) by (apply Wg_range; exact Hx).
    destruct (Z_le_gt_dec (frame + 64) x) as [Lo|Lo]; [destruct (Z_lt_ge_dec x (frame + 80)) as [Hi|Hi]|].
    * replace x with (frame + 64 + (x - (frame + 64))) by lia. apply W4. lia.
    * apply (proj1 (proj2 (Smem x Hr ltac:(lia)))). destruct Hx as [Hx|Hx]; [exact (Hscr x Hx) | exact (HW x Hx)].
    * apply (proj1 (proj2 (Smem x Hr ltac:(lia)))). destruct Hx as [Hx|Hx]; [exact (Hscr x Hx) | exact (HW x Hx)].
  + set (E4 := env_post E K1 regs2 xv).
    assert (EA : forall n, (n < 200)%nat -> ew E4 n = ew E n) by exact (proj1 (env_post_agree E K1 regs2 xv)).
    assert (LC : ss_mem (bss Lcont) = [YP09.mkRegion (Some 22%nat) 8 176 8 112 stk_base; YP09.mkRegion (Some 29%nat) 136 140 136 136 [mkChunk 136 (CVal 4 (SLit 47))];
       YP09.mkRegion None CA_alloc_pixels CA_av_cpu_count_printed CA_alloc_pixels CA_max_alloc_pixels [mkChunk CA_alloc_pixels (CVal 8 (SAlu ALU_ADD (SMd M_MUL (SOff 70 0) (SOff 71 0)) (SOff 72 0)));
                      mkChunk CA_max_alloc_pixels (CVal 8 (SOff 73 0))]]) by (vm_compute; reflexivity).
    assert (B28 : base_val E4 (Some 28%nat) = frame) by (cbn [base_val]; rewrite EA by lia; exact H28).
    assert (B29 : base_val E4 (Some 29%nat) = ctx) by (cbn [base_val]; rewrite EA by lia; exact H29).
    (* memory at the call vs the entry, for cells the function does not write *)
    assert (TE : forall a0, g_cells2 ctx frame cod a0 -> ~ Wg a0 ->
      mbyte zsegs mem2 a0 = mbyte zsegs (s_mem s0) a0 /\ (writable_at zsegs (s_mem s0) a0 <-> writable_at zsegs mem2 a0)).
    { intros a0 Ha Hn. assert (Hr : 0 <= a0 < 2 ^ 64) by (unfold g_cells2, ALLOC_PIXELS_G in Ha; lia).
      destruct (T4m a0 Hr (NSC a0 Ha) ltac:(unfold Wg in Hn; lia)) as [Q1 Q2]. destruct (Hout a0 Hr (Hfp2 a0 Ha) Hn (Ex_cells a0 Ha)) as [Q3 Q4].
      split; [congruence|]. rewrite Q4. exact Q2. }
    unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
    * rewrite LC. intros r dr ad Hin o Ho _. cbn in Hin. destruct Hin as [Hq|[Hq|[Hq|[]]]]; injection Hq as <- <- <-; cbn [r_base r_lo r_hi base_val] in Ho |- *.
      -- rewrite H22. apply T4m; [lia | unfold scratch_k; rewrite Hspm; lia | lia].
      -- rewrite H29. apply T4m; [lia | exact (NSC (ctx + o) ltac:(unfold g_cells2; lia)) | lia].
      -- apply T4m; [unfold ALLOC_PIXELS_G in *; lia | exact (NSC (0 + o) ltac:(unfold g_cells2, ALLOC_PIXELS_G; lia)) | unfold ALLOC_PIXELS_G in *; lia].
    * intros r dr ad Hin o _ Hd. rewrite LC in Hin. cbn in Hin. destruct Hin as [Hq|[Hq|[Hq|[]]]]; injection Hq as <- <- <-; discriminate Hd.
    * intros r dr ad Hin. rewrite LC in Hin. cbn in Hin. destruct Hin as [Hq|[Hq|[Hq|[]]]]; injection Hq as <- <- <-; constructor.
    * fold E4. assert (OF : forall a0 z, (forall k, 0 <= k < 4 -> 0 <= a0 + k < 2 ^ 64 /\ g_cells2 ctx frame cod (a0 + k)) ->
        h4 h' a0 z -> fld4 mem2 a0 z).
      { intros a0 z Ha Hz k Hk. destruct (Ha (Z.of_nat k) ltac:(lia)) as [Hr Hgc].
        rewrite <- (proj1 (Om (a0 + Z.of_nat k) Hr (NSC (a0 + Z.of_nat k) Hgc))). exact (Hz k Hk). }
      assert (WF2 : forall o, 0 <= o < 104 \/ 184 <= o < 216 -> writable_at zsegs mem2 (frame + o)).
      { intros o Ho. destruct (Z_le_gt_dec 64 o) as [Lo|Lo]; [destruct (Z_lt_ge_dec o 80) as [Hi|Hi]|].
        - apply (proj2 (Om (frame + o) ltac:(lia) (NSC (frame + o) ltac:(unfold g_cells2; lia)))).
          replace (frame + o) with (frame + 64 + (o - 64)) by lia. apply W4. lia.
        - apply (proj2 (T4m (frame + o) ltac:(lia) (NSC (frame + o) ltac:(unfold g_cells2; lia)) ltac:(lia))). apply HW. unfold Wg. lia.
        - apply (proj2 (T4m (frame + o) ltac:(lia) (NSC (frame + o) ltac:(unfold g_cells2; lia)) ltac:(lia))). apply HW. unfold Wg. lia. }
      constructor; [|constructor; [|constructor; [|constructor]]]; unfold region_ok; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks nr1].
      -- rewrite B29. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor].
         apply (chunkv4_ok E4 _ ctx 24 (SOff 234 0) cid); [lia | rewrite denot_off0; exact (env_post_x E K1 regs2 xv 2) |].
         intros k Hk. rewrite (proj1 (TE (ctx + 24 + Z.of_nat k) ltac:(unfold g_cells2; lia) ltac:(unfold Wg, ALLOC_PIXELS_G in *; lia))). exact (Hcid k Hk).
      -- rewrite B28. split; [lia|]. split; [lia|]. split; [intros o Ho; apply WF2; lia|].
         constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]].
         ++ apply (chunkv4_ok E4 _ frame 64 (SOff 232 0) (ls0 w)); [rewrite ls0_eq by lia; lia | rewrite denot_off0; exact (env_post_x E K1 regs2 xv 0)|].
            rewrite ls0_eq by lia. apply OF; [intros k Hk; split; [lia | unfold g_cells2; lia] | exact L0].
         ++ apply (chunkv4_ok E4 _ frame 68 (SOff 233 0) (ls12 w)); [rewrite ls12_eq by lia; lia | rewrite denot_off0; exact (env_post_x E K1 regs2 xv 1)|].
            rewrite ls12_eq by lia. apply OF; [intros k Hk; split; [lia | unfold g_cells2; lia] | replace (frame + 68) with (frame + 64 + 4) by lia; exact L1].
         ++ apply (chunkv4_ok E4 _ frame 72 (SOff 233 0) (ls12 w)); [rewrite ls12_eq by lia; lia | rewrite denot_off0; exact (env_post_x E K1 regs2 xv 1)|].
            rewrite ls12_eq by lia. apply OF; [intros k Hk; split; [lia | unfold g_cells2; lia] | replace (frame + 72) with (frame + 64 + 8) by lia; exact L2'].
         ++ apply (chunkv4_ok E4 _ frame 76 (SLit 0) 0); [lia | reflexivity|].
            apply OF; [intros k Hk; split; [lia | unfold g_cells2; lia] | replace (frame + 76) with (frame + 64 + 12) by lia; exact L3].
      -- rewrite B28. split; [lia|]. split; [lia|]. split; [intros o Ho; apply WF2; lia | constructor].
    * cbn [pairwise_disjoint all_disjoint nr1]. unfold extent_disjoint. cbn [r_base r_lo r_hi base_val].
      fold E4. rewrite !EA by lia. rewrite H28, H29. repeat split; lia.
    * intros r y Hr Hy. rewrite LC in Hr. cbn [nr1 In] in Hy. unfold extent_disjoint. fold E4.
      cbn in Hr. destruct Hr as [<-|[<-|[<-|[]]]]; destruct Hy as [<-|[<-|[<-|[]]]]; cbn [r_base r_lo r_hi base_val];
        rewrite ?EA by lia; rewrite ?H22, ?H28, ?H29; unfold ALLOC_PIXELS_G in *; lia.
    * cbn [atoms_ok nfa1]. unfold afact_ok. cbn [af_lo af_hi af_al2]. fold E4.
      replace (ew E4 210) with (getr regs2 (Z_to_bv 5 10)) by (symmetry; exact (env_post_reg E K1 regs2 xv 10 ltac:(lia))).
      rewrite EA by lia. rewrite H28.
      replace (ew E4 232) with (xv 0%nat) by (symmetry; exact (env_post_x E K1 regs2 xv 0)).
      replace (ew E4 233) with (xv 1%nat) by (symmetry; exact (env_post_x E K1 regs2 xv 1)).
      replace (ew E4 234) with (xv 2%nat) by (symmetry; exact (env_post_x E K1 regs2 xv 2)).
      unfold xv. rewrite ls0_eq, ls12_eq by lia. destruct AW as (AW1 & AW2 & AW3). rewrite !U64g by lia.
      replace (Z_to_bv 5 10) with (10%bv : reg) by (apply bv_eq; reflexivity).
      assert (M2 : (2 * aw w) mod 2 ^ 4 = 0) by (apply Z.mod_divide in AW2 as [q Hq]; [|lia]; rewrite Hq; replace (2 * (q * 16)) with ((2 * q) * 2 ^ 4) by ring; apply Z.mod_mul; lia).
      assert (M1 : aw w mod 2 ^ 4 = 0) by exact AW2.
      rewrite !Z.mod_1_r. repeat split; lia.
  + (* the engine segment to the memset call *)
    intros ms' HFI'. assert (EL : L2 = s_L s0) by congruence. assert (EA2 : A2 = s_A s0) by congruence.
    assert (Em : md2 = s_md s0) by congruence. subst L2 A2 md2. rewrite SL, SA, Smd in HFI'. rewrite Smd.
    set (E4 := env_post E K1 regs2 xv) in *.
    assert (EA : forall n, (n < 200)%nat -> ew E4 n = ew E n) by exact (proj1 (env_post_agree E K1 regs2 xv)).
    pose proof HFI' as (_ & _ & HMR' & _).
    destruct (mr_model B MR LAWS _ _ _ _ HMR') as (Hh' & Hlz' & _).
    assert (FL1 : bx_fl P1 = 264%nat) by (vm_compute; reflexivity).
    apply (FI_seg API AX ftbl ftbl_ok_z s0 E0 k0 stk Wg Ex Wg_dec Wg_range (s_L s0) (s_A s0) (s_md s0) E4 P1 ms' M1 400 [CA_memset; CA_av_image_fill_plane_sizes; FG_RET] 4 Q HFI' (m1_eq zsegs)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(rewrite FL1; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    * intros a0 (b & lo & hi & wl & wh & Ht & Ha).
      replace (skB P1) with [(Some 22%nat, 8, 176, 8, 112); (Some 29%nat, 136, 140, 136, 136); (None, CA_alloc_pixels, CA_av_cpu_count_printed, CA_alloc_pixels, CA_max_alloc_pixels);
        (Some 29%nat, 24, 28, 24, 24); (Some 28%nat, 0, 104, 0, 104); (Some 28%nat, 184, 216, 184, 216)] in Ht by (vm_compute; reflexivity).
      cbn in Ht. destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha;
        rewrite ?EA in Ha by lia; rewrite ?H22, ?H28, ?H29 in Ha; first [lia | left; unfold scratch_k; left; lia | right; unfold Wg, ALLOC_PIXELS_G; lia].
    * intros a0 (b & lo & hi & wl & wh & Ht & Ha). right.
      replace (skB P1) with [(Some 22%nat, 8, 176, 8, 112); (Some 29%nat, 136, 140, 136, 136); (None, CA_alloc_pixels, CA_av_cpu_count_printed, CA_alloc_pixels, CA_max_alloc_pixels);
        (Some 29%nat, 24, 28, 24, 24); (Some 28%nat, 0, 104, 0, 104); (Some 28%nat, 184, 216, 184, 216)] in Ht by (vm_compute; reflexivity).
      cbn in Ht. destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha;
        rewrite ?EA in Ha by lia; rewrite ?H22, ?H28, ?H29 in Ha; intros Ho.
      -- pose proof (mr_owned_low B MR LAWS _ _ _ _ a0 HMR' Ho). lia.
      -- lia.
      -- apply (Nal (a0 - ALLOC_PIXELS_G)); [unfold ALLOC_PIXELS_G; lia|]. replace (ALLOC_PIXELS_G + (a0 - ALLOC_PIXELS_G)) with a0 by lia. exact Ho.
      -- lia.
      -- apply (Nfr (a0 - frame)); [lia|]. replace (frame + (a0 - frame)) with a0 by lia. exact Ho.
      -- apply (Nfr (a0 - frame)); [lia|]. replace (frame + (a0 - frame)) with a0 by lia. exact Ho.
    * exact Hh'.
    * exact Hlz'.
    * intros E5 ms5 HFI5 HA5. rewrite FL1 in HA5. destruct HA5 as [HA5 _].
      apply (K E5 ms5 HFI5).
      -- intros n Hn. rewrite HA5, EA by lia. reflexivity.
      -- rewrite HA5 by lia. replace (ew E4 232) with (xv 0%nat) by (symmetry; exact (env_post_x E K1 regs2 xv 0)). unfold xv. rewrite ls0_eq by lia. apply U64g. lia.
      -- rewrite HA5 by lia. replace (ew E4 233) with (xv 1%nat) by (symmetry; exact (env_post_x E K1 regs2 xv 1)). unfold xv. rewrite ls12_eq by lia. apply U64g. lia.
      -- rewrite HA5 by lia. exact (env_post_x E K1 regs2 xv 2).
Qed.
End c.
End NativeWorldImage.
Print Assumptions fill_step3.
