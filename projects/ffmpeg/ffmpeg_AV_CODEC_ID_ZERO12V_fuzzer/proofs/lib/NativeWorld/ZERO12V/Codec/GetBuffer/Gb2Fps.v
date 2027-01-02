(* Experiment 11: the av_image_fill_plane_sizes call of fuzz_get_buffer2 and the segment to the first
   av_buffer_allocz call, with FnInv.FI_call / FI_seg (same layout as Exp10.Gb2Mset), plus the 2^28 plane bound. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng3 Gb2Eng4 Gb2Fill3 Gb2Mset.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng5.
Import ListNotations.
Open Scope Z_scope.


Lemma sz_bounds : forall w h, 1 <= w <= 16384 -> 1 <= h <= 16384 -> w * h <= 2 ^ 24 ->
  1 <= sz0 w h <= 2 ^ 28 /\ 1 <= sz12 w h <= 2 ^ 28.
Proof.
intros w h Hw Hh Hp. destruct (aw_facts w Hw) as (A1 & _ & A3). destruct (ah_facts h Hh) as (H1 & H2).
pose proof (aw_ge16 w ltac:(lia)). pose proof (ah_ge32 h ltac:(lia)).
unfold sz0, sz12. rewrite ls0_eq, ls12_eq by lia. split; nia.
Qed.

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
Hypothesis Ex_cells : forall L A a, g_cells2 ctx frame cod a -> ~ Ex L A a.

Let Wg := Wg frame.
Let Wg_dec := Wg_dec frame k0 Hk0.
Let Wg_range := Wg_range API ERRNO_LOW ALpre stk s0 ctx frame cod cid w ht alloc maxp k0 Habi Hpo Hk0.
Let FIg := FI API s0 E0 k0 stk Wg Ex (s_L s0) (s_A s0) (s_md s0).



Theorem fps_step : forall E ms Q,
  FIg E M2 ms ->
  bv_unsigned (ew E 22) = spZ (s_regs s0) - 176 -> bv_unsigned (ew E 28) = frame -> bv_unsigned (ew E 29) = ctx ->
  ew E 24 = getr (s_regs s0) 4 -> bv_unsigned (ew E 70) = ah ht ->
  bv_unsigned (ew E 232) = ls0 w -> bv_unsigned (ew E 233) = ls12 w -> w * ht <= 2 ^ 24 ->
  (forall E' ms', FIg E' M3 ms' -> (forall n, (n < 328)%nat -> ew E' n = ew E n) ->
     bv_unsigned (ew E' 360) = sz0 w ht -> bv_unsigned (ew E' 361) = sz12 w ht -> SR zsegs (mkCfg ms' (s_md s0)) Q) ->
  SR zsegs (mkCfg ms (s_md s0)) Q.
Proof.
intros E ms Q HFI H22 H28 H29 H24 H70 H232 H233 Hpix K.
pose proof Habi as (Hfrm0 & Harg0 & Hcp). pose proof Hpo as (Hpc & Hok). hnf in Hpc.
destruct Hpc as (Ht12 & Hcod & Hcid & Hpf & Hcap & Hw4 & Hh4 & Hal & Hmx & Hw & Hh & Ra & Rm & Rc & Rcod & Rx0 & Rx1 & Rf0 & Rf1
  & Wal & Nal & Hinit & D1 & D2 & D3 & D4 & D5 & D6 & Hapre).
destruct Hok as (Hbud & Hcid34 & Hfra & Hfrb & Hctx47 & Wfr & Wfb & Nfr & DF1 & DF2 & DF3).
destruct Hcp as (HMR0 & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
cbn [h_mem h_A h_L hs] in *. pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ (s_regs s0)) in *.
pose proof HFI as (HS & Hag & HMR & Hout & Hscr & HW & Hfrm & Hfr).
pose proof HS as ((HF & _) & _). pose proof (st_okF_regs_ok zsegs E _ ms HF) as R.
pose proof HF as (_ & _ & _ & _ & _ & _ & _ & HM & _).
assert (RL : forall (r : reg) v, sr_get (ss_regs (bss M2)) r = v -> getr (ms_regs ms) r = sv_denot E v) by (intros r v Hv; rewrite (R r); f_equal; exact Hv).
pose proof (bv_unsigned_in_range 64 (getr (s_regs s0) 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ (s_regs s0)) sp in Rsp.
assert (U22 : forall o, sv_denot E (SOff 22 o) = Z_to_bv 64 (sp - 176 + o)) by (intros o; cbn [sv_denot]; rewrite H22; reflexivity).
assert (G1 : getr (ms_regs ms) 1%bv = Z_to_bv 64 CA_fgb2_p164) by (rewrite (RL 1%bv (SLit CA_fgb2_p164)) by (vm_compute; reflexivity); reflexivity).
assert (G2 : getr (ms_regs ms) 2%bv = Z_to_bv 64 (sp - 176)) by (rewrite (RL 2%bv (SOff 22 0)) by (vm_compute; reflexivity); rewrite U22; f_equal; lia).
assert (Hspm : spZ (ms_regs ms) = sp - 176) by (unfold spZ; rewrite G2; apply U64g; lia).
pose proof (aw_facts w Hw) as AW. pose proof (ah_facts ht Hh) as AH. pose proof (aw_ge16 w ltac:(lia)). pose proof (ah_ge32 ht ltac:(lia)).
destruct (gb_ranges w ht Hw Hh) as (GR1 & GR2 & _).
destruct (sz_bounds w ht Hw Hh Hpix) as (SZ0 & SZ12).
(* the four linesize1 words the callee reads (stack offsets 80..104 of the call leaf) *)
set (r0 := nth 0 (ss_mem (bss M2)) gctx3).
assert (I0 : In r0 (ss_mem (bss M2))) by (apply nth_In; vm_compute; lia).
assert (B0 : r_base r0 = Some 22%nat) by (vm_compute; reflexivity).
destruct (mem_ok_region zsegs E (ms_mem ms) _ r0 HM I0) as (_ & _ & _ & C0). rewrite Forall_forall in C0.
rewrite B0 in C0. cbn [base_val] in C0. rewrite H22 in C0.
assert (LW : forall o v z, In (mkChunk o (CVal 8 v)) (r_chunks r0) -> 0 <= z < 2 ^ 64 -> sv_denot E v = Z_to_bv 64 z -> fld8 (ms_mem ms) (sp - 176 + o) z)
  by (intros o v z Hin Hz Hv; exact (chunk_fld8 E _ (sp - 176) o v z Hz Hv (C0 _ Hin))).
assert (L80 : fld8 (ms_mem ms) (sp - 176 + 80) (ls0 w)).
{ apply (LW 80 (SOff 232 0)); [vm_compute; repeat (first [left; reflexivity | right]) | lia | rewrite denot_off0, <- H232; symmetry; apply Z_to_bv_bv_unsigned]. }
assert (L88 : fld8 (ms_mem ms) (sp - 176 + 88) (ls12 w)).
{ apply (LW 88 (SOff 233 0)); [vm_compute; repeat (first [left; reflexivity | right]) | lia | rewrite denot_off0, <- H233; symmetry; apply Z_to_bv_bv_unsigned]. }
assert (L96 : fld8 (ms_mem ms) (sp - 176 + 96) (ls12 w)).
{ apply (LW 96 (SOff 233 0)); [vm_compute; repeat (first [left; reflexivity | right]) | lia | rewrite denot_off0, <- H233; symmetry; apply Z_to_bv_bv_unsigned]. }
assert (L104 : fld8 (ms_mem ms) (sp - 176 + 104) 0).
{ apply (LW 104 (SLit 0)); [vm_compute; repeat (first [left; reflexivity | right]) | lia | reflexivity]. }
(* ===== step-specific part starts here ===== *)
apply (FI_call API s0 E0 k0 stk Wg Ex Wg_range (S_fill_plane_sizes FPstk) FILL_PLANE_SIZES
  (sp - 176 + 48, 47, ah ht, sp - 176 + 80, ls0 w, ls12 w)
  (s_L s0) (s_A s0) (s_md s0) E M2 ms CA_fgb2_p164 K3 cs3 [] nfa3 Q FP); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_fill_plane_sizes].
- intros ? ? ? [].
- exact HFI.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- exact P3_atoms.
- unfold K3. lia.
- vm_compute. reflexivity.
- exact P3_wf.
- exact G1.
- unfold call_pre_k. rewrite Hspm.
  refine (conj HMR (conj HWF (conj Hbd (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
    [rewrite G1; vm_compute; reflexivity | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
  + intros x Hx. apply Hscr. unfold scratch_k. fold sp. lia.
  + rewrite (RL 4%bv (SOff 24 0)) by (vm_compute; reflexivity). rewrite denot_off0, H24. exact Htp.
  + intros x Hx. apply Hscr. unfold scratch_k. right. exact Hx.
  + intros Hf. congruence.
- intros i v Hn Hi. destruct i as [|[|[|[|i]]]]; cbn [nth_error] in Hn; try (destruct i; discriminate); injection Hn as <-.
  + replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity).
    rewrite (RL 10%bv (SOff 22 48)) by (vm_compute; reflexivity). apply U22.
  + replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity).
    rewrite (RL 11%bv (SLit 47)) by (vm_compute; reflexivity). reflexivity.
  + replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) by (apply bv_eq; reflexivity).
    rewrite (RL 12%bv (SOff 70 0)) by (vm_compute; reflexivity). rewrite denot_off0, <- H70. symmetry. apply Z_to_bv_bv_unsigned.
  + replace (Z_to_bv 5 (10 + Z.of_nat 3)) with (13%bv : reg) by (apply bv_eq; reflexivity).
    rewrite (RL 13%bv (SOff 22 80)) by (vm_compute; reflexivity). apply U22.
- cbn [h_mem]. split; [reflexivity|]. split; [lia|]. split; [exact L80|]. split; [replace (sp - 176 + 80 + 8) with (sp - 176 + 88) by lia; exact L88|].
  split; [replace (sp - 176 + 80 + 16) with (sp - 176 + 96) by lia; exact L96|]. split; [replace (sp - 176 + 80 + 24) with (sp - 176 + 104) by lia; exact L104|].
  split; [lia|]. split; [lia|]. split; [intros i Hi; apply Hscr; unfold scratch_k; fold sp; lia | lia].
- intros x Hx. unfold scratch_k. rewrite Hspm. lia.
- intros x Hx. unfold scratch_k in Hx |- *. rewrite Hspm in Hx. fold sp. lia.
- intros L2 A2 regs2 mem2 md2 h' HMR2 OL OA Omd Om Hrt.
  destruct Hrt as (Hr0 & (SL & SA & Smd & Smem) & Z0 & Z1 & Z2 & Z3 & Wz). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
  set (xv := fun j : nat => Z_to_bv 64 (match j with 0%nat => sz0 w ht | _ => sz12 w ht end)).
  exists xv. split; [|split; [|split]].
  + intros x Hx Hn Hw' Hex. split; [replace (s_L s0) with L2 by congruence; replace (s_A s0) with A2 by congruence; exact Hex|].
    apply Smem; [exact Hx|]. intros Hc. apply Hn. unfold scratch_k. fold sp. lia.
  + intros x Hx Hn. assert (Hr : 0 <= x < 2 ^ 64) by (apply Wg_range; exact Hx).
    destruct (Z_le_gt_dec (sp - 128) x) as [Lo|Lo]; [destruct (Z_lt_ge_dec x (sp - 96)) as [Hi|Hi]|].
    * replace x with (sp - 176 + 48 + (x - (sp - 128))) by lia. apply Wz. lia.
    * apply (proj1 (proj2 (Smem x Hr ltac:(lia)))). destruct Hx as [Hx|Hx]; [exact (Hscr x Hx) | exact (HW x Hx)].
    * apply (proj1 (proj2 (Smem x Hr ltac:(lia)))). destruct Hx as [Hx|Hx]; [exact (Hscr x Hx) | exact (HW x Hx)].
  + assert (T : forall a0, 0 <= a0 < 2 ^ 64 -> ~ scratch_k B FPstk (ms_regs ms) a0 -> ~ (sp - 128 <= a0 < sp - 96) ->
      mbyte zsegs mem2 a0 = mbyte zsegs (ms_mem ms) a0 /\ (writable_at zsegs (ms_mem ms) a0 <-> writable_at zsegs mem2 a0)).
    { intros a0 Ha Hn Hc. destruct (Om a0 Ha Hn) as [O1 O2]. destruct (Smem a0 Ha ltac:(lia)) as [S3 S4]. split; [congruence|]. rewrite S4. exact O2. }
    assert (NS : forall a0, sp - 176 <= a0 -> ~ scratch_k B FPstk (ms_regs ms) a0) by (intros a0 Ha; unfold scratch_k; rewrite Hspm; destruct ERRNO_LOW; lia).
    assert (NSG : forall a0, g_cells2 ctx frame cod a0 -> ~ scratch_k B FPstk (ms_regs ms) a0 /\ ~ (sp - 128 <= a0 < sp - 96)).
    { intros a0 Ha. pose proof (Hfp2 a0 Ha) as Hn. unfold scratch_k in Hn |- *. rewrite Hspm. fold sp in Hn. lia. }
    set (E4 := env_post E K3 regs2 xv).
    assert (EA : forall n, (n < 328)%nat -> ew E4 n = ew E n) by exact (proj1 (env_post_agree E K3 regs2 _)).
    assert (CB : combine (map skel (ss_mem (bss M2))) cs3 = [((Some 22%nat, 8, 176, 8, 112), ([(48, 80)],
          [mkChunk 48 (CVal 8 (SOff 360 0)); mkChunk 56 (CVal 8 (SOff 361 0)); mkChunk 64 (CVal 8 (SOff 361 0)); mkChunk 72 (CVal 8 (SLit 0))]));
        ((Some 29%nat, 136, 140, 136, 136), ([], [])); ((None, CA_alloc_pixels, CA_av_cpu_count_printed, CA_alloc_pixels, CA_max_alloc_pixels), ([], []));
        ((Some 29%nat, 24, 28, 24, 24), ([], [])); ((Some 28%nat, 0, 104, 0, 104), ([], [])); ((Some 28%nat, 184, 216, 184, 216), ([], []))])
      by (vm_compute; reflexivity).
    assert (CS : forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss M2)) cs3) ->
      In ((r_base r, r_lo r, r_hi r, r_wlo r, r_whi r), (dr, ad)) (combine (map skel (ss_mem (bss M2))) cs3))
      by (intros r dr ad Hq0; exact (in_combine_skel _ _ r _ Hq0)).
    unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
    * intros r dr ad Hin o Ho Hd. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
      destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]; injection Hq as Hb Hlo Hhi _ _ <- <-; rewrite <- Hb in *; rewrite <- Hlo, <- Hhi in Ho;
        cbn [base_val]; rewrite ?H22, ?H28, ?H29.
      -- cbn in Hd. apply T; [lia | apply NS; lia |]. intros Hc.
         assert (Hx : (48 <=? o) && (o <? 80) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
         rewrite Hx in Hd. discriminate.
      -- apply T; [lia | apply (NSG (ctx + o)); unfold g_cells2; lia | apply (NSG (ctx + o)); unfold g_cells2; lia].
      -- apply T; [unfold ALLOC_PIXELS_G in *; lia | apply (NSG (0 + o)); unfold g_cells2, ALLOC_PIXELS_G; lia | apply (NSG (0 + o)); unfold g_cells2, ALLOC_PIXELS_G; lia].
      -- apply T; [lia | apply (NSG (ctx + o)); unfold g_cells2; lia | apply (NSG (ctx + o)); unfold g_cells2; lia].
      -- apply T; [lia | apply (NSG (frame + o)); unfold g_cells2; lia | apply (NSG (frame + o)); unfold g_cells2; lia].
      -- apply T; [lia | apply (NSG (frame + o)); unfold g_cells2; lia | apply (NSG (frame + o)); unfold g_cells2; lia].
    * intros r dr ad Hin o Ho Hd. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
      destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]; injection Hq as Hb _ _ Hwl Hwh <- <-; try discriminate Hd.
      rewrite <- Hb, <- Hwl, <- Hwh in *. cbn [base_val]. rewrite H22. cbn in Hd.
      assert (Hx : 48 <= o < 80) by (destruct ((48 <=? o) && (o <? 80)) eqn:Qd; [apply andb_prop in Qd as [Q1 Q2]; apply Z.leb_le in Q1; apply Z.ltb_lt in Q2; lia | discriminate Hd]).
      apply (proj1 (proj2 (Om (sp - 176 + o) ltac:(lia) (NS (sp - 176 + o) ltac:(lia))))). replace (sp - 176 + o) with (sp - 176 + 48 + (o - 48)) by lia. apply Wz. lia.
    * intros r dr ad Hin. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
      destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]; injection Hq as Hb _ _ _ _ <- <-; try exact (Forall_nil _).
      rewrite <- Hb. cbn [base_val]. rewrite H22.
      assert (OF : forall a0 z, (forall k, 0 <= k < 8 -> 0 <= a0 + k < 2 ^ 64 /\ sp - 176 <= a0 + k) -> h8 h' a0 z -> fld8 mem2 a0 z).
      { intros a0 z Ha Hz k Hk. destruct (Ha (Z.of_nat k) ltac:(lia)) as [Hr Hs]. rewrite <- (proj1 (Om (a0 + Z.of_nat k) Hr (NS _ Hs))). exact (Hz k Hk). }
      constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]].
      -- apply (chunkv8_ok E4 _ (sp - 176) 48 (SOff 360 0) (sz0 w ht)); [lia | rewrite denot_off0; exact (env_post_x E K3 regs2 xv 0)|].
         apply OF; [intros k Hk; lia | exact Z0].
      -- apply (chunkv8_ok E4 _ (sp - 176) 56 (SOff 361 0) (sz12 w ht)); [lia | rewrite denot_off0; exact (env_post_x E K3 regs2 xv 1)|].
         apply OF; [intros k Hk; lia | replace (sp - 176 + 56) with (sp - 176 + 48 + 8) by lia; exact Z1].
      -- apply (chunkv8_ok E4 _ (sp - 176) 64 (SOff 361 0) (sz12 w ht)); [lia | rewrite denot_off0; exact (env_post_x E K3 regs2 xv 1)|].
         apply OF; [intros k Hk; lia | replace (sp - 176 + 64) with (sp - 176 + 48 + 16) by lia; exact Z2].
      -- apply (chunkv8_ok E4 _ (sp - 176) 72 (SLit 0) 0); [lia | reflexivity|].
         apply OF; [intros k Hk; lia | replace (sp - 176 + 72) with (sp - 176 + 48 + 24) by lia; exact Z3].
    * constructor.
    * exact I.
    * intros r y _ [].
    * cbn [atoms_ok nfa3]. unfold afact_ok. cbn [af_lo af_hi af_al2]. fold xv. fold E4.
      replace (ew E4 338) with (getr regs2 (Z_to_bv 5 10)) by (symmetry; exact (env_post_reg E K3 regs2 xv 10 ltac:(lia))).
      replace (ew E4 360) with (xv 0%nat) by (symmetry; exact (env_post_x E K3 regs2 xv 0)).
      replace (ew E4 361) with (xv 1%nat) by (symmetry; exact (env_post_x E K3 regs2 xv 1)).
      unfold xv. rewrite !U64g by lia. replace (Z_to_bv 5 10) with (10%bv : reg) by (apply bv_eq; reflexivity).
      rewrite !Z.mod_1_r. repeat split; lia.
  + intros ms' HFI'. assert (EL : L2 = s_L s0) by congruence. assert (EA2 : A2 = s_A s0) by congruence.
    assert (Em : md2 = s_md s0) by congruence. subst L2 A2 md2. rewrite SL, SA, Smd in HFI'. rewrite Smd.
    set (E4 := env_post E K3 regs2 xv) in *.
    assert (EA : forall n, (n < 328)%nat -> ew E4 n = ew E n) by exact (proj1 (env_post_agree E K3 regs2 _)).
    pose proof HFI' as (_ & _ & HMR' & _).
    destruct (mr_model B MR LAWS _ _ _ _ HMR') as (Hh' & Hlz' & _).
    assert (FL3 : bx_fl P3 = 392%nat) by (vm_compute; reflexivity).
    assert (SK : skB P3 = [(Some 22%nat, 8, 176, 8, 112); (Some 29%nat, 136, 140, 136, 136); (None, CA_alloc_pixels, CA_av_cpu_count_printed, CA_alloc_pixels, CA_max_alloc_pixels);
        (Some 29%nat, 24, 28, 24, 24); (Some 28%nat, 0, 104, 0, 104); (Some 28%nat, 184, 216, 184, 216)]) by (vm_compute; reflexivity).
    apply (FI_seg API AX ftbl ftbl_ok_z s0 E0 k0 stk Wg Ex Wg_dec Wg_range (s_L s0) (s_A s0) (s_md s0) E4 P3 ms' M3 400 [CA_av_buffer_allocz; CA_av_buffer_alloc; CA_av_frame_unref; FG_RET] 4 Q HFI' (m3_eq zsegs)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(rewrite FL3; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    * intros a0 (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
      cbn in Ht. destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha;
        rewrite ?EA in Ha by lia; rewrite ?H22, ?H28, ?H29 in Ha; first [lia | left; unfold scratch_k; left; lia | right; unfold Wg, Gb2Fill3.Wg, ALLOC_PIXELS_G; lia].
    * intros a0 (b & lo & hi & wl & wh & Ht & Ha). right. rewrite SK in Ht.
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
    * intros E5 ms5 HFI5 HA5. rewrite FL3 in HA5. destruct HA5 as [HA5 _].
      apply (K E5 ms5 HFI5).
      -- intros n Hn. rewrite HA5, EA by lia. reflexivity.
      -- rewrite HA5 by lia. replace (ew E4 360) with (xv 0%nat) by (symmetry; exact (env_post_x E K3 regs2 xv 0)). unfold xv. apply U64g. lia.
      -- rewrite HA5 by lia. replace (ew E4 361) with (xv 1%nat) by (symmetry; exact (env_post_x E K3 regs2 xv 1)). unfold xv. apply U64g. lia.
Qed.
End c.
End NativeWorldImage.
Print Assumptions fps_step.
