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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng3 Gb2Eng4 Gb2Fill3.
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

Let Wg := Wg frame.
Let Wg_dec := Wg_dec frame k0 Hk0.
Let Wg_range := Wg_range API ERRNO_LOW ALpre stk s0 ctx frame cod cid w ht alloc maxp k0 Habi Hpo Hk0.
Let FIg := FI API s0 E0 k0 stk Wg Ex (s_L s0) (s_A s0) (s_md s0).


Lemma in_combine_skel : forall (rs : smem) (cs : list (list (Z * Z) * list chunk)) r c,
  In (r, c) (combine rs cs) -> In (skel r, c) (combine (map skel rs) cs).
Proof.
induction rs as [|r0 rs IH]; intros cs r c H; destruct cs as [|c0 cs]; cbn in *; try contradiction.
destruct H as [H|H]; [injection H as <- <-; left; reflexivity | right; exact (IH cs r c H)].
Qed.

(* the memset(linesize1 + 3, 0, 8) call: a callee that writes the CALLER's own stack frame (drop + add in the stack region) *)
Theorem mset_step : forall E ms Q,
  FIg E M1 ms ->
  bv_unsigned (ew E 22) = spZ (s_regs s0) - 176 -> bv_unsigned (ew E 28) = frame -> bv_unsigned (ew E 29) = ctx ->
  ew E 24 = getr (s_regs s0) 4 ->
  (forall E' ms', FIg E' M2 ms' -> (forall n, (n < 264)%nat -> ew E' n = ew E n) -> SR zsegs (mkCfg ms' (s_md s0)) Q) ->
  SR zsegs (mkCfg ms (s_md s0)) Q.
Proof.
intros E ms Q HFI H22 H28 H29 H24 K.
pose proof Habi as (Hfrm0 & Harg0 & Hcp). pose proof Hpo as (Hpc & Hok). hnf in Hpc.
destruct Hpc as (Ht12 & Hcod & Hcid & Hpf & Hcap & Hw4 & Hh4 & Hal & Hmx & Hw & Hh & Ra & Rm & Rc & Rcod & Rx0 & Rx1 & Rf0 & Rf1
  & Wal & Nal & Hinit & D1 & D2 & D3 & D4 & D5 & D6 & Hapre).
destruct Hok as (Hbud & Hcid34 & Hfra & Hfrb & Hctx47 & Wfr & Wfb & Nfr & DF1 & DF2 & DF3).
destruct Hcp as (HMR0 & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
cbn [h_mem h_A h_L hs] in *. pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ (s_regs s0)) in *.
pose proof HFI as (HS & Hag & HMR & Hout & Hscr & HW & Hfrm & Hfr).
pose proof HS as ((HF & _) & _). pose proof (st_okF_regs_ok zsegs E _ ms HF) as R.
assert (RL : forall (r : reg) v, sr_get (ss_regs (bss M1)) r = v -> getr (ms_regs ms) r = sv_denot E v) by (intros r v Hv; rewrite (R r); f_equal; exact Hv).
pose proof (bv_unsigned_in_range 64 (getr (s_regs s0) 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ (s_regs s0)) sp in Rsp.
assert (U22 : forall o, sv_denot E (SOff 22 o) = Z_to_bv 64 (sp - 176 + o)).
{ intros o. cbn [sv_denot]. rewrite H22. reflexivity. }
assert (G1 : getr (ms_regs ms) 1%bv = Z_to_bv 64 CA_fgb2_p14c) by (rewrite (RL 1%bv (SLit CA_fgb2_p14c)) by (vm_compute; reflexivity); reflexivity).
assert (G2 : getr (ms_regs ms) 2%bv = Z_to_bv 64 (sp - 176)) by (rewrite (RL 2%bv (SOff 22 0)) by (vm_compute; reflexivity); rewrite U22; f_equal; lia).
assert (Hspm : spZ (ms_regs ms) = sp - 176) by (unfold spZ; rewrite G2; apply U64g; lia).
assert (S2 : frame + 216 <= sp - 176 \/ sp <= frame).
{ destruct (Z_le_gt_dec (frame + 216) (sp - 176)) as [|Gq]; [left; lia|]. right.
  destruct (Z_le_gt_dec sp frame) as [|Gq2]; [lia|]. exfalso.
  apply (Hfp2 (Z.max frame (sp - 176)) ltac:(unfold g_cells2; lia)). unfold scratch_k. left. fold sp. lia. }
assert (S1 : ctx + 140 <= sp - 176 \/ sp <= ctx + 24).
{ destruct (Z_le_gt_dec (ctx + 140) (sp - 176)) as [|Gq]; [left; lia|]. right.
  destruct (Z_le_gt_dec sp (ctx + 24)) as [|Gq2]; [lia|]. exfalso.
  apply (Hfp2 (Z.max (ctx + 24) (sp - 176)) ltac:(unfold g_cells2; lia)). unfold scratch_k. left. fold sp. lia. }
(* ===== step-specific part starts here ===== *)
apply (FI_call API s0 E0 k0 stk Wg Ex Wg_range (S_memset0 MSstk) MEMSET (sp - 176 + 104, 8)
  (s_L s0) (s_A s0) (s_md s0) E M1 ms CA_fgb2_p14c K2 cs2 [] [] Q MS); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_memset0].
- intros ? ? ? [].
- exact HFI.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- exact P2_atoms.
- unfold K2. lia.
- vm_compute. reflexivity.
- exact P2_wf.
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
    rewrite (RL 10%bv (SOff 22 104)) by (vm_compute; reflexivity). apply U22.
  + replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity).
    rewrite (RL 11%bv (SLit 0)) by (vm_compute; reflexivity). reflexivity.
  + replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) by (apply bv_eq; reflexivity).
    rewrite (RL 12%bv (SLit 8)) by (vm_compute; reflexivity). reflexivity.
- split; [lia|]. split; [lia|]. split; [lia|]. intros i Hi. cbn [h_mem]. apply Hscr. unfold scratch_k. fold sp. lia.
- intros x Hx. unfold scratch_k. rewrite Hspm. lia.
- intros x Hx. unfold scratch_k in Hx |- *. rewrite Hspm in Hx. fold sp. lia.
- intros L2 A2 regs2 mem2 md2 h' HMR2 OL OA Omd Om Hrt.
  destruct Hrt as ((SL & SA & Smd & Smem) & Hz & Wz). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
  exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
  + intros x Hx Hn Hw' Hex. split; [replace (s_L s0) with L2 by congruence; replace (s_A s0) with A2 by congruence; exact Hex|].
    apply Smem; [exact Hx|]. intros Hc. apply Hn. unfold scratch_k. fold sp. lia.
  + intros x Hx Hn. assert (Hr : 0 <= x < 2 ^ 64) by (apply Wg_range; exact Hx).
    destruct (Z_le_gt_dec (sp - 72) x) as [Lo|Lo]; [destruct (Z_lt_ge_dec x (sp - 64)) as [Hi|Hi]|].
    * replace x with (sp - 176 + 104 + (x - (sp - 72))) by lia. apply Wz. lia.
    * apply (proj1 (proj2 (Smem x Hr ltac:(lia)))). destruct Hx as [Hx|Hx]; [exact (Hscr x Hx) | exact (HW x Hx)].
    * apply (proj1 (proj2 (Smem x Hr ltac:(lia)))). destruct Hx as [Hx|Hx]; [exact (Hscr x Hx) | exact (HW x Hx)].
  + assert (T : forall a0, 0 <= a0 < 2 ^ 64 -> ~ scratch_k B MSstk (ms_regs ms) a0 -> ~ (sp - 72 <= a0 < sp - 64) ->
      mbyte zsegs mem2 a0 = mbyte zsegs (ms_mem ms) a0 /\ (writable_at zsegs (ms_mem ms) a0 <-> writable_at zsegs mem2 a0)).
    { intros a0 Ha Hn Hc. destruct (Om a0 Ha Hn) as [O1 O2]. destruct (Smem a0 Ha ltac:(lia)) as [S3 S4]. split; [congruence|]. rewrite S4. exact O2. }
    assert (NS : forall a0, sp - 176 <= a0 -> ~ scratch_k B MSstk (ms_regs ms) a0) by (intros a0 Ha; unfold scratch_k; rewrite Hspm; destruct ERRNO_LOW; lia).
    set (E4 := env_post E K2 regs2 (fun _ => Z_to_bv 64 0)).
    assert (EA : forall n, (n < 264)%nat -> ew E4 n = ew E n) by exact (proj1 (env_post_agree E K2 regs2 _)).
    assert (NSG : forall a0, g_cells2 ctx frame cod a0 -> ~ scratch_k B MSstk (ms_regs ms) a0 /\ ~ (sp - 72 <= a0 < sp - 64)).
    { intros a0 Ha. pose proof (Hfp2 a0 Ha) as Hn. unfold scratch_k in Hn |- *. rewrite Hspm. fold sp in Hn. lia. }
    assert (CB : combine (map skel (ss_mem (bss M1))) cs2 = [((Some 22%nat, 8, 176, 8, 112), ([(104, 112)], [mkChunk 104 (CVal 8 (SLit 0))]));
        ((Some 29%nat, 136, 140, 136, 136), ([], [])); ((None, CA_alloc_pixels, CA_av_cpu_count_printed, CA_alloc_pixels, CA_max_alloc_pixels), ([], []));
        ((Some 29%nat, 24, 28, 24, 24), ([], [])); ((Some 28%nat, 0, 104, 0, 104), ([], [])); ((Some 28%nat, 184, 216, 184, 216), ([], []))])
      by (vm_compute; reflexivity).
    assert (CS : forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss M1)) cs2) ->
      In ((r_base r, r_lo r, r_hi r, r_wlo r, r_whi r), (dr, ad)) (combine (map skel (ss_mem (bss M1))) cs2))
      by (intros r dr ad H; exact (in_combine_skel _ _ r _ H)).
    unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
    * intros r dr ad Hin o Ho Hd. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
      destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]; injection Hq as Hb Hlo Hhi _ _ <- <-; rewrite <- Hb in *; rewrite <- Hlo, <- Hhi in Ho;
        cbn [base_val]; rewrite ?H22, ?H28, ?H29.
      -- cbn in Hd. apply T; [lia | apply NS; lia |]. intros Hc.
         assert (Hx : (104 <=? o) && (o <? 112) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
         rewrite Hx in Hd. discriminate.
      -- apply T; [lia | apply (NSG (ctx + o)); unfold g_cells2; lia | apply (NSG (ctx + o)); unfold g_cells2; lia].
      -- apply T; [unfold ALLOC_PIXELS_G in *; lia | apply (NSG (0 + o)); unfold g_cells2, ALLOC_PIXELS_G; lia | apply (NSG (0 + o)); unfold g_cells2, ALLOC_PIXELS_G; lia].
      -- apply T; [lia | apply (NSG (ctx + o)); unfold g_cells2; lia | apply (NSG (ctx + o)); unfold g_cells2; lia].
      -- apply T; [lia | apply (NSG (frame + o)); unfold g_cells2; lia | apply (NSG (frame + o)); unfold g_cells2; lia].
      -- apply T; [lia | apply (NSG (frame + o)); unfold g_cells2; lia | apply (NSG (frame + o)); unfold g_cells2; lia].
    * intros r dr ad Hin o Ho Hd. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
      destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]; injection Hq as Hb _ _ Hwl Hwh <- <-; try discriminate Hd.
      rewrite <- Hb, <- Hwl, <- Hwh in *. cbn [base_val]. rewrite H22. cbn in Hd.
      assert (Hx : 104 <= o < 112) by (destruct ((104 <=? o) && (o <? 112)) eqn:Qd; [apply andb_prop in Qd as [Q1 Q2]; apply Z.leb_le in Q1; apply Z.ltb_lt in Q2; lia | discriminate Hd]).
      apply (proj1 (proj2 (Om (sp - 176 + o) ltac:(lia) (NS (sp - 176 + o) ltac:(lia))))). replace (sp - 176 + o) with (sp - 176 + 104 + (o - 104)) by lia. apply Wz. lia.
    * intros r dr ad Hin. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
      destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]; injection Hq as Hb _ _ _ _ <- <-; try exact (Forall_nil _).
      rewrite <- Hb. cbn [base_val]. rewrite H22. constructor; [|constructor]. intros i Hi. cbn in Hi. exists (Z_to_bv 8 0). split.
      -- cbn [cbyte c_val]. f_equal. unfold byte_of_word. rewrite Z.shiftr_0_l. reflexivity.
      -- cbn [c_off]. rewrite <- (proj1 (Om (sp - 176 + 104 + i) ltac:(lia) (NS (sp - 176 + 104 + i) ltac:(lia)))).
         exact (Hz i Hi).
    * constructor.
    * exact I.
    * intros r y _ [].
    * exact I.
  + intros ms' HFI'. assert (EL : L2 = s_L s0) by congruence. assert (EA2 : A2 = s_A s0) by congruence.
    assert (Em : md2 = s_md s0) by congruence. subst L2 A2 md2. rewrite SL, SA, Smd in HFI'. rewrite Smd.
    set (E4 := env_post E K2 regs2 (fun _ => Z_to_bv 64 0)) in *.
    assert (EA : forall n, (n < 264)%nat -> ew E4 n = ew E n) by exact (proj1 (env_post_agree E K2 regs2 _)).
    pose proof HFI' as (_ & _ & HMR' & _).
    destruct (mr_model B MR LAWS _ _ _ _ HMR') as (Hh' & Hlz' & _).
    assert (FL2 : bx_fl P2 = 328%nat) by (vm_compute; reflexivity).
    assert (SK : skB P2 = [(Some 22%nat, 8, 176, 8, 112); (Some 29%nat, 136, 140, 136, 136); (None, CA_alloc_pixels, CA_av_cpu_count_printed, CA_alloc_pixels, CA_max_alloc_pixels);
        (Some 29%nat, 24, 28, 24, 24); (Some 28%nat, 0, 104, 0, 104); (Some 28%nat, 184, 216, 184, 216)]) by (vm_compute; reflexivity).
    apply (FI_seg API AX ftbl ftbl_ok_z s0 E0 k0 stk Wg Ex Wg_dec Wg_range (s_L s0) (s_A s0) (s_md s0) E4 P2 ms' M2 400 [CA_av_image_fill_plane_sizes; CA_av_buffer_allocz; CA_av_buffer_alloc; FG_RET] 4 Q HFI' (m2_eq zsegs)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(rewrite FL2; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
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
    * intros E5 ms5 HFI5 HA5. rewrite FL2 in HA5. destruct HA5 as [HA5 _].
      apply (K E5 ms5 HFI5). intros n Hn. rewrite HA5, EA by lia. reflexivity.
Qed.
End c.
End NativeWorldImage.
Print Assumptions mset_step.
