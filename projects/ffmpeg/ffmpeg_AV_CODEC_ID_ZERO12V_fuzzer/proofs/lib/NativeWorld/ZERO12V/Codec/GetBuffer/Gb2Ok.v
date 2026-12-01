(* Experiment 9: fuzz_get_buffer2's success path from the entry to the first av_buffer_allocz call (continuation
   form: the theorem hands the state at that call to a continuation K).  Reuses Gb2Refuse's text for the entry and
   the avcodec_align_dimensions2 call.  Originally: fuzz_get_buffer2's pixel-budget refusal outcome, proved: entry and stack frame (engine), the call of
   avcodec_align_dimensions2 by its contract (Exp8.CallSite.call_site), the alloc_pixels update and the unsigned
   budget comparison (engine, with the source-level product from Exp9.GbArith), the epilogue and ret. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame EngBase ZdenBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2Eng2 Gb2Refuse.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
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

(* the continuation at the call of av_image_fill_linesizes (0x9cf5c), after the budget check passed: the engine
   state Lcont, the values of its atoms, the memory relative to the entry and the allocator invariant *)
Definition FillK (s : fstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) (Q : config -> Prop) : Prop :=
  let '(ctx, frame, cod, cid, w, ht, alloc, maxp) := a in
  forall ms E, st_okB zsegs E Lcont ms ->
    (forall n, (n < 200)%nat -> (20 <= n < 52)%nat \/ (61 <= n < 69)%nat \/ (70 <= n < 74)%nat \/ (100 <= n < 132)%nat ->
       exists v, ew E n = v) ->
    bv_unsigned (ew E 22) = spZ (s_regs s) - 176 -> bv_unsigned (ew E 70) = ah ht -> bv_unsigned (ew E 71) = aw w ->
    (forall j, (j < 8)%nat -> ew E (61 + j) = sv_g (s_regs s) j) ->
    (forall a0, 0 <= a0 < 2 ^ 64 -> ~ scratch_k B stk (s_regs s) a0 ->
       ~ (ALLOC_PIXELS_G <= a0 < ALLOC_PIXELS_G + 8) ->
       mbyte zsegs (ms_mem ms) a0 = mbyte zsegs (s_mem s) a0 /\ (writable_at zsegs (s_mem s) a0 <-> writable_at zsegs (ms_mem ms) a0)) ->
    MR (s_L s) (s_A s) (ms_mem ms) (s_md s) ->
    bv_unsigned (ew E 28) = frame -> bv_unsigned (ew E 29) = ctx -> ew E 72 = Z_to_bv 64 alloc -> ew E 73 = Z_to_bv 64 maxp ->
    (forall n : nat, In n [3; 4; 23; 24; 25; 26; 27]%nat -> ew E (20 + n) = getr (s_regs s) (Z_to_bv 5 (Z.of_nat n))) ->
    (forall x, scratch_k B stk (s_regs s) x -> writable_at zsegs (ms_mem ms) x) ->
    frm_zero (@fp_csr (fp_of ms)) -> (forall r, reg_get (ms_fregs ms) r = reg_get (@fp_regs (s_fx s)) r) ->
    SR zsegs (mkCfg ms (s_md s)) Q.

Theorem fgb2_to_fill : forall (s : fstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) Q,
  abi_pre API s stk (let '(ctx, frame, _, _, _, _, _, _) := a in [ctx; frame]) ->
  (forall x, (let '(ctx, frame, cod, _, _, _, _, _) := a in g_cells2 ctx frame cod x) -> ~ scratch_k B stk (s_regs s) x) ->
  fgb2_pre_ok ALpre (hs s) a -> FillK s a Q -> SR zsegs (f_entry FGB2 s) Q.
Proof.
intros [fx L A regs mem md] [[[[[[[ctx frame] cod] cid] w] ht] alloc] maxp] Q Habi Hfp2 Hpo K.
unfold abi_pre in Habi. destruct Habi as (Hfrm & Harg & Hcp). hnf in Hpo. destruct Hpo as (Hpc & Hok).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md] in Hfrm, Harg, Hcp, Hfp2, Hpc, Hok, K |- *.
assert (Hfp : forall x, g_cells ctx frame cod x -> ~ scratch_k B stk regs x)
  by (intros x Hx; apply Hfp2; unfold g_cells, g_cells2 in *; lia).
destruct Hok as (Hbud & Hcid34 & Hfra & Hfrb & Hctx47 & Wfr & Wfb & Nfr & DF1 & DF2 & DF3).
unfold fgb2_pre_common in Hpc. cbn [h_mem h_A h_L] in Hpc.
destruct Hpc as (Ht12 & Hcod & Hcid & Hpf & Hcap & Hw4 & Hh4 & Hal & Hmx & Hw & Hh & Ra & Rm & Rc & Rcod & Rx0 & Rx1 & Rf0 & Rf1
  & Wal & Nal & Hinit & D1 & D2 & D3 & D4 & D5 & D6 & Hapre).
pose proof Hcp as Hcp0.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (Ra0 : forall i v, nth_error [ctx; frame] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
set (E0 := h_env regs fp_regs (xs6 cod cid w ht alloc maxp)).
assert (X0 : ew E0 200 = Z_to_bv 64 cod) by exact (h_ew_x regs fp_regs _ 0).
assert (X1 : ew E0 201 = Z_to_bv 64 cid) by exact (h_ew_x regs fp_regs _ 1).
assert (X2 : ew E0 202 = Z_to_bv 64 w) by exact (h_ew_x regs fp_regs _ 2).
assert (X3 : ew E0 203 = Z_to_bv 64 ht) by exact (h_ew_x regs fp_regs _ 3).
assert (X4 : ew E0 204 = Z_to_bv 64 alloc) by exact (h_ew_x regs fp_regs _ 4).
assert (X5 : ew E0 205 = Z_to_bv 64 maxp) by exact (h_ew_x regs fp_regs _ 5).
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by lia; reflexivity).
assert (B10 : base_val E0 (Some 10%nat) = ctx).
{ cbn [base_val]. unfold E0. rewrite h_ew_r by lia. change (Z_to_bv 5 (Z.of_nat 10)) with (Z_to_bv 5 (10 + Z.of_nat 0)).
  rewrite (Ra0 0%nat ctx eq_refl ltac:(lia)). apply U64g. lia. }
assert (B11 : base_val E0 (Some 11%nat) = frame).
{ cbn [base_val]. unfold E0. rewrite h_ew_r by lia. change (Z_to_bv 5 (Z.of_nat 11)) with (Z_to_bv 5 (10 + Z.of_nat 1)).
  rewrite (Ra0 1%nat frame eq_refl ltac:(lia)). apply U64g. lia. }
assert (B200 : base_val E0 (Some 200%nat) = cod) by (cbn [base_val]; rewrite X0; apply U64g; lia).
assert (NS : forall x, g_cells ctx frame cod x -> ~ (sp - stk <= x < sp)).
{ intros x Hx Hs. apply (Hfp x Hx). unfold scratch_k. left. exact Hs. }
(* ---------- the entry state ---------- *)
set (ms0 := @mkst fx regs (Z_to_bv 64 FG_ENTRY) mem (seg_rom zsegs)).
assert (HS0 : st_okB zsegs E0 g_inv ms0).
{ split; [split|].
  - unfold st_okF. cbn [g_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
    rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hfrm|]. split; [reflexivity|]. split; [apply h_regs_ok|]. split.
    + split; [reflexivity|]. split.
      * constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]];
          unfold region_ok; cbn [gstk gctx gcod gfr gglob r_base r_lo r_hi r_wlo r_whi r_chunks].
        -- rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
        -- rewrite B10. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
           constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]].
           ++ apply (chunkv4_ok E0 _ ctx 12 (SLit 0) 0); [lia | reflexivity | exact Ht12].
           ++ apply (chunkv8_ok E0 _ ctx 16 (SOff 200 0) cod); [lia | rewrite denot_off0; exact X0 | exact Hcod].
           ++ apply (chunkv4_ok E0 _ ctx 24 (SOff 201 0) cid); [lia | rewrite denot_off0; exact X1 | exact Hcid].
           ++ apply (chunkv4_ok E0 _ ctx 136 (SLit 47) 47); [lia | reflexivity | exact Hpf].
        -- rewrite B200. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
           constructor; [|constructor]. intros i Hi. cbn [c_len c_val cv_len] in Hi. exists (Z_to_bv 8 2).
           replace i with 0 by (cbn in Hi; lia). split; [reflexivity|]. rewrite Z.add_0_r. exact Hcap.
        -- rewrite B11. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
           constructor; [|constructor; [|constructor]].
           ++ apply (chunkv4_ok E0 _ frame 104 (SOff 202 0) w); [lia | rewrite denot_off0; exact X2 | exact Hw4].
           ++ apply (chunkv4_ok E0 _ frame 108 (SOff 203 0) ht); [lia | rewrite denot_off0; exact X3 | exact Hh4].
        -- cbn [base_val]. split; [lia|]. split; [unfold ALLOC_PIXELS_G in *; lia|]. split; [intros o Ho; lia|].
           constructor; [|constructor; [|constructor]].
           ++ apply (chunkv8_ok E0 _ 0 CA_alloc_pixels (SOff 204 0) alloc); [lia | rewrite denot_off0; exact X4 | exact Hal].
           ++ apply (chunkv8_ok E0 _ 0 CA_max_alloc_pixels (SOff 205 0) maxp); [lia | rewrite denot_off0; exact X5 | exact Hmx].
      * cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
        cbn [gstk gctx gcod gfr gglob r_base r_lo r_hi]. rewrite B2, B10, B200, B11. cbn [base_val].
        unfold g_cells, ALLOC_PIXELS_G in *.
        assert (S1 : ctx + 140 <= sp - 176 \/ sp <= ctx + 12).
        { destruct (Z_le_gt_dec (ctx + 140) (sp - 176)) as [|G]; [left; lia|]. right.
          destruct (Z_le_gt_dec sp (ctx + 12)) as [|G2]; [lia|]. exfalso.
          apply (NS (Z.max (ctx + 12) (sp - 176))); [left; lia | lia]. }
        assert (S2 : cod + 25 <= sp - 176 \/ sp <= cod + 24).
        { destruct (Z_le_gt_dec (cod + 25) (sp - 176)) as [|G]; [left; lia|]. right.
          destruct (Z_le_gt_dec sp (cod + 24)) as [|G2]; [lia|]. exfalso. apply (NS (cod + 24)); [right; left; lia | lia]. }
        assert (S3 : frame + 112 <= sp - 176 \/ sp <= frame + 104).
        { destruct (Z_le_gt_dec (frame + 112) (sp - 176)) as [|G]; [left; lia|]. right.
          destruct (Z_le_gt_dec sp (frame + 104)) as [|G2]; [lia|]. exfalso.
          apply (NS (Z.max (frame + 104) (sp - 176))); [right; right; left; lia | lia]. }
        assert (S4 : CA_av_cpu_count_printed <= sp - 176) by lia.
        repeat split; lia.
    + split; [|split; exact I]. cbn [atoms_ok g_facts f_atoms]. unfold afact_ok.
      rewrite X0, X2, X3. rewrite !U64g by lia. cbn. repeat split; lia.
  - split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
  - split; [constructor|]. split; constructor. }
destruct (exploreB_frame zsegs ftbl ftbl_ok_z _ _ _ g_inv _ E0 ms0 (gE_eq zsegs) HS0 ltac:(vm_compute; reflexivity))
  as (Lf & ms1 & E1 & HL & Hm1 & HS1 & HA1 & _ & _ & _ & Hf1).
destruct HL as [<-|[]].
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
apply (SR_msteps zsegs ms0 ms1 md _ Hh0 Hlz Hm1).
assert (F1 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 176 <= a < sp) -> ms_mem ms1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)).
{ intros a Ha Hn. apply (Hf1 a Ha). split.
  - intros t Ht. unfold skB in Ht. cbn [g_inv bss bx_e sx_ss ss_mem skeleton map] in Ht.
    destruct Ht as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [skel gstk gctx gcod gfr gglob r_base r_lo r_hi r_wlo r_whi]; first [lia | rewrite B2; lia].
  - intros q []. }
pose proof HS1 as ((HF1 & _) & _).
pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
pose proof HF1 as (Hfr1 & _ & _ & _ & Hfrm1 & _ & _ & HM1 & _).
assert (EA : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
assert (Ereg : forall n, (n < 32)%nat -> ew E1 n = getr regs (Z_to_bv 5 (Z.of_nat n))).
{ intros n Hn. rewrite EA by lia. unfold E0. apply h_ew_r. lia. }
set (regs1 := ms_regs ms1) in *. set (mem1 := ms_mem ms1) in *.
assert (RL : forall (r : reg) v, sr_get (ss_regs (bss Lal)) r = v -> getr regs1 r = sv_denot E1 v).
{ intros r v Hv. rewrite (R1 r). f_equal. exact Hv. }
assert (B2' : base_val E1 (Some 2%nat) = sp) by (cbn [base_val]; rewrite EA by lia; exact B2).
assert (Gsp : forall o, -176 <= o <= 0 -> sv_denot E1 (SOff 2 o) = Z_to_bv 64 (sp + o)).
{ intros o Ho. cbn [sv_denot]. f_equal. f_equal. exact B2'. }
assert (G1 : getr regs1 1%bv = Z_to_bv 64 FG_AL_RET) by (rewrite (RL 1%bv (SLit FG_AL_RET)) by (vm_compute; reflexivity); reflexivity).
assert (G2 : getr regs1 2%bv = Z_to_bv 64 (sp - 176)) by (rewrite (RL 2%bv (SOff 2 (-176))) by (vm_compute; reflexivity); apply Gsp; lia).
assert (G10 : getr regs1 10%bv = Z_to_bv 64 ctx).
{ rewrite (RL 10%bv (SOff 10 0)) by (vm_compute; reflexivity). rewrite denot_off0, (Ereg 10%nat) by lia.
  exact (Ra0 0%nat ctx eq_refl ltac:(lia)). }
assert (G11 : getr regs1 11%bv = Z_to_bv 64 (sp - 164)) by (rewrite (RL 11%bv (SOff 2 (-164))) by (vm_compute; reflexivity); apply Gsp; lia).
assert (G12 : getr regs1 12%bv = Z_to_bv 64 (sp - 168)) by (rewrite (RL 12%bv (SOff 2 (-168))) by (vm_compute; reflexivity); apply Gsp; lia).
assert (G13 : getr regs1 13%bv = Z_to_bv 64 (sp - 160)) by (rewrite (RL 13%bv (SOff 2 (-160))) by (vm_compute; reflexivity); apply Gsp; lia).
assert (Gk : forall (n : nat), (n < 32)%nat -> sr_get (ss_regs (bss Lal)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0 ->
  getr regs1 (Z_to_bv 5 (Z.of_nat n)) = getr regs (Z_to_bv 5 (Z.of_nat n))).
{ intros n Hn Hv. rewrite (RL _ _ Hv), denot_off0. apply Ereg. exact Hn. }
assert (G4 : getr regs1 4%bv = getr regs 4%bv) by exact (Gk 4%nat ltac:(lia) ltac:(vm_compute; reflexivity)).
assert (Hsp1 : spZ regs1 = sp - 176) by (unfold spZ; rewrite G2; apply U64g; lia).
(* the frame after the entry run: saved words, w and h, writable *)
set (r0 := nth 0 (ss_mem (bss Lal)) gstk).
assert (Hr0in : In r0 (ss_mem (bss Lal))) by (apply nth_In; vm_compute; lia).
assert (Hr0 : r_base r0 = Some 2%nat /\ r_wlo r0 = -176 /\ r_whi r0 = 0) by (vm_compute; repeat split).
destruct (mem_ok_region zsegs E1 mem1 _ r0 HM1 Hr0in) as (_ & _ & Hwr0 & Hch0).
destruct Hr0 as (Hb0 & Hl0 & Hh0'). rewrite Hb0, B2' in Hwr0, Hch0. rewrite Hl0, Hh0' in Hwr0.
rewrite Forall_forall in Hch0.
assert (W2stk : forall a, sp - 176 <= a < sp -> writable_at zsegs mem1 a).
{ intros a Ha. replace a with (sp + (a - sp)) by lia. apply Hwr0. lia. }
assert (CH : forall k ch, nth_error (r_chunks r0) k = Some ch -> chunk_ok zsegs E1 mem1 sp ch).
{ intros k ch Hk. apply Hch0. exact (nth_error_In _ _ Hk). }
assert (FW : fld4 mem1 (sp - 164) w).
{ replace (sp - 164) with (sp + (-164)) by lia.
  apply (chunk_fld4 E1 mem1 sp (-164) (SOff 202 0) w); [lia | rewrite denot_off0, EA by lia; exact X2 | apply (CH 1%nat); vm_compute; reflexivity]. }
assert (FH : fld4 mem1 (sp - 168) ht).
{ replace (sp - 168) with (sp + (-168)) by lia.
  apply (chunk_fld4 E1 mem1 sp (-168) (SOff 203 0) ht); [lia | rewrite denot_off0, EA by lia; exact X3 | apply (CH 0%nat); vm_compute; reflexivity]. }
assert (SW1 : forall j, (j < 8)%nat -> fld8 mem1 (sp - 176 + 112 + 8 * Z.of_nat j) (bv_unsigned (sv_g regs j))).
{ intros j Hj.
  destruct j as [|[|[|[|[|[|[|[|j]]]]]]]]; try lia;
  [ pose proof (CH 2%nat (mkChunk (-64) (CVal 8 (SOff 22 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 3%nat (mkChunk (-56) (CVal 8 (SOff 21 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 4%nat (mkChunk (-48) (CVal 8 (SOff 20 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 5%nat (mkChunk (-40) (CVal 8 (SOff 19 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 6%nat (mkChunk (-32) (CVal 8 (SOff 18 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 7%nat (mkChunk (-24) (CVal 8 (SOff 9 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 8%nat (mkChunk (-16) (CVal 8 (SOff 8 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 9%nat (mkChunk (-8) (CVal 8 (SOff 1 0))) ltac:(vm_compute; reflexivity)) as C ];
  match goal with |- fld8 _ ?x ?z => match type of C with chunk_ok _ _ _ _ (mkChunk ?o (CVal 8 ?v)) =>
    replace x with (sp + o) by lia; apply (chunk_fld8 E1 mem1 sp o v z);
    [ apply bv_unsigned_in_range
    | rewrite denot_off0, Ereg by lia; rewrite Z_to_bv_bv_unsigned; cbn [sv_g];
      first [reflexivity | f_equal; apply bv_eq; reflexivity]
    | exact C ] end end. }
assert (F1w : forall x : word, ~ (spZ regs - 176 <= bv_unsigned x < spZ regs) -> mem1 x = mem x).
{ intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply F1; [apply bv_unsigned_in_range | exact Hx]. }
assert (FC : forall a, g_cells ctx frame cod a -> mbyte zsegs mem1 a = mbyte zsegs mem a /\
   (writable_at zsegs mem a <-> writable_at zsegs mem1 a)).
{ intros a Ha. apply mb_eq. apply F1; [unfold g_cells, ALLOC_PIXELS_G in *; lia | intros Hs; apply (NS a Ha); lia]. }
(* ---------- the call of avcodec_align_dimensions2, by its contract ---------- *)
rewrite (st_okF_mkst zsegs E1 _ ms1 HF1 ltac:(vm_compute; reflexivity)).
apply (call_site API AX ERRNO_LOW (S_align_dims2 ALstk ALpre) ALIGN_DIMS (ctx, sp - 164, sp - 168, sp - 160, w, ht) _
  (fp_of ms1) L A md regs regs1 mem mem1 stk 176 AL Hcp0);
  cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_align_dims2];
  [lia | reflexivity | lia | lia | exact Hsp1 | exact F1w | exact W2stk | rewrite G1; vm_compute; reflexivity
  | exact G4 | exact Hfrm1 | | exact Hinit | intros ? ? ? [] | | |].
{ intros i v Hn Hi. destruct i as [|[|[|[|i]]]]; cbn [nth_error] in Hn; try (destruct i; discriminate); injection Hn as <-.
  + replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity). exact G10.
  + replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity). exact G11.
  + replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) by (apply bv_eq; reflexivity). exact G12.
  + replace (Z_to_bv 5 (10 + Z.of_nat 3)) with (13%bv : reg) by (apply bv_eq; reflexivity). exact G13. }
{ split; [|split; [exact FW|split; [exact FH|split; [lia|split; [lia|split; [|split]]]]]].
  - apply (AL_local (HS L A mem md) (HS L A mem1 md) ctx Hapre eq_refl eq_refl eq_refl).
    intros a Ha. cbn [h_mem]. apply mb_eq. apply F1; lia.
  - intros i Hi. apply W2stk. lia.
  - intros i Hi. apply W2stk. lia.
  - intros i Hi. apply W2stk. lia. }
{ intros x Hx. unfold al_cells in Hx. unfold scratch_k. rewrite Hsp1. lia. }
intros MR1 fx2 L2 A2 regs2 mem2 md2 h' Hfrm2 Hfx2 Hpres2 HMR2 Hscr2 OL OA Omd Omem Hret2.
destruct Hret2 as ((SL & SA & Smd & Smem) & Hw' & Hh' & Hla & Ww & Wh & Wa). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
assert (EL : L2 = L) by congruence. assert (EA2 : A2 = A) by congruence. assert (Emd : md2 = md) by congruence.
rewrite EL, EA2, Emd in *. clear EL EA2 Emd L2 A2 md2.
(* ---------- after the call: memory transports ---------- *)
assert (P2 : forall r, callee_saved r -> getr regs2 (Z_to_bv 5 r) = getr regs1 (Z_to_bv 5 r)) by exact Hpres2.
assert (Hsp2 : spZ regs2 = sp - 176).
{ unfold spZ. pose proof (P2 2 ltac:(unfold callee_saved; lia)) as H. replace (Z_to_bv 5 2) with (2%bv : reg) in H by (apply bv_eq; reflexivity).
  rewrite H. exact Hsp1. }
assert (T21 : forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B ALstk regs1 a -> ~ al_cells (sp - 164) (sp - 168) (sp - 160) a ->
  mbyte zsegs mem2 a = mbyte zsegs mem1 a /\ (writable_at zsegs mem1 a <-> writable_at zsegs mem2 a)).
{ intros a Ha Hn Hc. destruct (Omem a Ha Hn) as [O1 O2]. destruct (Smem a Ha Hc) as [S1 S2].
  split; [congruence|]. rewrite S2. exact O2. }
assert (NSC : forall a, sp - 176 <= a < sp -> ~ scratch_k B ALstk regs1 a).
{ intros a Ha. unfold scratch_k. rewrite Hsp1. lia. }
assert (NSG : forall a, g_cells ctx frame cod a -> ~ scratch_k B ALstk regs1 a /\ ~ al_cells (sp - 164) (sp - 168) (sp - 160) a /\
   ~ (sp - 176 <= a < sp)).
{ intros a Ha. pose proof (Hfp a Ha) as Hn. unfold scratch_k in Hn |- *. rewrite Hsp1. unfold al_cells.
  change (spZ regs) with sp in Hn. lia. }
assert (TG : forall a, g_cells ctx frame cod a ->
  mbyte zsegs mem2 a = mbyte zsegs mem a /\ (writable_at zsegs mem a <-> writable_at zsegs mem2 a)).
{ intros a Ha. destruct (NSG a Ha) as (N1 & N2 & N3).
  assert (Hr : 0 <= a < 2 ^ 64) by (unfold g_cells, ALLOC_PIXELS_G in Ha; lia).
  destruct (T21 a Hr N1 N2) as [Q1 Q2]. destruct (FC a Ha) as [Q3 Q4]. split; [congruence|]. rewrite Q4. exact Q2. }
assert (T4 : forall a z, (forall k, 0 <= k < 4 -> mbyte zsegs mem2 (a + k) = mbyte zsegs mem (a + k)) -> fld4 mem a z -> fld4 mem2 a z)
  by (intros a z H F k Hk; rewrite H by lia; exact (F k Hk)).
assert (T8 : forall a z, (forall k, 0 <= k < 8 -> mbyte zsegs mem2 (a + k) = mbyte zsegs mem (a + k)) -> fld8 mem a z -> fld8 mem2 a z)
  by (intros a z H F k Hk; rewrite H by lia; exact (F k Hk)).
assert (H2c : forall a z, 0 <= a -> a + 4 <= 2 ^ 64 -> (forall k, 0 <= k < 4 -> ~ scratch_k B ALstk regs1 (a + k)) ->
   h4 h' a z -> fld4 mem2 a z).
{ intros a z H0 H1 Hn H k Hk. rewrite <- (proj1 (Omem (a + Z.of_nat k) ltac:(lia) (Hn (Z.of_nat k) ltac:(lia)))). exact (H k Hk). }
assert (G9 : getr regs2 9%bv = Z_to_bv 64 ctx).
{ replace (9%bv : reg) with (Z_to_bv 5 9) by (apply bv_eq; reflexivity). rewrite (P2 9) by (unfold callee_saved; lia).
  replace (Z_to_bv 5 9) with (9%bv : reg) by (apply bv_eq; reflexivity).
  rewrite (RL 9%bv (SOff 10 0)) by (vm_compute; reflexivity). rewrite denot_off0, (Ereg 10%nat) by lia.
  exact (Ra0 0%nat ctx eq_refl ltac:(lia)). }
set (xv := fun i : nat => match i with 0%nat => ah ht | 1%nat => aw w | 2%nat => alloc | _ => maxp end).
set (E2 := env_ga regs2 (@fp_regs fx2) (sv_g regs) xv).
pose proof (aw_facts w Hw) as AW. pose proof (ah_facts ht Hh) as AH. pose proof (aw_ge16 w ltac:(lia)) as AW16.
pose proof (ah_ge32 ht ltac:(lia)) as AH32.
assert (V70 : ew E2 70 = Z_to_bv 64 (ah ht)) by reflexivity.
assert (V71 : ew E2 71 = Z_to_bv 64 (aw w)) by reflexivity.
assert (V72 : ew E2 72 = Z_to_bv 64 alloc) by reflexivity.
assert (V73 : ew E2 73 = Z_to_bv 64 maxp) by reflexivity.
assert (BS : base_val E2 (Some 22%nat) = sp - 176) by exact Hsp2.
assert (BC : base_val E2 (Some 29%nat) = ctx).
{ change (bv_unsigned (getr regs2 (Z_to_bv 5 (Z.of_nat 9))) = ctx).
  replace (Z_to_bv 5 (Z.of_nat 9)) with (9%bv : reg) by (apply bv_eq; reflexivity). rewrite G9. apply U64g. lia. }
assert (HS2 : st_okB zsegs E2 ga_inv (@mkst fx2 regs2 (Z_to_bv 64 FG_AL_RET) mem2 (seg_rom zsegs))).
{ split; [split|].
  - unfold st_okF. cbn [ga_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
    split; [apply ga_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hfrm2|]. split; [reflexivity|]. split; [apply ga_regs_ok|]. split.
    + split; [reflexivity|]. split.
      * constructor; [|constructor; [|constructor; [|constructor]]];
          unfold region_ok; cbn [gstk2 gctx2 gglob2 r_base r_lo r_hi r_wlo r_whi r_chunks].
        -- rewrite BS. split; [lia|]. split; [lia|]. split.
           { intros o Ho. destruct (Z_lt_le_dec (sp - 176 + o) (sp - 144)) as [Lo|Hi].
             - assert (Hc : al_cells (sp - 164) (sp - 168) (sp - 160) (sp - 176 + o) \/ sp - 176 + o < sp - 168) by (unfold al_cells; lia).
               destruct Hc as [[Hc|[Hc|Hc]]|Hc].
               + apply (proj2 (Omem (sp - 176 + o) ltac:(lia) (NSC (sp - 176 + o) ltac:(lia)))). replace (sp - 176 + o) with (sp - 164 + (o - 12)) by lia. apply Ww. lia.
               + apply (proj2 (Omem (sp - 176 + o) ltac:(lia) (NSC (sp - 176 + o) ltac:(lia)))). replace (sp - 176 + o) with (sp - 168 + (o - 8)) by lia. apply Wh. lia.
               + apply (proj2 (Omem (sp - 176 + o) ltac:(lia) (NSC (sp - 176 + o) ltac:(lia)))). replace (sp - 176 + o) with (sp - 160 + (o - 16)) by lia. apply Wa. lia.
               + lia.
             - apply (proj2 (T21 (sp - 176 + o) ltac:(lia) (NSC (sp - 176 + o) ltac:(lia)) ltac:(unfold al_cells; lia))). apply W2stk. lia. }
           apply Forall_app. split.
           { constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]].
             - apply (chunkv4_ok E2 _ _ 8 (SOff 70 0) (ah ht)); [lia | rewrite denot_off0; exact V70|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 8) with (sp - 168) by lia. exact Hh'.
             - apply (chunkv4_ok E2 _ _ 12 (SOff 71 0) (aw w)); [lia | rewrite denot_off0; exact V71|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 12) with (sp - 164) by lia. exact Hw'.
             - apply (chunkv4_ok E2 _ _ 16 (SLit 8) 8); [lia | reflexivity|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 16) with (sp - 160 + 4 * 0) by lia. apply Hla. lia.
             - apply (chunkv4_ok E2 _ _ 20 (SLit 8) 8); [lia | reflexivity|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 20) with (sp - 160 + 4 * 1) by lia. apply Hla. lia.
             - apply (chunkv4_ok E2 _ _ 24 (SLit 8) 8); [lia | reflexivity|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 24) with (sp - 160 + 4 * 2) by lia. apply Hla. lia.
             - apply (chunkv4_ok E2 _ _ 28 (SLit 8) 8); [lia | reflexivity|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 28) with (sp - 160 + 4 * 3) by lia. apply Hla. lia. }
           apply Forall_forall. intros ch Hin. apply in_map_iff in Hin as (j & <- & Hj). apply in_seq in Hj.
           apply (chunkv8_ok E2 _ _ _ (SOff (61 + j) 0) (bv_unsigned (sv_g regs j))); [apply bv_unsigned_in_range| |].
           { rewrite denot_off0, Z_to_bv_bv_unsigned. unfold E2, env_ga. cbn [ew].
             destruct j as [|[|[|[|[|[|[|[|j]]]]]]]]; try lia; reflexivity. }
           intros k Hk. replace (sp - 176 + (112 + 8 * Z.of_nat j) + Z.of_nat k) with (sp - 176 + 112 + 8 * Z.of_nat j + Z.of_nat k) by lia.
           change (ms_mem (mkst regs2 (Z_to_bv 64 FG_AL_RET) mem2 (seg_rom zsegs))) with mem2. rewrite (proj1 (T21 (sp - 176 + 112 + 8 * Z.of_nat j + Z.of_nat k) ltac:(lia) (NSC (sp - 176 + 112 + 8 * Z.of_nat j + Z.of_nat k) ltac:(lia)) ltac:(unfold al_cells; lia))). exact (SW1 j ltac:(lia) k Hk).
        -- rewrite BC. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor].
           apply (chunkv4_ok E2 _ ctx 136 (SLit 47) 47); [lia | reflexivity|].
           apply T4; [|exact Hpf]. intros k Hk. apply TG. unfold g_cells. lia.
        -- cbn [base_val]. split; [lia|]. split; [unfold ALLOC_PIXELS_G in *; lia|].
           split; [intros o Ho; replace (0 + o) with o by lia; apply (proj2 (TG o ltac:(unfold g_cells, ALLOC_PIXELS_G; lia))); replace o with (ALLOC_PIXELS_G + (o - CA_alloc_pixels)) by (unfold ALLOC_PIXELS_G; lia); apply Wal; unfold ALLOC_PIXELS_G; lia|].
           constructor; [|constructor; [|constructor]].
           ++ apply (chunkv8_ok E2 _ 0 CA_alloc_pixels (SOff 72 0) alloc); [lia | rewrite denot_off0; exact V72|].
              apply T8; [|exact Hal]. intros k Hk. apply TG. unfold g_cells, ALLOC_PIXELS_G. lia.
           ++ apply (chunkv8_ok E2 _ 0 CA_max_alloc_pixels (SOff 73 0) maxp); [lia | rewrite denot_off0; exact V73|].
              apply T8; [|exact Hmx]. intros k Hk. apply TG. unfold g_cells, ALLOC_PIXELS_G. lia.
      * cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
        cbn [gstk2 gctx2 gglob2 r_base r_lo r_hi]. rewrite BS, BC. cbn [base_val].
        assert (S1 : ctx + 140 <= sp - 176 \/ sp <= ctx + 136).
        { destruct (Z_le_gt_dec (ctx + 140) (sp - 176)) as [|Gq]; [left; lia|]. right.
          destruct (Z_le_gt_dec sp (ctx + 136)) as [|Gq2]; [lia|]. exfalso.
          apply (NS (Z.max (ctx + 136) (sp - 176))); [left; lia | lia]. }
        unfold ALLOC_PIXELS_G in *. repeat split; lia.
    + split; [|split; exact I]. cbn [atoms_ok ga_facts f_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
      change (bv_unsigned (ew E2 22)) with (spZ regs2). rewrite Hsp2, V70, V71, !U64g by lia.
      pose proof (bv_unsigned_in_range 64 (ew E2 29)) as R29. change (bv_modulus 64) with (2 ^ 64) in R29.
      rewrite !Z.mod_1_r. repeat split; lia.
  - split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
  - split; [constructor|]. split; constructor. }
destruct (mr_model B MR LAWS _ _ _ _ HMR2) as (Hh2 & Hlz2 & _).
destruct (exploreB_frame zsegs ftbl ftbl_ok_z _ _ _ ga_inv _ E2 _ (gaE_eq zsegs) HS2 ltac:(vm_compute; reflexivity))
  as (Lf & ms3 & E3 & HL3 & Hm3 & HS3 & HA3 & _ & _ & _ & Hf3).
rewrite G1. apply (SR_msteps zsegs _ ms3 md _ Hh2 Hlz2 Hm3).
assert (EA3 : forall n, (n < 200)%nat -> ew E3 n = ew E2 n) by exact (proj1 HA3).
assert (SUM : bv_unsigned (sv_denot E3 (SAlu ALU_ADD (SMd M_MUL (SOff 70 0) (SOff 71 0)) (SOff 72 0))) = (alloc + pixels w ht) mod 2 ^ 64).
{ rewrite (sum_eval E3 (ah ht) (aw w) alloc).
  - unfold pixels. f_equal. ring.
  - unfold u. rewrite EA3, V70 by lia. apply U64g. lia.
  - unfold u. rewrite EA3, V71 by lia. apply U64g. lia.
  - unfold u. rewrite EA3, V72 by lia. apply U64g. lia.
  - nia. }
destruct HL3 as [<-|[<-|[]]].
{ (* the refusal leaf: contradicts the budget *)
  exfalso. assert (Hin : In (mkAC BC_LTU (SOff 73 0) (SAlu ALU_ADD (SMd M_MUL (SOff 70 0) (SOff 71 0)) (SOff 72 0)))
                        (f_conds (ss_facts (bss Lref)))) by (vm_compute; tauto).
  pose proof HS3 as [[(_ & _ & _ & _ & _ & _ & _ & _ & (_ & HC & _)) _] _].
  pose proof (conds_ok_In E3 _ _ HC Hin) as Hc. unfold acond_ok in Hc. cbn [ac_c ac_a ac_b branch_taken] in Hc.
  unfold bv_ltu in Hc. apply Z.ltb_lt in Hc. rewrite SUM, denot_off0, EA3, V73, U64g in Hc by lia. lia. }
(* the budget passed: hand the state at the call of av_image_fill_linesizes to the continuation *)
pose proof HS3 as ((HF3 & _) & _). pose proof HF3 as (_ & _ & _ & _ & _ & _ & _ & HM3 & _).
set (mem3 := ms_mem ms3) in *.
assert (OUT3 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 168 <= a < sp - 64) -> ~ (ALLOC_PIXELS_G <= a < ALLOC_PIXELS_G + 8) ->
  mem3 (Z_to_bv 64 a) = mem2 (Z_to_bv 64 a)).
{ intros a Ha Hn1 Hn2. apply Hf3; [exact Ha|]. split.
  - intros t Ht. unfold skB in Ht. cbn [ga_inv bss bx_e sx_ss ss_mem skeleton map] in Ht.
    destruct Ht as [<-|[<-|[<-|[]]]]; cbn [skel gstk2 gctx2 gglob2 r_base r_lo r_hi r_wlo r_whi];
      first [rewrite BS; lia | lia | cbn [base_val]; unfold ALLOC_PIXELS_G in Hn2; lia].
  - intros q []. }
set (rg3 := nth 2 (ss_mem (bss Lcont)) gstk2).
assert (Hrg3 : In rg3 (ss_mem (bss Lcont))) by (apply nth_In; vm_compute; lia).
assert (Prg3 : r_base rg3 = None /\ r_wlo rg3 = CA_alloc_pixels /\ r_whi rg3 = CA_max_alloc_pixels) by (vm_compute; repeat split).
destruct (mem_ok_region zsegs E3 mem3 _ rg3 HM3 Hrg3) as (_ & _ & Wg3 & _).
destruct Prg3 as (Bg3 & Lg3 & Hg3). rewrite Bg3, Lg3, Hg3 in Wg3. cbn [base_val] in Wg3.
unfold FillK in K. cbn [s_regs s_mem s_md s_L s_A] in K.
apply (K ms3 E3).
- exact HS3.
- intros n _ _; eexists; reflexivity.
- rewrite EA3 by lia. exact BS.
- rewrite EA3, V70 by lia. apply U64g. lia.
- rewrite EA3, V71 by lia. apply U64g. lia.
- intros j Hj. rewrite EA3 by lia. unfold E2, env_ga. cbn [ew].
  destruct j as [|[|[|[|[|[|[|[|j]]]]]]]]; try lia; reflexivity.
- intros a0 Ha Hn Hn2. cbn [s_regs s_mem] in Hn |- *. unfold scratch_k in Hn. change (spZ regs) with sp in Hn.
  destruct (mb_eq mem2 mem3 a0 (OUT3 a0 Ha ltac:(lia) Hn2)) as [Q1 Q2].
  destruct (T21 a0 Ha ltac:(unfold scratch_k; rewrite Hsp1; lia) ltac:(unfold al_cells; lia)) as [Q3 Q4].
  destruct (mb_eq mem mem1 a0 (F1 a0 Ha ltac:(lia))) as [Q5 Q6].
  change (ms_mem ms3) with mem3. split; [congruence|]. rewrite Q6, Q4. exact Q2.
- cbn [s_L s_A s_md s_mem].
  apply (MR_after API AX L A mem2 mem3 md (fun a => (sp - 168 <= a < sp - 64) \/ (ALLOC_PIXELS_G <= a < ALLOC_PIXELS_G + 8)) HMR2).
  + intros a. lia.
  + intros y Hy. rewrite <- (Z_to_bv_bv_unsigned 64 y). pose proof (bv_unsigned_in_range 64 y) as Ry. change (bv_modulus 64) with (2 ^ 64) in Ry.
    apply OUT3; [exact Ry | intros Qa; apply Hy; left; exact Qa | intros Qa; apply Hy; right; exact Qa].
  + intros a [Ha|Ha] Ho; [pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR2 Ho); lia|].
    apply (Nal (a - ALLOC_PIXELS_G)); [lia|]. replace (ALLOC_PIXELS_G + (a - ALLOC_PIXELS_G)) with a by lia. exact Ho.
  + intros a [Ha|Ha] Hl; [lia|]. replace a with (0 + a) by lia. apply Wg3. unfold ALLOC_PIXELS_G in Ha. lia.
- rewrite EA3 by lia. change (bv_unsigned (ew E2 28)) with (bv_unsigned (getr regs2 (Z_to_bv 5 (Z.of_nat 8)))).
  replace (Z_to_bv 5 (Z.of_nat 8)) with (Z_to_bv 5 8) by reflexivity. rewrite (P2 8) by (unfold callee_saved; lia).
  replace (Z_to_bv 5 8) with (8%bv : reg) by (apply bv_eq; reflexivity).
  rewrite (RL 8%bv (SOff 11 0)) by (vm_compute; reflexivity). rewrite denot_off0, EA by lia. exact B11.
- rewrite EA3 by lia. exact BC.
- rewrite EA3 by lia. exact V72.
- rewrite EA3 by lia. exact V73.
- intros n Hn. rewrite EA3 by (cbn in Hn; lia). unfold E2, env_ga. cbn [ew].
  replace (Nat.leb 20 (20 + n) && Nat.ltb (20 + n) 52) with true
    by (cbn in Hn; symmetry; apply andb_true_intro; split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia).
  replace (20 + n - 20)%nat with n by lia. cbn [s_regs].
  assert (Hc : callee_saved (Z.of_nat n)) by (unfold callee_saved; cbn in Hn; lia).
  rewrite (P2 _ Hc). apply Gk; [cbn in Hn; lia|]. cbn in Hn.
  destruct Hn as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; vm_compute; reflexivity.
- intros x Hx. cbn [s_regs] in Hx. unfold scratch_k in Hx. change (spZ regs) with sp in Hx.
  set (rs3 := nth 0 (ss_mem (bss Lcont)) gstk2).
  assert (Hrs3 : In rs3 (ss_mem (bss Lcont))) by (apply nth_In; vm_compute; lia).
  assert (Prs3 : r_base rs3 = Some 22%nat /\ r_wlo rs3 = 8 /\ r_whi rs3 = 112) by (vm_compute; repeat split).
  destruct (mem_ok_region zsegs E3 mem3 _ rs3 HM3 Hrs3) as (_ & _ & Ws3 & _).
  destruct Prs3 as (Bs3 & Ls3 & Hs3). rewrite Bs3, Ls3, Hs3 in Ws3. assert (B22 : base_val E3 (Some 22%nat) = sp - 176) by (cbn [base_val]; rewrite EA3 by lia; exact BS). rewrite B22 in Ws3.
  change (ms_mem ms3) with mem3.
  assert (NA : ~ (ALLOC_PIXELS_G <= x < ALLOC_PIXELS_G + 8)).
  { intros Ha. apply (Hfp2 x ltac:(unfold g_cells2; lia)). unfold scratch_k. change (spZ regs) with sp. exact Hx. }
  destruct (Z_le_gt_dec (sp - 168) x) as [L1|L1]; [destruct (Z_lt_ge_dec x (sp - 64)) as [L2|L2]|].
  { replace x with (sp - 176 + (x - (sp - 176))) by lia. apply Ws3. lia. }
  all: assert (Hx2 : 0 <= x < 2 ^ 64) by lia.
  all: assert (E32 : mem3 (Z_to_bv 64 x) = mem2 (Z_to_bv 64 x)) by (apply OUT3; [exact Hx2 | lia | exact NA]).
  all: apply (proj2 (mb_eq mem2 mem3 x E32)).
  all: assert (Hd : scratch_k B ALstk regs1 x \/ ~ scratch_k B ALstk regs1 x) by (unfold scratch_k; lia).
  all: destruct Hd as [Hd|Hd]; [exact (Hscr2 x Hd)|].
  all: unfold scratch_k in Hd; rewrite Hsp1 in Hd.
  all: destruct (Z_le_gt_dec (sp - 168) x) as [M1|M1]; [destruct (Z_lt_ge_dec x (sp - 144)) as [M2|M2]|].
  all: destruct (Z_lt_ge_dec x (sp - 176)) as [N1|N1].
  all: first
    [ (assert (Hc : al_cells (sp - 164) (sp - 168) (sp - 160) x) by (unfold al_cells; lia);
       apply (proj2 (Omem x Hx2 ltac:(unfold scratch_k; rewrite Hsp1; lia)));
       unfold al_cells in Hc; destruct Hc as [Hc|[Hc|Hc]];
       [ replace x with (sp - 164 + (x - (sp - 164))) by lia; apply Ww; lia
       | replace x with (sp - 168 + (x - (sp - 168))) by lia; apply Wh; lia
       | replace x with (sp - 160 + (x - (sp - 160))) by lia; apply Wa; lia ])
    | (apply (proj2 (T21 x Hx2 ltac:(unfold scratch_k; rewrite Hsp1; lia) ltac:(unfold al_cells; lia))); apply W2stk; lia)
    | (apply (proj2 (T21 x Hx2 ltac:(unfold scratch_k; rewrite Hsp1; lia) ltac:(unfold al_cells; lia)));
       apply (proj2 (mb_eq mem mem1 x (F1 x Hx2 ltac:(lia)))); apply Hstkw; lia) ].
- pose proof HF3 as (_ & _ & _ & _ & Hfrm3 & _). exact Hfrm3.
- intros r. pose proof (ridx_lt32 r) as Hr. pose proof HF3 as (Hfr3 & _).
  rewrite (Hfr3 r). change (ss_fregs (sx_ss (bx_e Lcont))) with (ss_fregs (bss Lcont)).
  replace (ss_fregs (bss Lcont)) with frs by (vm_compute; reflexivity).
  rewrite frs_get, denot_off0, EA3 by lia. unfold E2, env_ga. cbn [ew].
  destruct (Nat.leb 20 (100 + ridx r) && Nat.ltb (100 + ridx r) 52) eqn:Y1; [apply andb_prop in Y1 as [_ Y1]; apply Nat.ltb_lt in Y1; lia|].
  destruct (Nat.leb 61 (100 + ridx r) && Nat.ltb (100 + ridx r) 69) eqn:Y2; [apply andb_prop in Y2 as [_ Y2]; apply Nat.ltb_lt in Y2; lia|].
  destruct (Nat.leb 70 (100 + ridx r) && Nat.ltb (100 + ridx r) 74) eqn:Y3; [apply andb_prop in Y3 as [_ Y3]; apply Nat.ltb_lt in Y3; lia|].
  replace (Nat.leb 100 (100 + ridx r) && Nat.ltb (100 + ridx r) 132) with true
    by (symmetry; apply andb_true_intro; split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia).
  replace (100 + ridx r - 100)%nat with (ridx r) by lia. rewrite ridx_bv, (Hfx2 r).
  change (reg_get (ms_fregs ms1) r = reg_get (@fp_regs fx) r).
  rewrite (Hfr1 r). change (ss_fregs (sx_ss (bx_e Lal))) with (ss_fregs (bss Lal)).
  replace (ss_fregs (bss Lal)) with frs by (vm_compute; reflexivity).
  rewrite frs_get, denot_off0, EA by lia. unfold E0. rewrite (h_ew_fp regs fp_regs _ (ridx r) Hr), ridx_bv. reflexivity.
Qed.
End c.
End NativeWorldImage.
