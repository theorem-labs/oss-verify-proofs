(* Experiment 15: av_buffer_alloc (av_buffer_create inlined) as an FnForm2 contract. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0k.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0g YO0q.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require YN0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlProof AlPre AlGlue PostK PmPre PmGlue AlBig4 Mset0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Refuse.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvPreAll AvGlueAll AvmzRun AvmzRun2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import PmBridge AvBridgeAll Avmz AllocFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import AbSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import BaRun.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Import ListNotations.
Open Scope Z_scope.



Definition BA_STACK : Z := AVZ_STACK + 48.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation nat_to_reg := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.nat_to_reg (only parsing).
Section d. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis AVH : s_holds API S_av_malloc_all AV_ENTRY.
Hypothesis AZH : s_holds API S_av_mallocz AVZ_ENTRY.

(* the constants the allocation wrappers read are plain image data *)
Definition acells (a : Z) : Prop := MAXA <= a < MAXA + 8 \/ REPL <= a < REPL + 4 \/ FREEP <= a < FREEP + 8.
Lemma plain_cells : forall a, acells a -> plain a.
Proof.
intros a Ha. unfold acells, MAXA, REPL, FREEP in Ha.
let v := eval vm_compute in (errno_addr B) in assert (EV : errno_addr B = v) by (vm_compute; reflexivity).
split; [apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img; unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1; lia|].
split; [unfold ctxX, CTX_SIZE; cbn; unfold YH03.src0_D_malloc_context; lia|].
split; [|rewrite EV; lia].
unfold static_owned. cbn.
unfold YH03.src0_D_malloc_lock, YH03.src0_D_libc, YH03.src0_D_got_stack_chk_guard, YH03.src0_D_stack_chk_guard, YH03.src0_D_debruijn32, YH03.src0_D_size_classes,
  YH03.src0_D_small_cnt_tab, YH03.src0_D_med_cnt_tab, YH03.src0_D_vmlock. lia.
Qed.
Definition consts (m : word -> option byte) (fv : Z) : Prop :=
  word_mem zsegs m MAXA MAXV /\ (forall i, 0 <= i < 4 -> mbyte zsegs m (REPL + i) = Some (Z_to_bv 8 0)) /\ word_mem zsegs m FREEP fv.
Lemma consts_keep : forall m m' fv, (forall x, plain x -> eqv m m' x) -> consts m fv -> consts m' fv.
Proof.
intros m m' fv H (C1 & C2 & C3). split; [|split].
- apply (wm_eqv m); [|exact C1]. intros x Hx. apply H, plain_cells. unfold acells. lia.
- intros i Hi. rewrite (proj1 (H (REPL + i) (plain_cells (REPL + i) ltac:(unfold acells; lia)))). exact (C2 i Hi).
- apply (wm_eqv m); [|exact C3]. intros x Hx. apply H, plain_cells. unfold acells. lia.
Qed.

Definition buf_post (z : bool) (h : hstate) (n : Z) (b : rbound) (h' : hstate) (r : Z) : Prop :=
  exists (pr pb pd : sptr),
    keeps_blocks h h' /\ hframe_nl (fun _ => False) ctxX h h' /\
    st_init_done (h_A h') = true /\ res_ok (h_A h') (rb3 b n) /\
    length (user_blocks (h_A h')) = (length (user_blocks (h_A h)) + 3)%nat /\
    (forall p m, In (p, m) (user_blocks (h_A h')) -> In (p, m) (user_blocks (h_A h)) \/ (p, m) = (pr, 24) \/ (p, m) = (pb, 48) \/ (p, m) = (pd, n)) /\
    In (pr, 24) (user_blocks (h_A h')) /\ ~ In (pr, 24) (user_blocks (h_A h)) /\
    In (pb, 48) (user_blocks (h_A h')) /\ ~ In (pb, 48) (user_blocks (h_A h)) /\
    In (pd, n) (user_blocks (h_A h')) /\ ~ In (pd, n) (user_blocks (h_A h)) /\
    (pd, n) <> (pr, 24) /\ (pd, n) <> (pb, 48) /\
    r = ptr_addr (h_L h') pr /\
    h8 h' r (ptr_addr (h_L h') pb) /\ h8 h' (r + 8) (ptr_addr (h_L h') pd) /\ h8 h' (r + 16) n /\
    h8 h' (ptr_addr (h_L h') pb) (ptr_addr (h_L h') pd) /\ h8 h' (ptr_addr (h_L h') pb + 8) n /\
    (z = true -> hzero h' (ptr_addr (h_L h') pd) n) /\
    OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mchain (h_A h) [(pd, n); (pb, 48); (pr, 24)] (h_A h').
Definition buf_pre (h : hstate) (n : Z) (b : rbound) : Prop :=
  1 <= n <= MAXV /\ (exists fv, 0 <= fv < 2 ^ 64 /\ consts (h_mem h) fv) /\
  res_ok (h_A h) b /\ room b n /\ room (rb_malloc b n) 48 /\ room (rb_malloc (rb_malloc b n) 48) 24.
Definition S_buffer_alloc3 : scontract (Z * rbound) :=
  SC BA_STACK (fun a => let '(n, _) := a in [n]) (fun _ _ _ => False)
     (fun h a => let '(n, b) := a in buf_pre h n b)
     (fun h a h' r => let '(n, b) := a in buf_post false h n b h' r)
     s_noexit.

Lemma arg1 : forall (regs : bvmap 5 word) v, getr regs 10 = Z_to_bv 64 v -> arg_regs regs [v].
Proof.
intros regs v H i w Hi Hlt. destruct i as [|i]; cbn [nth_error] in Hi; [|destruct i; discriminate]. injection Hi as <-.
replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity). exact H.
Qed.
Lemma ret_lit : forall v, 0 <= v < 2 ^ 32 -> v mod 2 = 0 -> True. Proof. auto. Qed.

Theorem av_buffer_alloc_holds : s_holds API S_buffer_alloc3 BA_ENTRY.
Proof.
intros [fx L A regs mem md] [n b] ((Hfrm & Harg & Hcp) & _ & (Hn & (fv & Hfv & HC0) & HR & HRm1 & HRm2 & HRm3)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_buffer_alloc3] in *.
assert (H10 : getr regs 10 = Z_to_bv 64 n).
{ specialize (Harg 0%nat n eq_refl ltac:(lia)). replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) in Harg by (apply bv_eq; reflexivity). exact Harg. }
pose proof Hcp as (HMR0 & HWF0 & Hbd0 & Hret & Hal & Hceil & Hsp63 & Hstk & Htp & Herr & Hauxv).
destruct (mr_model B MR LAWS _ _ _ _ HMR0) as (Hh & Hlz & Hmat).
pose proof YM05.alloc_ceiling_val as ACV. pose proof (@errno_low native_image_ctx) as EL. pose proof (@libc_low native_image_ctx) as LL.
unfold BA_STACK, AVZ_STACK, PM_STACK, CALLOC_STACK, ALLOC_STACK in Hceil, Hstk.
assert (HSP0 : 0 <= spZ regs) by (unfold spZ; apply bv_unsigned_in_range).
assert (Hn10 : bv_unsigned (getr regs 10) = n) by (rewrite H10; apply U64g; unfold MAXV in Hn; lia).
assert (Hv0 : 0 <= 0 < 2 ^ 64 /\ 0 <= 0 < 2 ^ 64 /\ 0 <= 0 < 2 ^ 64 /\ 0 <= 0 < 2 ^ 64 /\ 0 <= 0 < 2 ^ 64) by lia.
assert (Hvf : 0 <= 0 < 2 ^ 64 /\ 0 <= 0 < 2 ^ 64 /\ 0 <= 0 < 2 ^ 64 /\ 0 <= 0 < 2 ^ 64 /\ 0 <= fv < 2 ^ 64) by lia.
set (sp := spZ regs) in *.
assert (STK : AV_STACK = 8192 + 32 + 16 + 48 /\ AVZ_STACK = 8192 + 32 + 16 + 48) by (split; reflexivity). destruct STK as [STKa STKz].
unfold f_entry, f_at. cbn [s_fx s_regs s_mem s_md].
(* ===== (1) entry to av_malloc(n) ===== *)
eapply SR_bind.
{ apply (@b1_SR native_image_ctx fx regs mem md 0 0 0 0 0 Hv0 Hh Hlz).
  - split; [exact Hal | fold sp; lia].
  - intros a Ha. apply Hstk. fold sp in Ha |- *. lia. }
intros c' (regs1 & mem1 & -> & R1 & R2 & R8 & R10 & RC & Fm & Wm & B8 & B16 & B24 & B32 & B40).
fold sp in R2, Fm, Wm, B8, B16, B24, B32, B40.
rewrite xa_lo in B16, B24, B32, B40 by lia.
assert (SP1 : spZ regs1 = sp - 48) by (unfold spZ at 1; rewrite R2; apply U64g; lia).
assert (Fm' : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 48 <= a < sp) -> eqv mem mem1 a).
{ intros a Ha Hn'. apply eqv_w. apply Fm. rewrite U64g by lia. exact Hn'. }
assert (MR1 : MR L A mem1 md).
{ apply (MR_after API AX L A mem mem1 md (fun x => sp - 48 <= x < sp) HMR0); [intros x; lia | exact Fm | |].
  - intros x Hx. apply (high_not_owned API L A mem md x HMR0). lia.
  - intros x Hx Hl. lia. }
assert (C1 : forall x, plain x -> eqv mem mem1 x).
{ intros x Hx. pose proof (img_rng x (proj1 Hx)). apply Fm'; lia. }
assert (PRE1 : call_pre_k B MR AV_STACK L A regs1 mem1 md).
{ unfold call_pre_k. split; [exact MR1|]. split; [exact HWF0|]. split; [exact Hbd0|].
  split; [rewrite R1; unfold Hoare.ret_ok; apply bv_eq; vm_compute; reflexivity|].
  rewrite SP1, STKa. split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity|].
  split; [lia|]. split; [lia|].
  split.
  { intros a Ha. destruct (Z_lt_dec a (sp - 48)) as [Hlt|Hge].
    - apply (proj2 (Fm' a ltac:(lia) ltac:(lia))). apply Hstk. lia.
    - apply Wm. lia. }
  split; [exact (eq_trans (RC 4%nat ltac:(cbn; tauto)) Htp)|].
  split.
  { intros a Ha. apply (proj2 (Fm' a ltac:(lia) ltac:(lia))). apply Herr. exact Ha. }
  intros Hid. apply (auxv_pre_mono B (ly_sec L) sp); [lia|].
  apply (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.auxv_pre_ext native_image_ctx (ly_sec L) sp mem); [| | exact (Hauxv Hid)].
  - intros x Hx. apply Fm'; lia.
  - intros x Hx. apply Fm'; lia. }
destruct (consts_keep _ _ _ C1 HC0) as (Cm1 & Cr1 & Cf1).
replace (Z_to_bv 64 AVE) with (Z_to_bv 64 AV_ENTRY) by reflexivity.
eapply (alloc_site API AX S_av_malloc_all AV_ENTRY (n, b) false n b _ fx L A md regs1 mem1 AVH PRE1 Hfrm).
{ apply arg1. rewrite R10. exact H10. }
{ intros h h' x Hx. exact Hx. }
{ cbn [sc_pre S_av_malloc_all h_mem h_A]. split; [lia|]. split; [exact Cm1|]. split; [exact Cr1|]. split; [exact HR | exact HRm1]. }
{ cbn [sc_fp sc_stk S_av_malloc_all]. intros x Hx. destruct (plain_cells x ltac:(unfold acells; unfold av_cells in Hx; lia)) as (Hi & _ & _ & He).
  pose proof (img_rng x Hi). intros [Hs|Hs]; [rewrite SP1, STKa in Hs; lia | exact (He Hs)]. }
{ intros h' r Hr. cbv beta iota delta [sc_ret S_av_malloc_all] in Hr. destruct Hr as (p & l1 & l2 & E1 & E2 & H3 & H4 & H5 & H6 & _ & H8m).
  exists p, l1, l2. split; [exact E1|]. split; [exact E2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [intros D; discriminate | exact H8m]. }
{ lia. }
{ cbn [sc_stk S_av_malloc_all]. rewrite STKa. lia. }
intros fx2 L2 A2 regs2 mem2 md2 pd l1 l2 Hfrm2 Hfx2 PRS2 HMR2 HWF2 Hbd2 Hini2 _ Hvm2 E1 E2 Had2 G10_2 Rd1 Rd2 HR2 Hscr2 Khi2 Kpl2 Kbl2 _ Ms2.
cbn [sc_stk S_av_malloc_all] in Hscr2.
set (pdv := ptr_addr L2 pd) in *.
rewrite R1.
(* ---- shared arithmetic of the three call sites ---- *)
assert (SCR : forall stk (rg : bvmap 5 word) x, stk = 8288 -> spZ rg = sp - 48 ->
  (scratch_k B stk rg x <-> ((sp - 8336 <= x < sp - 48) \/ (errno_addr B <= x < errno_addr B + 4)))).
{ intros stk rg x -> Hs. unfold scratch_k. rewrite Hs. split; intros [H|H]; [left; lia | right; exact H | left; lia | right; exact H]. }
set (good := fun a : Z => (alloc_ceiling <= a < 2 ^ 64 /\ ~ (sp - 8336 <= a < sp)) \/ plain a).
assert (good_rng : forall a, good a -> 0 <= a < 2 ^ 64 /\ ~ (sp - 8336 <= a < sp) /\ ~ (errno_addr B <= a < errno_addr B + 4)).
{ intros a [Ha|(Hi & _ & _ & He)]; [lia|]. pose proof (img_rng a Hi). split; [lia|]. split; [lia | exact He]. }
assert (good_nb : forall L' A' m' md' p' n', MR L' A' m' md' -> In (p', n') (user_blocks A') -> forall a, good a ->
  ~ (ptr_addr L' p' <= a < ptr_addr L' p' + n')).
{ intros L' A' m' md' p' n' HM Hin a Hg Hr. pose proof (mr_blocks_range B MR LAWS L' A' m' md' p' n' HM Hin) as [Q1 Q2].
  destruct Hg as [Ha|(Hi & _)]; [lia|].
  apply (ax_blocks_img AX L' A' m' md' p' n' (a - ptr_addr L' p') HM Hin ltac:(lia)). replace (ptr_addr L' p' + (a - ptr_addr L' p')) with a by lia. exact Hi. }
assert (callK : forall stk (rg : bvmap 5 word) (m m' : word -> option byte), stk = 8288 -> spZ rg = sp - 48 ->
  (forall x, alloc_ceiling <= x < 2 ^ 64 -> ~ scratch_k B stk rg x -> eqv m m' x) -> (forall x, plain x -> eqv m m' x) ->
  (forall a, good a -> eqv m m' a) /\ (forall x, sp - 48 <= x < sp -> eqv m m' x)).
{ intros stk rg m m' Hs Hsp Kh Kp. split.
  - intros a [Ha|Hp]; [|exact (Kp a Hp)]. apply Kh; [lia|]. rewrite (SCR stk rg a Hs Hsp). lia.
  - intros x Hx. apply Kh; [lia|]. rewrite (SCR stk rg x Hs Hsp). lia. }
assert (G1 : forall a, good a -> eqv mem mem1 a) by (intros a Hg; destruct (good_rng a Hg) as (Q1 & Q2 & _); apply Fm'; lia).
assert (O1 : forall q k i, In (q, k) (user_blocks A) -> 0 <= i < k -> mbyte zsegs mem1 (ptr_addr L q + i) = mbyte zsegs mem (ptr_addr L q + i)).
{ intros q k i Hq Hi. pose proof (mr_blocks_range B MR LAWS L A mem md q k HMR0 Hq) as [Q1 Q2]. apply Fm'; lia. }
assert (RC1 : forall i, In i rest17 -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)) by (intros i Hi; exact (RC i (rest17_rest i Hi))).
(* ===== state after av_malloc: (L2, A2, regs2, mem2, md2), data block pd ===== *)
destruct (mr_model B MR LAWS _ _ _ _ HMR2) as (Hh2 & Hlz2 & _).
destruct (callK AV_STACK regs1 mem1 mem2 ltac:(lia) SP1 Khi2 Kpl2) as [Kg2 Kf2].
assert (G2 : forall a, good a -> eqv mem mem2 a) by (intros a Hg; exact (eqv_trans _ _ _ _ (G1 a Hg) (Kg2 a Hg))).
assert (O2 : forall q k i, In (q, k) (user_blocks A) -> 0 <= i < k -> mbyte zsegs mem2 (ptr_addr L q + i) = mbyte zsegs mem (ptr_addr L q + i))
  by (intros q k i Hq Hi; rewrite (Kbl2 q k i Hq Hi); exact (O1 q k i Hq Hi)).
assert (In2 := split_in _ _ _ _ _ E1 E2).
assert (Ipd2 : In (pd, n) (user_blocks A2)) by (apply In2; left; reflexivity).
assert (Npd : ~ In (pd, n) (user_blocks A)) by exact (split_fresh API L2 A2 mem2 md2 A l1 l2 pd n HMR2 E1 E2 ltac:(lia)).
assert (RC2 : forall i, In i rest17 -> getr regs2 (nat_to_reg i) = getr regs (nat_to_reg i))
  by (intros i Hi; rewrite (pres_rest regs1 regs2 PRS2 i (rest17_rest i Hi)); exact (RC1 i Hi)).
assert (G2_2 : getr regs2 2 = getr regs1 2) by (apply (prs_lit regs1 regs2 2 _ PRS2); [unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (G8_2 : getr regs2 8 = Z_to_bv 64 n) by (rewrite (prs_lit regs1 regs2 8 _ PRS2), R8; [exact H10 | unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (SP2 : spZ regs2 = sp - 48) by (unfold spZ at 1; rewrite G2_2; exact SP1).
assert (Hsp2 : spZ regs2 mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs2 < 2 ^ 63)
  by (rewrite SP2; split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity | lia]).
assert (PV2 : pv regs2 = pdv) by (unfold pv; rewrite G10_2; apply U64g; lia).
(* ===== (2) to av_mallocz(48) ===== *)
eapply SR_bind.
{ apply (@b2_SR native_image_ctx fx2 regs2 mem2 md2 0 0 0 0 0 Hv0 Hh2 Hlz2 Hsp2).
  - rewrite PV2. lia.
  - rewrite SP2. intros a Ha. apply (proj2 (Kf2 a ltac:(lia))). apply Wm. lia. }
intros c' (regs3 & mem3 & -> & T1 & T2 & T8 & T10 & T18 & TC & Fm3 & Wm3). rewrite SP2 in Fm3, Wm3.
assert (SP3 : spZ regs3 = sp - 48) by (unfold spZ at 1; rewrite T2; exact SP2).
assert (E23 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 40 <= a < sp - 32) -> eqv mem2 mem3 a).
{ intros a Ha Hn'. apply eqv_w. apply Fm3. rewrite U64g by lia. lia. }
assert (MR3 : MR L2 A2 mem3 md2).
{ apply (MR_after API AX L2 A2 mem2 mem3 md2 (fun x => sp - 40 <= x < sp - 32) HMR2); [intros x; lia | | |].
  - intros x Hx. apply Fm3. lia.
  - intros x Hx. apply (high_not_owned API L2 A2 mem2 md2 x HMR2). lia.
  - intros x Hx Hl. lia. }
assert (G3 : forall a, good a -> eqv mem mem3 a).
{ intros a Hg. destruct (good_rng a Hg) as (Q1 & Q2 & _). exact (eqv_trans _ _ _ _ (G2 a Hg) (E23 a Q1 ltac:(lia))). }
assert (O3 : forall q k i, In (q, k) (user_blocks A) -> 0 <= i < k -> mbyte zsegs mem3 (ptr_addr L q + i) = mbyte zsegs mem (ptr_addr L q + i)).
{ intros q k i Hq Hi. pose proof (mr_blocks_range B MR LAWS L A mem md q k HMR0 Hq) as [Q1 Q2].
  rewrite (proj1 (E23 (ptr_addr L q + i) ltac:(lia) ltac:(lia))). exact (O2 q k i Hq Hi). }
assert (F3c : forall x, sp - 48 <= x < sp -> ~ (sp - 40 <= x < sp - 32) -> eqv mem1 mem3 x)
  by (intros x Hx Hn'; exact (eqv_trans _ _ _ _ (Kf2 x Hx) (E23 x ltac:(lia) Hn'))).
assert (RC3 : forall i, In i rest17 -> getr regs3 (nat_to_reg i) = getr regs (nat_to_reg i)) by (intros i Hi; rewrite (TC i Hi); exact (RC2 i Hi)).
assert (PRE3 : call_pre_k B MR AVZ_STACK L2 A2 regs3 mem3 md2).
{ apply (next_pre API AVZ_STACK L2 A2 regs3 mem3 md2 MR3 HWF2 Hbd2 Hini2).
  - rewrite T1. unfold Hoare.ret_ok. apply bv_eq. vm_compute. reflexivity.
  - rewrite SP3. rewrite <- Zminus_mod_idemp_l, Hal. reflexivity.
  - rewrite SP3, STKz. lia. - rewrite SP3. lia.
  - intros a Ha. apply (SCR AVZ_STACK regs3 a ltac:(lia) SP3) in Ha.
    assert (Ha0 : 0 <= a < 2 ^ 64) by lia.
    apply (proj2 (E23 a Ha0 ltac:(lia))). apply Hscr2. apply (SCR AV_STACK regs1 a ltac:(lia) SP1). exact Ha.
  - exact (eq_trans (RC3 4%nat ltac:(cbn; tauto)) Htp). }
destruct (consts_keep _ _ _ (fun x Hx => G3 x (or_intror Hx)) HC0) as (Cm3 & Cr3 & Cf3).
eapply (alloc_site API AX S_av_mallocz AVZ_ENTRY (48, rb_malloc b n) true 48 (rb_malloc b n) _ fx2 L2 A2 md2 regs3 mem3 AZH PRE3 Hfrm2).
{ apply arg1. exact T10. }
{ intros h h' x Hx. exact Hx. }
{ cbn [sc_pre S_av_mallocz h_mem h_A]. split; [unfold MAXV; lia|]. split; [exact Cm3|]. split; [exact Cr3|]. split; [exact HR2 | exact HRm2]. }
{ cbn [sc_fp sc_stk S_av_mallocz]. intros x Hx. destruct (plain_cells x ltac:(unfold acells; unfold av_cells in Hx; lia)) as (Hi & _ & _ & He).
  pose proof (img_rng x Hi). intros Hs. apply (SCR AVZ_STACK regs3 x ltac:(lia) SP3) in Hs. destruct Hs as [Hs|Hs]; [lia | exact (He Hs)]. }
{ intros h' r Hr. cbv beta iota delta [sc_ret S_av_mallocz] in Hr. destruct Hr as (p & la & lb & Ea & Eb & H3 & H4 & H5 & H6 & H7 & H8m).
  exists p, la, lb. split; [exact Ea|]. split; [exact Eb|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [intros _; exact H7 | exact H8m]. }
{ lia. }
{ cbn [sc_stk S_av_mallocz]. rewrite STKz. lia. }
intros fx4 L4 A4 regs4 mem4 md4 pb l3 l4 Hfrm4 Hfx4 PRS4 HMR4 HWF4 Hbd4 Hini4 _ Hvm4 E3 E4 Had4 G10_4 Rb1 Rb2 HR4 Hscr4 Khi4 Kpl4 Kbl4 _ Ms4.
cbn [sc_stk S_av_mallocz] in Hscr4, Khi4.
set (pbv := ptr_addr L4 pb) in *. rewrite T1.
(* ===== state after av_mallocz(48): (L4, A4, regs4, mem4, md4), AVBuffer block pb ===== *)
destruct (mr_model B MR LAWS _ _ _ _ HMR4) as (Hh4 & Hlz4 & _).
destruct (callK AVZ_STACK regs3 mem3 mem4 ltac:(lia) SP3 Khi4 Kpl4) as [Kg4 Kf4].
assert (G4 : forall a, good a -> eqv mem mem4 a) by (intros a Hg; exact (eqv_trans _ _ _ _ (G3 a Hg) (Kg4 a Hg))).
assert (In4 := split_in _ _ _ _ _ E3 E4).
assert (Ipb4 : In (pb, 48) (user_blocks A4)) by (apply In4; left; reflexivity).
assert (Npb2 : ~ In (pb, 48) (user_blocks A2)) by exact (split_fresh API L4 A4 mem4 md4 A2 l3 l4 pb 48 HMR4 E3 E4 ltac:(lia)).
assert (Sub2 : forall y, In y (user_blocks A) -> In y (user_blocks A2)) by (intros y Hy; apply In2; right; exact Hy).
assert (Sub4 : forall y, In y (user_blocks A2) -> In y (user_blocks A4)) by (intros y Hy; apply In4; right; exact Hy).
assert (Ad4 : forall q k, In (q, k) (user_blocks A) -> ptr_addr L4 q = ptr_addr L q)
  by (intros q k Hq; rewrite (Had4 q k (Sub2 _ Hq)); exact (Had2 q k Hq)).
assert (O4 : forall q k i, In (q, k) (user_blocks A) -> 0 <= i < k -> mbyte zsegs mem4 (ptr_addr L q + i) = mbyte zsegs mem (ptr_addr L q + i)).
{ intros q k i Hq Hi. rewrite <- (Had2 q k Hq) at 1. rewrite (Kbl4 q k i (Sub2 _ Hq) Hi). rewrite (Had2 q k Hq). exact (O3 q k i Hq Hi). }
assert (F4c : forall x, sp - 48 <= x < sp -> ~ (sp - 40 <= x < sp - 32) -> eqv mem1 mem4 x)
  by (intros x Hx Hn'; exact (eqv_trans _ _ _ _ (F3c x Hx Hn') (Kf4 x Hx))).
assert (Ws4 : forall x, sp - 40 <= x < sp - 32 -> writable_at zsegs mem4 x) by (intros x Hx; apply (proj2 (Kf4 x ltac:(lia))); apply Wm3; lia).
assert (RC4 : forall i, In i rest17 -> getr regs4 (nat_to_reg i) = getr regs (nat_to_reg i))
  by (intros i Hi; rewrite (pres_rest regs3 regs4 PRS4 i (rest17_rest i Hi)); exact (RC3 i Hi)).
assert (G2_4 : getr regs4 2 = getr regs3 2) by (apply (prs_lit regs3 regs4 2 _ PRS4); [unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (G8_4 : getr regs4 8 = Z_to_bv 64 n) by (rewrite (prs_lit regs3 regs4 8 _ PRS4), T8; [exact G8_2 | unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (G18_4 : getr regs4 18 = Z_to_bv 64 pdv) by (rewrite (prs_lit regs3 regs4 18 _ PRS4), T18; [exact G10_2 | unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (SP4 : spZ regs4 = sp - 48) by (unfold spZ at 1; rewrite G2_4; exact SP3).
assert (PV4 : pv regs4 = pbv) by (unfold pv; rewrite G10_4; apply U64g; lia).
assert (NI4 : forall i, 0 <= i < 48 -> ~ (AX_page_ro <= pbv + i < AX_page_end)).
{ intros i Hi Hr. apply (ax_blocks_img AX L4 A4 mem4 md4 pb 48 i HMR4 Ipb4 Hi). apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img. exact Hr. }
destruct (consts_keep _ _ _ (fun x Hx => G4 x (or_intror Hx)) HC0) as (Cm4 & Cr4 & Cf4).
(* ===== (3) the AVBuffer fields, to av_mallocz(24) ===== *)
eapply SR_bind.
{ apply (@b3_SR native_image_ctx fx4 regs4 mem4 md4 0 0 0 0 fv Hvf Hh4 Hlz4).
  - rewrite PV4. lia.
  - rewrite PV4. intros a Ha. replace a with (pbv + (a - pbv)) by lia. exact (user_writable API L4 A4 mem4 md4 pb 48 (a - pbv) HMR4 Ipb4 ltac:(lia)).
  - exact Cf4.
  - rewrite PV4. pose proof (NI4 0 ltac:(lia)). pose proof (NI4 47 ltac:(lia)). unfold FREEP. lia. }
intros c' (regs5 & mem5 & -> & U1 & U2 & U8 & U9 & U10 & U18 & UC & Fm5 & Wm5 & Bb0 & Bb8). rewrite PV4 in Fm5, Wm5, Bb0, Bb8.
rewrite xa_lo in Bb0, Bb8 by lia.
rewrite (val_of regs4 (nat_to_reg 18) pdv G18_4 ltac:(lia)) in Bb0. rewrite (val_of regs4 (nat_to_reg 8) n G8_4 ltac:(unfold MAXV in Hn; lia)) in Bb8.
assert (SP5 : spZ regs5 = sp - 48) by (unfold spZ at 1; rewrite U2; exact SP4).
assert (E45 : forall a, 0 <= a < 2 ^ 64 -> ~ (pbv <= a < pbv + 48) -> eqv mem4 mem5 a).
{ intros a Ha Hn'. apply eqv_w. apply Fm5. rewrite U64g by lia. exact Hn'. }
assert (MR5 : MR L4 A4 mem5 md4).
{ apply (MR_after API AX L4 A4 mem4 mem5 md4 (fun x => pbv <= x < pbv + 48) HMR4); [intros x; lia | exact Fm5 | |].
  - intros x Hx. destruct (mr_blocks B MR LAWS L4 A4 mem4 md4 pb 48 (x - pbv) HMR4 Ipb4 ltac:(lia)) as (_ & _ & _ & Hno). fold pbv in Hno.
    replace (pbv + (x - pbv)) with x in Hno by lia. exact Hno.
  - intros x Hx _. apply Wm5. exact Hx. }
assert (G5 : forall a, good a -> eqv mem mem5 a).
{ intros a Hg. destruct (good_rng a Hg) as (Q1 & _). exact (eqv_trans _ _ _ _ (G4 a Hg) (E45 a Q1 (good_nb L4 A4 mem4 md4 pb 48 HMR4 Ipb4 a Hg))). }
assert (O5 : forall q k i, In (q, k) (user_blocks A) -> 0 <= i < k -> mbyte zsegs mem5 (ptr_addr L q + i) = mbyte zsegs mem (ptr_addr L q + i)).
{ intros q k i Hq Hi. pose proof (mr_blocks_range B MR LAWS L A mem md q k HMR0 Hq) as [Q1 Q2].
  assert (Dj : ptr_addr L4 pb + 48 <= ptr_addr L4 q \/ ptr_addr L4 q + k <= ptr_addr L4 pb)
    by (apply (new_disj API L4 A4 mem4 md4 l3 l4 pb 48 q k HMR4 E3); rewrite <- E4; exact (Sub2 _ Hq)).
  rewrite (Ad4 q k Hq) in Dj. fold pbv in Dj.
  rewrite (proj1 (E45 (ptr_addr L q + i) ltac:(lia) ltac:(lia))). exact (O4 q k i Hq Hi). }
assert (F5c : forall x, sp - 48 <= x < sp -> ~ (sp - 40 <= x < sp - 32) -> eqv mem1 mem5 x)
  by (intros x Hx Hn'; exact (eqv_trans _ _ _ _ (F4c x Hx Hn') (E45 x ltac:(lia) ltac:(lia)))).
assert (Ws5 : forall x, sp - 40 <= x < sp - 32 -> writable_at zsegs mem5 x) by (intros x Hx; apply (proj2 (E45 x ltac:(lia) ltac:(lia))); exact (Ws4 x Hx)).
assert (RC5 : forall i, In i rest17 -> getr regs5 (nat_to_reg i) = getr regs (nat_to_reg i)) by (intros i Hi; rewrite (UC i Hi); exact (RC4 i Hi)).
assert (PRE5 : call_pre_k B MR AVZ_STACK L4 A4 regs5 mem5 md4).
{ apply (next_pre API AVZ_STACK L4 A4 regs5 mem5 md4 MR5 HWF4 Hbd4 Hini4).
  - rewrite U1. unfold Hoare.ret_ok. apply bv_eq. vm_compute. reflexivity.
  - rewrite SP5. rewrite <- Zminus_mod_idemp_l, Hal. reflexivity.
  - rewrite SP5, STKz. lia. - rewrite SP5. lia.
  - intros a Ha. pose proof Ha as Ha'. apply (SCR AVZ_STACK regs5 a ltac:(lia) SP5) in Ha'.
    assert (Ha0 : 0 <= a < 2 ^ 64) by lia.
    assert (Nb : ~ (pbv <= a < pbv + 48)).
    { intros Hr. destruct Ha' as [Hs|Hs]; [lia|]. exact (errno_blk API AX L4 A4 mem4 md4 pb 48 (a - pbv) HMR4 Ipb4 ltac:(lia) ltac:(fold pbv; lia)). }
    apply (proj2 (E45 a Ha0 Nb)). apply Hscr4. apply (SCR AVZ_STACK regs3 a ltac:(lia) SP3). exact Ha'.
  - exact (eq_trans (RC5 4%nat ltac:(cbn; tauto)) Htp). }
destruct (consts_keep _ _ _ (fun x Hx => G5 x (or_intror Hx)) HC0) as (Cm5 & Cr5 & Cf5).
eapply (alloc_site API AX S_av_mallocz AVZ_ENTRY (24, rb_malloc (rb_malloc b n) 48) true 24 (rb_malloc (rb_malloc b n) 48) _ fx4 L4 A4 md4 regs5 mem5 AZH PRE5 Hfrm4).
{ apply arg1. exact U10. }
{ intros h h' x Hx. exact Hx. }
{ cbn [sc_pre S_av_mallocz h_mem h_A]. split; [unfold MAXV; lia|]. split; [exact Cm5|]. split; [exact Cr5|]. split; [exact HR4 | exact HRm3]. }
{ cbn [sc_fp sc_stk S_av_mallocz]. intros x Hx. destruct (plain_cells x ltac:(unfold acells; unfold av_cells in Hx; lia)) as (Hi & _ & _ & He).
  pose proof (img_rng x Hi). intros Hs. apply (SCR AVZ_STACK regs5 x ltac:(lia) SP5) in Hs. destruct Hs as [Hs|Hs]; [lia | exact (He Hs)]. }
{ intros h' r Hr. cbv beta iota delta [sc_ret S_av_mallocz] in Hr. destruct Hr as (p & la & lb & Ea & Eb & H3 & H4 & H5 & H6 & H7 & H8m).
  exists p, la, lb. split; [exact Ea|]. split; [exact Eb|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [intros _; exact H7 | exact H8m]. }
{ lia. }
{ cbn [sc_stk S_av_mallocz]. rewrite STKz. lia. }
intros fx6 L6 A6 regs6 mem6 md6 pr l5 l6 Hfrm6 Hfx6 PRS6 HMR6 HWF6 Hbd6 Hini6 _ Hvm6 E5 E6 Had6 G10_6 Rr1 Rr2 HR6 Hscr6 Khi6 Kpl6 Kbl6 _ Ms6.
cbn [sc_stk S_av_mallocz] in Hscr6, Khi6.
set (prv := ptr_addr L6 pr) in *. rewrite U1.
(* ===== state after av_mallocz(24): (L6, A6, regs6, mem6, md6), AVBufferRef block pr ===== *)
destruct (mr_model B MR LAWS _ _ _ _ HMR6) as (Hh6 & Hlz6 & _).
destruct (callK AVZ_STACK regs5 mem5 mem6 ltac:(lia) SP5 Khi6 Kpl6) as [Kg6 Kf6].
assert (G6 : forall a, good a -> eqv mem mem6 a) by (intros a Hg; exact (eqv_trans _ _ _ _ (G5 a Hg) (Kg6 a Hg))).
assert (In6 := split_in _ _ _ _ _ E5 E6).
assert (Ipr6 : In (pr, 24) (user_blocks A6)) by (apply In6; left; reflexivity).
assert (Npr4 : ~ In (pr, 24) (user_blocks A4)) by exact (split_fresh API L6 A6 mem6 md6 A4 l5 l6 pr 24 HMR6 E5 E6 ltac:(lia)).
assert (Sub6 : forall y, In y (user_blocks A4) -> In y (user_blocks A6)) by (intros y Hy; apply In6; right; exact Hy).
assert (Ad6 : forall q k, In (q, k) (user_blocks A) -> ptr_addr L6 q = ptr_addr L q)
  by (intros q k Hq; rewrite (Had6 q k (Sub4 _ (Sub2 _ Hq))); exact (Ad4 q k Hq)).
assert (Apb : ptr_addr L6 pb = pbv) by exact (Had6 pb 48 Ipb4).
assert (Apd : ptr_addr L6 pd = pdv) by (rewrite (Had6 pd n (Sub4 _ Ipd2)); exact (Had4 pd n Ipd2)).
assert (O6 : forall q k i, In (q, k) (user_blocks A) -> 0 <= i < k -> mbyte zsegs mem6 (ptr_addr L q + i) = mbyte zsegs mem (ptr_addr L q + i)).
{ intros q k i Hq Hi. rewrite <- (Ad4 q k Hq) at 1. rewrite (Kbl6 q k i (Sub4 _ (Sub2 _ Hq)) Hi). rewrite (Ad4 q k Hq). exact (O5 q k i Hq Hi). }
assert (F6c : forall x, sp - 48 <= x < sp -> ~ (sp - 40 <= x < sp - 32) -> eqv mem1 mem6 x)
  by (intros x Hx Hn'; exact (eqv_trans _ _ _ _ (F5c x Hx Hn') (Kf6 x Hx))).
assert (Ws6 : forall x, sp - 40 <= x < sp - 32 -> writable_at zsegs mem6 x) by (intros x Hx; apply (proj2 (Kf6 x ltac:(lia))); exact (Ws5 x Hx)).
assert (RC6 : forall i, In i rest17 -> getr regs6 (nat_to_reg i) = getr regs (nat_to_reg i))
  by (intros i Hi; rewrite (pres_rest regs5 regs6 PRS6 i (rest17_rest i Hi)); exact (RC5 i Hi)).
assert (G2_6 : getr regs6 2 = getr regs5 2) by (apply (prs_lit regs5 regs6 2 _ PRS6); [unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (G8_6 : getr regs6 8 = Z_to_bv 64 n) by (rewrite (prs_lit regs5 regs6 8 _ PRS6), U8; [exact G8_4 | unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (G9_6 : getr regs6 9 = Z_to_bv 64 pbv) by (rewrite (prs_lit regs5 regs6 9 _ PRS6), U9; [exact G10_4 | unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (G18_6 : getr regs6 18 = Z_to_bv 64 pdv) by (rewrite (prs_lit regs5 regs6 18 _ PRS6), U18; [exact G18_4 | unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (SP6 : spZ regs6 = sp - 48) by (unfold spZ at 1; rewrite G2_6; exact SP5).
assert (Hsp6 : spZ regs6 mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs6 < 2 ^ 63)
  by (rewrite SP6; split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity | lia]).
assert (PV6 : pv regs6 = prv) by (unfold pv; rewrite G10_6; apply U64g; lia).
set (rav := bv_unsigned (getr regs (nat_to_reg 1))). set (s0v := bv_unsigned (getr regs (nat_to_reg 8))).
set (s1v := bv_unsigned (getr regs (nat_to_reg 9))). set (s2v := bv_unsigned (getr regs (nat_to_reg 18))).
assert (Hv4 : 0 <= rav < 2 ^ 64 /\ 0 <= s0v < 2 ^ 64 /\ 0 <= s1v < 2 ^ 64 /\ 0 <= s2v < 2 ^ 64 /\ 0 <= 0 < 2 ^ 64).
{ unfold rav, s0v, s1v, s2v. pose proof (bv_unsigned_in_range 64 (getr regs (nat_to_reg 1))). pose proof (bv_unsigned_in_range 64 (getr regs (nat_to_reg 8))).
  pose proof (bv_unsigned_in_range 64 (getr regs (nat_to_reg 9))). pose proof (bv_unsigned_in_range 64 (getr regs (nat_to_reg 18))).
  change (bv_modulus 64) with (2 ^ 64) in *. lia. }
assert (BT : forall o v, -32 <= o <= -8 -> OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are mem1 (sp + o) 8 v ->
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are mem6 (spZ regs6 + (o + 48)) 8 v).
{ intros o v Ho Hb k Hk. rewrite SP6. replace (sp - 48 + (o + 48) + Z.of_nat k) with (sp + o + Z.of_nat k) by lia.
  exact (eq_trans (proj1 (F6c (sp + o + Z.of_nat k) ltac:(lia) ltac:(lia))) (Hb k Hk)). }
(* ===== (4) the AVBufferRef fields, and return ===== *)
eapply SR_bind.
{ apply (@b4_SR native_image_ctx fx6 regs6 mem6 md6 rav s0v s1v s2v 0 Hv4 Hh6 Hlz6 Hsp6).
  - rewrite PV6. lia.
  - rewrite PV6, SP6. lia.
  - rewrite PV6. intros a Ha. replace a with (prv + (a - prv)) by lia. exact (user_writable API L6 A6 mem6 md6 pr 24 (a - prv) HMR6 Ipr6 ltac:(lia)).
  - rewrite SP6. intros a Ha. apply (proj2 (F6c a ltac:(lia) ltac:(lia))). apply Wm. lia.
  - exact (BT (-32) _ ltac:(lia) B16).
  - exact (BT (-24) _ ltac:(lia) B24).
  - exact (BT (-16) _ ltac:(lia) B32).
  - exact (BT (-8) _ ltac:(lia) B40).
  - unfold rav. rewrite Z_to_bv_bv_unsigned. exact Hret. }
intros c' (regs7 & mem7 & -> & Fm7 & Wb7 & Wf7 & V10 & V2 & V8 & V9 & V18 & VC & Br0 & Br8 & Br16).
rewrite PV6 in Fm7, Wb7, Br0, Br8, Br16. rewrite SP6 in Fm7, Wf7, V2.
rewrite xa_lo in Br0, Br8, Br16 by lia.
rewrite (val_of regs6 (nat_to_reg 9) pbv G9_6 ltac:(lia)) in Br0. rewrite (val_of regs6 (nat_to_reg 18) pdv G18_6 ltac:(lia)) in Br8.
rewrite (val_of regs6 (nat_to_reg 8) n G8_6 ltac:(unfold MAXV in Hn; lia)) in Br16.
apply SR_ret.
assert (E67 : forall a, 0 <= a < 2 ^ 64 -> ~ (prv <= a < prv + 24) -> ~ (sp - 32 <= a < sp) -> eqv mem6 mem7 a).
{ intros a Ha Hn1 Hn2. apply eqv_w. apply Fm7; rewrite U64g by lia; lia. }
assert (HMR7 : MR L6 A6 mem7 md6).
{ apply (MR_after API AX L6 A6 mem6 mem7 md6 (fun x => (prv <= x < prv + 24) \/ (sp - 32 <= x < sp)) HMR6); [intros x; lia | | |].
  - intros x Hx. apply Fm7; lia.
  - intros x [Hx|Hx]; [|apply (high_not_owned API L6 A6 mem6 md6 x HMR6); lia].
    destruct (mr_blocks B MR LAWS L6 A6 mem6 md6 pr 24 (x - prv) HMR6 Ipr6 ltac:(lia)) as (_ & _ & _ & Hno). fold prv in Hno.
    replace (prv + (x - prv)) with x in Hno by lia. exact Hno.
  - intros x [Hx|Hx] _; [apply Wb7; exact Hx | apply Wf7; lia]. }
assert (G7 : forall a, good a -> eqv mem mem7 a).
{ intros a Hg. destruct (good_rng a Hg) as (Q1 & Q2 & _). exact (eqv_trans _ _ _ _ (G6 a Hg) (E67 a Q1 (good_nb L6 A6 mem6 md6 pr 24 HMR6 Ipr6 a Hg) ltac:(lia))). }
assert (O7 : forall q k i, In (q, k) (user_blocks A) -> 0 <= i < k -> mbyte zsegs mem7 (ptr_addr L q + i) = mbyte zsegs mem (ptr_addr L q + i)).
{ intros q k i Hq Hi. pose proof (mr_blocks_range B MR LAWS L A mem md q k HMR0 Hq) as [Q1 Q2].
  assert (Dj : ptr_addr L6 pr + 24 <= ptr_addr L6 q \/ ptr_addr L6 q + k <= ptr_addr L6 pr)
    by (apply (new_disj API L6 A6 mem6 md6 l5 l6 pr 24 q k HMR6 E5); rewrite <- E6; exact (Sub4 _ (Sub2 _ Hq))).
  rewrite (Ad6 q k Hq) in Dj. fold prv in Dj.
  rewrite (proj1 (E67 (ptr_addr L q + i) ltac:(lia) ltac:(lia) ltac:(lia))). exact (O6 q k i Hq Hi). }
assert (PR7 : regs_preserved regs regs7).
{ apply pres_intro.
  - rewrite V2. replace (sp - 48 + 48) with sp by lia. unfold sp, spZ. apply Z_to_bv_bv_unsigned.
  - rewrite V8. unfold s0v. apply Z_to_bv_bv_unsigned.
  - rewrite V9. unfold s1v. apply Z_to_bv_bv_unsigned.
  - intros i Hi. destruct (rest_17 i Hi) as [-> | Hi'].
    + exact (eq_trans V18 (Z_to_bv_bv_unsigned _ _)).
    + rewrite (VC i Hi'). exact (RC6 i Hi'). }
assert (BAS : forall x, scratch_k B BA_STACK regs x <-> ((sp - 8336 <= x < sp) \/ (errno_addr B <= x < errno_addr B + 4))).
{ intros x. unfold scratch_k. fold sp. unfold BA_STACK. rewrite STKz. split; intros [H|H]; [left; lia | right; exact H | left; lia | right; exact H]. }
assert (VO : forall L' A' m' md' p' n' i, MR L' A' m' md' -> In (p', n') (user_blocks A') -> 0 <= i < n' ->
  mbyte zsegs (view BA_STACK regs mem mem7) (ptr_addr L' p' + i) = mbyte zsegs mem7 (ptr_addr L' p' + i)).
{ intros L' A' m' md' p' n' i HM Hin Hi. pose proof (mr_blocks_range B MR LAWS L' A' m' md' p' n' HM Hin) as [Q1 Q2].
  apply (view_out BA_STACK regs mem mem7); [lia|]. rewrite BAS. intros [Hs|Hs]; [lia | exact (errno_blk API AX L' A' m' md' p' n' i HM Hin Hi Hs)]. }
assert (Dbr : ptr_addr L6 pr + 24 <= ptr_addr L6 pb \/ ptr_addr L6 pb + 48 <= ptr_addr L6 pr)
  by (apply (new_disj API L6 A6 mem6 md6 l5 l6 pr 24 pb 48 HMR6 E5); rewrite <- E6; exact Ipb4).
rewrite Apb in Dbr. fold prv in Dbr.
assert (Bpb : forall o v, 0 <= o <= 8 -> OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are mem5 (pbv + o) 8 v -> word_mem zsegs (view BA_STACK regs mem mem7) (pbv + o) v).
{ intros o v Ho Hb k Hk. rewrite <- Apb. rewrite <- Z.add_assoc. rewrite (VO L6 A6 mem6 md6 pb 48 (o + Z.of_nat k) HMR6 (Sub6 _ Ipb4) ltac:(lia)).
  rewrite Apb. rewrite (proj1 (E67 (pbv + (o + Z.of_nat k)) ltac:(lia) ltac:(lia) ltac:(lia))).
  refine (eq_trans (Kbl6 pb 48 (o + Z.of_nat k) Ipb4 ltac:(lia)) _). fold pbv. rewrite Z.add_assoc. exact (Hb k Hk). }
assert (Bpr : forall o v, 0 <= o <= 16 -> OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are mem7 (prv + o) 8 v -> word_mem zsegs (view BA_STACK regs mem mem7) (prv + o) v).
{ intros o v Ho Hb k Hk. rewrite <- Z.add_assoc. refine (eq_trans (VO L6 A6 mem6 md6 pr 24 (o + Z.of_nat k) HMR6 Ipr6 ltac:(lia)) _). fold prv. rewrite Z.add_assoc. exact (Hb k Hk). }
assert (Hr7 : bv_unsigned (getr regs7 10) = prv) by (rewrite V10, G10_6; apply U64g; lia).
exists (FS fx6 L6 A6 regs7 mem7 md6). left. split; [unfold f_at; cbn [s_fx s_regs s_mem s_md]; unfold rav; rewrite Z_to_bv_bv_unsigned; reflexivity|].
split; [split; [split; [exact Hfrm6 | intros r; rewrite Hfx6, Hfx4, Hfx2; reflexivity] | split; [exact PR7 | exact HMR7]]|].
split.
{ intros x Hsx. assert (Hsx' : scratch_k B BA_STACK regs x) by exact Hsx. clear Hsx. apply (proj1 (BAS x)) in Hsx'. cbn [s_mem].
  assert (Hx0 : 0 <= x < 2 ^ 64) by lia.
  assert (Low : (sp - 8336 <= x < sp - 48) \/ (errno_addr B <= x < errno_addr B + 4) -> writable_at zsegs mem7 x).
  { intros Hlo. assert (Nb : ~ (prv <= x < prv + 24)).
    { intros Hr. destruct Hlo as [Hs|Hs]; [lia|]. exact (errno_blk API AX L6 A6 mem6 md6 pr 24 (x - prv) HMR6 Ipr6 ltac:(lia) ltac:(fold prv; lia)). }
    apply (proj2 (E67 x Hx0 Nb ltac:(lia))). apply Hscr6. apply (SCR AVZ_STACK regs5 x ltac:(lia) SP5). exact Hlo. }
  destruct Hsx' as [Hs|Hs]; [|exact (Low (or_intror Hs))].
  destruct (Z_lt_dec x (sp - 48)) as [Hlt|Hge]; [apply Low; left; lia|].
  destruct (Z_lt_dec x (sp - 32)) as [Hl2|Hg2]; [|apply Wf7; lia].
  apply (proj2 (E67 x Hx0 ltac:(lia) ltac:(lia))).
  destruct (Z_lt_dec x (sp - 40)) as [Hl3|Hg3]; [apply (proj2 (F6c x ltac:(lia) ltac:(lia))); apply Wm; lia | apply Ws6; lia]. }
exists (HS L6 A6 (view BA_STACK regs mem mem7) md6). split; [apply view_off|].
cbn [h_L h_A h_mem h_md hs s_L s_A s_mem s_md s_regs sc_ret S_buffer_alloc3]. unfold buf_post. cbn [h_L h_A h_mem h_md].
exists pr, pb, pd. rewrite Apb, Apd. fold prv.
assert (KB : forall y, In y (user_blocks A) -> In y (user_blocks A6)) by (intros y Hy; exact (Sub6 _ (Sub4 _ (Sub2 _ Hy)))).
split; [exact KB|]. split.
{ apply (view_hframe_nl BA_STACK (fun _ => False) ctxX L A regs mem md L6 A6 mem7 md6 HWF6 Hbd6).
  - intros q k Hq _. exact (Ad6 q k Hq).
  - destruct Hvm2 as [v2 Ev2]. destruct Hvm4 as [v4 Ev4]. destruct Hvm6 as [v6 Ev6]. exists v6. rewrite Ev6, Ev4, Ev2. reflexivity.
  - intros a Ha N1 N2 NX _ Ns. apply G7. rewrite BAS in Ns. destruct Ha as [Ha|Ha]; [left; lia|]. right.
    split; [exact Ha|]. split; [exact NX|]. split; [intros Hs; apply N1; right; exact Hs | lia].
  - intros q k i Hq _ Hi _ _ _. exact (O7 q k i Hq Hi).
  - intros q k Hq. pose proof (mr_blocks_range B MR LAWS L A mem md q k HMR0 Hq) as [Q1 Q2]. lia. }
split; [exact Hini6|]. split; [exact HR6|].
split; [rewrite (split_len _ _ _ _ _ E5 E6), (split_len _ _ _ _ _ E3 E4), (split_len _ _ _ _ _ E1 E2); rewrite Nat.add_comm; reflexivity|].
split.
{ intros p m Hp. apply In6 in Hp as [Hp|Hp]; [right; left; exact Hp|]. apply In4 in Hp as [Hp|Hp]; [right; right; left; exact Hp|].
  apply In2 in Hp as [Hp|Hp]; [right; right; right; exact Hp | left; exact Hp]. }
split; [exact Ipr6|]. split; [intros Hc; exact (Npr4 (Sub4 _ (Sub2 _ Hc)))|].
split; [exact (Sub6 _ Ipb4)|]. split; [intros Hc; exact (Npb2 (Sub2 _ Hc))|].
split; [exact (Sub6 _ (Sub4 _ Ipd2))|]. split; [exact Npd|].
split; [intros Hc; apply Npr4; rewrite <- Hc; exact (Sub4 _ Ipd2)|].
split; [intros Hc; apply Npb2; rewrite <- Hc; exact Ipd2|].
split; [exact Hr7|]. rewrite Hr7.
split; [rewrite <- (Z.add_0_r prv); exact (Bpr 0 pbv ltac:(lia) Br0)|].
split; [exact (Bpr 8 pdv ltac:(lia) Br8)|].
split; [exact (Bpr 16 n ltac:(lia) Br16)|].
split; [rewrite <- (Z.add_0_r pbv); exact (Bpb 0 pdv ltac:(lia) Bb0)|].
split; [exact (Bpb 8 n ltac:(lia) Bb8)|].
split; [intros D; discriminate|].
exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mc_cons _ _ _ _ _ _ Ms2 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mc_cons _ _ _ _ _ _ Ms4 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mc_cons _ _ _ _ _ _ Ms6 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mc_nil _)))).
Qed.
End d.
End NativeWorldImage.
Print Assumptions av_buffer_alloc_holds.
