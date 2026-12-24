(* Experiment 15: av_refstruct_alloc_ext_c(size, 0, opaque, free_cb) as an FnForm2 contract.  In this binary it calls
   av_malloc(size + 32) (not av_mallocz), stores the RefCount header and tail-jumps into memset(obj, 0, size). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvPreAll AvGlueAll AvmzRun AvmzRun2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import PmBridge AvBridgeAll Avmz AllocFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import AbSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import BaRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import Ba.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import RsRun.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
Import ListNotations.
Open Scope Z_scope.





Definition RS_STACK : Z := AV_STACK + 48.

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

Lemma plain_rsgot : forall a, RSGOT <= a < RSGOT + 8 -> plain a.
Proof.
intros a Ha. unfold RSGOT in Ha.
let v := eval vm_compute in (errno_addr B) in assert (EV : errno_addr B = v) by (vm_compute; reflexivity).
split; [apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img; unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1; lia|].
split; [unfold ctxX, CTX_SIZE; cbn; unfold YH03.src0_D_malloc_context; lia|].
split; [|rewrite EV; lia].
unfold static_owned. cbn.
unfold YH03.src0_D_malloc_lock, YH03.src0_D_libc, YH03.src0_D_got_stack_chk_guard, YH03.src0_D_stack_chk_guard, YH03.src0_D_debruijn32, YH03.src0_D_size_classes,
  YH03.src0_D_small_cnt_tab, YH03.src0_D_med_cnt_tab, YH03.src0_D_vmlock. lia.
Qed.

(* av_refstruct_alloc_ext_c(size, 0, opaque, free_cb): one fresh block of size + 32 bytes; the RefCount header
   (refcount 1, opaque, free_cb, the free function gv read from the GOT) at its start, the object -- the returned
   pointer, 32 bytes in -- zeroed. *)
Definition S_refstruct_alloc0 : scontract (Z * Z * Z * rbound * Z) :=
  SC RS_STACK (fun a => let '(size, opq, fcb, _, _) := a in [size; 0; opq; fcb]) (fun _ _ _ => False)
     (fun h a => let '(size, opq, fcb, b, gv) := a in
        0 <= size <= MAXV - 32 /\ 0 <= opq < 2 ^ 64 /\ 0 <= fcb < 2 ^ 64 /\ 0 <= gv < 2 ^ 64 /\
        word_mem zsegs (h_mem h) MAXA MAXV /\ (forall i, 0 <= i < 4 -> mbyte zsegs (h_mem h) (REPL + i) = Some (Z_to_bv 8 0)) /\
        word_mem zsegs (h_mem h) RSGOT gv /\ res_ok (h_A h) b /\ room b (size + 32))
     (fun h a h' r => let '(size, opq, fcb, b, gv) := a in exists p l1 l2,
        user_blocks (h_A h') = l1 ++ (p, size + 32) :: l2 /\ user_blocks (h_A h) = l1 ++ l2 /\
        r = ptr_addr (h_L h') p + 32 /\ res_ok (h_A h') (rb_malloc b (size + 32)) /\
        hframe (fun _ => False) ctxX h h' /\
        h8 h' (ptr_addr (h_L h') p) 1 /\ h8 h' (ptr_addr (h_L h') p + 8) opq /\ h8 h' (ptr_addr (h_L h') p + 16) fcb /\
        h8 h' (ptr_addr (h_L h') p + 24) gv /\ hzero h' r size /\ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mstep (h_A h) p (size + 32) (h_A h'))
     s_noexit.

Lemma argn : forall (regs : bvmap 5 word) l i v (r : reg), arg_regs regs l -> nth_error l i = Some v -> (i < 8)%nat ->
  r = Z_to_bv 5 (10 + Z.of_nat i) -> getr regs r = Z_to_bv 64 v.
Proof. intros regs l i v r H Hn Hi ->. exact (H i v Hn Hi). Qed.

Theorem av_refstruct_alloc0_holds : s_holds API S_refstruct_alloc0 RS_ENTRY.
Proof.
intros [fx L A regs mem md] [[[[size opq] fcb] b] gv] ((Hfrm & Harg & Hcp) & _ & (Hn & Hopq & Hfcb & Hgv & Hmax & Hrepl & Hgot & HR & HRm)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_refstruct_alloc0] in *.
assert (H10 : getr regs 10 = Z_to_bv 64 size) by (apply (argn regs _ 0%nat size _ Harg eq_refl ltac:(lia)); apply bv_eq; reflexivity).
assert (H11 : getr regs 11 = Z_to_bv 64 0) by (apply (argn regs _ 1%nat 0 _ Harg eq_refl ltac:(lia)); apply bv_eq; reflexivity).
assert (H12 : getr regs 12 = Z_to_bv 64 opq) by (apply (argn regs _ 2%nat opq _ Harg eq_refl ltac:(lia)); apply bv_eq; reflexivity).
assert (H13 : getr regs 13 = Z_to_bv 64 fcb) by (apply (argn regs _ 3%nat fcb _ Harg eq_refl ltac:(lia)); apply bv_eq; reflexivity).
pose proof Hcp as (HMR0 & HWF0 & Hbd0 & Hret & Hal & Hceil & Hsp63 & Hstk & Htp & Herr & Hauxv).
destruct (mr_model B MR LAWS _ _ _ _ HMR0) as (Hh & Hlz & Hmat).
pose proof YM05.alloc_ceiling_val as ACV. pose proof (@errno_low native_image_ctx) as EL. pose proof (@libc_low native_image_ctx) as LL.
assert (STK : AV_STACK = 8288 /\ RS_STACK = 8336) by (split; reflexivity). destruct STK as [STKa STKr].
rewrite STKr in Hceil, Hstk. unfold MAXV in Hn.
set (sp := spZ regs) in *.
assert (HSP0 : 0 <= sp) by (unfold sp, spZ; apply bv_unsigned_in_range).
assert (PV0 : pv regs = size) by (unfold pv; rewrite H10; apply U64g; lia).
set (rav := bv_unsigned (getr regs (nat_to_reg 1))). set (s0v := bv_unsigned (getr regs (nat_to_reg 8))). set (s1v := bv_unsigned (getr regs (nat_to_reg 9))).
set (s2v := bv_unsigned (getr regs (nat_to_reg 18))). set (s3v := bv_unsigned (getr regs (nat_to_reg 19))).
assert (Hv : 0 <= rav < 2 ^ 64 /\ 0 <= s0v < 2 ^ 64 /\ 0 <= s1v < 2 ^ 64 /\ 0 <= s2v < 2 ^ 64 /\ 0 <= s3v < 2 ^ 64 /\ 0 <= gv < 2 ^ 64).
{ unfold rav, s0v, s1v, s2v, s3v. pose proof (bv_unsigned_in_range 64 (getr regs (nat_to_reg 1))). pose proof (bv_unsigned_in_range 64 (getr regs (nat_to_reg 8))).
  pose proof (bv_unsigned_in_range 64 (getr regs (nat_to_reg 9))). pose proof (bv_unsigned_in_range 64 (getr regs (nat_to_reg 18))).
  pose proof (bv_unsigned_in_range 64 (getr regs (nat_to_reg 19))). change (bv_modulus 64) with (2 ^ 64) in *. lia. }
unfold f_entry, f_at. cbn [s_fx s_regs s_mem s_md].
(* ===== (1) entry to av_malloc(size + 32) ===== *)
eapply SR_bind.
{ apply (@r1_SR native_image_ctx fx regs mem md rav s0v s1v s2v s3v gv Hv Hh Hlz).
  - split; [exact Hal | fold sp; lia].
  - rewrite PV0. lia.
  - intros a Ha. apply Hstk. fold sp in Ha |- *. lia. }
intros c' (regs1 & mem1 & -> & R1 & R2 & R8 & R9 & R10 & R18 & R19 & RC & Fm & Wm & B8 & B16 & B24 & B32 & B40).
fold sp in R2, Fm, Wm, B8, B16, B24, B32, B40. rewrite PV0 in R10. rewrite RsRun.xa_lo in B8, B16, B24, B32, B40 by lia.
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
replace (Z_to_bv 64 AVE) with (Z_to_bv 64 AV_ENTRY) by reflexivity.
eapply (alloc_site API AX S_av_malloc_all AV_ENTRY (size + 32, b) false (size + 32) b _ fx L A md regs1 mem1 AVH PRE1 Hfrm).
{ apply arg1. exact R10. }
{ intros h h' x Hx. exact Hx. }
{ cbn [sc_pre S_av_malloc_all h_mem h_A]. split; [unfold MAXV; lia|].
  split; [apply (wm_eqv mem); [intros x Hx; apply C1, plain_cells; unfold acells; lia | exact Hmax]|].
  split; [intros i Hi; rewrite (proj1 (C1 (REPL + i) (plain_cells (REPL + i) ltac:(unfold acells; lia)))); exact (Hrepl i Hi)|].
  split; [exact HR | exact HRm]. }
{ cbn [sc_fp sc_stk S_av_malloc_all]. intros x Hx. destruct (plain_cells x ltac:(unfold acells; unfold av_cells in Hx; lia)) as (Hi & _ & _ & He).
  pose proof (img_rng x Hi). intros [Hs|Hs]; [rewrite SP1, STKa in Hs; lia | exact (He Hs)]. }
{ intros h' r Hr. cbv beta iota delta [sc_ret S_av_malloc_all] in Hr. destruct Hr as (p & l1 & l2 & E1 & E2 & H3 & H4 & H5 & H6 & _ & H8m).
  exists p, l1, l2. split; [exact E1|]. split; [exact E2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [intros D; discriminate | exact H8m]. }
{ lia. }
{ cbn [sc_stk S_av_malloc_all]. rewrite STKa. lia. }
intros fx2 L2 A2 regs2 mem2 md2 p l1 l2 Hfrm2 Hfx2 PRS2 HMR2 HWF2 Hbd2 Hini2 Hlay2 Hvm2 E1 E2 Had2 G10_2 Rp1 Rp2 HR2 Hscr2 Khi2 Kpl2 Kbl2 _ Ms2.
cbn [sc_stk S_av_malloc_all] in Hscr2, Khi2.
set (ptr := ptr_addr L2 p) in *. rewrite R1.
destruct (mr_model B MR LAWS _ _ _ _ HMR2) as (Hh2 & Hlz2 & _).
assert (Ip : In (p, size + 32) (user_blocks A2)) by (rewrite E1; apply in_app_iff; right; left; reflexivity).
assert (Sub : forall y, In y (user_blocks A) -> In y (user_blocks A2)) by (intros y Hy; apply (split_in _ _ _ _ _ E1 E2); right; exact Hy).
assert (SCR : forall x, scratch_k B AV_STACK regs1 x <-> ((sp - 8336 <= x < sp - 48) \/ (errno_addr B <= x < errno_addr B + 4))).
{ intros x. unfold scratch_k. rewrite SP1, STKa. split; intros [H|H]; [left; lia | right; exact H | left; lia | right; exact H]. }
assert (Xhi : forall x, sp - 48 <= x < 2 ^ 64 -> eqv mem1 mem2 x) by (intros x Hx; apply Khi2; [lia | rewrite SCR; lia]).
assert (G2_2 : getr regs2 2 = getr regs1 2) by (apply (prs_lit regs1 regs2 2 _ PRS2); [unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (G8_2 : getr regs2 8 = Z_to_bv 64 size) by (rewrite (prs_lit regs1 regs2 8 _ PRS2), R8; [exact H10 | unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (G9_2 : getr regs2 9 = Z_to_bv 64 fcb) by (rewrite (prs_lit regs1 regs2 9 _ PRS2), R9; [exact H13 | unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (G18_2 : getr regs2 18 = Z_to_bv 64 opq) by (rewrite (prs_lit regs1 regs2 18 _ PRS2), R18; [exact H12 | unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (G19_2 : getr regs2 19 = Z_to_bv 64 0) by (rewrite (prs_lit regs1 regs2 19 _ PRS2), R19; [exact H11 | unfold callee_saved; lia | apply bv_eq; reflexivity]).
assert (SP2 : spZ regs2 = sp - 48) by (unfold spZ at 1; rewrite G2_2; exact SP1).
assert (Hsp2 : spZ regs2 mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs2 < 2 ^ 63)
  by (rewrite SP2; split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity | lia]).
assert (PV2 : pv regs2 = ptr) by (unfold pv; rewrite G10_2; apply U64g; lia).
assert (NI : forall i, 0 <= i < size + 32 -> ~ (AX_page_ro <= ptr + i < AX_page_end)).
{ intros i Hi Hr. apply (ax_blocks_img AX L2 A2 mem2 md2 p (size + 32) i HMR2 Ip Hi). apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img. exact Hr. }
assert (BT : forall o v, -40 <= o <= -8 -> OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are mem1 (sp + o) 8 v ->
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are mem2 (spZ regs2 + (o + 48)) 8 v).
{ intros o v Ho Hb k Hk. rewrite SP2. replace (sp - 48 + (o + 48) + Z.of_nat k) with (sp + o + Z.of_nat k) by lia.
  exact (eq_trans (proj1 (Xhi (sp + o + Z.of_nat k) ltac:(lia))) (Hb k Hk)). }
(* ===== (2) the header, the frame restored, into memset ===== *)
eapply SR_bind.
{ apply (@r2_SR native_image_ctx fx2 regs2 mem2 md2 rav s0v s1v s2v s3v gv Hv Hh2 Hlz2 Hsp2).
  - rewrite PV2. lia.
  - rewrite PV2, SP2. lia.
  - exact G19_2.
  - rewrite PV2. intros a Ha. replace a with (ptr + (a - ptr)) by lia. exact (user_writable API L2 A2 mem2 md2 p (size + 32) (a - ptr) HMR2 Ip ltac:(lia)).
  - rewrite SP2. intros a Ha. apply (proj2 (Xhi a ltac:(lia))). apply Wm. lia.
  - intros k Hk. assert (Pk : plain (RSGOT + Z.of_nat k)) by (apply plain_rsgot; lia).
    exact (eq_trans (proj1 (Kpl2 _ Pk)) (eq_trans (proj1 (C1 _ Pk)) (Hgot k Hk))).
  - rewrite PV2. pose proof (NI 0 ltac:(lia)). pose proof (NI 31 ltac:(lia)). unfold RSGOT. lia.
  - exact (BT (-40) _ ltac:(lia) B8).
  - exact (BT (-32) _ ltac:(lia) B16).
  - exact (BT (-24) _ ltac:(lia) B24).
  - exact (BT (-16) _ ltac:(lia) B32).
  - exact (BT (-8) _ ltac:(lia) B40). }
intros c' (regs3 & mem3 & -> & T1 & T2 & T8 & T9 & T18 & T19 & T10 & T11 & T12 & TC & Fm3 & Wb3 & Wf3 & Bh0 & Bh8 & Bh16 & Bh24).
rewrite PV2 in T10, Fm3, Wb3, Bh0, Bh8, Bh16, Bh24. rewrite SP2 in T2, Fm3, Wf3. rewrite RsRun.xa_lo in Bh8, Bh16 by lia.
rewrite (val_of regs2 (nat_to_reg 18) opq G18_2 Hopq) in Bh8. rewrite (val_of regs2 (nat_to_reg 9) fcb G9_2 Hfcb) in Bh16.
assert (E23 : forall a, 0 <= a < 2 ^ 64 -> ~ (ptr <= a < ptr + 32) -> ~ (sp - 40 <= a < sp) -> mem3 (Z_to_bv 64 a) = mem2 (Z_to_bv 64 a)).
{ intros a Ha Hn1 Hn2. apply Fm3; rewrite U64g by lia; lia. }
(* memset(obj, 0, size) *)
assert (Hst : store_ok (ms_segs B) mem3 (Z_to_bv 64 (ptr + 32)) (Z.to_nat size) = true).
{ apply (store_ok_of_present B mem3 (Z.to_nat size) (ptr + 32)); [| lia | rewrite Z2Nat.id by lia; lia].
  intros i Hi. rewrite Z2Nat.id in Hi by lia.
  destruct (mr_blocks B MR LAWS L2 A2 mem2 md2 p (size + 32) (32 + i) HMR2 Ip ltac:(lia)) as ((bb & Hb) & _). fold ptr in Hb.
  exists bb. rewrite <- Z.add_assoc. rewrite E23 by lia. exact Hb. }
assert (Hnw : bv_unsigned (getr regs3 12) = Z.of_nat (Z.to_nat size)) by (rewrite T12, G8_2, U64g, Z2Nat.id by lia; reflexivity).
destruct (@src0_memset native_image_ctx fx2 (Z_to_bv 64 (ptr + 32)) (Z_to_bv 64 0) (getr regs3 12) (Z.to_nat size) mem3 (seg_rom zsegs) regs3 T10 T11 eq_refl
    Hnw Hst ltac:(rewrite U64g, Z2Nat.id by lia; lia)) as (regs4 & Hms4 & Q4a & Q4r).
replace (Z_to_bv 64 MSET) with (Z_to_bv 64 YH03.src0_A_memset) by reflexivity.
eapply SR_msteps; [exact Hh2 | exact Hlz2 | exact Hms4 |].
rewrite T1. assert (Hrv : SeqExec.v_jalr (Z_to_bv 64 rav) 0 = getr regs 1) by (unfold rav; rewrite Z_to_bv_bv_unsigned; exact Hret). rewrite Hrv.
set (mem4 := CatExec.wbytes mem3 (Z_to_bv 64 (ptr + 32)) (repeat (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 0) mod 256)) (Z.to_nat size))).
assert (M4 : forall x : word, mem4 x = if (ptr + 32 <=? bv_unsigned x) && (bv_unsigned x <? ptr + 32 + size) then Some (Z_to_bv 8 0) else mem3 x).
{ intros x. unfold mem4. rewrite wbytes_repeat_spec by (rewrite U64g, Z2Nat.id by lia; lia). rewrite U64g, Z2Nat.id by lia. reflexivity. }
clearbody mem4.
apply SR_ret.
assert (E34 : forall a, 0 <= a < 2 ^ 64 -> ~ (ptr + 32 <= a < ptr + 32 + size) -> mem4 (Z_to_bv 64 a) = mem3 (Z_to_bv 64 a)).
{ intros a Ha Hn1. rewrite M4, U64g by lia. destruct ((ptr + 32 <=? a) && (a <? ptr + 32 + size)) eqn:E; [|reflexivity].
  apply andb_prop in E as [Ea Eb]. apply Z.leb_le in Ea. apply Z.ltb_lt in Eb. lia. }
assert (Z4 : forall i, 0 <= i < size -> mem4 (Z_to_bv 64 (ptr + 32 + i)) = Some (Z_to_bv 8 0)).
{ intros i Hi. rewrite M4, U64g by lia.
  assert (C : (ptr + 32 <=? ptr + 32 + i) && (ptr + 32 + i <? ptr + 32 + size) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  rewrite C. reflexivity. }
set (W := fun a : Z => (ptr <= a < ptr + (size + 32)) \/ (sp - 40 <= a < sp)).
assert (MW : forall x : word, ~ W (bv_unsigned x) -> mem4 x = mem2 x).
{ intros x Hx. unfold W in Hx. rewrite M4.
  destruct ((ptr + 32 <=? bv_unsigned x) && (bv_unsigned x <? ptr + 32 + size)) eqn:E.
  - apply andb_prop in E as [Ea Eb]. apply Z.leb_le in Ea. apply Z.ltb_lt in Eb. lia.
  - apply Fm3; lia. }
assert (E24 : forall a, 0 <= a < 2 ^ 64 -> ~ W a -> eqv mem2 mem4 a) by (intros a Ha Hw; apply eqv_w; apply MW; rewrite U64g by lia; exact Hw).
assert (HMR4 : MR L2 A2 mem4 md2).
{ apply (MR_after API AX L2 A2 mem2 mem4 md2 W HMR2); [intros a; unfold W; lia | exact MW | |].
  - intros a [Hs|Hs]; [|apply (high_not_owned API L2 A2 mem2 md2 a HMR2); lia].
    destruct (mr_blocks B MR LAWS L2 A2 mem2 md2 p (size + 32) (a - ptr) HMR2 Ip ltac:(lia)) as (_ & _ & _ & Hno). fold ptr in Hno.
    replace (ptr + (a - ptr)) with a in Hno by lia. exact Hno.
  - intros a [Hs|Hs] Hlt; [|lia].
    destruct (Z_lt_dec a (ptr + 32)) as [Hl|Hg].
    + apply (proj2 (eqv_w mem3 mem4 a (E34 a ltac:(lia) ltac:(lia)))). apply Wb3. lia.
    + unfold writable_at, wview. replace a with (ptr + 32 + (a - ptr - 32)) by lia. rewrite (Z4 (a - ptr - 32) ltac:(lia)). discriminate. }
assert (PR4 : regs_preserved regs regs4).
{ apply pres_intro.
  - rewrite Q4r by discriminate. rewrite T2. replace (sp - 48 + 48) with sp by lia. unfold sp, spZ. apply Z_to_bv_bv_unsigned.
  - rewrite Q4r by discriminate. rewrite T8. unfold s0v. apply Z_to_bv_bv_unsigned.
  - rewrite Q4r by discriminate. rewrite T9. unfold s1v. apply Z_to_bv_bv_unsigned.
  - intros i Hi. destruct (rest_19 i Hi) as [-> | [-> | Hi']].
    + refine (eq_trans (Q4r 18%bv ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)) _).
      rewrite T18. unfold s2v. apply Z_to_bv_bv_unsigned.
    + refine (eq_trans (Q4r 19%bv ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)) _).
      rewrite T19. unfold s3v. apply Z_to_bv_bv_unsigned.
    + assert (K4 : getr regs4 (nat_to_reg i) = getr regs3 (nat_to_reg i)).
      { unfold rest19 in Hi'. cbn [In] in Hi'. repeat (destruct Hi' as [<- | Hi']; [apply Q4r; discriminate|]). destruct Hi'. }
      rewrite K4, (TC i Hi'), (pres_rest regs1 regs2 PRS2 i Hi). exact (RC i Hi'). }
assert (RSS : forall x, scratch_k B RS_STACK regs x <-> ((sp - 8336 <= x < sp) \/ (errno_addr B <= x < errno_addr B + 4))).
{ intros x. unfold scratch_k. fold sp. rewrite STKr. split; intros [H|H]; [left; lia | right; exact H | left; lia | right; exact H]. }
assert (VO : forall i, 0 <= i < size + 32 -> mbyte zsegs (view RS_STACK regs mem mem4) (ptr + i) = mbyte zsegs mem4 (ptr + i)).
{ intros i Hi. apply (view_out RS_STACK regs mem mem4); [lia|]. rewrite RSS. intros [Hs|Hs]; [lia | exact (errno_blk API AX L2 A2 mem2 md2 p (size + 32) i HMR2 Ip Hi Hs)]. }
assert (HD : forall o v, 0 <= o <= 24 -> OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are mem3 (ptr + o) 8 v -> word_mem zsegs (view RS_STACK regs mem mem4) (ptr + o) v).
{ intros o v Ho Hb k Hk. rewrite <- Z.add_assoc. rewrite (VO (o + Z.of_nat k) ltac:(lia)). rewrite Z.add_assoc.
  rewrite (proj1 (eqv_w mem3 mem4 (ptr + o + Z.of_nat k) (E34 (ptr + o + Z.of_nat k) ltac:(lia) ltac:(lia)))). exact (Hb k Hk). }
assert (Hr4 : bv_unsigned (getr regs4 10) = ptr + 32) by (rewrite Q4a; apply U64g; lia).
exists (FS fx2 L2 A2 regs4 mem4 md2). left. split; [reflexivity|].
split; [split; [split; [exact Hfrm2 | exact Hfx2] | split; [exact PR4 | exact HMR4]]|].
split.
{ intros x Hsx. assert (Hsx' : scratch_k B RS_STACK regs x) by exact Hsx. clear Hsx. apply (proj1 (RSS x)) in Hsx'. cbn [s_mem].
  assert (Hx0 : 0 <= x < 2 ^ 64) by lia.
  assert (Low : (sp - 8336 <= x < sp - 48) \/ (errno_addr B <= x < errno_addr B + 4) -> writable_at zsegs mem4 x).
  { intros Hlo. assert (Nw : ~ W x).
    { unfold W. intros [Hw|Hw]; [|lia]. destruct Hlo as [Hs|Hs]; [lia|].
      exact (errno_blk API AX L2 A2 mem2 md2 p (size + 32) (x - ptr) HMR2 Ip ltac:(lia) ltac:(fold ptr; lia)). }
    apply (proj2 (E24 x Hx0 Nw)). apply Hscr2. apply (proj2 (SCR x)). exact Hlo. }
  destruct Hsx' as [Hs|Hs]; [|exact (Low (or_intror Hs))].
  destruct (Z_lt_dec x (sp - 48)) as [Hlt|Hge]; [apply Low; left; lia|].
  destruct (Z_lt_dec x (sp - 40)) as [Hl2|Hg2].
  - apply (proj2 (E24 x Hx0 ltac:(unfold W; lia))). apply (proj2 (Xhi x ltac:(lia))). apply Wm. lia.
  - apply (proj2 (eqv_w mem3 mem4 x (E34 x Hx0 ltac:(lia)))). apply Wf3. lia. }
exists (HS L2 A2 (view RS_STACK regs mem mem4) md2). split; [apply view_off|].
cbn [h_L h_A h_mem h_md hs s_L s_A s_mem s_md s_regs sc_ret S_refstruct_alloc0].
exists p, l1, l2. fold ptr. split; [exact E1|]. split; [exact E2|]. split; [exact Hr4|]. split; [exact HR2|]. split.
{ apply (view_hframe RS_STACK (fun _ => False) ctxX L A regs mem md L2 A2 mem4 md2 HWF2 Hbd2 Hlay2).
  - intros q k Hq _. exact (Had2 q k Hq).
  - exact Hvm2.
  - intros a Ha N1 N2 NX _ Ns. rewrite RSS in Ns.
    assert (Ha0 : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; [lia | pose proof (img_rng a Ha); lia]).
    assert (Nw : ~ W a).
    { unfold W. intros [Hw|Hw]; [|lia]. destruct Ha as [Ha|Ha]; [lia|]. apply (NI (a - ptr) ltac:(lia)). pose proof (img_rng a Ha). lia. }
    refine (eqv_trans _ _ _ _ (Fm' a Ha0 ltac:(lia)) (eqv_trans _ _ _ _ _ (E24 a Ha0 Nw))).
    destruct Ha as [Ha|Ha]; [apply Khi2; [lia | rewrite SCR; lia]|].
    apply Kpl2. split; [exact Ha|]. split; [exact NX|]. split; [intros Hs; apply N1; right; exact Hs | lia].
  - intros q k i Hq _ Hi _ _ _. pose proof (mr_blocks_range B MR LAWS L A mem md q k HMR0 Hq) as [Q1' Q2'].
    assert (Dj : ptr_addr L2 p + (size + 32) <= ptr_addr L2 q \/ ptr_addr L2 q + k <= ptr_addr L2 p)
      by (apply (new_disj API L2 A2 mem2 md2 l1 l2 p (size + 32) q k HMR2 E1); rewrite <- E2; exact Hq).
    rewrite (Had2 q k Hq) in Dj. fold ptr in Dj.
    rewrite (proj1 (E24 (ptr_addr L q + i) ltac:(lia) ltac:(unfold W; lia))). rewrite (Kbl2 q k i Hq Hi). apply Fm'; lia.
  - intros q k Hq. pose proof (mr_blocks_range B MR LAWS L A mem md q k HMR0 Hq) as [Q1' Q2']. lia. }
unfold h8, fld8, hzero, bytes_zero. cbn [h_mem].
split; [rewrite <- (Z.add_0_r ptr); exact (HD 0 1 ltac:(lia) Bh0)|].
split; [exact (HD 8 opq ltac:(lia) Bh8)|].
split; [exact (HD 16 fcb ltac:(lia) Bh16)|].
split; [exact (HD 24 gv ltac:(lia) Bh24)|].
split; [|exact Ms2].
rewrite Hr4. intros i Hi. rewrite <- Z.add_assoc. rewrite (VO (32 + i) ltac:(lia)). rewrite Z.add_assoc. unfold mbyte. rewrite (Z4 i Hi). reflexivity.
Qed.
End d.
End NativeWorldImage.
Print Assumptions av_refstruct_alloc0_holds.
