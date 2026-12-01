From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: adapted from Reusable/YL01.v (its frame and call_post lemmas): carrying a harness-state invariant HI, local to the harness's written globals [ms_hw], across the driver's code between harness calls and across allocator calls, and deriving HI at a driver state from the image's bytes of those globals. *)
(** Carrying a harness-state invariant HI between harness calls.  HI must depend only on the bytes of the
    harness's own written globals [ms_hw] (hi_local).  The driver's own code changes memory only in its
    writable ranges, which wr_check confines to the stack, [keep] (disjoint from [ms_hw] by keep_check) and
    errno; an allocator call changes only owned memory, scratch and the freed block. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei Open.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0o YK0s YK15 YM06 YP0m YP09 YP0l.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO05 YO0p YO0j YO0m YO0l YO0n YO0k YO0o YO09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YI16 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YL07 YL01 YL00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YI06 YI14.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Definition in_hwB (B : malloc_syms) (a : Z) : Prop := exists q, In q (ms_hw B) /\ fst q <= a < snd q.
Definition hi_local (B : malloc_syms) (HI : (word -> option byte) -> Prop) : Prop :=
forall m m', (forall a, in_hwB B a -> mbyte (ms_segs B) m' a = mbyte (ms_segs B) m a) -> HI m -> HI m'.
Lemma hi_local_true : forall B, hi_local B (fun _ => True).
Proof. intros B m m' _ _. exact I. Qed.
(* B with no harness globals: its keep_check of [ms_hw B] says each written global lies in the image, below
   the allocation ceiling, and clear of musl's and the allocator's statics, the malloc context and errno *)
Definition B_nohw (B : malloc_syms) : malloc_syms :=
MSyms (ms_segs B) (ms_pcs B) (ms_malloc B) (ms_free B) (ms_calloc B) (ms_ctx B) (ms_lock B) (ms_libc B)
(ms_got_guard B) (ms_guard B) (ms_replaced B) (ms_size_classes B) (ms_small_cnt B) (ms_med_cnt B)
(ms_debruijn B) (ms_tp B) (ms_errno_off B) (ms_realloc B) (ms_vmlock B) [] (ms_hr B).
Definition hw_check (B : malloc_syms) : bool := keep_check (B_nohw B) (ms_hw B).
Section s. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma hw_check_sound : forall B a, hw_check B = true -> in_hwB B a ->
in_img B a /\ 0 <= a < alloc_ceiling /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE) /\ ~ (errno_addr B <= a < errno_addr B + 4).
Proof.
intros B a H (q & Hq & Ha).
assert (Hi : in_ivl (ms_hw B) a = true).
{ unfold in_ivl. apply existsb_exists. exists q. split; [exact Hq|]. apply andb_true_intro. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
exact (keep_check_sound (B_nohw B) (ms_hw B) a H Hi).
Qed.
Lemma mbyte_of_raw : forall segs (m m' : word -> option byte) a,
(m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)) -> mbyte segs m' a = mbyte segs m a.
Proof. intros segs m m' a H. unfold mbyte. rewrite H. reflexivity. Qed.
(* the driver's own code between calls: a symbolic run's frame *)
Theorem HI_after_frame : forall B HI E G keep rs (m m' : word -> option byte),
hi_local B HI -> hw_check B = true ->
stack_anchored E G -> wr_check B G keep rs = true ->
frame_of E rs m m' -> HI m -> HI m'.
Proof.
intros B HI E G keep rs m m' Hloc Hhw HSA Hck HF Hm.
apply (Hloc m m'); [|exact Hm]. intros a Ha.
destruct (hw_check_sound B a Hhw Ha) as (Himg & Hlow & Hst & Hctx & Herr).
unfold wr_check in Hck. apply andb_prop in Hck as [Hck Hall]. apply andb_prop in Hck as [Hkc Herrc].
assert (Hn : ~ in_wrange E rs a).
{ intros (r & Hin & Har). pose proof (forallb_In _ _ r Hall Hin) as Hr. unfold wr_region_ok in Hr.
apply orb_prop in Hr as [Hr|Hr]; [apply Z.leb_le in Hr; lia|].
destruct (r_base r) as [n|] eqn:Hb; cbn [base_val] in Har.
- destruct (anch_lo G n) as [K|] eqn:HK; [|discriminate]. apply Z.leb_le in Hr.
pose proof (stack_anchored_sound E G n K HSA HK). lia.
- apply orb_prop in Hr as [Hr|Hr].
+ pose proof (sub_ivl_sound _ _ _ a Hr ltac:(lia)) as Hk.
destruct Ha as (q & Hq & Hqa). exact (keep_check_hw B keep a Hkc Hk q Hq Hqa).
+ pose proof (sub_ivl_sound _ _ _ a Hr ltac:(lia)) as Hx.
destruct (in_ivl_In _ a Hx) as (q & [<-|[]] & Hq). cbn [fst snd] in Hq. exact (Herr Hq). }
pose proof YM05.alloc_ceiling_val as Hac.
apply mbyte_of_raw. apply HF. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
rewrite Z.mod_small by lia. exact Hn.
Qed.
(* an allocator call (malloc, free, posix_memalign, ...) *)
Theorem HI_after_call_post : forall B MR (AX : AllocExtra B MR) HI L A regs mem md Efree L' A' regs' mem' md',
hi_local B HI -> hw_check B = true ->
MR L A mem md -> call_post B MR L A regs mem md Efree L' A' regs' mem' md' ->
alloc_ceiling + ALLOC_STACK <= spZ regs -> (forall a, Efree a -> ~ in_img B a) ->
HI mem -> HI mem'.
Proof.
intros B MR AX HI L A regs mem md Efree L' A' regs' mem' md' Hloc Hhw HMR HP Hsp HE Hm.
apply (Hloc mem mem'); [|exact Hm]. intros a Ha.
destruct (hw_check_sound B a Hhw Ha) as (Himg & Hlow & Hst & Hctx & Herr).
destruct HP as (HMR' & _ & _ & _ & _ & _ & _ & Hfr & _).
apply (Hfr a).
- right. exact Himg.
- intros [Ho|Ho]; [| exact (Hst Ho)]. apply Hctx. exact (ax_img AX L A mem md a HMR Himg Ho).
- intros [Ho|Ho]; [| exact (Hst Ho)]. apply Hctx. exact (ax_img AX L' A' mem' md' a HMR' Himg Ho).
- unfold scratch. intros [Hs|Hs]; [lia | exact (Herr Hs)].
- intros He. exact (HE a He Himg).
Qed.
End s.
(* the image: a byte inside a CImg chunk of an absolute region holds the image's byte *)
Lemma st_ok_img_byte : forall {fx : PropExec.FPState} segs E ss ms r c a,
st_ok segs E ss ms -> In r (ss_mem ss) -> r_base r = None -> In c (r_chunks r) ->
(exists len, c_val c = CImg len) -> c_off c <= a < c_off c + c_len c ->
mbyte segs (ms_mem ms) a = img_byte segs a.
Proof.
intros fx segs E ss ms r c a HS Hr Hb Hc [len Hl] Ha.
destruct HS as (_ & _ & _ & _ & _ & _ & _ & (_ & HF & _) & _).
pose proof (proj1 (Forall_forall _ _) HF r Hr) as (_ & _ & _ & Hch).
pose proof (proj1 (Forall_forall _ _) Hch c Hc (a - c_off c) ltac:(lia)) as (b & Hcb & Hmb).
rewrite Hb in Hcb, Hmb. cbn [base_val] in Hcb, Hmb. rewrite Hl in Hcb. cbn [cbyte] in Hcb.
replace (0 + c_off c + (a - c_off c)) with a in Hmb by lia.
replace (0 + c_off c + (a - c_off c)) with a in Hcb by lia. congruence.
Qed.
(** A harness-state invariant at a driver state from the image: if HI holds of every memory that agrees with
    the image on the harness's written globals [ms_hw] (HI_img), and each range of [ms_hw] lies inside a CImg
    chunk of an absolute region of the symbolic state (hw_cov, decided by vm_compute), then HI holds of the
    memory of every concrete state that state describes.  Used at the first harness call of each driver path:
    the driver has written none of the harness's globals by then. *)
Definition HI_img (B : malloc_syms) (HI : (word -> option byte) -> Prop) : Prop :=
forall m, (forall a, in_hwB B a -> mbyte (ms_segs B) m a = img_byte (ms_segs B) a) -> HI m.
Lemma HI_img_true : forall B, HI_img B (fun _ => True).
Proof. intros B m _. exact I. Qed.
(* the CImg chunks of a symbolic state's absolute regions that hold all of [a, a + n) *)
Definition img_cov (a n : Z) (ss : sstate) : list (Z * Z) :=
flat_map (fun r => match r_base r with None =>
flat_map (fun c => match c_val c with
| CImg len => if (c_off c <=? a) && (a + n <=? c_off c + len) then [(c_off c, len)] else []
| _ => [] end) (r_chunks r)
| Some _ => [] end) (ss_mem ss).
Definition hw_cov (hw : list (Z * Z)) (ss : sstate) : bool :=
forallb (fun q => match img_cov (fst q) (snd q - fst q) ss with [] => false | _ => true end) hw.
Lemma img_cov_sound : forall {fx : PropExec.FPState} segs E ss ms a n,
st_ok segs E ss ms -> img_cov a n ss <> [] ->
forall x, a <= x < a + n -> mbyte segs (ms_mem ms) x = img_byte segs x.
Proof.
intros fx segs E ss ms a n HS Hne x Hx. unfold img_cov in Hne.
destruct (flat_map _ (ss_mem ss)) as [|[o len] rest] eqn:Hf; [congruence|].
assert (Hin : In (o, len) (flat_map (fun r => match r_base r with None =>
flat_map (fun c => match c_val c with
| CImg len => if (c_off c <=? a) && (a + n <=? c_off c + len) then [(c_off c, len)] else []
| _ => [] end) (r_chunks r)
| Some _ => [] end) (ss_mem ss))) by (rewrite Hf; left; reflexivity).
apply in_flat_map in Hin as (r & Hr & Hin).
destruct (r_base r) eqn:Hb; [destruct Hin|].
apply in_flat_map in Hin as (c & Hc & Hin).
destruct (c_val c) as [| |len'|] eqn:Hv; try destruct Hin.
destruct ((c_off c <=? a) && (a + n <=? c_off c + len')) eqn:Hk; [|destruct Hin].
apply andb_prop in Hk as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
apply (st_ok_img_byte segs E ss ms r c x HS Hr Hb Hc (ex_intro _ len' Hv)).
unfold c_len. rewrite Hv. cbn [cv_len]. lia.
Qed.
Theorem HI_of_cov : forall {fx : PropExec.FPState} B HI E ss ms,
HI_img B HI -> st_ok (ms_segs B) E ss ms -> hw_cov (ms_hw B) ss = true -> HI (ms_mem ms).
Proof.
intros fx B HI E ss ms Himg HS Hc. apply Himg. intros a (q & Hq & Ha).
unfold hw_cov in Hc. pose proof (forallb_In _ _ q Hc Hq) as Hq'. cbn beta in Hq'.
destruct (img_cov (fst q) (snd q - fst q) ss) eqn:E'; [discriminate|].
apply (img_cov_sound (ms_segs B) E ss ms (fst q) (snd q - fst q) HS ltac:(rewrite E'; discriminate)). lia.
Qed.

End NativeWorldImage.
