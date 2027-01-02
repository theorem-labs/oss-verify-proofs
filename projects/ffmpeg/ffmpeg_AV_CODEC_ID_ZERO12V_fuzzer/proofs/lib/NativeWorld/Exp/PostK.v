From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation B_errno := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.B_errno native_image_ctx) (only parsing).
Local Notation src0_img_range := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.src0_img_range native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
(* A function with a frame of fr bytes that calls a callee meeting call_post_k stk meets call_post_k (stk + fr):
   its own frame is scratch for its caller, and E (bytes above its stack that it writes) is exempt. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0s YM06 YP09 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03 YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN2b.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Section g. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Notation B := src0_msyms.
Lemma errno_low : 0 <= errno_addr B /\ errno_addr B + 4 <= CEIL_MIN.
Proof. rewrite B_errno. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma img_low : 0 <= AX_page_ro /\ AX_page_end <= CEIL_MIN.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma libc_low : 0 <= ms_libc B /\ ms_libc B + 16 <= CEIL_MIN.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
(* Ec: the bytes the callee itself may write above its stack, all within the wrapper's frame *)
Lemma post_compose_gen : forall stk fr (E Ec : Z -> Prop) L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem'',
  0 <= stk -> 0 <= fr ->
  call_pre_k B (MRx B) (stk + fr) L A regs mem md ->
  spZ regs1 = spZ regs - fr ->
  (forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - fr <= a < spZ regs) ->
     mbyte src0segs mem1 a = mbyte src0segs mem a /\ (writable_at src0segs mem1 a <-> writable_at src0segs mem a)) ->
  call_post_k B (MRx B) stk L A regs1 mem1 md Ec L' A' regs' mem' md' ->
  (forall z, Ec z -> spZ regs - fr <= z < spZ regs) ->
  (forall z, E z -> spZ regs <= z) ->
  (* outside its own frame and E, the wrapper's code after the call changes nothing *)
  (forall z, 0 <= z < 2 ^ 64 -> ~ E z -> ~ (spZ regs - fr <= z < spZ regs) -> mbyte src0segs mem'' z = mbyte src0segs mem' z) ->
  (forall z, 0 <= z < 2 ^ 64 -> ~ (spZ regs - fr <= z < spZ regs) -> present mem' z -> present mem'' z) ->
  (forall z, 0 <= z < 2 ^ 64 -> ~ E z -> ~ (spZ regs - fr <= z < spZ regs) ->
     (writable_at src0segs mem' z <-> writable_at src0segs mem'' z)) ->
  (forall a, spZ regs - fr <= a < spZ regs -> writable_at src0segs mem'' a) ->
  regs_preserved regs regs'' ->
  call_post_k B (MRx B) (stk + fr) L A regs mem md E L' A' regs'' mem'' md'.
Proof.
intros stk fr E Ec L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem'' Hs0 Hf0 PRE SP1 Fm POST HEc HE Em Pm Wm2 Wf PRS.
pose proof PRE as (MX & HW & HB & Hret & Hal & Hceil & Hsp63 & Hstk & Htp & Herr & Hauxv).
pose proof (MRx_MRc _ _ _ _ _ MX) as M.
destruct POST as (MX' & HW' & HB' & LE & PA & PR1 & VM & FR & BLK & SCR).
pose proof (MRx_MRc _ _ _ _ _ MX') as M'. destruct (mc_md _ _ _ _ _ M') as (Hh' & Hlz' & Hmat').
pose proof alloc_ceiling_val as ACV. pose proof errno_low as EL. pose proof img_low as IL.
change (ms_segs B) with src0segs in *.
assert (NE : forall a, a < spZ regs -> ~ E a) by (intros a Ha He; pose proof (HE a He); lia).
assert (NS1 : forall a, ~ (spZ regs1 - stk <= a < spZ regs1) -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ scratch_k B stk regs1 a)
  by (intros a H1 H2 [H|H]; contradiction).
unfold call_post_k. change (ms_segs B) with src0segs.
split.
{ apply (mr_frame _ _ (MRx_laws B) L' A' mem' mem'' md' md' MX').
  - intros x Ho. pose proof (owned_low B L' A' mem' md' x M' Ho). apply Em; [lia | apply NE; lia | lia].
  - intros x Ho Hx. pose proof (owned_low B L' A' mem' md' x M' Ho). apply Pm; [lia | lia | exact Hx].
  - intros p k i Hin Hi. destruct (blocks_facts B L' A' mem' md' p k i M' Hin Hi) as (Hp & Hlo & Hhi & _). apply Pm; [lia | lia | exact Hp].
  - reflexivity. - exact Hh'. - exact Hlz'. - exact Hmat'. - reflexivity. }
split; [exact HW'|]. split; [exact HB'|]. split; [exact LE|]. split; [exact PA|]. split; [exact PRS|]. split; [exact VM|].
split.
{ intros a Ha No No' Ns Ne.
  assert (Ha64 : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; [lia | apply src0_img_range in Ha; lia]).
  assert (Nst : ~ (spZ regs - (stk + fr) <= a < spZ regs)) by (intros H; apply Ns; left; exact H).
  assert (Ner : ~ (errno_addr B <= a < errno_addr B + 4)) by (intros H; apply Ns; right; exact H).
  assert (NEc : ~ Ec a) by (intros h; pose proof (HEc a h); lia).
  destruct (FR a Ha No No' (NS1 a ltac:(rewrite SP1; lia) Ner) NEc) as (E1 & W1).
  destruct (Fm a Ha64 ltac:(lia)) as (E2 & W2).
  rewrite (Em a Ha64 Ne ltac:(lia)). split; [rewrite E1; exact E2 |]. pose proof (Wm2 a Ha64 Ne ltac:(lia)). tauto. }
split.
{ intros p k i Hin Hin' Hi.
  destruct (blocks_facts B L A mem md p k i M Hin Hi) as (_ & Hlo & Hhi & _).
  rewrite (Em (ptr_addr L p + i) ltac:(lia) ltac:(apply NE; lia) ltac:(lia)). rewrite (BLK p k i Hin Hin' Hi).
  exact (proj1 (Fm (ptr_addr L p + i) ltac:(lia) ltac:(lia))). }
{ intros a Hs. destruct Hs as [Hs | Hs].
  - destruct (Z_lt_dec a (spZ regs - fr)) as [Hlt|Hge].
    + apply Wm2; [lia | apply NE; lia | lia |]. apply SCR. left. rewrite SP1. lia.
    + apply Wf. lia.
  - apply Wm2; [lia | apply NE; lia | lia |]. apply SCR. right. exact Hs. }
Qed.
Lemma post_compose : forall stk fr (E : Z -> Prop) L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem'',
  0 <= stk -> 0 <= fr ->
  call_pre_k B (MRx B) (stk + fr) L A regs mem md ->
  spZ regs1 = spZ regs - fr ->
  (forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - fr <= a < spZ regs) ->
     mbyte src0segs mem1 a = mbyte src0segs mem a /\ (writable_at src0segs mem1 a <-> writable_at src0segs mem a)) ->
  call_post_k B (MRx B) stk L A regs1 mem1 md (fun _ => False) L' A' regs' mem' md' ->
  (forall z, E z -> spZ regs <= z) ->
  (forall z, 0 <= z < 2 ^ 64 -> ~ E z -> ~ (spZ regs - fr <= z < spZ regs) -> mbyte src0segs mem'' z = mbyte src0segs mem' z) ->
  (forall z, 0 <= z < 2 ^ 64 -> ~ (spZ regs - fr <= z < spZ regs) -> present mem' z -> present mem'' z) ->
  (forall z, 0 <= z < 2 ^ 64 -> ~ E z -> ~ (spZ regs - fr <= z < spZ regs) ->
     (writable_at src0segs mem' z <-> writable_at src0segs mem'' z)) ->
  (forall a, spZ regs - fr <= a < spZ regs -> writable_at src0segs mem'' a) ->
  regs_preserved regs regs'' ->
  call_post_k B (MRx B) (stk + fr) L A regs mem md E L' A' regs'' mem'' md'.
Proof.
intros stk fr E L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem'' Hs0 Hf0 PRE SP1 Fm POST.
apply (post_compose_gen stk fr E (fun _ => False) L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem''); try assumption.
intros z [].
Qed.
End g.

End NativeWorldImage.
