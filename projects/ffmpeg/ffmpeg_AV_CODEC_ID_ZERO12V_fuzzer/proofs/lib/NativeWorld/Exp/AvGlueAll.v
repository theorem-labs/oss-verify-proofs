(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0d.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO0d.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; musl's vmlock, which this binary's __vm_wait reads and zlib's binary does not link, added to the static memory the proofs track, and the proofs extended to it; the fuzz target's own globals that its harness writes or reads (ms_hw, ms_hr) added. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0d.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YO0d.v: its malloc_leaf, renamed av_leaf and restated with av_malloc's stack allowance. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlNull.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlProof.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPostAll.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig3.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig4.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Exp5.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPost.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation M := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.M native_image_ctx) (only parsing).
Local Notation MX := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.MX native_image_ctx) (only parsing).
Local Notation POST := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.POST native_image_ctx) (only parsing).
Local Notation Qavr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPostAll.Qavr native_image_ctx) (only parsing).
Local Notation auxv_pre_ext := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.auxv_pre_ext native_image_ctx) (only parsing).
Local Notation av0_SR := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPostAll.av0_SR native_image_ctx) (only parsing).
Local Notation av1_SR := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPostAll.av1_SR native_image_ctx) (only parsing).
Local Notation av_pre_SR := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.av_pre_SR native_image_ctx) (only parsing).
Local Notation bytes_are := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are native_image_ctx) (only parsing).
Local Notation bytes_frame := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlGlue.bytes_frame native_image_ctx) (only parsing).
Local Notation errno_low := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.errno_low native_image_ctx) (only parsing).
Local Notation libc_low := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.libc_low native_image_ctx) (only parsing).
Local Notation post_compose_gen := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.post_compose_gen native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0_pm16_all := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig4.src0_pm16_all native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
(* av_malloc(n), 0 < n <= MAXV, max_alloc_size = INT_MAX, meets malloc's contract with AV_STACK: the
   entry run (AvPre), posix_memalign's contract (PmGlue), the return runs (AvPost), joined by post_compose_gen. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YP0n YM06 YK0s YM02 YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YO0i YO0f YK1a YM05 YO0x YO10 YO0u YO0s YO0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a YN1d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN2b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0d YN0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Exp5.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlDefs AlProof AlNull AlPre.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlCtr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlGlue PostK PmPre PmPost PmGlue AlBig3 AlBig4. From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvPreAll AvPostAll.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Definition AV_STACK : Z := PM_STACK + 48.
Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variable B : malloc_syms.
Variable MR : MR_t.
Let segs := ms_segs B.
(* malloc_leaf with the stack av_malloc needs *)
Definition av_leaf (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model) (n : Z)
(r : option sptr * astate) (c' : config) : Prop :=
exists L' regs' mem' md',
c' = mkCfg (mkst regs' (getr regs 1) mem' (seg_rom segs)) md' /\
call_post_k B MR AV_STACK L A regs mem md (fun _ => False) L' (snd r) regs' mem' md' /\
match fst r with
| None => getr regs' 10 = Z_to_bv 64 0 /\ user_blocks (snd r) = user_blocks A
| Some q => getr regs' 10 = Z_to_bv 64 (ptr_addr L' q) /\ ptr_addr L' q <> 0 /\
(exists l1 l2, user_blocks (snd r) = l1 ++ (q, n) :: l2 /\ user_blocks A = l1 ++ l2) /\
(allzero_block (snd r) q = true ->
forall i, 0 <= i < n -> mbyte segs mem' (ptr_addr L' q + i) = Some (Z_to_bv 8 0))
end.
(* av_malloc(n) at pc, with max_alloc_size (at maxa) INT_MAX and __malloc_replaced (at repl) zero *)
Definition av_realizes_all (pc maxa repl : Z) : Prop :=
forall L A regs mem md n,
call_pre_k B MR AV_STACK L A regs mem md ->
getr regs 10 = Z_to_bv 64 n -> 0 < n <= MAXV ->
word_mem segs mem maxa MAXV ->
(forall i, 0 <= i < 4 -> mbyte segs mem (repl + i) = Some (Z_to_bv 8 0)) ->
mreal segs (mkCfg (mkst regs (Z_to_bv 64 pc) mem (seg_rom segs)) md)
(malloc n A)
(av_leaf L A regs mem md n).
End c.
Section g. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Notation B := src0_msyms.
Theorem src0_av_all : malloc_realizes B (MRx B) -> av_realizes_all B (MRx B) AV_ENTRY MAXA REPL.
Proof.
intros HM L A regs mem md n PRE H10 Hn Hmax Hrepl.
pose proof PRE as (MX & HW & HB & Hret & Hal & Hceil & Hsp63 & Hstk & Htp & Herr & Hauxv).
pose proof (MRx_MRc _ _ _ _ _ MX) as M. destruct (mc_md _ _ _ _ _ M) as (Hh & Hlz & Hmat).
pose proof alloc_ceiling_val as ACV. pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.errno_low as EL. pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.img_low as IL. pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.libc_low as LL.
change (ms_segs B) with src0segs in *.
unfold AV_STACK, PM_STACK, CALLOC_STACK, ALLOC_STACK in Hceil, Hstk.
assert (HSP0 : 0 <= spZ regs) by (unfold spZ; apply bv_unsigned_in_range).
assert (Hn10 : bv_unsigned (getr regs 10) = n) by (rewrite H10; apply u64_lit; unfold MAXV in Hn; lia).
eapply mreal_SR_pre.
{ apply (av_pre_SR regs mem md).
  - unfold spZ in *. lia.
  - intros a Ha. apply Hstk. lia.
  - rewrite Hn10. lia.
  - exact Hmax.
  - exact Hh. - exact Hlz. }
intros c' (regs1 & mem1 & -> & R1 & R2 & R8 & R10 & R11 & R12 & RC & Fm & Wm & B8 & B24 & B32 & B40).
assert (SP1 : spZ regs1 = spZ regs - 48) by (unfold spZ at 1; rewrite R2; apply u64_lit; lia).
assert (Fm' : forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - 48 <= a < spZ regs) ->
  mbyte src0segs mem1 a = mbyte src0segs mem a /\ (writable_at src0segs mem1 a <-> writable_at src0segs mem a)).
{ intros a Ha Hn'. assert (E : mem1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)) by (apply Fm; rewrite u64_lit by lia; exact Hn').
  unfold mbyte, writable_at, wview. rewrite E. tauto. }
assert (PRE1 : call_pre_k B (MRx B) PM_STACK L A regs1 mem1 md).
{ unfold call_pre_k. split.
  { apply (mr_frame _ _ (MRx_laws B) L A mem mem1 md md MX).
    - intros x Ho. pose proof (owned_low B L A mem md x M Ho). apply Fm'; lia.
    - intros x Ho (b & Hb). pose proof (owned_low B L A mem md x M Ho). exists b. rewrite Fm; [exact Hb|].
      rewrite u64_lit by lia. lia.
    - intros p k i Hin Hi. destruct (blocks_facts B L A mem md p k i M Hin Hi) as ((b & Hb) & Hlo & Hhi & _).
      exists b. rewrite Fm; [exact Hb|]. rewrite u64_lit by lia. lia.
    - reflexivity. - exact Hh. - exact Hlz. - exact Hmat. - reflexivity. }
  split; [exact HW|]. split; [exact HB|].
  split; [rewrite R1; unfold Hoare.ret_ok; apply bv_eq; vm_compute; reflexivity|].
  rewrite SP1. split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity|].
  split; [unfold PM_STACK, CALLOC_STACK, ALLOC_STACK; lia|]. split; [lia|].
  split.
  { intros a Ha. unfold PM_STACK, CALLOC_STACK, ALLOC_STACK in Ha. destruct (Z_lt_dec a (spZ regs - 48)) as [Hlt|Hge].
    - apply (proj2 (proj2 (Fm' a ltac:(lia) ltac:(lia)))). apply Hstk. lia.
    - apply Wm. lia. }
  split; [exact (eq_trans (RC 4%nat ltac:(cbn; tauto)) Htp)|].
  split.
  { intros a Ha. apply (proj2 (proj2 (Fm' a ltac:(lia) ltac:(lia)))). apply Herr. exact Ha. }
  intros Hid. apply (auxv_pre_mono B (ly_sec L) (spZ regs)); [lia|].
  apply (auxv_pre_ext (ly_sec L) (spZ regs) mem); [| | exact (Hauxv Hid)].
  - intros x Hx. apply Fm'; lia.
  - intros x Hx. apply Fm'; lia. }
set (res := spZ regs - 40).
eapply mreal_SR_post.
{ apply (src0_pm16_all HM L A regs1 mem1 md n res PRE1); [exact R10 | exact R11 | rewrite R12; exact H10 | unfold MAXV in Hn; lia
  | rewrite SP1; unfold res; lia | unfold res; lia | intros i Hi; apply Wm; unfold res; lia |].
  change (ms_segs B) with src0segs. intros i Hi. rewrite (proj1 (Fm' (REPL + i) ltac:(unfold REPL; lia) ltac:(unfold REPL; lia))). apply Hrepl. exact Hi. }
intros [r A'] c' (L' & regs' & mem' & md' & -> & POST & LEAF). cbn [fst snd] in LEAF |- *.
rewrite R1.
pose proof POST as (MX' & HW' & HB' & LE & PA & PRS & VM & FR & BLK & SCR).
pose proof (MRx_MRc _ _ _ _ _ MX') as M'. destruct (mc_md _ _ _ _ _ M') as (Hh' & Hlz' & Hmat').
change (ms_segs B) with src0segs in *.
assert (SP' : spZ regs' = spZ regs - 48) by (unfold spZ at 1; rewrite <- SP1; unfold spZ; rewrite <- bv5_2, (PRS 2 ltac:(unfold callee_saved; lia)); reflexivity).
assert (PR : forall k : Z, callee_saved k -> getr regs' (Z_to_bv 5 k) = getr regs1 (Z_to_bv 5 k)) by exact PRS.
assert (G8 : getr regs' 8 = getr regs 10).
{ replace (8%bv : bv 5) with (Z_to_bv 5 8) by (apply bv_eq; reflexivity). rewrite (PR 8 ltac:(unfold callee_saved; lia)).
  replace (Z_to_bv 5 8) with (8%bv : bv 5) by (apply bv_eq; reflexivity). exact R8. }
(* memory at and above av_malloc's sp, outside res, is as it was before posix_memalign *)
assert (FRm : forall x, spZ regs - 48 <= x < 2 ^ 64 -> ~ pm_E res (r, A') x ->
  mbyte src0segs mem' x = mbyte src0segs mem1 x /\ (writable_at src0segs mem1 x <-> writable_at src0segs mem' x)).
{ intros x Hx HnE.
  assert (No : ~ owned B L A x) by (intros Ho; pose proof (owned_low B L A mem md x M Ho); lia).
  assert (No' : ~ owned B L' A' x) by (intros Ho; pose proof (owned_low B L' A' mem' md' x M' Ho); lia).
  apply (FR x ltac:(left; lia) No No'); [| exact HnE].
  intros [Hs|Hs]; [rewrite SP1 in Hs; unfold PM_STACK, CALLOC_STACK, ALLOC_STACK in Hs; lia | lia]. }
assert (NEo : forall x, ~ (res <= x < res + 8) -> ~ pm_E res (r, A') x)
  by (intros x Hx HE; unfold pm_E in HE; destruct (fst (r, A')); [exact (Hx HE) | exact HE]).
assert (NE24 : forall x, spZ regs - 24 <= x -> ~ pm_E res (r, A') x) by (intros x Hx; apply NEo; unfold res; lia).
assert (Bf : forall o v, 24 <= o <= 40 -> bytes_are mem1 (spZ regs - 48 + o) 8 v -> bytes_are mem' (spZ regs' + o) 8 v).
{ intros o v Ho Hb. rewrite SP'. apply (bytes_frame mem1); [|exact Hb]. intros k Hk. apply FRm; [lia|]. apply NE24. lia. }
assert (Hvals0 : 0 <= xp regs 1 < 2 ^ 64 /\ 0 <= xp regs 8 < 2 ^ 64 /\ 0 <= xp regs 9 < 2 ^ 64)
  by (pose proof (xp_range regs 1); pose proof (xp_range regs 8); pose proof (xp_range regs 9); lia).
assert (Hret1 : Hoare.ret_ok (Z_to_bv 64 (xp regs 1))) by (rewrite regp; exact Hret).
assert (RA : Z_to_bv 64 (xp regs 1) = getr regs 1) by (rewrite regp; reflexivity).
assert (Hsp' : spZ regs' mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs' < 2 ^ 63)
  by (rewrite SP'; split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity | lia]).
assert (Hn' : 1 <= bv_unsigned (getr regs' 8) <= MAXV) by (rewrite G8, Hn10; lia).
assert (Hb24 : bytes_are mem' (spZ regs' + 24) 8 (xp regs 9)) by (apply Bf; [lia | exact B24]).
assert (Hb32 : bytes_are mem' (spZ regs' + 32) 8 (xp regs 8)) by (apply Bf; [lia | exact B32]).
assert (Hb40 : bytes_are mem' (spZ regs' + 40) 8 (xp regs 1)) by (apply Bf; [lia | exact B40]).
(* the frame is writable after posix_memalign: res by pm_leaf, the rest as before *)
assert (Hwf : (forall a, res <= a < res + 8 -> pm_E res (r, A') a -> writable_at src0segs mem' a) ->
  forall a, spZ regs' <= a < spZ regs' + 48 -> writable_at src0segs mem' a).
{ intros Wres a Ha. rewrite SP' in Ha.
  destruct (Z_lt_dec a res) as [Hlt|Hge]; [| destruct (Z_lt_dec a (res + 8)) as [Hlt'|Hge']].
  - apply (proj2 (FRm a ltac:(lia) (NEo a ltac:(lia)))). apply Wm. lia.
  - destruct r as [q|].
    + apply Wres; [lia|]. cbn. lia.
    + apply (proj2 (FRm a ltac:(lia) (fun HE => HE))). apply Wm. lia.
  - apply (proj2 (FRm a ltac:(lia) (NEo a ltac:(lia)))). apply Wm. lia. }
(* the composition, for whatever av_malloc's tail did inside its frame *)
assert (CP : forall regs'' mem'',
  (forall x : word, ~ (spZ regs' <= bv_unsigned x < spZ regs' + 48) -> mem'' x = mem' x) ->
  (forall a, spZ regs' <= a < spZ regs' + 48 -> writable_at src0segs mem'' a) ->
  getr regs'' 2 = Z_to_bv 64 (spZ regs' + 48) -> getr regs'' 8 = Z_to_bv 64 (xp regs 8) ->
  getr regs'' 9 = Z_to_bv 64 (xp regs 9) ->
  (forall i, In i callee_rest -> getr regs'' (nat_to_reg i) = getr regs' (nat_to_reg i)) ->
  call_post_k B (MRx B) AV_STACK L A regs mem md (fun _ => False) L' A' regs'' mem'' md').
{ intros regs'' mem'' Qm Qw Q2 Q8 Q9 QC.
  assert (Qeq : forall z, 0 <= z < 2 ^ 64 -> ~ (spZ regs - 48 <= z < spZ regs) -> mem'' (Z_to_bv 64 z) = mem' (Z_to_bv 64 z))
    by (intros z Hz Hz'; apply Qm; rewrite u64_lit, SP' by lia; lia).
  unfold AV_STACK.
  apply (post_compose_gen PM_STACK 48 (fun _ => False) (pm_E res (r, A')) L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem'');
    try (unfold PM_STACK, CALLOC_STACK, ALLOC_STACK; lia); try assumption.
  - intros z Hz. unfold pm_E in Hz. destruct (fst (r, A')); [unfold res in Hz; lia | destruct Hz].
  - intros z Hz _ Hz'. unfold mbyte. rewrite (Qeq z Hz Hz'). reflexivity.
  - intros z Hz Hz' (b & Hb). exists b. rewrite (Qeq z Hz Hz'). exact Hb.
  - intros z Hz _ Hz'. unfold writable_at, wview. rewrite (Qeq z Hz Hz'). reflexivity.
  - intros a Ha. apply Qw. rewrite SP'. lia.
  - apply pres_intro.
    + rewrite Q2, SP'. replace (spZ regs - 48 + 48) with (spZ regs) by lia. unfold spZ. apply Z_to_bv_bv_unsigned.
    + rewrite Q8. apply (regp regs 8).
    + rewrite Q9. apply (regp regs 9).
    + intros i Hi. rewrite (QC i Hi), (pres_rest _ _ PRS i Hi). exact (RC i Hi). }
destruct r as [q|].
- (* posix_memalign stored the block at res and returned 0 *)
  destruct LEAF as (Ha0 & Hnz & (l1 & l2 & Hl1 & Hl2) & Hzero & Hwm & Hwr).
  assert (Hin : In (q, n) (user_blocks A')) by (rewrite Hl1; apply in_or_app; right; left; reflexivity).
  destruct (blocks_facts B L' A' mem' md' q n 0 M' Hin ltac:(lia)) as (_ & Hq1 & Hq2 & _).
  assert (Hb8 : bytes_are mem' (spZ regs' + 8) 8 (ptr_addr L' q)) by (rewrite SP'; replace (spZ regs - 48 + 8) with res by (unfold res; lia); exact Hwm).
  eapply SR_mono.
  { apply (av1_SR regs' mem' md' (xp regs 1) (xp regs 8) (xp regs 9) (ptr_addr L' q) Hsp' ltac:(lia) Hn'
      (Hwf (fun a Ha _ => Hwr a Ha)) Hb24 Hb32 Hb40 Hret1 Hh' Hlz' Ha0 Hb8). }
  intros c'' (regs'' & mem'' & -> & Qm & Qw & Q10 & Q2 & Q8 & Q9 & QC).
  exists L', regs'', mem'', md'. split; [rewrite RA; reflexivity|].
  split; [exact (CP regs'' mem'' Qm Qw Q2 Q8 Q9 QC)|].
  split; [exact Q10|]. split; [exact Hnz|]. split; [exists l1, l2; split; assumption|].
  intros HZ i Hi. destruct (blocks_facts B L' A' mem' md' q n i M' Hin Hi) as (_ & _ & Hhi' & _).
  unfold mbyte. rewrite Qm by (rewrite u64_lit, SP' by lia; lia). apply Hzero; [exact HZ | exact Hi].
- (* posix_memalign failed and left res, which holds 0 *)
  rename LEAF into Hub.
  assert (Hb8 : bytes_are mem' (spZ regs' + 8) 8 0).
  { rewrite SP'. apply (bytes_frame mem1); [| exact B8]. intros k Hk. apply FRm; [lia | intros []]. }
  assert (Hwf' := Hwf (fun a _ HE => match HE with end)).
  assert (TAIL : SR src0segs (mkCfg (mkst regs' (Z_to_bv 64 AV_RET) mem' (seg_rom src0segs)) md')
    (Qavr regs' mem' md' (xp regs 1) (xp regs 8) (xp regs 9) 0)).
  { destruct (decide (getr regs' 10 = Z_to_bv 64 0)) as [Z0|NZ].
    - exact (av1_SR regs' mem' md' (xp regs 1) (xp regs 8) (xp regs 9) 0 Hsp' ltac:(lia) Hn' Hwf' Hb24 Hb32 Hb40 Hret1 Hh' Hlz' Z0 Hb8).
    - exact (av0_SR regs' mem' md' (xp regs 1) (xp regs 8) (xp regs 9) 0 Hsp' ltac:(lia) Hn' Hwf' Hb24 Hb32 Hb40 Hret1 Hh' Hlz' NZ Hb8). }
  eapply SR_mono; [exact TAIL|].
  intros c'' (regs'' & mem'' & -> & Qm & Qw & Q10 & Q2 & Q8 & Q9 & QC).
  exists L', regs'', mem'', md'. split; [rewrite RA; reflexivity|].
  split; [exact (CP regs'' mem'' Qm Qw Q2 Q8 Q9 QC)|].
  split; [exact Q10 | exact Hub].
Qed.
End g.
Print Assumptions src0_av_all.

End NativeWorldImage.
