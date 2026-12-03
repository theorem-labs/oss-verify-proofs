(* SPDX-License-Identifier: MIT *)
(** Corrected statements of fuzz_get_buffer2's callee contracts ([Gb2Spec.S_memset0], ...).

    Why a correction is needed.  [to_fc] makes every [scontract] promise [ret_std], whose last clause is the allocator
    invariant [MR] at the return.  [MR] constrains the bytes the allocator owns ([owned B L A]: allocator metadata and
    statics), so a callee that writes memory keeps [MR] only when the written bytes are not owned
    ([Y216Impl0.MR_after], [MRUser.MR_after_user]).  [Gb2Spec.S_memset0] asks only that the target be writable
    ([wcells]); a call of memset(p, 0, n) whose target is allocator metadata satisfies that precondition and breaks
    [MR], so [s_holds API (S_memset0 MSstk) MEMSET] cannot be proved for any [MSstk].  (A second, minor gap: with
    p = 0 and n = 2^64 the length register wraps to 0 and nothing is written, while the post claims every byte zero.)

    [S_memset0n] adds the missing clauses: the target bytes are not owned, and p + n < 2^64.  Every caller in this root writes
    its own stack frame (above the allocation ceiling, never owned: [mr_owned_low]) or a live user block
    ([MRUser.user_not_owned]).

    The other three callee contracts of [Gb2Spec] have the same ownership gap (they write [pl], [ps], [pw]/[ph]/[pa]
    under [wcells] only), and two of them a second one: av_image_fill_linesizes and av_image_fill_plane_sizes read
    av_pix_fmt_descriptors[47] (av_pix_fmt_desc_get(47) = av_pix_fmt_descriptors + 47 * 112, in .data.rel.ro, i.e. the
    RW RELRO load segment), but their preconditions say nothing about those bytes.  The model's memory is an overlay
    on the image and [abi_pre]/[MR] do not constrain non-allocator image bytes, so a state whose descriptor reads,
    say, flags with AV_PIX_FMT_FLAG_HWACCEL satisfies [Gb2Spec.S_fill_linesizes]'s precondition while the code
    returns AVERROR(EINVAL) and leaves the linesizes 0: the contracts as stated are false.  The corrected statements
    below add (a) the written cells are not owned, (b) for the two image helpers, the 112 descriptor bytes are the
    image's ([img_same]).  avcodec_align_dimensions2's descriptor/jump-table reads are covered by its own
    precondition family [ALpre], for which [AL_PRE] is the concrete instance fuzz_get_buffer2's call state implies.
    The descriptor and jump-table addresses are parameters here ([desc], [jt]); the instances are the codec sites
    av_pix_fmt_descriptors+0x1490 and .rodata+0x26bc4 (the 4-byte entry 47 of the switch table at .rodata+0x26b08). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

(** The n bytes at a are not owned by the allocator. *)
Definition ncells (h : hstate) (a n : Z) : Prop := forall i, 0 <= i < n -> ~ owned B (h_L h) (h_A h) (a + i).

(** memset(p, 0, n): [Gb2Spec.S_memset0] with the target not owned and p + n < 2^64.  Same arguments, footprint and
    post. *)
Variables (MSstk : Z).
Definition S_memset0n : scontract (Z * Z) :=
  SC MSstk (fun a => let '(pp, n) := a in [pp; 0; n]) (fun _ a x => let '(pp, n) := a in pp <= x < pp + n)
     (fun h a => let '(pp, n) := a in 0 <= pp /\ 0 <= n /\ pp + n < 2 ^ 64 /\ wcells h pp n /\ ncells h pp n)
     (fun h a h' _ => let '(pp, n) := a in hsame (fun x => pp <= x < pp + n) h h' /\ hzero h' pp n /\ wcells h' pp n)
     s_noexit.

(** The n bytes at a read as the loaded image's bytes (no overlay write has changed them). *)
Definition img_same (h : hstate) (a n : Z) : Prop :=
  forall i, 0 <= i < n -> mbyte zsegs (h_mem h) (a + i) = img_byte zsegs (a + i).

(** av_image_fill_linesizes(linesizes, 47, w'): [Gb2Spec.S_fill_linesizes] plus (a) and (b). *)
Variables (desc FLstk : Z).
Definition S_fill_linesizes_n : scontract (Z * Z * Z) :=
  SC FLstk (fun a => let '(pl, fmt, w') := a in [pl; fmt; w'])
     (fun _ a x => let '(pl, _, _) := a in pl <= x < pl + 16)
     (fun h a => let '(pl, fmt, w') := a in fmt = 47 /\ 16 <= w' <= 16384 /\ w' mod 16 = 0 /\ wcells h pl 16 /\
        0 <= pl /\ pl + 16 < 2 ^ 64 /\ ncells h pl 16 /\ img_same h desc 112 /\ (pl + 16 <= desc \/ desc + 112 <= pl))
     (fun h a h' r => let '(pl, _, w') := a in r = 0 /\ hsame (fun x => pl <= x < pl + 16) h h' /\
        h4 h' pl (2 * w') /\ h4 h' (pl + 4) w' /\ h4 h' (pl + 8) w' /\ h4 h' (pl + 12) 0 /\ wcells h' pl 16)
     s_noexit.

(** av_image_fill_plane_sizes(sizes, 47, h', linesizes): [Gb2Spec.S_fill_plane_sizes] plus (a) and (b). *)
Variables (FPstk : Z).
Definition S_fill_plane_sizes_n : scontract (Z * Z * Z * Z * Z * Z) :=
  SC FPstk (fun a => let '(ps, fmt, h', pl, _, _) := a in [ps; fmt; h'; pl])
     (fun _ a x => let '(ps, _, _, pl, _, _) := a in ps <= x < ps + 32 \/ pl <= x < pl + 32)
     (fun h a => let '(ps, fmt, ha, pl, l0, l12) := a in fmt = 47 /\ 32 <= ha <= 16384 /\
        0 <= ps /\ ps + 32 < 2 ^ 64 /\ 0 <= pl /\ pl + 32 < 2 ^ 64 /\
        h8 h pl l0 /\ h8 h (pl + 8) l12 /\ h8 h (pl + 16) l12 /\ h8 h (pl + 24) 0 /\
        1 <= l0 <= 2 ^ 24 /\ 1 <= l12 <= 2 ^ 24 /\ wcells h ps 32 /\ (pl + 32 <= ps \/ ps + 32 <= pl) /\
        ncells h ps 32 /\ img_same h desc 112 /\ (ps + 32 <= desc \/ desc + 112 <= ps) /\
        (pl + 32 <= desc \/ desc + 112 <= pl))
     (fun h a h' r => let '(ps, _, ha, _, l0, l12) := a in r = 0 /\ hsame (fun x => ps <= x < ps + 32) h h' /\
        h8 h' ps (l0 * ha) /\ h8 h' (ps + 8) (l12 * ha) /\ h8 h' (ps + 16) (l12 * ha) /\ h8 h' (ps + 24) 0 /\
        wcells h' ps 32)
     s_noexit.

(** avcodec_align_dimensions2(ctx, &w, &h, linesize_align): [Gb2Spec.S_align_dims2] plus (a) for the three cells, and
    the three cells apart from each other, from the context fields it reads after writing them, and from the
    descriptor and the switch-table entry [jt]. *)
Variables (ALstk jt : Z) (ALpre : hstate -> Z -> Prop).
Definition S_align_dims2_n : scontract (Z * Z * Z * Z * Z * Z) :=
  SC ALstk (fun a => let '(ctx, pw, ph, pa, _, _) := a in [ctx; pw; ph; pa])
     (fun _ a x => let '(_, pw, ph, pa, _, _) := a in al_cells pw ph pa x)
     (fun h a => let '(ctx, pw, ph, pa, w, ht) := a in
        ALpre h ctx /\ h4 h pw w /\ h4 h ph ht /\ 1 <= w <= 16384 /\ 1 <= ht <= 16384 /\
        0 <= pw /\ pw + 4 < 2 ^ 64 /\ 0 <= ph /\ ph + 4 < 2 ^ 64 /\ 0 <= pa /\ pa + 16 < 2 ^ 64 /\
        wcells h pw 4 /\ wcells h ph 4 /\ wcells h pa 16 /\ ncells h pw 4 /\ ncells h ph 4 /\ ncells h pa 16 /\
        (pw + 4 <= ph \/ ph + 4 <= pw) /\ (pw + 4 <= pa \/ pa + 16 <= pw) /\ (ph + 4 <= pa \/ pa + 16 <= ph) /\
        (forall x, al_cells pw ph pa x -> ~ (ctx + 24 <= x < ctx + 724) /\ ~ (desc <= x < desc + 112) /\ ~ (jt <= x < jt + 4)))
     (fun h a h' _ => let '(_, pw, ph, pa, w, ht) := a in
        hsame (al_cells pw ph pa) h h' /\ h4 h' pw (aw w) /\ h4 h' ph (ah ht) /\
        (forall i, 0 <= i < 4 -> h4 h' (pa + 4 * i) 8) /\
        wcells h' pw 4 /\ wcells h' ph 4 /\ wcells h' pa 16)
     s_noexit.

(** The concrete precondition of avcodec_align_dimensions2 at fuzz_get_buffer2's call: the
    context lies below the allocation ceiling, codec_id (+24) is 200 (AV_CODEC_ID_ZERO12V_Y216, outside every special
    list of the function), pix_fmt (+136) is 47, lowres (+720) is 0, and the descriptor and the switch-table entry it
    reads are the image's.  Every clause reads memory below the ceiling, so [pre_local1] holds. *)
Definition AL_PRE (h : hstate) (ctx : Z) : Prop :=
  0 <= ctx /\ ctx + 724 <= alloc_ceiling /\ h4 h (ctx + 24) 200 /\ h4 h (ctx + 136) 47 /\ h4 h (ctx + 720) 0 /\
  img_same h desc 112 /\ img_same h jt 4 /\
  (ctx + 724 <= desc \/ desc + 112 <= ctx + 24) /\ (ctx + 724 <= jt \/ jt + 4 <= ctx + 24).
End c.
End NativeWorldImage.

(** The instances in this binary. *)
Definition PIXDESC47 : Z := CA_pixdesc_yuv422p16.
Definition AL_JT47 : Z := CA_align_jt47.
