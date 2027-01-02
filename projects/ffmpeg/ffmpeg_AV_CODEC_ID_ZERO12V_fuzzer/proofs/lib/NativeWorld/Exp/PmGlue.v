(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0d.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO0d.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; musl's vmlock, which this binary's __vm_wait reads and zlib's binary does not link, added to the static memory the proofs track, and the proofs extended to it; the fuzz target's own globals that its harness writes or reads (ms_hw, ms_hr) added. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0d.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YO0d.v: its malloc_leaf, renamed pm_leaf and restated for posix_memalign, which returns 0 and stores the block's address; the rest is new. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlNull.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlProof.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Exp5.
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
Local Notation auxv_pre_ext := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.auxv_pre_ext native_image_ctx) (only parsing).
Local Notation bytes_are := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are native_image_ctx) (only parsing).
Local Notation bytes_frame := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlGlue.bytes_frame native_image_ctx) (only parsing).
Local Notation errno_low := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.errno_low native_image_ctx) (only parsing).
Local Notation libc_low := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.libc_low native_image_ctx) (only parsing).
Local Notation pm0_SR := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPost.pm0_SR native_image_ctx) (only parsing).
Local Notation pm1_SR := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPost.pm1_SR native_image_ctx) (only parsing).
Local Notation pm_pre_SR := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.pm_pre_SR native_image_ctx) (only parsing).
Local Notation post_compose := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.post_compose native_image_ctx) (only parsing).
Local Notation src0_aligned16 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlGlue.src0_aligned16 native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation writable_off_img_present := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.writable_off_img_present native_image_ctx) (only parsing).
(* posix_memalign(res, 16, n) meets its contract: the entry run (PmPre), aligned_alloc's contract (AlGlue), the two
   return runs (PmPost), joined by post_compose (PostK). The block's address is stored at res; on 0 res is untouched. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlGlue PostK PmPre PmPost.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Definition PM_STACK : Z := CALLOC_STACK + 16.
Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variable B : malloc_syms.
Variable MR : MR_t.
Let segs := ms_segs B.
(* the bytes posix_memalign itself writes above its stack: res, when it stores a block there *)
Definition pm_E (res : Z) (r : option sptr * astate) (a : Z) : Prop :=
  match fst r with Some _ => res <= a < res + 8 | None => False end.
Definition pm_leaf (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model) (n res : Z)
(r : option sptr * astate) (c' : config) : Prop :=
exists L' regs' mem' md',
c' = mkCfg (mkst regs' (getr regs 1) mem' (seg_rom segs)) md' /\
call_post_k B MR PM_STACK L A regs mem md (pm_E res r) L' (snd r) regs' mem' md' /\
match fst r with
| None => user_blocks (snd r) = user_blocks A
| Some q => getr regs' 10 = Z_to_bv 64 0 /\ ptr_addr L' q <> 0 /\
(exists l1 l2, user_blocks (snd r) = l1 ++ (q, n) :: l2 /\ user_blocks A = l1 ++ l2) /\
(allzero_block (snd r) q = true ->
forall i, 0 <= i < n -> mbyte segs mem' (ptr_addr L' q + i) = Some (Z_to_bv 8 0)) /\
word_mem segs mem' res (ptr_addr L' q) /\ (forall a, res <= a < res + 8 -> writable_at segs mem' a)
end.
(* posix_memalign(res, 16, n) at pc, with __malloc_replaced (at repl) zero and res above the stack *)
Definition pm16_realizes (pc repl : Z) : Prop :=
forall L A regs mem md n res,
call_pre_k B MR PM_STACK L A regs mem md ->
getr regs 10 = Z_to_bv 64 res -> getr regs 11 = Z_to_bv 64 16 -> getr regs 12 = Z_to_bv 64 n ->
0 < n < MMAP_THRESHOLD -> spZ regs <= res -> res + 8 <= 2 ^ 64 ->
(forall i, 0 <= i < 8 -> writable_at segs mem (res + i)) ->
(forall i, 0 <= i < 4 -> mbyte segs mem (repl + i) = Some (Z_to_bv 8 0)) ->
mreal segs (mkCfg (mkst regs (Z_to_bv 64 pc) mem (seg_rom segs)) md)
(malloc n A)
(pm_leaf L A regs mem md n res).
End c.
Section g. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Notation B := src0_msyms.
Theorem src0_pm16 : malloc_realizes B (MRx B) -> pm16_realizes B (MRx B) PM_ENTRY REPL.
Proof.
intros HM L A regs mem md n res PRE H10 H11 H12 Hn Hr1 Hr2 Hwr Hrepl.
pose proof PRE as (MX & HW & HB & Hret & Hal & Hceil & Hsp63 & Hstk & Htp & Herr & Hauxv).
pose proof (MRx_MRc _ _ _ _ _ MX) as M. destruct (mc_md _ _ _ _ _ M) as (Hh & Hlz & Hmat).
pose proof alloc_ceiling_val as ACV. pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.errno_low as EL. pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.img_low as IL. pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.libc_low as LL.
change (ms_segs B) with src0segs in *.
unfold PM_STACK, CALLOC_STACK, ALLOC_STACK in Hceil, Hstk.
assert (HSP0 : 0 <= spZ regs) by (unfold spZ; apply bv_unsigned_in_range).
assert (Hres : bv_unsigned (getr regs 10) = res) by (rewrite H10; apply u64_lit; lia).
eapply mreal_SR_pre.
{ apply (pm_pre_SR regs mem md H11).
  - unfold spZ in *. lia.
  - intros a Ha. apply Hstk. lia.
  - exact Hh. - exact Hlz. }
intros c' (regs1 & mem1 & -> & R1 & R2 & R8 & R10 & R11 & R9 & RC & Fm & Wm & B0 & B8).
assert (SP1 : spZ regs1 = spZ regs - 16) by (unfold spZ at 1; rewrite R2; apply u64_lit; lia).
assert (Fm' : forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - 16 <= a < spZ regs) ->
  mbyte src0segs mem1 a = mbyte src0segs mem a /\ (writable_at src0segs mem1 a <-> writable_at src0segs mem a)).
{ intros a Ha Hn'. assert (E : mem1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)) by (apply Fm; rewrite u64_lit by lia; exact Hn').
  unfold mbyte, writable_at, wview. rewrite E. tauto. }
assert (PRE1 : call_pre_k B (MRx B) CALLOC_STACK L A regs1 mem1 md).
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
  rewrite SP1. split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity|]. split; [unfold CALLOC_STACK, ALLOC_STACK; lia|]. split; [lia|].
  split.
  { intros a Ha. unfold CALLOC_STACK, ALLOC_STACK in Ha. destruct (Z_lt_dec a (spZ regs - 16)) as [Hlt|Hge].
    - apply (proj2 (proj2 (Fm' a ltac:(lia) ltac:(lia)))). apply Hstk. lia.
    - apply Wm. lia. }
  split; [exact (eq_trans (RC 4%nat ltac:(cbn; tauto)) Htp)|].
  split.
  { intros a Ha. apply (proj2 (proj2 (Fm' a ltac:(lia) ltac:(lia)))). apply Herr. exact Ha. }
  intros Hid. apply (auxv_pre_mono B (ly_sec L) (spZ regs)); [lia|].
  apply (auxv_pre_ext (ly_sec L) (spZ regs) mem); [| | exact (Hauxv Hid)].
  - intros x Hx. apply Fm'; lia.
  - intros x Hx. apply Fm'; lia. }
eapply mreal_SR_post.
{ apply (src0_aligned16 HM L A regs1 mem1 md n PRE1); [exact R10 | rewrite R11; exact H12 | lia |].
  change (ms_segs B) with src0segs. intros i Hi. rewrite (proj1 (Fm' (REPL + i) ltac:(unfold REPL; lia) ltac:(unfold REPL; lia))). apply Hrepl. exact Hi. }
intros [r A'] c' (L' & regs' & mem' & md' & -> & POST & LEAF). cbn [fst snd] in LEAF |- *.
rewrite R1.
pose proof POST as (MX' & HW' & HB' & LE & PA & PRS & VM & FR & BLK & SCR).
pose proof (MRx_MRc _ _ _ _ _ MX') as M'. destruct (mc_md _ _ _ _ _ M') as (Hh' & Hlz' & Hmat').
change (ms_segs B) with src0segs in *.
assert (SP' : spZ regs' = spZ regs - 16) by (unfold spZ at 1; rewrite <- SP1; unfold spZ; rewrite <- bv5_2, (PRS 2 ltac:(unfold callee_saved; lia)); reflexivity).
assert (PR : forall k : Z, callee_saved k -> getr regs' (Z_to_bv 5 k) = getr regs1 (Z_to_bv 5 k)) by exact PRS.
assert (G8 : getr regs' 8 = Z_to_bv 64 res).
{ replace (8%bv : bv 5) with (Z_to_bv 5 8) by (apply bv_eq; reflexivity). rewrite (PR 8 ltac:(unfold callee_saved; lia)).
  replace (Z_to_bv 5 8) with (8%bv : bv 5) by (apply bv_eq; reflexivity). rewrite R8. exact H10. }
assert (G9 : getr regs' 9 = getr regs 9).
{ replace (9%bv : bv 5) with (Z_to_bv 5 9) by (apply bv_eq; reflexivity). rewrite (PR 9 ltac:(unfold callee_saved; lia)).
  replace (Z_to_bv 5 9) with (9%bv : bv 5) by (apply bv_eq; reflexivity). exact R9. }
assert (G4 : getr regs' 4 = Z_to_bv 64 TP).
{ change (4%bv : bv 5) with (nat_to_reg 4). rewrite (pres_rest _ _ PRS 4 ltac:(cbn; tauto)), (RC 4%nat ltac:(cbn; tauto)). exact Htp. }
(* memory at and above posix_memalign's sp is as it was before aligned_alloc *)
assert (FRm : forall x, spZ regs - 16 <= x < 2 ^ 64 ->
  mbyte src0segs mem' x = mbyte src0segs mem1 x /\ (writable_at src0segs mem1 x <-> writable_at src0segs mem' x)).
{ intros x Hx.
  assert (No : ~ owned B L A x) by (intros Ho; pose proof (owned_low B L A mem md x M Ho); lia).
  assert (No' : ~ owned B L' A' x) by (intros Ho; pose proof (owned_low B L' A' mem' md' x M' Ho); lia).
  apply (FR x ltac:(left; lia) No No'); [| exact (fun h => h)].
  intros [Hs|Hs]; [rewrite SP1 in Hs; unfold CALLOC_STACK, ALLOC_STACK in Hs; lia | lia]. }
assert (Bf : forall o v, 0 <= o <= 8 -> bytes_are mem1 (spZ regs - 16 + o) 8 v -> bytes_are mem' (spZ regs' + o) 8 v).
{ intros o v Ho Hb. rewrite SP'. apply (bytes_frame mem1); [|exact Hb]. intros k Hk. apply FRm. lia. }
assert (Hb0 : bytes_are mem' (spZ regs') 8 (xp regs 8)).
{ rewrite <- (Z.add_0_r (spZ regs')). apply (Bf 0); [lia|]. rewrite Z.add_0_r. exact B0. }
assert (Hb8 : bytes_are mem' (spZ regs' + 8) 8 (xp regs 1)) by (apply (Bf 8); [lia | exact B8]).
assert (Hvals : 0 <= xp regs 8 < 2 ^ 64 /\ 0 <= xp regs 1 < 2 ^ 64)
  by (pose proof (xp_range regs 8); pose proof (xp_range regs 1); lia).
assert (Hret1 : Hoare.ret_ok (Z_to_bv 64 (xp regs 1))) by (rewrite regp; exact Hret).
assert (RA : Z_to_bv 64 (xp regs 1) = getr regs 1) by (rewrite regp; reflexivity).
assert (Hsp' : spZ regs' mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs' < 2 ^ 63)
  by (rewrite SP'; split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity | lia]).
assert (Pfin : forall regs'', getr regs'' 2 = Z_to_bv 64 (spZ regs' + 16) -> getr regs'' 8 = Z_to_bv 64 (xp regs 8) ->
  getr regs'' 9 = getr regs' 9 ->
  (forall i, In i callee_rest -> getr regs'' (nat_to_reg i) = getr regs' (nat_to_reg i)) -> regs_preserved regs regs'').
{ intros regs'' Q2 Q8 Q9 QC. apply pres_intro.
  - rewrite Q2, SP'. replace (spZ regs - 16 + 16) with (spZ regs) by lia. unfold spZ. apply Z_to_bv_bv_unsigned.
  - rewrite Q8. apply (regp regs 8).
  - rewrite Q9. exact G9.
  - intros i Hi. rewrite (QC i Hi), (pres_rest _ _ PRS i Hi). exact (RC i Hi). }
destruct r as [q|].
- (* a block: posix_memalign stores it at res and returns 0 *)
  destruct LEAF as (Ha0 & Hnz & (l1 & l2 & Hl1 & Hl2) & Hzero).
  assert (Hin : In (q, n) (user_blocks A')) by (rewrite Hl1; apply in_or_app; right; left; reflexivity).
  destruct (blocks_facts B L' A' mem' md' q n 0 M' Hin ltac:(lia)) as (_ & Hq1 & Hq2 & _).
  assert (Hu10 : bv_unsigned (getr regs' 10) = ptr_addr L' q) by (rewrite Ha0; apply u64_lit; lia).
  assert (Hwr' : forall i, 0 <= i < 8 -> writable_at src0segs mem' (bv_unsigned (getr regs' 8) + i)).
  { intros i Hi. rewrite G8, u64_lit by lia. apply (proj2 (FRm (res + i) ltac:(lia))).
    apply (proj2 (proj2 (Fm' (res + i) ltac:(lia) ltac:(lia)))). apply Hwr. exact Hi. }
  eapply SR_mono.
  { apply (pm1_SR regs' mem' md' (xp regs 8) (xp regs 1) Hsp' Hvals Hb0 Hb8 Hret1).
    - rewrite Hu10. lia.
    - rewrite G8, u64_lit by lia. lia.
    - exact Hwr'.
    - exact Hh'. - exact Hlz'. }
  rewrite G8, u64_lit by lia. rewrite Hu10.
  intros c'' (regs'' & mem'' & -> & Qm & Qw & Qb & Q10 & Q2 & Q8 & Q9 & QC).
  assert (Qeq : forall z, 0 <= z < 2 ^ 64 -> ~ (res <= z < res + 8) -> mem'' (Z_to_bv 64 z) = mem' (Z_to_bv 64 z))
    by (intros z Hz Hn'; apply Qm; rewrite u64_lit by lia; exact Hn').
  exists L', regs'', mem'', md'. split; [rewrite RA; reflexivity|].
  split.
  { apply (post_compose CALLOC_STACK 16 (pm_E res (Some q, A')) L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem'');
      try (unfold CALLOC_STACK, ALLOC_STACK; lia); try assumption.
    - intros z Hz. cbn [pm_E fst] in Hz. lia.
    - intros z Hz Hn' _. cbn [pm_E fst] in Hn'. unfold mbyte. rewrite (Qeq z Hz Hn'). reflexivity.
    - intros z Hz _ (b & Hb). destruct (Z_lt_dec z res) as [Hlt|Hge]; [| destruct (Z_lt_dec z (res + 8)) as [Hlt'|Hge']].
      + exists b. rewrite (Qeq z Hz ltac:(lia)). exact Hb.
      + apply writable_off_img_present; [exact Hz | unfold in_img1; lia | apply Qw; lia].
      + exists b. rewrite (Qeq z Hz ltac:(lia)). exact Hb.
    - intros z Hz Hn' _. cbn [pm_E fst] in Hn'. unfold writable_at, wview. rewrite (Qeq z Hz Hn'). reflexivity.
    - intros a Ha. assert (Ew : writable_at src0segs mem'' a <-> writable_at src0segs mem' a)
        by (unfold writable_at, wview; rewrite (Qeq a ltac:(lia) ltac:(lia)); reflexivity).
      apply Ew. apply (proj2 (FRm a ltac:(lia))). apply Wm. exact Ha.
    - apply Pfin; [exact Q2 | exact Q8 | exact Q9 | exact QC]. }
  split; [exact Q10|]. split; [exact Hnz|]. split; [exists l1, l2; split; assumption|].
  split.
  { intros HZ i Hi. destruct (blocks_facts B L' A' mem' md' q n i M' Hin Hi) as (_ & _ & Hhi' & _).
    unfold mbyte. rewrite (Qeq (ptr_addr L' q + i) ltac:(lia) ltac:(lia)). apply Hzero; [exact HZ | exact Hi]. }
  split; [intros k Hk; exact (Qb k Hk) | exact Qw].
- (* 0: posix_memalign returns errno and leaves res alone *)
  destruct LEAF as (Ha0 & Hub).
  eapply SR_mono.
  { apply (pm0_SR regs' mem' md' (xp regs 8) (xp regs 1) Hsp' Hvals Hb0 Hb8 Hret1 Ha0 G4 Hh' Hlz'). }
  intros c'' (regs'' & mem'' & -> & Qm & Q2 & Q8 & Q9 & QC).
  exists L', regs'', mem'', md'. split; [rewrite RA; reflexivity|].
  split; [| exact Hub].
  apply (post_compose CALLOC_STACK 16 (pm_E res (None, A')) L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem'');
    try (unfold CALLOC_STACK, ALLOC_STACK; lia); try assumption.
  + intros z Hz. cbn [pm_E fst] in Hz. destruct Hz.
  + intros z _ _ _. unfold mbyte. rewrite Qm. reflexivity.
  + intros z _ _ (b & Hb). exists b. rewrite Qm. exact Hb.
  + intros z _ _ _. unfold writable_at, wview. rewrite Qm. reflexivity.
  + intros a Ha. assert (Ew : writable_at src0segs mem'' a <-> writable_at src0segs mem' a)
      by (unfold writable_at, wview; rewrite Qm; reflexivity).
    apply Ew. apply (proj2 (FRm a ltac:(lia))). apply Wm. exact Ha.
  + apply Pfin; [exact Q2 | exact Q8 | exact Q9 | exact QC].
Qed.
End g.
Print Assumptions src0_pm16.

End NativeWorldImage.
