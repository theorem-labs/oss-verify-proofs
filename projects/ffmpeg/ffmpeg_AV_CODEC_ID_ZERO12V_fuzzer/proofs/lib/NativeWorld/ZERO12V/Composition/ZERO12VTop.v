(* SPDX-License-Identifier: MIT *)
(* Layer D (composition).  The top of the ZERO12V proof, stated from the first scaffold onward and kept compiling.

   Goal (the same two results VNULL's VExactFinal proves for its image):
     - Statements.plain_halts, the published halting statement for this plain image, and
     - exact per-call preservation of the multiset of live (address, size) blocks, in the harness contract form
       (zero12v_contract_exact_on, VNULL's vnull_contract_exact_on with ZERO12V's harness invariant).

   Everything not yet proved is a field of the record ZERO12VOpen; zero12v_final_of_open derives both results from it.
   No field is assumed anywhere else.  As pieces close, fields are removed and the README's Open list (copied from this
   record by tools/ffmpeg-main/zero12v_index.py) shrinks with them.

   The allocator invariant IP and bound Bd of the harness contract are parameters: VNULL's driver proof establishes
   one admissible pair (ZERO12VNetStart.RIa / BdA, at most 2 large live mappings); ZERO12V's frame planes may need a wider
   bound, which then needs its own driver_RI proof (the premise of zero12v_final_of_open). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VHI.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VHI.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VNetStart.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZNet.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation tgt_API := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx) (only parsing).
Local Notation tgt_harness_contract_r := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZNet.tgt_harness_contract_r native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05 YO10 YI16 YK02 YK0o YK0s.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0i YL0s.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YI14 YI5b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO05 YH03 YL00 YI06 YO09 YO0j YO0m YO0o YO0l YO0k YO03 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1c.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib Require Import ZComplete ZAllocator ZNet.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.VFinish Require Import ExactBlocks.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

(** The per-call no-leak count: no more user blocks after the call than before (VNULL's no_leak). *)
Definition zero12v_no_leak (A A' : astate) : Prop := (length (user_blocks A') <= length (user_blocks A))%nat.

(** The harness contract at LLVMFuzzerTestOneInput with the leak clause, restricted to payload lengths [P n]. *)
Definition zero12v_contract_nl_on (IP : RunCeil -> astate -> Prop) (Bd : rbound) (P : Z -> Prop) : Prop :=
  forall (rc : RunCeil) (fx : FPState) L A regs mem md p n pl b (K : lleaf -> TSet),
  P n ->
  lib_pre_xr (LS:=net_shape Bd) (SH:=src0_sink_head) (SK:=src0_sink) src0_msyms ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx) rc) (zero12v_HI zsegs) (IP rc)
    LIB_STACK EMPTY L A regs mem md RA_LIB p n pl b ->
  frm_zero fp_csr ->
  (forall (l : lleaf) (c' : config),
    (exists (fx' : FPState) L' A' regs' mem' md',
      c' = mkCfg (@mkst fx' regs' (Z_to_bv 64 RA_LIB) mem' (seg_rom zsegs)) md' /\
      frm_zero (@fp_csr fx') /\
      lib_post_xr (LS:=net_shape Bd) (SH:=src0_sink_head) (SK:=src0_sink) src0_msyms ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx) rc) (zero12v_HI zsegs)
        (IP rc) LIB_STACK L A regs mem md p n b l L' A' regs' mem' md' /\ zero12v_no_leak A A') ->
    realizes zsegs c' (K l)) ->
  realizes zsegs (mkCfg (mkst regs (Z_to_bv 64 LIBPC) mem (seg_rom zsegs)) md) (@LIBK (net_shape Bd) pl (m_fs md) K).

(** The same with exact preservation of the live (address, size) multiset in place of the count. *)
Definition zero12v_contract_exact_on (IP : RunCeil -> astate -> Prop) (Bd : rbound) (P : Z -> Prop) : Prop :=
  forall (rc : RunCeil) (fx : FPState) L A regs mem md p n pl b (K : lleaf -> TSet),
  P n ->
  lib_pre_xr (LS:=net_shape Bd) (SH:=src0_sink_head) (SK:=src0_sink) src0_msyms ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx) rc) (zero12v_HI zsegs) (IP rc)
    LIB_STACK EMPTY L A regs mem md RA_LIB p n pl b ->
  frm_zero fp_csr ->
  (forall (l : lleaf) (c' : config),
    (exists (fx' : FPState) L' A' regs' mem' md',
      c' = mkCfg (@mkst fx' regs' (Z_to_bv 64 RA_LIB) mem' (seg_rom zsegs)) md' /\
      frm_zero (@fp_csr fx') /\
      lib_post_xr (LS:=net_shape Bd) (SH:=src0_sink_head) (SK:=src0_sink) src0_msyms ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx) rc) (zero12v_HI zsegs)
        (IP rc) LIB_STACK L A regs mem md p n b l L' A' regs' mem' md' /\
      Permutation (live_block_pairs L A) (live_block_pairs L' A')) ->
    realizes zsegs c' (K l)) ->
  realizes zsegs (mkCfg (mkst regs (Z_to_bv 64 LIBPC) mem (seg_rom zsegs)) md) (@LIBK (net_shape Bd) pl (m_fs md) K).

Lemma zero12v_nl_split : forall IP Bd,
  zero12v_contract_nl_on IP Bd (fun n => n <= 1024) -> zero12v_contract_nl_on IP Bd (fun n => 1024 < n) ->
  zero12v_contract_nl_on IP Bd (fun _ => True).
Proof.
intros IP Bd HS HL rc fx L A regs mem md p n pl b K _ Hpre Hf HK. destruct (Z_le_gt_dec n 1024) as [Hn|Hn].
- exact (HS rc fx L A regs mem md p n pl b K Hn Hpre Hf HK).
- assert (Hn' : 1024 < n) by lia. exact (HL rc fx L A regs mem md p n pl b K Hn' Hpre Hf HK).
Qed.

Lemma zero12v_harness_of_nl : forall IP Bd,
  zero12v_contract_nl_on IP Bd (fun _ => True) -> tgt_harness_contract_r (zero12v_HI zsegs) IP Bd.
Proof.
intros IP Bd H rc fx L A regs mem md p n pl b K Hpre Hf HK.
apply (H rc fx L A regs mem md p n pl b K I Hpre Hf).
intros l c' (fx' & L' & A' & regs' & mem' & md' & Hc & Hf' & Hpost & _).
apply HK. exists fx', L', A', regs', mem', md'. exact (conj Hc (conj Hf' Hpost)).
Qed.

(** VNULL's vnull_exact_of_count, over ZERO12V's contract. *)
Theorem zero12v_exact_of_count : forall IP Bd P,
  zero12v_contract_nl_on IP Bd P -> zero12v_contract_exact_on IP Bd P.
Proof.
intros IP Bd P H rc fx L A regs mem md p n pl b K Hn Hpre Hfrm HK.
pose proof Hpre as [[[HP _] _] _].
destruct HP as (HM & HW & _).
assert (HL : layout_ok L A).
{ exact (mc_layout _ _ _ _ _ (proj1 HM)). }
apply (H rc fx L A regs mem md p n pl b K Hn Hpre Hfrm).
intros l c' (fx' & L' & A' & regs' & mem' & md' & Hc & Hfrm' & Hpost & HC).
apply HK. exists fx', L', A', regs', mem', md'.
split; [exact Hc|]. split; [exact Hfrm'|]. split; [exact Hpost|].
apply (exact_blocks_of_count_and_preservation L A L' A' HW HL HC).
destruct Hpost as [[HkeepPost _] _].
destruct HkeepPost as (_ & _ & _ & _ & _ & _ & _ & Hkeep & _).
exact Hkeep.
Qed.

End NativeWorldImage.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YM05 YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO09 YO0o.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib Require Import ZNet ZAllocator.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VHI ZERO12VNetStart.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage OfficialEntryFacts.
Open Scope Z_scope.

(** The open obligations of the whole ZERO12V proof.  This record is the complete list: the README's Open section is
    generated from it.  Each field is a statement about the binary that is not yet proved. *)
Record ZERO12VOpen (IP : RunCeil -> astate -> Prop) (Bd : rbound) : Prop := {
  (* Harness contract for CLI payloads of at most 1024 bytes (no option trailer: width = height = 0; the codec is
     still opened and every non-empty packet reaches decode_frame, whose ff_get_buffer call is expected to
     fail on the zero dimensions; that is to be proved, not assumed). *)
  open_small_half : forall image : NativeRunImage, @zero12v_contract_nl_on image IP Bd (fun n => n <= 1024);
  (* Harness contract for payloads above 1024 bytes (option trailer, real frames, ff_get_buffer/fuzz_get_buffer2,
     decode_frame's loops, frame cleanup).  Route under comparison: VNULL's cut graph with the decoder inlined,
     or a generic harness theorem over Specs/CodecInterface.codec_interface (README, Open, item 3). *)
  open_large_half : forall image : NativeRunImage, @zero12v_contract_nl_on image IP Bd (fun n => 1024 < n)
}.

(** The top theorem: halting and exact per-call no-leak from the open obligations, for any allocator invariant whose
    driver-side establishment is proved. *)
Theorem zero12v_final_of_open : forall (IP : RunCeil -> astate -> Prop) (Bd : rbound),
  driver_RI IP ->
  ZERO12VOpen IP Bd ->
  Statements.plain_halts /\
  (forall image : NativeRunImage, @zero12v_contract_exact_on image IP Bd (fun _ => True)).
Proof.
intros IP Bd HRI [HS HL]. split.
- apply (plain_halts_from_harness_r (fun image => zero12v_HI (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs image)) (fun _ => IP) Bd).
  + intros image. apply zero12v_hi_local.
  + intros image. apply zero12v_hw_check.
  + intros image. apply zero12v_HI_img.
  + intros image. exact HRI.
  + intros image. apply zero12v_harness_of_nl, zero12v_nl_split; [apply HS | apply HL].
- intros image. apply zero12v_exact_of_count, zero12v_nl_split; [apply HS | apply HL].
Qed.

(** The same with VNULL's driver bound (RIa, BdA), whose driver-side establishment is already proved. *)
Theorem zero12v_final_netbound :
  ZERO12VOpen RIa BdA ->
  Statements.plain_halts /\
  (forall image : NativeRunImage, @zero12v_contract_exact_on image RIa BdA (fun _ => True)).
Proof.
intros H. apply zero12v_final_of_open; [apply net_driver_RI | exact H].
Qed.

Print Assumptions zero12v_final_of_open.
