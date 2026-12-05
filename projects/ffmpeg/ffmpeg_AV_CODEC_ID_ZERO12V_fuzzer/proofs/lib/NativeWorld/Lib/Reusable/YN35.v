From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation src0tbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx) (only parsing).
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YN35.v, with its module paths and addresses changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YN35.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YN35.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YP0n.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP09 YP02 YP0l YP0k YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope bv_scope.
Open Scope Z_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Definition SRC1_EXIT : Z := (AX_exit).
Definition SRC1_STDIO_WRITE : Z := (AX___stdio_write).
Definition SRC1_CLOSE_STDOUT_RET : Z := (AX___stdio_exit_needed_b0).
Definition SRC1_STDOUT_FILE : Z := (AX___stdout_FILE).
Section b.
Variable segs : list Segment.
Variable tbl : ctable.
Hypothesis tbl_ok : table_ok segs tbl.
Definition exit_run_check (ss : sstate) (code : Z) : bool :=
match sym_runN segs tbl FUEL ss with
| (ss', RS_ecall) =>
match sr_get (ss_regs ss') 17, sr_get (ss_regs ss') 10, ss_resv ss' with
| SLit no, SLit c, None => ((no =? 93) || (no =? 94)) && (c =? code)
| _, _, _ => false
end
| _ => false
end.
Theorem realizes_exit_by_run : forall E ss ms model code,
st_ok segs E ss ms ->
0 <= code < 256 ->
exit_run_check ss code = true ->
m_halted model = None -> m_vm_lazy model = [] ->
realizes segs (mkCfg ms model) (t_exit (Z_to_bv 64 code) (m_fs model)).
Proof.
intros E ss ms model code HS Hcode Hchk Hh Hlz. unfold exit_run_check in Hchk.
destruct (sym_runN segs tbl FUEL ss) as [ss' st] eqn:Hrun.
destruct st; try discriminate.
destruct (sr_get (ss_regs ss') 17) as [no| | | | | | | | | |] eqn:H17; try discriminate.
destruct (sr_get (ss_regs ss') 10) as [c| | | | | | | | | |] eqn:H10; try discriminate.
destruct (ss_resv ss') eqn:Hrv; try discriminate.
apply andb_prop in Hchk as [Hno Hc]. apply Z.eqb_eq in Hc. subst c.
eapply (rz_run_ecall segs tbl tbl_ok FUEL E ss ss' ms model _ Hh Hlz HS Hrun).
intros ms' HS' _.
apply (rz_sym_exit segs E ss' ms' model code Hh Hlz HS' Hrv).
- rewrite H17. cbn [sv_denot]. apply orb_prop in Hno as [Hno|Hno]; apply Z.eqb_eq in Hno; subst no;
[left | right]; reflexivity.
- rewrite H10. reflexivity.
- exact Hcode.
Qed.
Definition run_to_check (stop : Z) (ss : sstate) : option sstate :=
match sym_run_toN segs tbl FUEL stop ss with
| (ss', RS_running) => if ss_pc ss' =? stop then Some ss' else None
| _ => None
end.
Theorem realizes_run_to : forall stop E ss ss1 ms model T,
st_ok segs E ss ms ->
run_to_check stop ss = Some ss1 ->
m_halted model = None -> m_vm_lazy model = [] ->
(forall ms1, st_ok segs E ss1 ms1 ->
frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms1) ->
realizes segs (mkCfg ms1 model) T) ->
realizes segs (mkCfg ms model) T.
Proof using native_image_ctx tbl_ok.
intros stop E ss ss1 ms model T HS Hchk Hh Hlz K. unfold run_to_check in Hchk.
destruct (sym_run_toN segs tbl FUEL stop ss) as [ss' st] eqn:Hrun.
destruct st; try discriminate.
destruct (ss_pc ss' =? stop); [|discriminate]. injection Hchk as ->.
exact (rz_run_to_running segs tbl tbl_ok FUEL stop E ss ss1 ms model T Hh Hlz HS Hrun K).
Qed.
End b.
Theorem src0_exit : forall E ss ms model code,
st_ok src0segs E ss ms ->
0 <= code < 256 ->
exit_run_check src0segs src0tbl ss code = true ->
m_halted model = None -> m_vm_lazy model = [] ->
realizes src0segs (mkCfg ms model) (t_exit (Z_to_bv 64 code) (m_fs model)).
Proof using native_image_ctx. exact (realizes_exit_by_run src0segs src0tbl src0tbl_ok). Qed.
Theorem src0_exit_to_flush : forall E ss ss1 ms model T,
st_ok src0segs E ss ms ->
run_to_check src0segs src0tbl SRC1_STDIO_WRITE ss = Some ss1 ->
m_halted model = None -> m_vm_lazy model = [] ->
(forall ms1, st_ok src0segs E ss1 ms1 ->
frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms1) ->
realizes src0segs (mkCfg ms1 model) T) ->
realizes src0segs (mkCfg ms model) T.
Proof. exact (realizes_run_to src0segs src0tbl src0tbl_ok SRC1_STDIO_WRITE). Qed.
End a.
Ltac src0_exit_tac HS :=
first
[ lazymatch type of HS with st_ok _ ?E ?ss ?ms =>
lazymatch goal with |- realizes _ (mkCfg _ ?model) (t_exit (Z_to_bv 64 ?code) _) =>
apply (src0_exit E ss ms model code HS); [lia | vm_compute; reflexivity | assumption | assumption]
end end
| sym_run_with constr:(src0tbl_ok) HS; sym_exit_with HS ].
Section d. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
End d.

End NativeWorldImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YP0n.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP09 YP02 YP0l YP0k YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Ltac src0_exit_tac HS :=
first
[ lazymatch type of HS with st_ok _ ?E ?ss ?ms =>
lazymatch goal with |- realizes _ (mkCfg _ ?model) (t_exit (Z_to_bv 64 ?code) _) =>
apply (src0_exit E ss ms model code HS); [lia | vm_compute; reflexivity | assumption | assumption]
end end
| sym_run_with constr:(src0tbl_ok) HS; sym_exit_with HS ].
