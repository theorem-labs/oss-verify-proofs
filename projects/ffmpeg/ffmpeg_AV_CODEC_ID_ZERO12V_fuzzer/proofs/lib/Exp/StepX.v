(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/cgif/cgif_rgb_fuzzer/proofs/lib/YQ07.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and the modules it requires renamed to this library's (the same definitions under other file names). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/FStep.v: its sym_run_toF and sym_run_toF_sound, renamed sym_run_toX and sym_run_toX_sound, for the step sym_stepX. *)
(* The executor step for the harness run: ChunkNorm's memory rewrite (norm_ss), then AlgnAF's aligned-AND rule over
   Exp7's sym_stepW (FStep's FP step plus the 32-bit add/sub rule). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7 ChunkNorm AlgnA AlgnAF.
Import ListNotations.
Open Scope Z_scope.
Section c. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Definition sym_stepX (ss : sstate) : sres := sym_stepAW segs tbl (norm_ss tbl ss).
Fixpoint sym_run_toX (fuel : nat) (stop_pc : Z) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if ss_pc ss =? stop_pc then (ss, RS_running) else
  match sym_stepX ss with
  | SRun ss' => sym_run_toX f stop_pc ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
Section g.
Hypothesis Htbl : table_ok segs tbl.
Theorem sym_stepX_sound : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepX ss = SRun ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepAW_sound segs tbl Htbl E (norm_ss tbl ss) ss' ms (st_okF_norm segs tbl E ss ms HS) H) as (ms' & Hst & Hok & Hfr).
exists ms'. split; [exact Hst|]. split; [exact Hok|].
eapply frame_of_trans; [symmetry; apply norm_ss_skeleton | apply frame_of_refl | exact Hfr].
Qed.
Lemma sym_stepX_ecall : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepX ss = SEcall ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF_ecall segs E ss' ms'
  /\ ms_mem ms' = ms_mem ms /\ skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepAW_ecall segs tbl Htbl E (norm_ss tbl ss) ss' ms (st_okF_norm segs tbl E ss ms HS) H) as (ms' & Hst & Hok & Hm & ->).
exists ms'. split; [exact Hst|]. split; [exact Hok|]. split; [exact Hm|]. apply norm_ss_skeleton.
Qed.
Lemma sym_stepX_skeleton : forall ss ss',
  sym_stepX ss = SRun ss' -> skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros ss ss' H. rewrite (sym_stepAW_skeleton segs tbl (norm_ss tbl ss) ss' H). apply norm_ss_skeleton.
Qed.
Theorem sym_run_toX_sound : forall fuel stop E ss ss' st ms,
st_okF segs E ss ms -> sym_run_toX fuel stop ss = (ss', st) ->
exists ms', msteps segs ms ms' /\
match st with
| RS_ecall => st_okF_ecall segs E ss' ms'
| _ => st_okF segs E ss' ms'
end /\ skeleton (ss_mem ss') = skeleton (ss_mem ss) /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
induction fuel as [|fuel IH]; intros stop E ss ss' st ms HS H; cbn [sym_run_toX] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
- destruct (ss_pc ss =? stop).
{ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl]. }
destruct (sym_stepX ss) as [ss1|ss1|why] eqn:Hs.
+ destruct (sym_stepX_sound E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hfr1).
pose proof (sym_stepX_skeleton ss ss1 Hs) as Hsk1.
destruct (IH stop E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS' & Hsk & Hfr).
exists ms'. split.
{ eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS'|]. split; [congruence|].
eapply frame_of_trans; [symmetry; exact Hsk1 | exact Hfr1 | exact Hfr].
+ injection H as <- <-.
destruct (sym_stepX_ecall E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hm & Hsk).
exists ms1. split.
{ eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS1|]. split; [exact Hsk|]. rewrite Hm. apply frame_of_refl.
+ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
Qed.
End g.
End c.
Print Assumptions sym_run_toX_sound.
