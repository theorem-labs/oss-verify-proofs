(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/cgif/cgif_rgb_fuzzer/proofs/lib/YQ07.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and the modules it requires renamed to this library's (the same definitions under other file names). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/FStep.v: its sym_run_toF and sym_run_toF_sound, renamed sym_run_toY and sym_run_toY_sound, for the step sym_stepY. *)
(* sym_stepY: the three new rules over StepX's sym_stepX.
   1. EngAmo's AMO rule (amoadd/amoswap .w/.d) runs first;
   2. otherwise the state is rewritten by EngBr's branch pre-pass (br_pre: add the decided condition to the facts)
      and EngChunk's symbolic chunk split/merge (sym_ss), then sym_stepX runs on it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7 ChunkNorm AlgnA AlgnAF StepX EngAmo EngBr EngChunk.
Import ListNotations.
Open Scope Z_scope.
Section c. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Definition pre_ss (ss : sstate) : sstate := sym_ss tbl (br_pre tbl ss).
Definition sym_stepY (ss : sstate) : sres :=
match amo_step segs tbl ss with
| Some ss' => SRun ss'
| None => sym_stepX segs tbl (pre_ss ss)
end.
Fixpoint sym_run_toY (fuel : nat) (stop_pc : Z) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if ss_pc ss =? stop_pc then (ss, RS_running) else
  match sym_stepY ss with
  | SRun ss' => sym_run_toY f stop_pc ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
Lemma pre_ss_skeleton : forall ss, skeleton (ss_mem (pre_ss ss)) = skeleton (ss_mem ss).
Proof. intros ss. unfold pre_ss. rewrite sym_ss_skeleton, br_pre_mem. reflexivity. Qed.
Lemma st_okF_pre : forall E ss ms, st_okF segs E ss ms -> st_okF segs E (pre_ss ss) ms.
Proof. intros E ss ms H. apply st_okF_sym, st_okF_br_pre. exact H. Qed.
Section g.
Hypothesis Htbl : table_ok segs tbl.
Theorem sym_stepY_sound : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepY ss = SRun ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss ss' ms HS H. unfold sym_stepY in H.
destruct (amo_step segs tbl ss) as [s1|] eqn:Ha.
- injection H as <-. exact (amo_step_sound segs tbl Htbl E ss s1 ms HS Ha).
- destruct (sym_stepX_sound segs tbl Htbl E (pre_ss ss) ss' ms (st_okF_pre E ss ms HS) H) as (ms' & Hst & Hok & Hfr).
  exists ms'. split; [exact Hst|]. split; [exact Hok|].
  eapply frame_of_trans; [symmetry; apply pre_ss_skeleton | apply frame_of_refl | exact Hfr].
Qed.
Lemma sym_stepY_ecall : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepY ss = SEcall ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF_ecall segs E ss' ms'
  /\ ms_mem ms' = ms_mem ms /\ skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros E ss ss' ms HS H. unfold sym_stepY in H.
destruct (amo_step segs tbl ss) as [s1|] eqn:Ha; [discriminate|].
destruct (sym_stepX_ecall segs tbl Htbl E (pre_ss ss) ss' ms (st_okF_pre E ss ms HS) H) as (ms' & Hst & Hok & Hm & Hsk).
exists ms'. split; [exact Hst|]. split; [exact Hok|]. split; [exact Hm|]. rewrite Hsk. apply pre_ss_skeleton.
Qed.
End g.
Lemma sym_stepY_skeleton : forall ss ss',
  sym_stepY ss = SRun ss' -> skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros ss ss' H. unfold sym_stepY in H.
destruct (amo_step segs tbl ss) as [s1|] eqn:Ha.
- injection H as <-. exact (amo_step_skeleton segs tbl ss s1 Ha).
- rewrite (sym_stepX_skeleton segs tbl (pre_ss ss) ss' H). apply pre_ss_skeleton.
Qed.
Section g2.
Hypothesis Htbl : table_ok segs tbl.
Theorem sym_run_toY_sound : forall fuel stop E ss ss' st ms,
st_okF segs E ss ms -> sym_run_toY fuel stop ss = (ss', st) ->
exists ms', msteps segs ms ms' /\
match st with
| RS_ecall => st_okF_ecall segs E ss' ms'
| _ => st_okF segs E ss' ms'
end /\ skeleton (ss_mem ss') = skeleton (ss_mem ss) /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
induction fuel as [|fuel IH]; intros stop E ss ss' st ms HS H; cbn [sym_run_toY] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
- destruct (ss_pc ss =? stop).
{ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl]. }
destruct (sym_stepY ss) as [ss1|ss1|why] eqn:Hs.
+ destruct (sym_stepY_sound Htbl E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hfr1).
pose proof (sym_stepY_skeleton ss ss1 Hs) as Hsk1.
destruct (IH stop E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS' & Hsk & Hfr).
exists ms'. split.
{ eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS'|]. split; [congruence|].
eapply frame_of_trans; [symmetry; exact Hsk1 | exact Hfr1 | exact Hfr].
+ injection H as <- <-.
destruct (sym_stepY_ecall Htbl E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hm & Hsk).
exists ms1. split.
{ eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS1|]. split; [exact Hsk|]. rewrite Hm. apply frame_of_refl.
+ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
Qed.
End g2.
End c.
Print Assumptions sym_run_toY_sound.
