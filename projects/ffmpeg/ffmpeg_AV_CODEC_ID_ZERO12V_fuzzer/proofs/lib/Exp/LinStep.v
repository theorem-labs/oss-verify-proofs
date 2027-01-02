(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/cgif/cgif_rgb_fuzzer/proofs/lib/YQ07.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and the modules it requires renamed to this library's (the same definitions under other file names). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/FStep.v: its sym_run_toF and sym_run_toF_sound, renamed sym_run_toL and sym_run_toL_sound, for the step sym_stepL. *)
(* LinStep: the linear facts in branch decisions, as a pre-pass like EngBr.br_pre.
   br_preL: at a branch that neither decide_cond2 nor decideY decides but LinFM.decideL does, the decided condition is
   added to the facts; the unchanged step then takes one side (cond_assumed).  Only the facts change, and the added
   condition holds, so st_okF is kept.  sym_stepL = sym_stepY after br_preL, and sym_run_toL_sound as for Y. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7 ChunkNorm AlgnA AlgnAF StepX EngAmo EngBr EngChunk EngY LinFM.
Import ListNotations.
Open Scope Z_scope.

Definition decide_addL (G : facts) (c : branch_cond) (a b : sv) : facts :=
match decide_cond2 G c a b with
| Some _ => G
| None =>
  match decideY G c a b with
  | Some _ => G
  | None =>
    match decideL G c a b with
    | Some true => EngBr.add_cond G (mkAC c a b)
    | Some false => EngBr.add_cond G (mkAC (neg_bc c) a b)
    | None => G
    end
  end
end.
Lemma decide_addL_ok : forall E G c a b, facts_ok E G -> facts_ok E (decide_addL G c a b).
Proof.
intros E G c a b HG. unfold decide_addL.
destruct (decide_cond2 G c a b); [exact HG|]. destruct (decideY G c a b); [exact HG|].
destruct (decideL G c a b) as [[|]|] eqn:Hd; [| |exact HG]; apply add_cond_ok; try exact HG;
  unfold acond_ok; cbn [ac_c ac_a ac_b]; pose proof (decideL_sound E G c a b _ HG Hd) as Ht.
- exact Ht.
- rewrite branch_taken_neg, Ht. reflexivity.
Qed.

Section d. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Definition br_preL (ss : sstate) : sstate :=
match clookup tbl (ss_pc ss) with
| None => ss
| Some wz =>
  match decode_any (Z_to_bv 32 wz) with
  | Some (Branch c rs1 rs2 _, _) =>
    mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) (ss_mem ss) (ss_resv ss)
      (decide_addL (ss_facts ss) c (sr_get (ss_regs ss) rs1) (sr_get (ss_regs ss) rs2))
  | _ => ss
  end
end.
Lemma st_okF_br_preL : forall E ss ms, st_okF segs E ss ms -> st_okF segs E (br_preL ss) ms.
Proof.
intros E ss ms HS. unfold br_preL.
destruct (clookup tbl (ss_pc ss)); [|exact HS].
destruct (decode_any _) as [[i isz]|]; [|exact HS]. destruct i; try exact HS.
destruct HS as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (decide_addL_ok E _ _ _ _ A9))))))))).
Qed.
Lemma br_preL_mem : forall ss, ss_mem (br_preL ss) = ss_mem ss.
Proof.
intros ss. unfold br_preL. destruct (clookup tbl (ss_pc ss)); [|reflexivity].
destruct (decode_any _) as [[i isz]|]; [|reflexivity]. destruct i; reflexivity.
Qed.

Definition sym_stepL (ss : sstate) : sres := sym_stepY segs tbl (br_preL ss).
Fixpoint sym_run_toL (fuel : nat) (stop_pc : Z) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if ss_pc ss =? stop_pc then (ss, RS_running) else
  match sym_stepL ss with
  | SRun ss' => sym_run_toL f stop_pc ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.

Section g.
Hypothesis Htbl : table_ok segs tbl.
Theorem sym_stepL_sound : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepL ss = SRun ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss ss' ms HS H. unfold sym_stepL in H.
destruct (sym_stepY_sound segs tbl Htbl E (br_preL ss) ss' ms (st_okF_br_preL E ss ms HS) H) as (ms' & Hst & Hok & Hfr).
exists ms'. split; [exact Hst|]. split; [exact Hok|]. rewrite br_preL_mem in Hfr. exact Hfr.
Qed.
Lemma sym_stepL_ecall : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepL ss = SEcall ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF_ecall segs E ss' ms'
  /\ ms_mem ms' = ms_mem ms /\ skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros E ss ss' ms HS H. unfold sym_stepL in H.
destruct (sym_stepY_ecall segs tbl Htbl E (br_preL ss) ss' ms (st_okF_br_preL E ss ms HS) H) as (ms' & Hst & Hok & Hm & Hsk).
exists ms'. split; [exact Hst|]. split; [exact Hok|]. split; [exact Hm|]. rewrite Hsk, br_preL_mem. reflexivity.
Qed.
End g.
Lemma sym_stepL_skeleton : forall ss ss', sym_stepL ss = SRun ss' -> skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof. intros ss ss' H. unfold sym_stepL in H. rewrite (sym_stepY_skeleton segs tbl _ ss' H), br_preL_mem. reflexivity. Qed.

Section g2.
Hypothesis Htbl : table_ok segs tbl.
Theorem sym_run_toL_sound : forall fuel stop E ss ss' st ms,
st_okF segs E ss ms -> sym_run_toL fuel stop ss = (ss', st) ->
exists ms', msteps segs ms ms' /\
match st with
| RS_ecall => st_okF_ecall segs E ss' ms'
| _ => st_okF segs E ss' ms'
end /\ skeleton (ss_mem ss') = skeleton (ss_mem ss) /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
induction fuel as [|fuel IH]; intros stop E ss ss' st ms HS H; cbn [sym_run_toL] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
- destruct (ss_pc ss =? stop).
{ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl]. }
destruct (sym_stepL ss) as [ss1|ss1|why] eqn:Hs.
+ destruct (sym_stepL_sound Htbl E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hfr1).
pose proof (sym_stepL_skeleton ss ss1 Hs) as Hsk1.
destruct (IH stop E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS' & Hsk & Hfr).
exists ms'. split.
{ eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS'|]. split; [congruence|].
eapply frame_of_trans; [symmetry; exact Hsk1 | exact Hfr1 | exact Hfr].
+ injection H as <- <-.
destruct (sym_stepL_ecall Htbl E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hm & Hsk).
exists ms1. split.
{ eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS1|]. split; [exact Hsk|]. rewrite Hm. apply frame_of_refl.
+ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
Qed.
End g2.
End d.
Print Assumptions sym_run_toL_sound.
