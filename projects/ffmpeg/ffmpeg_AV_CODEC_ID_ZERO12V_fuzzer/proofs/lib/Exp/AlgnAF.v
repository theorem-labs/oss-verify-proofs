(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/cgif/cgif_rgb_fuzzer/proofs/lib/YQ07.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and the modules it requires renamed to this library's (the same definitions under other file names). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/FStep.v: its sym_run_toF and sym_run_toF_sound, renamed sym_run_toAW and sym_run_toAW_sound, for the step sym_stepAW. *)
(* The aligned-AND rule of AlgnA.v layered over Exp7's sym_stepW (the step with floating point, FStep), so that
   runs pass the `fsd` that sym_stepB stops on.  Same proofs, with st_okF. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7 AlgnA.
Open Scope Z_scope.
Section d. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Definition sym_stepAW (ss : sstate) : sres :=
match clookup tbl (ss_pc ss) with
| None => sym_stepW segs tbl ss
| Some wz =>
  let w := Z_to_bv 32 wz in
  if is_ecall w then sym_stepW segs tbl ss else
  match decode_any w with
  | Some (i, isz) =>
    if isz =? 4 then match a_op ss i with Some ss' => SRun ss' | None => sym_stepW segs tbl ss end
    else sym_stepW segs tbl ss
  | None => sym_stepW segs tbl ss
  end
end.
Fixpoint sym_runAW (fuel : nat) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => match sym_stepAW ss with
  | SRun ss' => sym_runAW f ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
Fixpoint sym_run_toAW (fuel : nat) (stop_pc : Z) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if ss_pc ss =? stop_pc then (ss, RS_running) else
  match sym_stepAW ss with
  | SRun ss' => sym_run_toAW f stop_pc ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
Lemma sym_stepAW_cases : forall ss,
  sym_stepAW ss = sym_stepW segs tbl ss \/
  exists wz i ss', clookup tbl (ss_pc ss) = Some wz /\ is_ecall (Z_to_bv 32 wz) = false /\
    decode_any (Z_to_bv 32 wz) = Some (i, 4) /\ a_op ss i = Some ss' /\ sym_stepAW ss = SRun ss'.
Proof.
intros ss. unfold sym_stepAW.
destruct (clookup tbl (ss_pc ss)) as [wz|] eqn:Hlk; [|left; reflexivity]. cbv zeta.
destruct (is_ecall (Z_to_bv 32 wz)) eqn:Hec; [left; reflexivity|].
destruct (decode_any (Z_to_bv 32 wz)) as [[i isz]|] eqn:Hd; [|left; reflexivity].
destruct (isz =? 4) eqn:Hsz; [|left; reflexivity]. apply Z.eqb_eq in Hsz. subst isz.
destruct (a_op ss i) as [ss'|] eqn:Hw; [|left; reflexivity].
right. exists wz, i, ss'. repeat split; assumption.
Qed.
Section g.
Hypothesis Htbl : table_ok segs tbl.
Lemma a_op_soundW : forall E ss i wz ss' ms,
  st_okF segs E ss ms -> clookup tbl (ss_pc ss) = Some wz -> is_ecall (Z_to_bv 32 wz) = false ->
  decode_any (Z_to_bv 32 wz) = Some (i, 4) -> a_op ss i = Some ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss i wz ss' ms HS Hlk Hec Hd Hw.
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
unfold a_op in Hw. destruct i; try discriminate Hw. destruct op; try discriminate Hw.
destruct (and_w_rule (ss_facts ss) (sr_get (ss_regs ss) rs1) (bv_signed imm)) as [r|] eqn:Hr; [|discriminate].
injection Hw as <-.
assert (HF : sym_stepF segs tbl ss = SRun (setreg ss rd (s_alu2 (ss_facts ss) ALU_AND (sr_get (ss_regs ss) rs1) (SLit (bv_signed imm))) (ss_pc ss + 4))).
{ unfold sym_stepF, sym_step. cbv zeta. rewrite !Hlk, !Hec, !Hd. reflexivity. }
destruct (sym_stepF_sound segs tbl Htbl E ss _ ms HS HF) as (ms' & Hst & Hok & Hfr).
exists ms'. split; [exact Hst|]. split; [|exact Hfr].
pose proof (and_w_rule_sound E _ _ _ r HG Hr) as Heq.
destruct Hok as (A1 & A2 & A3 & A4 & A5 & A6 & Hregs & Hmem & HG').
unfold setreg in *. cbn [ss_regs ss_mem ss_facts ss_pc ss_resv ss_fregs] in *.
exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj (regs_ok_set_eq E _ _ rd _ _ Heq Hregs) (conj Hmem HG')))))))).
Qed.
Theorem sym_stepAW_sound : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepAW ss = SRun ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepAW_cases ss) as [E1 | (wz & i & s1 & Hlk & Hec & Hd & Hw & E1)]; rewrite E1 in H.
- exact (sym_stepW_sound segs tbl Htbl E ss ss' ms HS H).
- injection H as <-. exact (a_op_soundW E ss i wz s1 ms HS Hlk Hec Hd Hw).
Qed.
Lemma sym_stepAW_ecall : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepAW ss = SEcall ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF_ecall segs E ss' ms'
  /\ ms_mem ms' = ms_mem ms /\ ss' = ss.
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepAW_cases ss) as [E1 | (wz & i & s1 & _ & _ & _ & _ & E1)]; rewrite E1 in H; [|discriminate].
exact (sym_stepW_ecall segs tbl Htbl E ss ss' ms HS H).
Qed.
Lemma sym_stepAW_skeleton : forall ss ss',
  sym_stepAW ss = SRun ss' -> skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros ss ss' H.
destruct (sym_stepAW_cases ss) as [E1 | (wz & i & s1 & _ & _ & _ & Hw & E1)]; rewrite E1 in H.
- exact (sym_stepW_skeleton segs tbl ss ss' H).
- injection H as <-. unfold a_op in Hw. destruct i; try discriminate Hw.
  destruct op; try discriminate Hw; destruct (and_w_rule _ _ _); try discriminate Hw; injection Hw as <-; reflexivity.
Qed.
Theorem sym_run_toAW_sound : forall fuel stop E ss ss' st ms,
st_okF segs E ss ms -> sym_run_toAW fuel stop ss = (ss', st) ->
exists ms', msteps segs ms ms' /\
match st with
| RS_ecall => st_okF_ecall segs E ss' ms'
| _ => st_okF segs E ss' ms'
end /\ skeleton (ss_mem ss') = skeleton (ss_mem ss) /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
induction fuel as [|fuel IH]; intros stop E ss ss' st ms HS H; cbn [sym_run_toAW] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
- destruct (ss_pc ss =? stop).
{ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl]. }
destruct (sym_stepAW ss) as [ss1|ss1|why] eqn:Hs.
+ destruct (sym_stepAW_sound E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hfr1).
pose proof (sym_stepAW_skeleton ss ss1 Hs) as Hsk1.
destruct (IH stop E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS' & Hsk & Hfr).
exists ms'. split.
{ eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS'|]. split; [congruence|].
eapply frame_of_trans; [symmetry; exact Hsk1 | exact Hfr1 | exact Hfr].
+ injection H as <- <-.
destruct (sym_stepAW_ecall E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hm & Hss). subst ss1.
exists ms1. split.
{ eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS1|]. split; [reflexivity|]. rewrite Hm. apply frame_of_refl.
+ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
Qed.
End g.
End d.
Print Assumptions sym_run_toAW_sound.
