(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YP0k.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YP0k.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YP0k.v for ffmpeg_AV_CODEC_ID_ANULL_DEC_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/ProofKit/Reusable/YP0k.v: its sym_run_to_soundP, renamed sym_run_toA_sound, for the step sym_stepA. *)
(* The aligned-AND rule, layered over Exp7's sym_stepB.
   `negw` gives SAluw ALU_SUB (SLit 0) p, and the simplifier's aligned-pointer AND rule (s_and_ptr, inside s_alu)
   only sees the 64-bit SAlu ALU_SUB (SLit 0) p.  An AND with a mask in [0, 2^32) reads only the low 32 bits, where
   the 32-bit and 64-bit add/sub agree, so `andi rd, rs, m` with rs = SAluw op a b (op add or sub) may be simplified
   as `andi` on SAlu op a b.  The rule fires only when that gives a literal. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7.
Open Scope Z_scope.

Lemma mod32_wrap64 : forall z, bv_wrap 64 z mod 2 ^ 32 = z mod 2 ^ 32.
Proof.
intros z. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
apply Z.mod_mod_divide. exists (2 ^ 32). reflexivity.
Qed.
Lemma mod32_swrap32 : forall z, bv_swrap 32 z mod 2 ^ 32 = z mod 2 ^ 32.
Proof.
intros z. unfold bv_swrap, bv_wrap. change (bv_modulus 32) with (2 ^ 32).
set (h := bv_half_modulus 32). rewrite Zminus_mod_idemp_l. f_equal. ring.
Qed.
Lemma U_aluw_mod32 : forall E op a b, op = ALU_ADD \/ op = ALU_SUB ->
  U E (SAluw op a b) mod 2 ^ 32 = U E (SAlu op a b) mod 2 ^ 32.
Proof.
intros E op a b Hop.
rewrite (U_of_S E (SAluw op a b)), S_SAluw, U_SAlu. rewrite mod32_wrap64, mod32_swrap32.
unfold zcanon, M64. rewrite Z.mod_mod_divide by (exists (2 ^ 32); reflexivity).
destruct Hop as [-> | ->]; cbn [zalu_raw].
- rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r. reflexivity.
- rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r. reflexivity.
Qed.
Lemma land_low32_eq : forall x y m, 0 <= m < 2 ^ 32 -> x mod 2 ^ 32 = y mod 2 ^ 32 -> Z.land x m = Z.land y m.
Proof.
intros x y m Hm Hxy. apply Z.bits_inj'. intros i Hi. rewrite !Z.land_spec.
destruct (Z_lt_le_dec i 32).
- rewrite <- (Z.mod_pow2_bits_low x 32 i) by lia. rewrite <- (Z.mod_pow2_bits_low y 32 i) by lia.
  rewrite Hxy. reflexivity.
- replace (Z.testbit m i) with false; [rewrite !andb_false_r; reflexivity|].
  symmetry. rewrite <- (Z.mod_small m (2 ^ 32)) by lia. apply Z.mod_pow2_bits_high. lia.
Qed.
(* AND with a mask below 2^32 does not see the difference between the 32-bit and 64-bit add/sub *)
Lemma and_aluw_narrow : forall E op a b m, op = ALU_ADD \/ op = ALU_SUB -> 0 <= m < 2 ^ 32 ->
  sv_denot E (SAlu ALU_AND (SAluw op a b) (SLit m)) = sv_denot E (SAlu ALU_AND (SAlu op a b) (SLit m)).
Proof.
intros E op a b m Hop Hm. apply bv_eq.
fold (U E (SAlu ALU_AND (SAluw op a b) (SLit m))) (U E (SAlu ALU_AND (SAlu op a b) (SLit m))).
rewrite (U_SAlu E ALU_AND (SAluw op a b)), (U_SAlu E ALU_AND (SAlu op a b)). cbn [zalu_raw].
rewrite U_SLit. rewrite (zcanon_id m); [f_equal | change M64 with (2 ^ 64); lia].
apply land_low32_eq; [exact Hm|]. apply U_aluw_mod32. exact Hop.
Qed.

(* the rule: Some r when `v & m` is the literal r *)
Definition and_w_rule (G : facts) (v : sv) (m : Z) : option Z :=
if (0 <=? m) && (m <? 2 ^ 32) then
  match v with
  | SAluw op a b =>
    match op with
    | ALU_ADD | ALU_SUB =>
      match s_alu2 G ALU_AND (SAlu op a b) (SLit m) with SLit r => Some r | _ => None end
    | _ => None
    end
  | _ => None
  end
else None.
Lemma and_w_rule_sound : forall E G v m r, facts_ok E G -> and_w_rule G v m = Some r ->
  sv_denot E (s_alu2 G ALU_AND v (SLit m)) = sv_denot E (SLit r).
Proof.
intros E G v m r HG H. unfold and_w_rule in H.
destruct ((0 <=? m) && (m <? 2 ^ 32)) eqn:Hm; [|discriminate].
apply andb_prop in Hm as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
destruct v; try discriminate H.
assert (Hop : op = ALU_ADD \/ op = ALU_SUB) by (destruct op; try discriminate H; auto).
assert (H' : match s_alu2 G ALU_AND (SAlu op v1 v2) (SLit m) with SLit r => Some r | _ => None end = Some r)
  by (destruct Hop as [-> | ->]; exact H).
clear H.
destruct (s_alu2 G ALU_AND (SAlu op v1 v2) (SLit m)) eqn:Hs; try discriminate H'. injection H' as <-.
rewrite s_alu2_sound by exact HG.
change (sv_denot E (SAlu ALU_AND (SAluw op v1 v2) (SLit m)) = sv_denot E (SLit z)).
rewrite and_aluw_narrow by (exact Hop || lia). rewrite <- Hs. rewrite s_alu2_sound by exact HG. reflexivity.
Qed.

Section d. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Definition a_op (ss : sstate) (i : instr) : option sstate :=
match i with
| OpImm ALU_AND rd rs1 imm =>
  match and_w_rule (ss_facts ss) (sr_get (ss_regs ss) rs1) (bv_signed imm) with
  | Some r => Some (setreg ss rd (SLit r) (ss_pc ss + 4))
  | None => None
  end
| _ => None
end.
Definition sym_stepA (ss : sstate) : sres :=
match clookup tbl (ss_pc ss) with
| None => sym_stepB segs tbl ss
| Some wz =>
  let w := Z_to_bv 32 wz in
  if is_ecall w then sym_stepB segs tbl ss else
  match decode_any w with
  | Some (i, isz) =>
    if isz =? 4 then match a_op ss i with Some ss' => SRun ss' | None => sym_stepB segs tbl ss end
    else sym_stepB segs tbl ss
  | None => sym_stepB segs tbl ss
  end
end.
Fixpoint sym_runA (fuel : nat) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => match sym_stepA ss with
  | SRun ss' => sym_runA f ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
Fixpoint sym_run_toA (fuel : nat) (stop_pc : Z) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if ss_pc ss =? stop_pc then (ss, RS_running) else
  match sym_stepA ss with
  | SRun ss' => sym_run_toA f stop_pc ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
Lemma sym_stepA_cases : forall ss,
  sym_stepA ss = sym_stepB segs tbl ss \/
  exists wz i ss', clookup tbl (ss_pc ss) = Some wz /\ is_ecall (Z_to_bv 32 wz) = false /\
    decode_any (Z_to_bv 32 wz) = Some (i, 4) /\ a_op ss i = Some ss' /\ sym_stepA ss = SRun ss'.
Proof.
intros ss. unfold sym_stepA.
destruct (clookup tbl (ss_pc ss)) as [wz|] eqn:Hlk; [|left; reflexivity]. cbv zeta.
destruct (is_ecall (Z_to_bv 32 wz)) eqn:Hec; [left; reflexivity|].
destruct (decode_any (Z_to_bv 32 wz)) as [[i isz]|] eqn:Hd; [|left; reflexivity].
destruct (isz =? 4) eqn:Hsz; [|left; reflexivity]. apply Z.eqb_eq in Hsz. subst isz.
destruct (a_op ss i) as [ss'|] eqn:Hw; [|left; reflexivity].
right. exists wz, i, ss'. repeat split; assumption.
Qed.
Section g.
Hypothesis Htbl : table_ok segs tbl.
Lemma a_op_sound : forall E ss i wz ss' ms,
  st_ok segs E ss ms -> clookup tbl (ss_pc ss) = Some wz -> is_ecall (Z_to_bv 32 wz) = false ->
  decode_any (Z_to_bv 32 wz) = Some (i, 4) -> a_op ss i = Some ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_ok segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss i wz ss' ms HS Hlk Hec Hd Hw.
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
unfold a_op in Hw. destruct i; try discriminate Hw. destruct op; try discriminate Hw.
destruct (and_w_rule (ss_facts ss) (sr_get (ss_regs ss) rs1) (bv_signed imm)) as [r|] eqn:Hr; [|discriminate].
injection Hw as <-.
assert (HF : sym_step segs tbl ss = SRun (setreg ss rd (s_alu2 (ss_facts ss) ALU_AND (sr_get (ss_regs ss) rs1) (SLit (bv_signed imm))) (ss_pc ss + 4))).
{ unfold sym_step. cbv zeta. rewrite !Hlk, !Hec, !Hd. reflexivity. }
destruct (sym_step_sound segs tbl Htbl E ss _ ms HS HF) as (ms' & Hst & Hok & Hfr).
exists ms'. split; [exact Hst|]. split; [|exact Hfr].
pose proof (and_w_rule_sound E _ _ _ r HG Hr) as Heq.
destruct Hok as (A1 & A2 & A3 & A4 & A5 & A6 & Hregs & Hmem & HG').
unfold setreg in *. cbn [ss_regs ss_mem ss_facts ss_pc ss_resv ss_fregs] in *.
exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj (regs_ok_set_eq E _ _ rd _ _ Heq Hregs) (conj Hmem HG')))))))).
Qed.
Theorem sym_stepA_sound : forall E ss ss' ms,
  st_ok segs E ss ms -> sym_stepA ss = SRun ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_ok segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepA_cases ss) as [E1 | (wz & i & s1 & Hlk & Hec & Hd & Hw & E1)]; rewrite E1 in H.
- exact (sym_stepB_sound segs tbl Htbl E ss ss' ms HS H).
- injection H as <-. exact (a_op_sound E ss i wz s1 ms HS Hlk Hec Hd Hw).
Qed.
Lemma sym_stepA_ecall : forall E ss ss' ms,
  st_ok segs E ss ms -> sym_stepA ss = SEcall ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_ok_ecall segs E ss' ms'
  /\ ms_mem ms' = ms_mem ms /\ ss' = ss.
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepA_cases ss) as [E1 | (wz & i & s1 & _ & _ & _ & _ & E1)]; rewrite E1 in H; [|discriminate].
exact (sym_stepB_ecall segs tbl Htbl E ss ss' ms HS H).
Qed.
Lemma sym_stepA_skeleton : forall ss ss',
  sym_stepA ss = SRun ss' -> skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros ss ss' H.
destruct (sym_stepA_cases ss) as [E1 | (wz & i & s1 & _ & _ & _ & Hw & E1)]; rewrite E1 in H.
- exact (sym_stepB_skeleton segs tbl ss ss' H).
- injection H as <-. unfold a_op in Hw. destruct i; try discriminate Hw.
  destruct op; try discriminate Hw; destruct (and_w_rule _ _ _); try discriminate Hw; injection Hw as <-; reflexivity.
Qed.
Theorem sym_run_toA_sound : forall fuel stop E ss ss' st ms,
st_ok segs E ss ms -> sym_run_toA fuel stop ss = (ss', st) ->
exists ms', msteps segs ms ms' /\
match st with
| RS_ecall => st_ok_ecall segs E ss' ms'
| _ => st_ok segs E ss' ms'
end /\ skeleton (ss_mem ss') = skeleton (ss_mem ss) /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
induction fuel as [|fuel IH]; intros stop E ss ss' st ms HS H; cbn [sym_run_toA] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
- destruct (ss_pc ss =? stop).
{ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl]. }
destruct (sym_stepA ss) as [ss1|ss1|why] eqn:Hs.
+ destruct (sym_stepA_sound E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hfr1).
pose proof (sym_stepA_skeleton ss ss1 Hs) as Hsk1.
destruct (IH stop E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS' & Hsk & Hfr).
exists ms'. split.
{ eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS'|]. split; [congruence|].
eapply frame_of_trans; [symmetry; exact Hsk1 | exact Hfr1 | exact Hfr].
+ injection H as <- <-.
destruct (sym_stepA_ecall E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hm & Hss). subst ss1.
exists ms1. split.
{ eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS1|]. split; [reflexivity|]. rewrite Hm. apply frame_of_refl.
+ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
Qed.
End g.
End d.
Print Assumptions sym_run_toA_sound.
