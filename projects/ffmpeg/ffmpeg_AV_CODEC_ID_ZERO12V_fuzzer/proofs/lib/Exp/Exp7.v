(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/cgif/cgif_rgb_fuzzer/proofs/lib/YQ07.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and the modules it requires renamed to this library's (the same definitions under other file names). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/FStep.v: its sym_run_toF and sym_run_toF_sound, renamed for the steps sym_stepW and sym_stepB. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
Open Scope Z_scope.

Lemma mod32_of_64 : forall x y, (x - y) mod 2 ^ 64 = 0 -> (x - y) mod 2 ^ 32 = 0.
Proof.
intros x y H. apply Z.mod_divide in H; [|lia]. apply Z.mod_divide; [lia|].
destruct H as [k Hk]. exists (k * 2 ^ 32). rewrite Hk. rewrite <- Z.mul_assoc. reflexivity.
Qed.
Lemma wrap32_sum : forall x y s, (x + y - s) mod 2 ^ 32 = 0 -> (x mod 2 ^ 32 + y mod 2 ^ 32 - s) mod 2 ^ 32 = 0.
Proof.
intros x y s H. rewrite (Z.mod_eq x), (Z.mod_eq y) by lia.
replace (x - 2 ^ 32 * (x / 2 ^ 32) + (y - 2 ^ 32 * (y / 2 ^ 32)) - s) with ((x + y - s) + (- (x / 2 ^ 32) - y / 2 ^ 32) * 2 ^ 32) by lia.
rewrite Z_mod_plus_full. exact H.
Qed.
Lemma wrap32_diff : forall x y s, (x - y - s) mod 2 ^ 32 = 0 -> (x mod 2 ^ 32 - y mod 2 ^ 32 - s) mod 2 ^ 32 = 0.
Proof.
intros x y s H. rewrite (Z.mod_eq x), (Z.mod_eq y) by lia.
replace (x - 2 ^ 32 * (x / 2 ^ 32) - (y - 2 ^ 32 * (y / 2 ^ 32)) - s) with ((x - y - s) + (- (x / 2 ^ 32) + y / 2 ^ 32) * 2 ^ 32) by lia.
rewrite Z_mod_plus_full. exact H.
Qed.

(* A 32-bit add or subtract equals the 64-bit one when the 64-bit result fits in 32 signed bits. *)
Lemma aluw_fits : forall E op a b, (op = ALU_ADD \/ op = ALU_SUB) ->
  - 2 ^ 31 <= Sg E (SAlu op a b) < 2 ^ 31 ->
  sv_denot E (SAluw op a b) = sv_denot E (SAlu op a b).
Proof.
intros E op a b Hop Hr.
assert (HS : Sg E (SAluw op a b) = Sg E (SAlu op a b)).
{ rewrite S_SAluw. rewrite S_SAlu in Hr |- *.
  revert Hr. generalize (U E a) (U E b). intros x y Hr.
  destruct Hop as [-> | ->]; cbn [zalu_raw] in *.
  - rewrite (swrap32_congr _ (bv_swrap 64 (x + y))); [apply swrap32_id; exact Hr|].
    unfold two32. apply wrap32_sum. apply mod32_of_64. apply swrap64_self_congr.
  - rewrite (swrap32_congr _ (bv_swrap 64 (x - y))); [apply swrap32_id; exact Hr|].
    unfold two32. apply wrap32_diff. apply mod32_of_64. apply swrap64_self_congr. }
apply bv_eq. fold (U E (SAluw op a b)) (U E (SAlu op a b)). rewrite !U_of_S, HS. reflexivity.
Qed.

Section d. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Definition fits32 (G : facts) (v : sv) : bool :=
match sv_srange G v with Some (l, h) => (- 2 ^ 31 <=? l) && (h <? 2 ^ 31) | None => false end.
(* addw or subw whose 64-bit result is known to fit in 32 signed bits: the result is the 64-bit one, which the
   aliases and the linear forms then simplify *)
Definition w_op (ss : sstate) (i : instr) : option sstate :=
match i with
| Op32 op rd rs1 rs2 =>
  match op with
  | ALU_ADD | ALU_SUB =>
    let v := s_alu2 (ss_facts ss) op (sr_get (ss_regs ss) rs1) (sr_get (ss_regs ss) rs2) in
    if fits32 (ss_facts ss) v then Some (setreg ss rd v (ss_pc ss + 4)) else None
  | _ => None
  end
| _ => None
end.
Definition sym_stepW (ss : sstate) : sres :=
match clookup tbl (ss_pc ss) with
| None => sym_stepF segs tbl ss
| Some wz =>
  let w := Z_to_bv 32 wz in
  if is_ecall w then sym_stepF segs tbl ss else
  match decode_any w with
  | Some (i, isz) =>
    if isz =? 4 then match w_op ss i with Some ss' => SRun ss' | None => sym_stepF segs tbl ss end
    else sym_stepF segs tbl ss
  | None => sym_stepF segs tbl ss
  end
end.
Fixpoint sym_runW (fuel : nat) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => match sym_stepW ss with
  | SRun ss' => sym_runW f ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
Fixpoint sym_run_toW (fuel : nat) (stop_pc : Z) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if ss_pc ss =? stop_pc then (ss, RS_running) else
  match sym_stepW ss with
  | SRun ss' => sym_run_toW f stop_pc ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
Lemma sym_stepW_cases : forall ss,
  sym_stepW ss = sym_stepF segs tbl ss \/
  exists wz i ss', clookup tbl (ss_pc ss) = Some wz /\ is_ecall (Z_to_bv 32 wz) = false /\
    decode_any (Z_to_bv 32 wz) = Some (i, 4) /\ w_op ss i = Some ss' /\ sym_stepW ss = SRun ss'.
Proof.
intros ss. unfold sym_stepW.
destruct (clookup tbl (ss_pc ss)) as [wz|] eqn:Hlk; [|left; reflexivity]. cbv zeta.
destruct (is_ecall (Z_to_bv 32 wz)) eqn:Hec; [left; reflexivity|].
destruct (decode_any (Z_to_bv 32 wz)) as [[i isz]|] eqn:Hd; [|left; reflexivity].
destruct (isz =? 4) eqn:Hsz; [|left; reflexivity]. apply Z.eqb_eq in Hsz. subst isz.
destruct (w_op ss i) as [ss'|] eqn:Hw; [|left; reflexivity].
right. exists wz, i, ss'. repeat split; assumption.
Qed.
Lemma regs_ok_set_eq : forall E sr regs r v v', sv_denot E v = sv_denot E v' ->
  regs_ok E (sr_set sr r v) regs -> regs_ok E (sr_set sr r v') regs.
Proof.
intros E sr regs r v v' Hv H r'. rewrite (H r').
destruct (bv_eqb r 0) eqn:H0.
{ unfold sr_set. rewrite H0. reflexivity. }
destruct (decide (r' = r)) as [->|Hne].
- rewrite !sr_get_set_same by exact H0. exact Hv.
- rewrite !sr_get_set_other by exact Hne. reflexivity.
Qed.
Section g.
Hypothesis Htbl : table_ok segs tbl.
Lemma w_op_sound : forall E ss i wz ss' ms,
  st_okF segs E ss ms -> clookup tbl (ss_pc ss) = Some wz -> is_ecall (Z_to_bv 32 wz) = false ->
  decode_any (Z_to_bv 32 wz) = Some (i, 4) -> w_op ss i = Some ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss i wz ss' ms HS Hlk Hec Hd Hw.
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
unfold w_op in Hw. destruct i; try discriminate Hw.
assert (Hop : op = ALU_ADD \/ op = ALU_SUB) by (destruct op; try discriminate Hw; auto).
set (a := sr_get (ss_regs ss) rs1) in *. set (b := sr_get (ss_regs ss) rs2) in *.
assert (Hw' : (if fits32 (ss_facts ss) (s_alu2 (ss_facts ss) op a b) then Some (setreg ss rd (s_alu2 (ss_facts ss) op a b) (ss_pc ss + 4)) else None) = Some ss')
  by (destruct Hop as [-> | ->]; exact Hw).
clear Hw.
destruct (fits32 (ss_facts ss) (s_alu2 (ss_facts ss) op a b)) eqn:Hf; [|discriminate]. injection Hw' as <-.
assert (HF : sym_stepF segs tbl ss = SRun (setreg ss rd (s_aluw3 (ss_facts ss) op a b) (ss_pc ss + 4))).
{ unfold sym_stepF, sym_step. cbv zeta. rewrite !Hlk, !Hec, !Hd. reflexivity. }
destruct (sym_stepF_sound segs tbl Htbl E ss _ ms HS HF) as (ms' & Hst & Hok & Hfr).
exists ms'. split; [exact Hst|]. split; [|exact Hfr].
assert (Heq : sv_denot E (s_aluw3 (ss_facts ss) op a b) = sv_denot E (s_alu2 (ss_facts ss) op a b)).
{ rewrite s_aluw3_sound, s_alu2_sound by exact HG.
  change (sv_denot E (SAluw op a b) = sv_denot E (SAlu op a b)). apply aluw_fits; [exact Hop|].
  unfold fits32 in Hf. destruct (sv_srange (ss_facts ss) (s_alu2 (ss_facts ss) op a b)) as [[l h]|] eqn:Hr; [|discriminate].
  apply andb_prop in Hf as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  pose proof (sv_srange_sound E _ _ l h HG Hr) as Hb. rewrite s_alu2_sound in Hb by exact HG.
  unfold Sg. cbn [sv_denot]. lia. }
destruct Hok as (A1 & A2 & A3 & A4 & A5 & A6 & Hregs & Hmem & HG').
unfold setreg in *. cbn [ss_regs ss_mem ss_facts ss_pc ss_resv ss_fregs] in *.
exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj (regs_ok_set_eq E _ _ rd _ _ Heq Hregs) (conj Hmem HG')))))))).
Qed.
Theorem sym_stepW_sound : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepW ss = SRun ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepW_cases ss) as [E1 | (wz & i & s1 & Hlk & Hec & Hd & Hw & E1)]; rewrite E1 in H.
- exact (sym_stepF_sound segs tbl Htbl E ss ss' ms HS H).
- injection H as <-. exact (w_op_sound E ss i wz s1 ms HS Hlk Hec Hd Hw).
Qed.
Lemma sym_stepW_ecall : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepW ss = SEcall ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF_ecall segs E ss' ms'
  /\ ms_mem ms' = ms_mem ms /\ ss' = ss.
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepW_cases ss) as [E1 | (wz & i & s1 & _ & _ & _ & _ & E1)]; rewrite E1 in H; [|discriminate].
exact (sym_stepF_ecall segs tbl Htbl E ss ss' ms HS H).
Qed.
Lemma sym_stepW_skeleton : forall ss ss',
  sym_stepW ss = SRun ss' -> skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros ss ss' H.
destruct (sym_stepW_cases ss) as [E1 | (wz & i & s1 & _ & _ & _ & Hw & E1)]; rewrite E1 in H.
- exact (sym_stepF_skeleton segs tbl ss ss' H).
- injection H as <-. unfold w_op in Hw. destruct i; try discriminate Hw.
  destruct op; try discriminate Hw; destruct (fits32 _ _); try discriminate Hw; injection Hw as <-; reflexivity.
Qed.
Theorem sym_run_toW_sound : forall fuel stop E ss ss' st ms,
st_okF segs E ss ms -> sym_run_toW fuel stop ss = (ss', st) ->
exists ms', msteps segs ms ms' /\
match st with
| RS_ecall => st_okF_ecall segs E ss' ms'
| _ => st_okF segs E ss' ms'
end /\ skeleton (ss_mem ss') = skeleton (ss_mem ss) /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
induction fuel as [|fuel IH]; intros stop E ss ss' st ms HS H; cbn [sym_run_toW] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
- destruct (ss_pc ss =? stop).
{ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl]. }
destruct (sym_stepW ss) as [ss1|ss1|why] eqn:Hs.
+ destruct (sym_stepW_sound E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hfr1).
pose proof (sym_stepW_skeleton ss ss1 Hs) as Hsk1.
destruct (IH stop E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS' & Hsk & Hfr).
exists ms'. split.
{ eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS'|]. split; [congruence|].
eapply frame_of_trans; [symmetry; exact Hsk1 | exact Hfr1 | exact Hfr].
+ injection H as <- <-.
destruct (sym_stepW_ecall E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hm & Hss). subst ss1.
exists ms1. split.
{ eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS1|]. split; [reflexivity|]. rewrite Hm. apply frame_of_refl.
+ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
Qed.
End g.
Definition sym_stepB (ss : sstate) : sres :=
match clookup tbl (ss_pc ss) with
| None => sym_step segs tbl ss
| Some wz =>
  let w := Z_to_bv 32 wz in
  if is_ecall w then sym_step segs tbl ss else
  match decode_any w with
  | Some (i, isz) =>
    if isz =? 4 then match w_op ss i with Some ss' => SRun ss' | None => sym_step segs tbl ss end
    else sym_step segs tbl ss
  | None => sym_step segs tbl ss
  end
end.
Fixpoint sym_runB (fuel : nat) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => match sym_stepB ss with
  | SRun ss' => sym_runB f ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
Fixpoint sym_run_toB (fuel : nat) (stop_pc : Z) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if ss_pc ss =? stop_pc then (ss, RS_running) else
  match sym_stepB ss with
  | SRun ss' => sym_run_toB f stop_pc ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
Lemma sym_stepB_cases : forall ss,
  sym_stepB ss = sym_step segs tbl ss \/
  exists wz i ss', clookup tbl (ss_pc ss) = Some wz /\ is_ecall (Z_to_bv 32 wz) = false /\
    decode_any (Z_to_bv 32 wz) = Some (i, 4) /\ w_op ss i = Some ss' /\ sym_stepB ss = SRun ss'.
Proof.
intros ss. unfold sym_stepB.
destruct (clookup tbl (ss_pc ss)) as [wz|] eqn:Hlk; [|left; reflexivity]. cbv zeta.
destruct (is_ecall (Z_to_bv 32 wz)) eqn:Hec; [left; reflexivity|].
destruct (decode_any (Z_to_bv 32 wz)) as [[i isz]|] eqn:Hd; [|left; reflexivity].
destruct (isz =? 4) eqn:Hsz; [|left; reflexivity]. apply Z.eqb_eq in Hsz. subst isz.
destruct (w_op ss i) as [ss'|] eqn:Hw; [|left; reflexivity].
right. exists wz, i, ss'. repeat split; assumption.
Qed.
Section gB.
Hypothesis Htbl : table_ok segs tbl.
Lemma w_op_soundB : forall E ss i wz ss' ms,
  st_ok segs E ss ms -> clookup tbl (ss_pc ss) = Some wz -> is_ecall (Z_to_bv 32 wz) = false ->
  decode_any (Z_to_bv 32 wz) = Some (i, 4) -> w_op ss i = Some ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_ok segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss i wz ss' ms HS Hlk Hec Hd Hw.
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
unfold w_op in Hw. destruct i; try discriminate Hw.
assert (Hop : op = ALU_ADD \/ op = ALU_SUB) by (destruct op; try discriminate Hw; auto).
set (a := sr_get (ss_regs ss) rs1) in *. set (b := sr_get (ss_regs ss) rs2) in *.
assert (Hw' : (if fits32 (ss_facts ss) (s_alu2 (ss_facts ss) op a b) then Some (setreg ss rd (s_alu2 (ss_facts ss) op a b) (ss_pc ss + 4)) else None) = Some ss')
  by (destruct Hop as [-> | ->]; exact Hw).
clear Hw.
destruct (fits32 (ss_facts ss) (s_alu2 (ss_facts ss) op a b)) eqn:Hf; [|discriminate]. injection Hw' as <-.
assert (HF : sym_step segs tbl ss = SRun (setreg ss rd (s_aluw3 (ss_facts ss) op a b) (ss_pc ss + 4))).
{ unfold sym_step. cbv zeta. rewrite !Hlk, !Hec, !Hd. reflexivity. }
destruct (sym_step_sound segs tbl Htbl E ss _ ms HS HF) as (ms' & Hst & Hok & Hfr).
exists ms'. split; [exact Hst|]. split; [|exact Hfr].
assert (Heq : sv_denot E (s_aluw3 (ss_facts ss) op a b) = sv_denot E (s_alu2 (ss_facts ss) op a b)).
{ rewrite s_aluw3_sound, s_alu2_sound by exact HG.
  change (sv_denot E (SAluw op a b) = sv_denot E (SAlu op a b)). apply aluw_fits; [exact Hop|].
  unfold fits32 in Hf. destruct (sv_srange (ss_facts ss) (s_alu2 (ss_facts ss) op a b)) as [[l h]|] eqn:Hr; [|discriminate].
  apply andb_prop in Hf as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  pose proof (sv_srange_sound E _ _ l h HG Hr) as Hb. rewrite s_alu2_sound in Hb by exact HG.
  unfold Sg. cbn [sv_denot]. lia. }
destruct Hok as (A1 & A2 & A3 & A4 & A5 & A6 & Hregs & Hmem & HG').
unfold setreg in *. cbn [ss_regs ss_mem ss_facts ss_pc ss_resv ss_fregs] in *.
exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj (regs_ok_set_eq E _ _ rd _ _ Heq Hregs) (conj Hmem HG')))))))).
Qed.
Theorem sym_stepB_sound : forall E ss ss' ms,
  st_ok segs E ss ms -> sym_stepB ss = SRun ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_ok segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepB_cases ss) as [E1 | (wz & i & s1 & Hlk & Hec & Hd & Hw & E1)]; rewrite E1 in H.
- exact (sym_step_sound segs tbl Htbl E ss ss' ms HS H).
- injection H as <-. exact (w_op_soundB E ss i wz s1 ms HS Hlk Hec Hd Hw).
Qed.
Lemma sym_stepB_ecall : forall E ss ss' ms,
  st_ok segs E ss ms -> sym_stepB ss = SEcall ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_ok_ecall segs E ss' ms'
  /\ ms_mem ms' = ms_mem ms /\ ss' = ss.
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepB_cases ss) as [E1 | (wz & i & s1 & _ & _ & _ & _ & E1)]; rewrite E1 in H; [|discriminate].
exact (sym_step_ecall segs tbl Htbl E ss ss' ms HS H).
Qed.
Lemma sym_stepB_skeleton : forall ss ss',
  sym_stepB ss = SRun ss' -> skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros ss ss' H.
destruct (sym_stepB_cases ss) as [E1 | (wz & i & s1 & _ & _ & _ & Hw & E1)]; rewrite E1 in H.
- exact (sym_step_skeleton segs tbl ss ss' H).
- injection H as <-. unfold w_op in Hw. destruct i; try discriminate Hw.
  destruct op; try discriminate Hw; destruct (fits32 _ _); try discriminate Hw; injection Hw as <-; reflexivity.
Qed.
Theorem sym_run_toB_sound : forall fuel stop E ss ss' st ms,
st_ok segs E ss ms -> sym_run_toB fuel stop ss = (ss', st) ->
exists ms', msteps segs ms ms' /\
match st with
| RS_ecall => st_ok_ecall segs E ss' ms'
| _ => st_ok segs E ss' ms'
end /\ skeleton (ss_mem ss') = skeleton (ss_mem ss) /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
induction fuel as [|fuel IH]; intros stop E ss ss' st ms HS H; cbn [sym_run_toB] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
- destruct (ss_pc ss =? stop).
{ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl]. }
destruct (sym_stepB ss) as [ss1|ss1|why] eqn:Hs.
+ destruct (sym_stepB_sound E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hfr1).
pose proof (sym_stepB_skeleton ss ss1 Hs) as Hsk1.
destruct (IH stop E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS' & Hsk & Hfr).
exists ms'. split.
{ eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS'|]. split; [congruence|].
eapply frame_of_trans; [symmetry; exact Hsk1 | exact Hfr1 | exact Hfr].
+ injection H as <- <-.
destruct (sym_stepB_ecall E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hm & Hss). subst ss1.
exists ms1. split.
{ eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS1|]. split; [reflexivity|]. rewrite Hm. apply frame_of_refl.
+ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
Qed.
End gB.
End d.
Print Assumptions sym_run_toB_sound.
