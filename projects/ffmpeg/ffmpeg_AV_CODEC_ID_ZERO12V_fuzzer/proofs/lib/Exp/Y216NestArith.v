(* Experiment 6, route H: the row-head predicate Hrow (ordinary Z arithmetic, products included) and the
   arithmetic of one row step.  zden evaluates the term fragment the engine produces here to Z. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov Y216Nest.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Export ZdenBase.
Import ListNotations.
Open Scope Z_scope.

(* ---------- the row-head predicate ---------- *)
Record Hrow (E : env) (i : Z) : Prop := HR {
  hr_i : 0 <= i < u E (rA 10);
  hr_h : u E (rA 10) <= 2 ^ 15;
  hr_a1 : u E (rA 11) = i;
  hr_a2 : u E (rA 12) = i;
  hr_a3 : u E (rA 13) = u E AY;
  hr_t1 : u E (rA 6) = u E AY + 2 + u E (rA 7) * i;
  hr_a4 : u E (rA 14) = u E AU + u E (rA 28) * i;
  hr_a5 : u E (rA 15) = u E AV + u E (rA 29) * i;
  hr_a6 : u E (rA 16) = u E PKT + 4 + u E (rA 17) * i;
  hr_t5 : u E (rA 30) = 4 * u E (rA 5) + 2;
  hr_w : u E (rA 5) <= 2 ^ 23;
  hr_ay : 4096 <= u E AY;
  hr_by : u E AY + u E (rA 7) * (u E (rA 10) - 1) + 4 * u E (rA 5) <= u E YEND;
  hr_bu : u E AU + u E (rA 28) * (u E (rA 10) - 1) + 2 * u E (rA 5) <= u E UEND;
  hr_bv : u E AV + u E (rA 29) * (u E (rA 10) - 1) + 2 * u E (rA 5) <= u E VEND;
  hr_bp : u E PKT + u E (rA 17) * (u E (rA 10) - 1) + 8 * u E (rA 5) <= u E PEND;
  hr_end : u E YEND <= 2 ^ 47 - 16 /\ u E UEND <= 2 ^ 47 /\ u E VEND <= 2 ^ 47 /\ u E PEND <= 2 ^ 47 }.

Definition const_atoms : list nat :=
  [AY; YEND; AU; UEND; AV; VEND; PKT; PEND; rA 5; rA 7; rA 10; rA 13; rA 17; rA 28; rA 29; rA 30].

Lemma Hrow_next : forall Eo E' i, Hrow Eo i ->
  (forall n, In n const_atoms -> ew E' n = ew Eo n) ->
  u E' (rA 6) = (u Eo (rA 6) + u Eo (rA 7)) mod 2 ^ 64 ->
  u E' (rA 11) = (u Eo (rA 11) + 1) mod 2 ^ 64 ->
  u E' (rA 12) = u Eo (rA 12) + 1 ->
  u E' (rA 14) = (u Eo (rA 14) + u Eo (rA 28)) mod 2 ^ 64 ->
  u E' (rA 15) = (u Eo (rA 15) + u Eo (rA 29)) mod 2 ^ 64 ->
  u E' (rA 16) = (u Eo (rA 16) + u Eo (rA 17)) mod 2 ^ 64 ->
  u Eo (rA 12) + 1 <> u Eo (rA 10) ->
  Hrow E' (i + 1).
Proof.
intros Eo E' i H HC E6 E11 E12 E14 E15 E16 Hne.
assert (C : forall n, In n const_atoms -> u E' n = u Eo n) by (intros n Hn; unfold u; rewrite (HC n Hn); reflexivity).
pose proof (C AY ltac:(cbn; tauto)) as CAY. pose proof (C YEND ltac:(cbn; tauto)) as CYE.
pose proof (C AU ltac:(cbn; tauto)) as CAU. pose proof (C UEND ltac:(cbn; tauto)) as CUE.
pose proof (C AV ltac:(cbn; tauto)) as CAV. pose proof (C VEND ltac:(cbn; tauto)) as CVE.
pose proof (C PKT ltac:(cbn; tauto)) as CPK. pose proof (C PEND ltac:(cbn; tauto)) as CPE.
pose proof (C (rA 5) ltac:(cbn; tauto)) as C5. pose proof (C (rA 7) ltac:(cbn; tauto)) as C7.
pose proof (C (rA 10) ltac:(cbn; tauto)) as C10. pose proof (C (rA 13) ltac:(cbn; tauto)) as C13.
pose proof (C (rA 17) ltac:(cbn; tauto)) as C17. pose proof (C (rA 28) ltac:(cbn; tauto)) as C28.
pose proof (C (rA 29) ltac:(cbn; tauto)) as C29. pose proof (C (rA 30) ltac:(cbn; tauto)) as C30.
destruct H as [Hi Hh H11 H12 H13 H6 H14 H15 H16 H30 Hw Hay Hby Hbu Hbv Hbp (Hye & Hue & Hve & Hpe)].
pose proof (u_range Eo (rA 7)) as R7. pose proof (u_range Eo (rA 28)) as R28.
pose proof (u_range Eo (rA 29)) as R29. pose proof (u_range Eo (rA 17)) as R17.
pose proof (u_range Eo (rA 5)) as R5. pose proof (u_range Eo AY) as RAY. pose proof (u_range Eo AU) as RAU.
pose proof (u_range Eo AV) as RAV. pose proof (u_range Eo PKT) as RPK.
assert (Hlt : i + 1 < u Eo (rA 10)) by lia.
assert (B7 : u Eo (rA 7) * (i + 1) <= u Eo (rA 7) * (u Eo (rA 10) - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (B28 : u Eo (rA 28) * (i + 1) <= u Eo (rA 28) * (u Eo (rA 10) - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (B29 : u Eo (rA 29) * (i + 1) <= u Eo (rA 29) * (u Eo (rA 10) - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (B17 : u Eo (rA 17) * (i + 1) <= u Eo (rA 17) * (u Eo (rA 10) - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (P7 : 0 <= u Eo (rA 7) * (i + 1)) by (apply Z.mul_nonneg_nonneg; lia).
assert (P28 : 0 <= u Eo (rA 28) * (i + 1)) by (apply Z.mul_nonneg_nonneg; lia).
assert (P29 : 0 <= u Eo (rA 29) * (i + 1)) by (apply Z.mul_nonneg_nonneg; lia).
assert (P17 : 0 <= u Eo (rA 17) * (i + 1)) by (apply Z.mul_nonneg_nonneg; lia).
rewrite Z.mul_add_distr_l, Z.mul_1_r in B7, B28, B29, B17, P7, P28, P29, P17.
constructor; rewrite ?CAY, ?CYE, ?CAU, ?CUE, ?CAV, ?CVE, ?CPK, ?CPE, ?C5, ?C7, ?C10, ?C13, ?C17, ?C28, ?C29, ?C30.
- lia.
- lia.
- rewrite E11, H11. apply Z.mod_small. lia.
- rewrite E12, H12. reflexivity.
- exact H13.
- rewrite E6, H6, Z.mod_small by lia. ring.
- rewrite E14, H14, Z.mod_small by lia. ring.
- rewrite E15, H15, Z.mod_small by lia. ring.
- rewrite E16, H16, Z.mod_small by lia. ring.
- exact H30.
- exact Hw.
- exact Hay.
- exact Hby.
- exact Hbu.
- exact Hbv.
- exact Hbp.
- tauto.
Qed.
