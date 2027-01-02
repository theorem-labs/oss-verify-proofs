(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UA_rt_plan_fakeA — DRAFT (g-residue,           ;       's ASan composition, r6): the FAKE arm of the
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      plan part on the round-trip ASan image, beside UA_rt_plan_chainA's real arm.

    On the fake arm __asan_stack_malloc handed out a fake frame FR (r6's post: 32-aligned, apart from the caller's
    client block, outside the image, outside the shadow of user space; LF1: below lo).  Segment 1f leaves sp = S1
    (no frame carved), so the callees (rt_settings_decode, rt_piece) run at sp = S1 with their frames in the free
    stack [lo, S1), and the plan lives in the fake frame, BELOW lo.  The tail is UA_rt_plan_chainA's, restated:
    - the callee sp is S1; the locals' fake-frame cell (S1 + 40) holds FR (s2 = FR), not 0 ([locF]);
    - the tail's writes are checked with [wokF] (at or above lo, or inside the fake frame), not "at or above lo";
      each byte read behind a check (the input, the tables, the cursor's and the plan's shadow, the image's cells)
      lies below lo and apart from the fake frame (r6's (a)-(c); [pcf_shx] for any shadow byte);
    - the frame's unwritten plan slots come from the frame's own [stk] (it is writable), not the free stack's;
    - rt_settings_decode is called through [rta_settings_decode_stmtF],           's proposed variant (the plan
      S = FR + 1072 lies below lo, apart from the image and the shadow), a Section hypothesis until it is proved. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan Asan.ZL2W.UA_run_end Asan.ZL2W.UA_rt_piece
  AsanOnly.ZL2W.UA_rt_settings_decode AsanOnly.ZL2W.UA_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2MemDefsA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtM3DefsA
  AsanOnly.ZL2W.UA_rt_arm_s1r AsanOnly.ZL2W.UA_rt_plan_chainA AsanOnly.ZL2W.UA_rt_arm_s1f AsanOnly.ZL2W.RtFsTblA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain
  Core.ZL2W.U_rt_settings_decode Core.ZL2W.U_rt_piece Core.ZL2W.U_cells_conv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** 0. rt_settings_decode with the plan below lo (          's proposed variant,         [bv_unsigned sp <= S]
    becomes a disjunction; the rest as UA_rt_settings_decode.rta_settings_decode_stmt).            's c0 build
    (      ): the high-shadow case also bounds the cursor and the input below UTOP, so the plan's stores miss the
    cursor's shadow.  A local copy until           's UA_rt_settings_decodeF lands; then this file Requires it. *)
Definition rta_settings_decode_stmtF : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> rta_shadow_dyn + 8 <= lo ->
    a0 = wz C -> a1 = wz S ->
    0 <= C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> 0 <= S -> S + 28 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 6) ->
    rw_cells psegs m S [CB 28 junk] ->
    0 <= p -> p + 6 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UA_run_end.rta_shadow_cells m ->
    zshR psegs m C 2 -> acc psegs m p (Z.min n 6) -> acc psegs m S 28 -> acc psegs m rta_strategy_table 20 ->
    bv_unsigned sp <= C ->
    (bv_unsigned sp <= S \/ (S + 28 <= lo /\ (S + 28 <= rta_img_lo \/ rta_img_hi <= S)
                              /\ (S + 28 <= shad 0 \/ (shad UTOP <= S /\ C + 16 <= UTOP /\ p + 6 <= UTOP)))) ->
    (bv_unsigned sp <= p \/ p + 6 <= lo) ->
    (C + 16 <= p \/ p + 6 <= C) -> (S + 28 <= p \/ p + 6 <= S) -> (C + 16 <= S \/ S + 28 <= C) ->
    shad C + 2 <= lo -> shad p + 2 <= lo -> shad S + 5 <= lo -> shad rta_strategy_table + 4 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 16); (S, S + 28)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 6)); C8 (wz (n - Z.min n 6))]
                 /\ rw_cells psegs m' S
                      (U_rt_settings_decode.settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs)))))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_settings_decode_entry) fc None m (seg_rom psegs)).

(** the frozen statement follows from the variant (its left disjunct) *)
Lemma sd_stmtF_stmt : rta_settings_decode_stmtF -> rta_settings_decode_stmt.
Proof.
  intros SDF. unfold rta_settings_decode_stmt. intros until junk. intros. eapply SDF; try eassumption.
  left. assumption.
Qed.

(** ** 1. The fake arm's geometry *)

(** sp0 = SP0; the locals at S1, at least a page above lo; the fake frame FR below lo, 32-aligned, outside the image
    and the shadow of user space; the shadow of every address below sp0 lies below lo; sp0 inside user space *)
Definition pgeoF (SP0 S1 FR lo : Z) : Prop :=
  S1 = Z.land (SP0 - 192) (-32) /\ FR + 1568 <= lo /\ 0 <= lo /\ lo <= S1 - 4096 /\ SP0 < 2 ^ 62
  /\ rta_shadow_dyn + 8 <= lo /\ (forall x, 0 <= x < SP0 -> shad x < lo) /\ SP0 <= UTOP
  /\ 0 < FR /\ FR mod 32 = 0
  /\ (FR + 1568 <= rta_img_lo \/ rta_img_hi <= FR) /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR).

Lemma pcf_shl : forall SP0 S1 FR lo, pgeoF SP0 S1 FR lo ->
  forall x k, 0 <= x -> 0 <= k -> x + 8 * k < SP0 -> shad x + k < lo.
Proof.
  intros SP0 S1 FR lo (_ & _ & _ & _ & _ & _ & SH & _) x k H0 H1 H2.
  rewrite <- pca_shad_add8. apply SH. lia.
Qed.

Lemma pcf_shl0 : forall SP0 S1 FR lo, pgeoF SP0 S1 FR lo -> forall x, 0 <= x < SP0 -> shad x < lo.
Proof. intros SP0 S1 FR lo (_ & _ & _ & _ & _ & _ & SH & _) x H. exact (SH x H). Qed.

(** the fake frame and its own shadow are apart *)
Lemma pcf_shff : forall FR, 0 < FR -> (FR + 1568 <= shad 0 \/ shad UTOP <= FR) ->
  shad FR + 196 <= FR \/ FR + 1568 <= shad FR.
Proof. intros FR H0 H. unfold shad, SHB, UTOP in *. Z.div_mod_to_equations. lia. Qed.

(** the shadow byte of any address below sp0 is apart from the fake frame *)
Lemma pcf_shx : forall SP0 S1 FR lo, pgeoF SP0 S1 FR lo ->
  forall x, 0 <= x < SP0 -> shad x + 1 <= FR \/ FR + 1568 <= shad x.
Proof.
  intros SP0 S1 FR lo (_ & _ & _ & _ & _ & _ & _ & UT & _ & _ & _ & FRS) x Hx.
  assert (A : shad 0 <= shad x /\ shad x + 1 <= shad UTOP) by (unfold shad, UTOP in *; Z.div_mod_to_equations; lia).
  lia.
Qed.

Lemma pcf_shk : forall SP0 S1 FR lo, pgeoF SP0 S1 FR lo ->
  forall x k, 0 <= x -> 0 <= k <= 8 -> x + 8 * k < SP0 -> shad x + k + 1 <= FR \/ FR + 1568 <= shad x.
Proof.
  intros SP0 S1 FR lo G x k H0 H1 H2.
  pose proof (pcf_shx SP0 S1 FR lo G x ltac:(lia)) as A.
  pose proof (pcf_shx SP0 S1 FR lo G (x + 8 * k) ltac:(lia)) as B. rewrite pca_shad_add8 in B. lia.
Qed.

Lemma pcf_geo : forall SP0 S1 FR lo, pgeoF SP0 S1 FR lo ->
  S1 mod 32 = 0 /\ SP0 - 223 <= S1 <= SP0 - 192 /\ FR mod 32 = 0 /\ lfa_geo S1 FR /\ shad FR + 196 <= lo.
Proof.
  intros SP0 S1 FR lo G. pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & SH & UT & FR0 & FRM & FRI & FRS).
  rewrite pca_land32 in ES1.
  pose proof (Z.mod_pos_bound (SP0 - 192) 32 ltac:(lia)) as MB.
  assert (M32 : S1 mod 32 = 0).
  { rewrite ES1. replace (SP0 - 192 - (SP0 - 192) mod 32) with (32 * ((SP0 - 192) / 32))
      by (pose proof (Z.div_mod (SP0 - 192) 32 ltac:(lia)); lia).
    rewrite Z.mul_comm. apply Z.mod_mul. lia. }
  assert (SHF : shad FR + 196 <= lo).
  { pose proof (pcf_shl SP0 S1 FR lo G FR 195 ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  pose proof (pcf_shff FR FR0 FRS) as SFF.
  split; [exact M32|]. split; [lia|]. split; [exact FRM|]. split; [|exact SHF].
  unfold lfa_geo. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact FRM|].
  split; [lia|]. apart_lia.
Qed.

(** the shadow of an image address (below the dynamic-shadow slot) lies below lo and apart from the fake frame *)
Lemma pcf_shl_img : forall SP0 S1 FR lo, pgeoF SP0 S1 FR lo ->
  forall x k, 0 <= x -> 0 <= k <= 8 -> x + 8 * k <= rta_shadow_dyn ->
  shad x + k < lo /\ (shad x + k + 1 <= FR \/ FR + 1568 <= shad x).
Proof.
  intros SP0 S1 FR lo G x k H0 H1 H2.
  pose proof G as (_ & _ & _ & LOS & _ & DYN & _).
  pose proof (pcf_geo SP0 S1 FR lo G) as (_ & SR & _).
  split; [apply (pcf_shl SP0 S1 FR lo G x k H0 ltac:(lia)); lia|].
  apply (pcf_shk SP0 S1 FR lo G x k H0 H1). lia.
Qed.

(** ** 2. The tail's writes: at or above lo, or inside the fake frame *)

Definition wokF (lo FR : Z) (iv : Z * Z) : Prop := lo <= fst iv \/ (FR <= fst iv /\ snd iv <= FR + 1568).

(** the eight locals at S1 + 8 the mode segments leave (v6: no fake-frame cell; FR stays in s4) *)
Definition locF (FR : Z) : list cell :=
  [C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416)); C8 (wz (FR + 480));
   C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072)); C8 (wz FR)].

(** where the tail writes: the callees' frames below S1, the plan in the fake frame, the locals and the cursor *)
Definition WRF (S1 FR : Z) : list (Z * Z) := [(S1 - 48, S1); (FR + 1072, FR + 1504); (S1 + 8, S1 + 88)].

Ltac sfpf := let x := fresh "x" in let H := fresh "H" in
  intros x H; unfold WRF in *; cbn [outside] in *; repeat split; try exact I; lia.

Lemma pcf_dj : forall (W : list (Z * Z)) lo FR A n, Forall (wokF lo FR) W -> A + n <= lo ->
  (A + n <= FR \/ FR + 1568 <= A) -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros lo FR A n HW H1 H2; cbn [disjoint_from]; [exact I|].
  inversion HW as [|? ? H3 H4]; subst. unfold wokF in H3. cbn [fst snd] in H3.
  split; [lia| exact (IH lo FR A n H4 H1 H2)].
Qed.

(** a shadow byte below sp0 misses every such write *)
Lemma pcf_dj_sh : forall SP0 S1 FR lo (W : list (Z * Z)) x, pgeoF SP0 S1 FR lo -> Forall (wokF lo FR) W ->
  0 <= x < SP0 -> disjoint_from W (shad x) 1.
Proof.
  intros SP0 S1 FR lo W x G WL Hx. apply (pcf_dj W lo FR); [exact WL| |].
  - pose proof (pcf_shl0 SP0 S1 FR lo G x Hx). lia.
  - pose proof (pcf_shx SP0 S1 FR lo G x Hx). lia.
Qed.

Lemma pcf_wrf_ok : forall SP0 S1 FR lo, pgeoF SP0 S1 FR lo -> Forall (wokF lo FR) (WRF S1 FR).
Proof.
  intros SP0 S1 FR lo G. pose proof G as (_ & EFR & _ & LOS & _). unfold WRF.
  repeat constructor; unfold wokF; cbn [fst snd]; lia.
Qed.

(** the constants and the cursor's shadow across such a write *)
Lemma pcf_low : forall SP0 S1 FR lo (m m' : mem) W, pgeoF SP0 S1 FR lo ->
  Forall (wokF lo FR) W -> munch W m m' -> kA m -> zshR psegs m (S1 + 72) 2 ->
  kA m' /\ zshR psegs m' (S1 + 72) 2.
Proof.
  intros SP0 S1 FR lo m m' W G WL MU (SC & TB) ZC.
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & SHG & UT & FR0 & FRM & FRI & FRS).
  pose proof (pcf_geo SP0 S1 FR lo G) as (M32 & SR & _ & _ & _).
  unfold rta_shadow_dyn, rta_img_lo, rta_img_hi in *.
  split.
  - destruct SC as [G1 G2]. split; [split|].
    + eapply ro_cells_transport; [exact G1| exact MU|].
      apply (pcf_dj _ lo FR); [exact WL| |]; unfold rta_got_shadow; cbn [cells_size csize]; lia.
    + eapply ro_cells_transport; [exact G2| exact MU|].
      apply (pcf_dj _ lo FR); [exact WL| |]; unfold rta_shadow_dyn; cbn [cells_size csize]; lia.
    + destruct TB as (T1 & T2 & T3).
      split; [|split]; (eapply acc_munch; [exact MU| | eassumption]);
        intros i Hi; apply (pcf_dj_sh SP0 S1 FR lo _ _ G WL);
        unfold rta_strategy_tbl, rta_dflush_tbl, rta_iflush_tbl in *; lia.
  - eapply zshR_munch; [exact ZC| exact MU|]. change (Z.of_nat 2) with 2.
    pose proof (pcf_shl SP0 S1 FR lo G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)).
    pose proof (pcf_shk SP0 S1 FR lo G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)).
    apply (pcf_dj _ lo FR); [exact WL| lia| lia].
Qed.

(** what the free stack, the constants and the cursor's shadow keep across the tail's writes *)
Lemma pcf_fix : forall SP0 S1 FR lo (m0 m : mem), pgeoF SP0 S1 FR lo ->
  stk psegs m0 lo SP0 -> kA m0 -> zshR psegs m0 (S1 + 72) 2 -> munch (WRF S1 FR) m0 m -> wmono psegs m0 m ->
  stk psegs m lo SP0 /\ kA m /\ zshR psegs m (S1 + 72) 2.
Proof.
  intros SP0 S1 FR lo m0 m G ST KA ZC MU WM.
  split; [exact (pca_stk_wmono m0 m lo SP0 ST WM)|].
  exact (pcf_low SP0 S1 FR lo m0 m _ G (pcf_wrf_ok SP0 S1 FR lo G) MU KA ZC).
Qed.

(** the input's [acc] and bytes across such a write, the input apart from the fake frame *)
Lemma pcf_cur_xport : forall SP0 S1 FR lo (m m' : mem) W P N rest, pgeoF SP0 S1 FR lo ->
  (P + N <= FR \/ FR + 1568 <= P) -> Forall (wokF lo FR) W -> munch W m m' ->
  ro_cells psegs m P (map C1 rest) -> length rest = Z.to_nat N -> 0 <= P -> 0 <= N -> P + N + 8 <= lo ->
  acc psegs m P N ->
  ro_cells psegs m' P (map C1 rest) /\ acc psegs m' P N.
Proof.
  intros SP0 S1 FR lo m m' W P N rest G IFP WL MU DAT LEN HP HN HPN AC.
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & SHG & UT & FR0 & FRM & FRI & FRS).
  pose proof (pcf_geo SP0 S1 FR lo G) as (_ & SR & _).
  split.
  - eapply ro_cells_transport; [exact DAT| exact MU|].
    apply (pcf_dj _ lo FR); [exact WL| |]; rewrite pca_cs_c1; lia.
  - eapply acc_munch; [exact MU| | exact AC]. intros i Hi. apply (pcf_dj_sh SP0 S1 FR lo _ (P + i) G WL). lia.
Qed.

(** ** 3. The tail on the fake arm (UA_rt_plan_chainA's sections 4-12, restated) *)

Lemma pcf_two : forall ret1 ret2 tab base, mid_stmt ret1 ret2 tab base ->
  0 <= ret1 < 2 ^ 64 -> ret1 mod 2 = 0 -> 0 <= ret2 < 2 ^ 64 -> ret2 mod 2 = 0 -> 64 <= base <= 256 ->
  forall (gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
         (SP0 S1 FR lo K P N : Z) (m : mem) (rest : list byte) (xin : word),
  pgeoF SP0 S1 FR lo -> 0 <= K <= 7 ->
  curA m S1 lo P N rest -> (P + N <= FR \/ FR + 1568 <= P) -> stk psegs m lo SP0 -> kA m -> zshR psegs m (S1 + 72) 2 ->
  rw_cells psegs m (FR + 1072 + base + 24 * K + -16) [C8 xin] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
      ms' = MS (mkR (wz ret2) (wz S1) gp tp t0' t1' t2' (wz SP0) (wz S1)
                    (wz (U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536)) a1' a2' a3' a4' a5' a6' a7'
                    (wz (FR + 1072 + base + 24 * K)) (wz (shad FR)) (wz FR) (wz SHB) (wz (FR + 32))
                    (wz (8 - K)) (wz 205) (wz tab) (wz (FR + 448)) (wz FR) t3' t4' t5' t6')
               Fr (wz ret2) fc None m' (seg_rom psegs)
      /\ curA m' S1 lo (P + Z.min N 3 + Z.min (N - Z.min N 3) 3) (N - Z.min N 3 - Z.min (N - Z.min N 3) 3)
              (skipn 3 (skipn 3 rest))
      /\ rw_cells psegs m' (FR + 1072 + base + 24 * K + -16) [C8 (wz (U_rt_piece.piece_val (firstn 3 rest) 65536))]
      /\ 1 <= U_rt_piece.piece_val (firstn 3 rest) 65536 <= 65536
      /\ 1 <= U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536 <= 65536
      /\ munch [(S1 - 48, S1); (S1 + 72, S1 + 88);
                (FR + 1072 + base + 24 * K + -16, FR + 1072 + base + 24 * K + -8)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR (wz ret1) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (FR + 1072 + base + 24 * K)) (wz (shad FR)) (wz FR) (wz SHB) (wz (FR + 32))
             (wz (8 - K)) (wz 205) (wz tab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
        Fr (wz rta_piece_entry) fc None m (seg_rom psegs)).
Proof.
  intros ret1 ret2 tab base MID R1 R1e R2 R2e HB gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc SP0 S1 FR lo K P N
    m rest xin G HK (CUR & DAT & LEN & HP & HN & HPN & AC) IFP ST KA ZC SIN MI.
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & SHG & UT & FR0 & FRM & FRI & FRS).
  pose proof (pcf_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  assert (UFR : bv_unsigned (wz FR) = FR) by (apply unsigned_lit; lia).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (STF : stk psegs m lo S1) by (exact (proj1 (stk_split psegs m lo S1 SP0 ST ltac:(lia)))).
  assert (C8M : (S1 + 72) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof rta_piece_proof as RP. unfold rta_piece_stmt in RP.
  pose proof (pcf_shl SP0 S1 FR lo G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SHC.
  pose proof (U_rt_plan_chain.piece_rng (firstn 3 rest)) as PR1.
  pose proof (U_rt_plan_chain.piece_rng (firstn 3 (skipn 3 rest))) as PR2.
  pose proof KA as (SC & _).
  (* first rt_piece: the step's in *)
  destruct (pca_move3 m P N rest DAT LEN HN) as (D3 & DR1 & LR1 & LF1).
  pose proof (pcf_shl SP0 S1 FR lo G P 2 HP ltac:(lia) ltac:(lia)) as SHP.
  assert (AC3 : acc psegs m P (Z.min N 3)) by (eapply acc_sub; [exact AC| lia| lia]).
  eapply evt_cut.
  { apply (RP (wz ret1) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (FR + 1072 + base + 24 * K)) (wz (shad FR)) (wz FR) (wz SHB) (wz (FR + 32))
             (wz (8 - K)) (wz 205) (wz tab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6 Fr fc m lo (S1 + 72) P N 65536
             (firstn 3 rest)); rewrite ?UFR, ?US1; first [reflexivity| assumption| lia]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1).
  rewrite ?US1 in MU1, ST1.
  rewrite ret_pc_even by first [lia| assumption].
  (* the segment between: the step's in stored *)
  assert (SIN1 : rw_cells psegs m1 (FR + 1072 + base + 24 * K + -16) [C8 xin]).
  { eapply rw_cells_transport; [exact SIN| exact MU1| exact WM1| cbn [cells_size csize]; dj]. }
  eapply evt_cut.
  { apply (MID (wz ret1) (wz S1) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz FR) t3' t4' t5' t6' xin S1 FR K
             (FR + 1072 + base + 24 * K) (U_rt_piece.piece_val (firstn 3 rest) 65536) Fr fc m1);
      first [reflexivity| assumption| lia]. }
  intros ms2 (m2 & -> & VIN2 & MU2 & WM2 & MI2).
  assert (MU12 : munch [(S1 - 48, S1); (S1 + 72, S1 + 88);
                        (FR + 1072 + base + 24 * K + -16, FR + 1072 + base + 24 * K + -8)] m m2).
  { eapply U_rt_plan_chain.munch_step; [eapply U_rt_plan_chain.munch_step; [exact (munch_refl _ m)| exact MU1| sfp]|
      exact MU2| sfp]. }
  assert (WL12 : Forall (wokF lo FR) [(S1 - 48, S1); (S1 + 72, S1 + 88);
                        (FR + 1072 + base + 24 * K + -16, FR + 1072 + base + 24 * K + -8)])
    by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
  destruct (pcf_low SP0 S1 FR lo m m2 _ G WL12 MU12 KA ZC) as ((SC2 & _) & ZC2).
  (* second rt_piece: the step's out *)
  assert (CUR2 : rw_cells psegs m2 (S1 + 72) [C8 (wz (P + Z.min N 3)); C8 (wz (N - Z.min N 3))]).
  { eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2| cbn [cells_size csize]; dj]. }
  assert (ST2 : stk psegs m2 lo S1) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| dj]).
  assert (AC1 : acc psegs m (P + Z.min N 3) (N - Z.min N 3)) by (eapply acc_sub; [exact AC| lia| lia]).
  destruct (pcf_cur_xport SP0 S1 FR lo m m2 _ (P + Z.min N 3) (N - Z.min N 3) (skipn 3 rest) G ltac:(lia) WL12 MU12
              DR1 LR1 ltac:(lia) ltac:(lia) ltac:(lia) AC1) as [DR12 AC12].
  destruct (pca_move3 m2 (P + Z.min N 3) (N - Z.min N 3) (skipn 3 rest) DR12 LR1 ltac:(lia)) as (D3b & DR2 & LR2 & LF2).
  pose proof (pcf_shl SP0 S1 FR lo G (P + Z.min N 3) 2 ltac:(lia) ltac:(lia) ltac:(lia)) as SHP2.
  assert (AC3b : acc psegs m2 (P + Z.min N 3) (Z.min (N - Z.min N 3) 3)) by (eapply acc_sub; [exact AC12| lia| lia]).
  eapply evt_cut.
  { apply (RP (wz ret2) (wz S1) gp tp t0' t1' t2' (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2' a3' a4' a5' a6' a7'
             (wz (FR + 1072 + base + 24 * K)) (wz (shad FR)) (wz FR) (wz SHB) (wz (FR + 32))
             (wz (8 - K)) (wz 205) (wz tab) (wz (FR + 448)) (wz FR) t3' t4' t5' t6' Fr fc m2 lo (S1 + 72)
             (P + Z.min N 3) (N - Z.min N 3) 65536 (firstn 3 (skipn 3 rest))); rewrite ?UFR, ?US1;
      first [reflexivity| assumption| lia]. }
  intros ms3 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 &
              -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite ?US1 in MU3, ST3.
  rewrite ret_pc_even by first [lia| assumption].
  apply evt_done.
  assert (WL3 : Forall (wokF lo FR) [(S1 - 48, S1); (S1 + 72, S1 + 72 + 16)])
    by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
  assert (AC2 : acc psegs m2 (P + Z.min N 3 + Z.min (N - Z.min N 3) 3) (N - Z.min N 3 - Z.min (N - Z.min N 3) 3))
    by (eapply acc_sub; [exact AC12| lia| lia]).
  destruct (pcf_cur_xport SP0 S1 FR lo m2 m3 _ (P + Z.min N 3 + Z.min (N - Z.min N 3) 3)
              (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) (skipn 3 (skipn 3 rest)) G ltac:(lia) WL3 MU3
              DR2 LR2 ltac:(lia) ltac:(lia) ltac:(lia) AC2) as [DR3 AC3c].
  exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m3.
  split; [reflexivity|].
  split; [split; [exact CUR3|]; split; [exact DR3|]; split; [exact LR2|]; split; [lia|]; split; [lia|]; split; [lia|];
          exact AC3c|].
  split; [eapply rw_cells_transport; [exact VIN2| exact MU3| exact WM3| cbn [cells_size csize]; dj]|].
  split; [exact PR1|]. split; [exact PR2|].
  split; [eapply U_rt_plan_chain.munch_step; [exact MU12| exact MU3| sfp]|].
  split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM3]| exact MI3].
Qed.

(** ** 5. The deflate steps' loop head *)

(** Before step [K]'s first rt_piece: the registers as the segments leave them (sp = FR, s2 = &d[K].flush, s7 = 8 - K
    steps left), the cursor and the bytes it points at, the settings and the mode / nd cells from [c]'s prefix,
    steps [0, K) written and equal to the first [K] of [steps_of 8 dflush_of c3], the rest still to read from the
    cursor; the locals at S1; the writes since [m0] in [WRF]. *)
Definition dinvF (gp tp : word) (Fr : bvmap 5 word) (fc : bv 32) (SP0 S1 FR lo : Z) (m0 : mem) (c : list Z)
    (CD CE : Z) (K : nat) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (st : rt_settings) (mb bd : Z) (c3 : list Z) (done : list rt_step),
    ms = MS (mkR (wz lfa_ret_d1) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
                 (wz (FR + 1072 + 64 + 24 * Z.of_nat K)) (wz (shad FR)) (wz FR) (wz SHB) (wz (FR + 32))
                 (wz (8 - Z.of_nat K)) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
            Fr (wz rta_piece_entry) fc None m (seg_rom psegs)
    /\ (K <= 7)%nat
    /\ curA m S1 lo P N rest /\ CD <= P /\ P + N = CE
    /\ U_rt_plan_chain.pfx c st mb bd c3
    /\ steps_of RT_STEPS dflush_of c3
       = (done ++ fst (steps_of (8 - K) dflush_of (map (fun b => bv_unsigned b) rest)),
          snd (steps_of (8 - K) dflush_of (map (fun b => bv_unsigned b) rest)))
    /\ length done = K
    /\ rw_cells psegs m (FR + 1072) (U_rt_settings_decode.settings_cells st)
    /\ rw_cells psegs m (FR + 1072 + 28) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))]
    /\ (forall k, (0 <= k < K)%nat ->
          rw_cells psegs m (FR + 1072 + 48 + 24 * Z.of_nat k)
            (U_rt_plan_chain.step_cells (nth k done U_rt_plan_chain.dflt_step)))
    /\ rw_cells psegs m (S1 + 8) (locF FR)
    /\ munch (WRF S1 FR) m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

Lemma pcf_d0 : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) P N rest st mb bd c3,
  curA m S1 lo P N rest -> CD <= P -> P + N = CE ->
  U_rt_plan_chain.pfx c st mb bd c3 -> c3 = map (fun b => bv_unsigned b) rest ->
  rw_cells psegs m (FR + 1072) (U_rt_settings_decode.settings_cells st) ->
  rw_cells psegs m (FR + 1072 + 28) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))] ->
  rw_cells psegs m (S1 + 8) (locF FR) ->
  munch (WRF S1 FR) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
  dinvF gp tp Fr fc SP0 S1 FR lo m0 c CD CE 0
    (MS (mkR (wz lfa_ret_d1) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (FR + 1072 + 64)) (wz (shad FR)) (wz FR) (wz SHB) (wz (FR + 32)) (wz 8) (wz 205)
             (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6) Fr (wz rta_piece_entry) fc None m (seg_rom psegs)).
Proof.
  intros until c3. intros CUR CDP CEP PF EC3 SET PL LOC MU WM MI.
  unfold dinvF. exists t0, t1, t2, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m, P, N, rest, st, mb, bd, c3, [].
  split; [cbn [Z.of_nat]; rewrite Z.mul_0_r, Z.add_0_r, Z.sub_0_r; reflexivity|].
  split; [lia|]. split; [exact CUR|]. split; [exact CDP|]. split; [exact CEP|]. split; [exact PF|].
  split; [subst c3; cbn [app Nat.sub]; unfold RT_STEPS; destruct (steps_of 8 dflush_of _); reflexivity|].
  split; [reflexivity|]. split; [exact SET|]. split; [exact PL|].
  split; [intros k Hk; lia|]. split; [exact LOC|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** the locals and the cursor the mode segments leave, apart *)
Lemma pcf_loc_split : forall (m : mem) S1 FR (P N : Z),
  rw_cells psegs m (S1 + 8) [C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416));
                             C8 (wz (FR + 480)); C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072)); C8 (wz FR);
                             C8 (wz P); C8 (wz N)] ->
  rw_cells psegs m (S1 + 8) (locF FR) /\ rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz N)].
Proof.
  intros m S1 FR P N H. change [C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416));
                             C8 (wz (FR + 480)); C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072)); C8 (wz FR);
                             C8 (wz P); C8 (wz N)] with (locF FR ++ [C8 (wz P); C8 (wz N)]) in H.
  apply rwc_app in H. destruct H as [H1 H2]. split; [exact H1|]. eapply rwc_eq; [exact H2|].
  unfold locF. cbn [cells_size csize]. lia.
Qed.

(** ** 6. The prefix: rt_settings_decode and the mode / nd bytes, to the deflate steps' loop head *)

Theorem pcf_prefix : forall (gp tp t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word)
    (fc : bv 32) (SP0 S1 FR lo D SZ : Z) (m : mem) (bs jf jA jg : list byte) (sv : list cell),
  rta_settings_decode_stmtF ->
  pgeoF SP0 S1 FR lo -> 0 < D -> 0 <= SZ -> D + SZ + 8 <= lo -> (D + SZ <= FR \/ FR + 1568 <= D) ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> acc psegs m D SZ ->
  stk psegs m lo SP0 -> kA m -> zshR psegs m (S1 + 72) 2 -> zshR psegs m (FR + 1072) 54 ->
  rw_cells psegs m FR ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1544 jf]) ->
  rw_cells psegs m S1 (lfa_top_mid (SP0 - 192 - S1) jA (wz (FR + 1072)) (wz FR) (wz D) (wz SZ) jg sv) ->
  mem_inv psegs m ->
  evt psegs (dinvF gp tp Fr fc SP0 S1 FR lo m (map (fun b => bv_unsigned b) bs) D (D + SZ) 0)
    (MS (mkR (wz lfa_ret_sd) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz (FR + 1072)) (wz (-13))
             (wz lfa_entry_pc) (wz (-15)) a5 a6 a7 (wz SZ) (wz (shad FR)) (wz FR) (wz SHB) (wz D) s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz rta_settings_decode_entry) fc None m (seg_rom psegs)).
Proof.
  intros until sv. intros SD G HD HSZ HDL IFD DAT LEN AC ST KA ZC ZP FRH TM MI.
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & SHG & UT & FR0 & FRM & FRI & FRS).
  pose proof (pcf_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  pose proof KA as (SC & TB). pose proof TB as (T1 & T2 & T3).
  assert (UFR : bv_unsigned (wz FR) = FR) by (apply unsigned_lit; lia).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (STF : stk psegs m lo S1) by (exact (proj1 (stk_split psegs m lo S1 SP0 ST ltac:(lia)))).
  assert (STP : stk psegs m FR (FR + 1568)) by (apply (pca_stk_of _ _ _ _ FRH); cbn [app cells_size csize]; lia).
  destruct (pca_top_split m S1 _ _ _ _ _ _ _ _ TM) as (T24 & T56 & TC & TR).
  (* the plan's settings slot, from the frame's block *)
  assert (FB : rw_cells psegs m (FR + 24) [CB 1544 jf]).
  { apply rwc_app in FRH. destruct FRH as [_ H]. eapply rwc_eq; [exact H| cbn [cells_size csize]; lia]. }
  pose proof (rwc_cut m (FR + 24) 1544 jf 1048 28 FB ltac:(lia)) as FS.
  replace (FR + 24 + Z.of_nat 1048) with (FR + 1072) in FS by lia.
  (* rt_settings_decode *)
  unfold rta_settings_decode_stmtF in SD.
  destruct (pca_roc_split m D bs 6 DAT) as [DAT6 DATR].
  rewrite length_firstn in DATR.
  assert (L6 : length (firstn 6 bs) = Z.to_nat (Z.min SZ 6)) by (rewrite length_firstn; lia).
  assert (AC6 : acc psegs m D (Z.min SZ 6)) by (eapply acc_sub; [exact AC| lia| lia]).
  assert (ACS0 : acc psegs m (FR + 1072) (8 * Z.of_nat 54)).
  { apply acc_zero_run; [Z.div_mod_to_equations; lia| lia| exact ZP]. }
  change (8 * Z.of_nat 54) with 432 in ACS0.
  assert (ACS : acc psegs m (FR + 1072) 28) by (eapply acc_sub; [exact ACS0| lia| lia]).
  assert (C8M : (S1 + 72) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof (pcf_shl SP0 S1 FR lo G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SHC.
  pose proof (pcf_shl SP0 S1 FR lo G D 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SHD.
  pose proof (pcf_shl SP0 S1 FR lo G (FR + 1072) 4 ltac:(lia) ltac:(lia) ltac:(lia)) as SHS.
  assert (STB : rta_strategy_table + 8 * 3 < SP0).
  { unfold rta_strategy_table. unfold rta_shadow_dyn in DYN. lia. }
  pose proof (pcf_shl SP0 S1 FR lo G rta_strategy_table 3 ltac:(unfold rta_strategy_table; lia) ltac:(lia) STB) as SHT.
  eapply evt_cut.
  { apply (SD (wz lfa_ret_sd) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz (FR + 1072)) (wz (-13))
             (wz lfa_entry_pc) (wz (-15)) a5 a6 a7 (wz SZ) (wz (shad FR)) (wz FR) (wz SHB) (wz D) s7 s8 s9 s10 (wz FR) t3 t4 t5 t6
             Fr fc m lo (S1 + 72) (FR + 1072) D SZ (firstn 6 bs) (firstn 28 (skipn 1048 jf)));
      rewrite ?UFR, ?US1; first [reflexivity| assumption| lia]. }
  intros ms2 (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 &
              -> & MU2 & WM2 & MI2 & ST2 & CUR2 & SET2).
  rewrite ?US1 in MU2, ST2.
  rewrite ret_pc_even by (unfold lfa_ret_sd; first [lia| reflexivity]).
  destruct (U_rt_plan_chain.sd_cut bs) as [SDF SDS]. rewrite SDF in SET2.
  assert (WL2 : Forall (wokF lo FR) [(S1 - 16, S1); (S1 + 72, S1 + 72 + 16); (FR + 1072, FR + 1072 + 28)])
    by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
  assert (ACR : acc psegs m (D + Z.min SZ 6) (SZ - Z.min SZ 6)) by (eapply acc_sub; [exact AC| lia| lia]).
  replace (D + Z.of_nat (Init.Nat.min 6 (length bs))) with (D + Z.min SZ 6) in DATR by lia.
  assert (LBR : length (skipn 6 bs) = Z.to_nat (SZ - Z.min SZ 6)) by (rewrite length_skipn; lia).
  destruct (pcf_cur_xport SP0 S1 FR lo m m2 _ (D + Z.min SZ 6) (SZ - Z.min SZ 6) (skipn 6 bs) G ltac:(lia) WL2 MU2
              DATR LBR ltac:(lia) ltac:(lia) ltac:(lia) ACR) as [DATR2 ACR2].
  destruct (pcf_low SP0 S1 FR lo m m2 _ G WL2 MU2 KA ZC) as (KA2 & ZC2).
  pose proof (pca_stk_wmono m m2 lo SP0 ST WM2) as STS2.
  pose proof (pca_stk_wmono m m2 FR (FR + 1568) STP WM2) as STP2.
  assert (T56b : rw_cells psegs m2 (S1 + 56) [C8 (wz (FR + 1072)); C8 (wz FR)])
    by (eapply rw_cells_transport; [exact T56| exact MU2| exact WM2| cbn [cells_size csize]; dj]).
  destruct (pca_stk_6c8 m2 lo SP0 (S1 + 8) STS2 ltac:(lia) ltac:(lia)) as (x8 & x16 & x24 & x32 & x40 & x48 & X4).
  destruct (pca_stk_3c4 m2 FR (FR + 1568) (FR + 1072 + 28) STP2 ltac:(lia) ltac:(lia)) as (x0 & x1 & x2 & XM).
  pose proof (pca_loc8 m2 S1 x8 x16 x24 x32 x40 x48 _ _ _ X4 T56b CUR2) as LOC2.
  set (P1 := D + Z.min SZ 6) in *.
  set (N1 := SZ - Z.min SZ 6) in *.
  assert (EP1 : P1 = D + Z.min SZ 6) by reflexivity.
  assert (EN1 : N1 = SZ - Z.min SZ 6) by reflexivity.
  pose proof (pcf_shl SP0 S1 FR lo G P1 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SHP1.
  pose proof (pcf_shk SP0 S1 FR lo G P1 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SKP1.
  assert (PF0 : forall c1, snd (settings_decode (map (fun b => bv_unsigned b) bs)) = c1 ->
            settings_decode (map (fun b => bv_unsigned b) bs)
            = (fst (settings_decode (map (fun b => bv_unsigned b) bs)), c1)).
  { intros c1 <-. destruct (settings_decode _); reflexivity. }
  assert (CASES : 2 <= N1 \/ N1 = 1 \/ N1 = 0) by lia.
  destruct CASES as [C2|[C1|C0]].
  - (* two or more bytes left: the mode byte and nd *)
    destruct (skipn 6 bs) as [|b0 [|b1 rest]] eqn:EB1; rewrite ?EB1 in LBR, DATR2, SDS; cbn [length] in LBR; try lia.
    pose proof lfa_s2b_proof as S2. unfold lfa_s2b_stmt in S2.
    destruct (pca_ro_c1 m2 P1 b0 (b1 :: rest) DATR2) as [RB0 DR1].
    destruct (pca_ro_c1 m2 (P1 + 1) b1 rest DR1) as [RB1 DR2'].
    assert (DR2 : ro_cells psegs m2 (P1 + 2) (map C1 rest)) by (eapply roc_eq; [exact DR2'| lia]).
    assert (RB01 : ro_cells psegs m2 P1 [C1 b0; C1 b1]).
    { change [C1 b0; C1 b1] with ([C1 b0] ++ [C1 b1]). apply roc_app. split; [exact RB0| exact RB1]. }
    assert (A2 : acc psegs m2 P1 2) by (eapply acc_sub; [exact ACR2| lia| lia]).
    eapply evt_cut.
    { apply (S2 (wz lfa_ret_sd) (wz S1) gp tp t0' t1' t2' (wz SP0) a0' a1' a2' a3' a4' a5' a6' a7' (wz SZ) (wz FR)
               (wz D) s7 s8 s9 s10 t3' t4' t5' t6' x0 x1 x2 x8 x16 x24 x32 x40 x48 b0 b1 S1 FR P1 N1 Fr fc m2);
        first [exact LOC2| assumption| lia| apart_lia]. }
    intros ms3 (a3s & m3 & -> & LOC3 & PL3 & MU3 & WM3 & MI3).
    apply evt_done.
    destruct (pcf_loc_split m3 S1 FR (P1 + 2) (N1 - 2) LOC3) as [LOC CUR3].
    assert (WL3 : Forall (wokF lo FR) [(FR + 1072 + 28, FR + 1072 + 40); (S1 + 8, S1 + 88)])
      by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
    destruct (pcf_cur_xport SP0 S1 FR lo m2 m3 _ (P1 + 2) (N1 - 2) rest G ltac:(lia) WL3 MU3 DR2 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(eapply acc_sub; [exact ACR2| lia| lia])) as [DR3 AC3].
    apply pcf_d0 with (P := P1 + 2) (N := N1 - 2) (rest := rest) (mb := bv_unsigned b0) (bd := bv_unsigned b1)
                      (st := fst (settings_decode (map (fun b => bv_unsigned b) bs)))
                      (c3 := map (fun b => bv_unsigned b) rest).
    + split; [exact CUR3|]. split; [exact DR3|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact AC3].
    + lia.
    + lia.
    + exists (snd (settings_decode (map (fun b => bv_unsigned b) bs))), (bv_unsigned b1 :: map (fun b => bv_unsigned b) rest).
      split; [apply PF0; reflexivity|]. rewrite SDS. split; reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [exact SET2| exact MU3| exact WM3| cbn [U_rt_settings_decode.settings_cells cells_size csize]; dj].
    + exact PL3.
    + exact LOC.
    + eapply U_rt_plan_chain.munch_step; [eapply U_rt_plan_chain.munch_step; [exact (munch_refl _ m)| exact MU2| sfpf]|
        exact MU3| sfpf].
    + eapply wmono_trans; eauto.
    + exact MI3.
  - (* one byte left: the mode byte; nd = 1 *)
    destruct (skipn 6 bs) as [|b0 [|b1 rest]] eqn:EB1; rewrite ?EB1 in LBR, DATR2, SDS; cbn [length] in LBR; try lia.
    pose proof lfa_s2a_proof as S2. unfold lfa_s2a_stmt in S2.
    destruct (pca_ro_c1 m2 P1 b0 [] DATR2) as [RB0 _].
    assert (A1 : acc psegs m2 P1 1) by (eapply acc_sub; [exact ACR2| lia| lia]).
    eapply evt_cut.
    { apply (S2 (wz lfa_ret_sd) (wz S1) gp tp t0' t1' t2' (wz SP0) a0' a1' a2' a3' a4' a5' a6' a7' (wz SZ) (wz FR)
               (wz D) s7 s8 s9 s10 t3' t4' t5' t6' x0 x1 x2 x8 x16 x24 x32 x40 x48 b0 S1 FR P1 N1 Fr fc m2);
        first [exact LOC2| assumption| lia| apart_lia]. }
    intros ms3 (a3s & m3 & -> & LOC3 & PL3 & MU3 & WM3 & MI3).
    apply evt_done.
    destruct (pcf_loc_split m3 S1 FR (P1 + 1) (N1 - 1) LOC3) as [LOC CUR3].
    apply pcf_d0 with (P := P1 + 1) (N := 0) (rest := []) (mb := bv_unsigned b0) (bd := 0) (c3 := [])
                      (st := fst (settings_decode (map (fun b => bv_unsigned b) bs))).
    + replace (N1 - 1) with 0 in CUR3 by lia.
      split; [exact CUR3|]. split; [apply pca_roc_nil; lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. intros i Hi. lia.
    + lia.
    + lia.
    + exists (snd (settings_decode (map (fun b => bv_unsigned b) bs))), [].
      split; [apply PF0; reflexivity|]. rewrite SDS. split; reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [exact SET2| exact MU3| exact WM3| cbn [U_rt_settings_decode.settings_cells cells_size csize]; dj].
    + exact PL3.
    + exact LOC.
    + eapply U_rt_plan_chain.munch_step; [eapply U_rt_plan_chain.munch_step; [exact (munch_refl _ m)| exact MU2| sfpf]|
        exact MU3| sfpf].
    + eapply wmono_trans; eauto.
    + exact MI3.
  - (* no byte left: file_mode = finish_last = 0, nd = 1 *)
    destruct (skipn 6 bs) as [|b0 rest] eqn:EB1; rewrite ?EB1 in LBR, DATR2, SDS; cbn [length] in LBR; try lia.
    pose proof lfa_s2z_proof as S2. unfold lfa_s2z_stmt in S2.
    eapply evt_cut.
    { apply (S2 (wz lfa_ret_sd) (wz S1) gp tp t0' t1' t2' (wz SP0) a0' a1' a2' a3' a4' a5' a6' a7' (wz SZ) (wz FR)
               (wz D) s7 s8 s9 s10 t3' t4' t5' t6' x0 x1 x2 x8 x16 x24 x32 x40 x48 S1 FR P1 N1 Fr fc m2);
        first [exact LOC2| assumption| lia]. }
    intros ms3 (m3 & -> & LOC3 & PL3 & MU3 & WM3 & MI3).
    apply evt_done.
    destruct (pcf_loc_split m3 S1 FR P1 N1 LOC3) as [LOC CUR3].
    apply pcf_d0 with (P := P1) (N := 0) (rest := []) (mb := 0) (bd := 0) (c3 := [])
                      (st := fst (settings_decode (map (fun b => bv_unsigned b) bs))).
    + rewrite C0 in CUR3.
      split; [exact CUR3|]. split; [apply pca_roc_nil; lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. intros i Hi. lia.
    + lia.
    + lia.
    + exists (snd (settings_decode (map (fun b => bv_unsigned b) bs))), [].
      split; [apply PF0; reflexivity|]. rewrite SDS. split; reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [exact SET2| exact MU3| exact WM3| cbn [U_rt_settings_decode.settings_cells cells_size csize]; dj].
    + exact PL3.
    + exact LOC.
    + eapply U_rt_plan_chain.munch_step; [eapply U_rt_plan_chain.munch_step; [exact (munch_refl _ m)| exact MU2| sfpf]|
        exact MU3| sfpf].
    + eapply wmono_trans; eauto.
    + exact MI3.
Qed.

Ltac szdjF := try unfold U_rt_plan_chain.step_cells; try unfold locF;
  cbn [U_rt_settings_decode.settings_cells cells_size csize]; dj.
Ltac xptF H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| szdjF].
Ltac xpt2F H MU WM MU' WM' := eapply rw_cells_transport; [xptF H MU WM| exact MU'| exact WM'| szdjF].

Theorem pcf_dloop : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE (K : nat) ms,
  pgeoF SP0 S1 FR lo -> stk psegs m0 lo SP0 -> stk psegs m0 FR (FR + 1568) -> (CE <= FR \/ FR + 1568 <= CD) ->
  kA m0 -> zshR psegs m0 (S1 + 72) 2 ->
  (K < 7)%nat ->
  dinvF gp tp Fr fc SP0 S1 FR lo m0 c CD CE K ms ->
  evt psegs (dinvF gp tp Fr fc SP0 S1 FR lo m0 c CD CE (S K)) ms.
Proof.
  intros until ms. intros G ST0 STP0 IFR KA0 ZC0 HK INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   done & -> & HK7 & CUR & CDP & CEP & PF & STEPS & LD & SET & PL & DONE & LOC & MU & WM & MI).
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & SHG & UT & FR0 & FRM & FRI & FRS).
  pose proof (pcf_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  destruct (pcf_fix SP0 S1 FR lo m0 m G ST0 KA0 ZC0 MU WM) as (ST & KA & ZC).
  pose proof (pca_stk_wmono m0 m FR (FR + 1568) STP0 WM) as STP.
  pose proof CUR as (CUR0 & DAT & LEN & HP & HN & HPN & AC).
  set (Kz := Z.of_nat K) in *.
  assert (EKz : Kz = Z.of_nat K) by reflexivity.
  destruct (pca_stk_slot m FR (FR + 1568) (FR + 1072 + 48 + 24 * Kz) STP ltac:(lia) ltac:(lia)) as (xin & xout & xfl & SIN & SOUT).
  eapply evt_cut.
  { apply (pcf_two lfa_ret_d1 lfa_ret_d2 lfa_dtab 64 pca_mid_d ltac:(unfold lfa_ret_d1; lia) ltac:(reflexivity)
             ltac:(unfold lfa_ret_d2; lia) ltac:(reflexivity) ltac:(lia) gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             SP0 S1 FR lo Kz P N m rest xin G ltac:(lia) CUR ltac:(lia) ST KA ZC); [eapply rwc_eq; [exact SIN| lia]| exact MI]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & CUR1 & VIN1 & PR1 & PR2 & MU1 & WM1 & MI1).
  set (V1 := U_rt_piece.piece_val (firstn 3 rest) 65536) in *.
  set (V2 := U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536) in *.
  set (P2 := P + Z.min N 3 + Z.min (N - Z.min N 3) 3) in *.
  set (N2 := N - Z.min N 3 - Z.min (N - Z.min N 3) 3) in *.
  assert (EP2 : P2 = P + Z.min N 3 + Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (EN2 : N2 = N - Z.min N 3 - Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (W1L : Forall (wokF lo FR) [(S1 - 48, S1); (S1 + 72, S1 + 88);
                  (FR + 1072 + 64 + 24 * Kz + -16, FR + 1072 + 64 + 24 * Kz + -8)])
    by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
  destruct (pcf_low SP0 S1 FR lo m m1 _ G W1L MU1 KA ZC) as ((SC1 & TB1) & ZC1).
  pose proof TB1 as (_ & T2 & _).
  assert (SOUT1 : rw_cells psegs m1 (FR + 1072 + 64 + 24 * Kz + -8) [C8 xout; C4 xfl])
    by (eapply rw_cells_transport; [eapply rwc_eq; [exact SOUT| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]).
  pose proof CUR1 as (CURC1 & DAT1 & LEN1 & HP1 & HN1 & HPN1 & AC1).
  replace (8 - K)%nat with (S (7 - K)) in STEPS by lia.
  rewrite U_rt_plan_chain.steps_step in STEPS.
  assert (MUm1 : munch (WRF S1 FR) m0 m1) by (eapply U_rt_plan_chain.munch_step; [exact MU| exact MU1| sfpf]).
  assert (CASES : 1 <= N2 \/ N2 = 0) by lia.
  destruct CASES as [C1|C0].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [lia|].
    pose proof lfa_s4l_proof as S4. unfold lfa_s4l_stmt in S4.
    destruct (pca_ro_c1 m1 P2 b rest3 DAT1) as [RB DR3].
    pose proof (pcf_shl0 SP0 S1 FR lo G P2 ltac:(lia)) as SHP2.
    pose proof (pcf_shk SP0 S1 FR lo G P2 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SKP2.
    pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as B5.
    pose proof (pcf_shl_img SP0 S1 FR lo G (lfa_dtab + 4 * (bv_unsigned b mod 5)) 3 ltac:(unfold lfa_dtab; lia) ltac:(lia)
                  ltac:(unfold lfa_dtab, rta_shadow_dyn; lia)) as (SHT & SKT).
    eapply evt_cut.
    { apply (S4 (wz lfa_ret_d2) (wz S1) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz FR) t3' t4' t5' t6' xout xfl b
               S1 FR Kz (FR + 1072 + 64 + 24 * Kz) V2 P2 N2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia| (eapply acc_sub; [exact AC1| lia| lia])|
               (eapply acc_sub; [exact T2| unfold lfa_dtab, rta_dflush_tbl; lia| unfold lfa_dtab, rta_dflush_tbl; lia])]. }
    intros ms2 (a2s & a3s & m2 & -> & CUR2 & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold dinvF.
    assert (W2L : Forall (wokF lo FR) [(S1 + 72, S1 + 88);
                    (FR + 1072 + 64 + 24 * Kz + -8, FR + 1072 + 64 + 24 * Kz + 4)])
      by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
    destruct (pcf_cur_xport SP0 S1 FR lo m1 m2 _ (P2 + 1) (N2 - 1) rest3 G ltac:(lia) W2L MU2 DR3 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(eapply acc_sub; [exact AC1| lia| lia])) as [DR4 AC4].
    exists t0', t1', t2', a2s, a3s, a4', a5', a6', a7', t3', t4', t5', t6', m2, (P2 + 1), (N2 - 1), rest3, st, mb, bd, c3,
      (done ++ [mkStep V1 V2 (dflush_of (bv_unsigned b))]).
    rewrite Nat2Z.inj_succ. unfold Z.succ. fold Kz.
    split; [replace (FR + 1072 + 64 + 24 * (Kz + 1)) with (FR + 1072 + 64 + 24 * Kz + 24) by lia;
            replace (8 - (Kz + 1)) with (7 - Kz) by lia; reflexivity|].
    split; [lia|].
    split; [split; [exact CUR2|]; split; [exact DR4|]; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia| exact AC4]|].
    split; [lia|]. split; [lia|]. split; [exact PF|].
    split; [rewrite STEPS; cbn [rd8 map fst snd]; rewrite <- app_assoc; reflexivity|].
    split; [rewrite length_app; cbn [length]; lia|].
    split; [xpt2F SET MU1 WM1 MU2 WM2|].
    split; [xpt2F PL MU1 WM1 MU2 WM2|].
    split.
    { intros k Hk. destruct (Nat.eq_dec k K) as [->|NE].
      - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step K LD). fold Kz.
        rewrite U_rt_plan_chain.dflush_lf. apply pca_step_cells.
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
        + eapply rwc_eq; [exact FL2| lia].
      - rewrite app_nth1 by lia. xpt2F (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
    split; [xpt2F LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpf]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [|lia].
    pose proof lfa_s4lz_proof as S4. unfold lfa_s4lz_stmt in S4.
    rewrite C0 in CURC1.
    pose proof (pcf_shl_img SP0 S1 FR lo G lfa_dtab 3 ltac:(unfold lfa_dtab; lia) ltac:(lia) ltac:(unfold lfa_dtab, rta_shadow_dyn; lia))
      as (SHT & SKT).
    eapply evt_cut.
    { apply (S4 (wz lfa_ret_d2) (wz S1) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz FR) t3' t4' t5' t6' xout xfl
               S1 FR Kz (FR + 1072 + 64 + 24 * Kz) V2 P2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia|
               (eapply acc_sub; [exact T2| unfold lfa_dtab, rta_dflush_tbl; lia| unfold lfa_dtab, rta_dflush_tbl; lia])]. }
    intros ms2 (a2s & m2 & -> & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold dinvF.
    exists t0', t1', t2', a2s, (wz (FR + 448)), a4', a5', a6', a7', t3', t4', t5', t6', m2, P2, 0, [], st, mb, bd, c3,
      (done ++ [mkStep V1 V2 (dflush_of 0)]).
    rewrite Nat2Z.inj_succ. unfold Z.succ. fold Kz.
    split; [replace (FR + 1072 + 64 + 24 * (Kz + 1)) with (FR + 1072 + 64 + 24 * Kz + 24) by lia;
            replace (8 - (Kz + 1)) with (7 - Kz) by lia; reflexivity|].
    split; [lia|].
    split; [split; [eapply rw_cells_transport; [exact CURC1| exact MU2| exact WM2| cbn [cells_size csize]; dj]|];
            split; [apply pca_roc_nil; lia|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; split; [lia|];
            intros i Hi; lia|].
    split; [lia|]. split; [lia|]. split; [exact PF|].
    split; [rewrite STEPS; cbn [rd8 map fst snd]; rewrite <- app_assoc; reflexivity|].
    split; [rewrite length_app; cbn [length]; lia|].
    split; [xpt2F SET MU1 WM1 MU2 WM2|].
    split; [xpt2F PL MU1 WM1 MU2 WM2|].
    split.
    { intros k Hk. destruct (Nat.eq_dec k K) as [->|NE].
      - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step K LD). fold Kz.
        change (dflush_of 0) with 0. apply pca_step_cells.
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
        + eapply rwc_eq; [exact FL2| lia].
      - rewrite app_nth1 by lia. xpt2F (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
    split; [xpt2F LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpf]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
Qed.

(** ** 8. The inflate steps' loop head *)

Definition iinvF (gp tp : word) (Fr : bvmap 5 word) (fc : bv 32) (SP0 S1 FR lo : Z) (m0 : mem) (c : list Z)
    (CD CE : Z) (J : nat) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (st : rt_settings) (mb bd : Z) (c3 : list Z) (ds : list rt_step) (c4 : list Z) (bi : Z) (c5 : list Z)
         (done : list rt_step),
    ms = MS (mkR (wz lfa_ret_i1) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
                 (wz (FR + 1072 + 256 + 24 * Z.of_nat J)) (wz (shad FR)) (wz FR) (wz SHB) (wz (FR + 32))
                 (wz (8 - Z.of_nat J)) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
            Fr (wz rta_piece_entry) fc None m (seg_rom psegs)
    /\ (J <= 7)%nat
    /\ curA m S1 lo P N rest /\ CD <= P /\ P + N = CE
    /\ U_rt_plan_chain.pfx c st mb bd c3
    /\ steps_of RT_STEPS dflush_of c3 = (ds, c4) /\ rd8 c4 = (bi, c5)
    /\ steps_of RT_STEPS iflush_of c5
       = (done ++ fst (steps_of (8 - J) iflush_of (map (fun b => bv_unsigned b) rest)),
          snd (steps_of (8 - J) iflush_of (map (fun b => bv_unsigned b) rest)))
    /\ length done = J
    /\ rw_cells psegs m (FR + 1072) (U_rt_settings_decode.settings_cells st)
    /\ rw_cells psegs m (FR + 1072 + 28) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))]
    /\ rw_cells psegs m (FR + 1072 + 40) [C4 (wz (lf_n8 bi))]
    /\ (forall k, (0 <= k < 8)%nat ->
          rw_cells psegs m (FR + 1072 + 48 + 24 * Z.of_nat k)
            (U_rt_plan_chain.step_cells (nth k ds U_rt_plan_chain.dflt_step)))
    /\ (forall k, (0 <= k < J)%nat ->
          rw_cells psegs m (FR + 1072 + 240 + 24 * Z.of_nat k)
            (U_rt_plan_chain.step_cells (nth k done U_rt_plan_chain.dflt_step)))
    /\ rw_cells psegs m (S1 + 8) (locF FR)
    /\ munch (WRF S1 FR) m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

Lemma pcf_i0 : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) P N rest st mb bd c3 ds c4 bi c5,
  curA m S1 lo P N rest -> CD <= P -> P + N = CE ->
  U_rt_plan_chain.pfx c st mb bd c3 -> steps_of RT_STEPS dflush_of c3 = (ds, c4) -> rd8 c4 = (bi, c5) ->
  c5 = map (fun b => bv_unsigned b) rest ->
  rw_cells psegs m (FR + 1072) (U_rt_settings_decode.settings_cells st) ->
  rw_cells psegs m (FR + 1072 + 28) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))] ->
  rw_cells psegs m (FR + 1072 + 40) [C4 (wz (lf_n8 bi))] ->
  (forall k, (0 <= k < 8)%nat ->
     rw_cells psegs m (FR + 1072 + 48 + 24 * Z.of_nat k) (U_rt_plan_chain.step_cells (nth k ds U_rt_plan_chain.dflt_step))) ->
  rw_cells psegs m (S1 + 8) (locF FR) ->
  munch (WRF S1 FR) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
  iinvF gp tp Fr fc SP0 S1 FR lo m0 c CD CE 0
    (MS (mkR (wz lfa_ret_i1) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (FR + 1072 + 256)) (wz (shad FR)) (wz FR) (wz SHB) (wz (FR + 32)) (wz 8) (wz 205)
             (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6) Fr (wz rta_piece_entry) fc None m (seg_rom psegs)).
Proof.
  intros until c5. intros CUR CDP CEP PF DS RI EC5 SET PL NI DD LOC MU WM MI.
  unfold iinvF. exists t0, t1, t2, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m, P, N, rest, st, mb, bd, c3, ds, c4, bi, c5, [].
  split; [cbn [Z.of_nat]; rewrite Z.mul_0_r, Z.add_0_r, Z.sub_0_r; reflexivity|].
  split; [lia|]. split; [exact CUR|]. split; [exact CDP|]. split; [exact CEP|]. split; [exact PF|].
  split; [exact DS|]. split; [exact RI|].
  split; [subst c5; cbn [app Nat.sub]; unfold RT_STEPS; destruct (steps_of 8 iflush_of _); reflexivity|].
  split; [reflexivity|]. split; [exact SET|]. split; [exact PL|]. split; [exact NI|]. split; [exact DD|].
  split; [intros k Hk; lia|]. split; [exact LOC|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** the plan pointer at S1 + 56, among the locals *)
Lemma pcf_loc56 : forall (m : mem) S1 FR, rw_cells psegs m (S1 + 8) (locF FR) ->
  ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072))].
Proof.
  intros m S1 FR H. unfold locF in H.
  change [C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416)); C8 (wz (FR + 480));
          C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072)); C8 (wz FR)]
    with ([C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416)); C8 (wz (FR + 480));
           C8 (wz (FR + 1072 + 48))] ++ [C8 (wz (FR + 1072))] ++ [C8 (wz FR)])
    in H.
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [[H _] _].
  eapply roc_eq; [exact H| cbn [cells_size csize]; lia].
Qed.

(** ** 9. The last deflate step and ni: on to the inflate steps' loop *)

Theorem pcf_dlast : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE ms,
  pgeoF SP0 S1 FR lo -> stk psegs m0 lo SP0 -> stk psegs m0 FR (FR + 1568) -> (CE <= FR \/ FR + 1568 <= CD) ->
  kA m0 -> zshR psegs m0 (S1 + 72) 2 ->
  dinvF gp tp Fr fc SP0 S1 FR lo m0 c CD CE 7 ms ->
  evt psegs (iinvF gp tp Fr fc SP0 S1 FR lo m0 c CD CE 0) ms.
Proof.
  intros until ms. intros G ST0 STP0 IFR KA0 ZC0 INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   done & -> & HK7 & CUR & CDP & CEP & PF & STEPS & LD & SET & PL & DONE & LOC & MU & WM & MI).
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & SHG & UT & FR0 & FRM & FRI & FRS).
  pose proof (pcf_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  destruct (pcf_fix SP0 S1 FR lo m0 m G ST0 KA0 ZC0 MU WM) as (ST & KA & ZC).
  pose proof (pca_stk_wmono m0 m FR (FR + 1568) STP0 WM) as STP.
  pose proof CUR as (CUR0 & DAT & LEN & HP & HN & HPN & AC).
  change (Z.of_nat 7) with 7 in *.
  destruct (pca_stk_slot m FR (FR + 1568) (FR + 1072 + 48 + 24 * 7) STP ltac:(lia) ltac:(lia)) as (xin & xout & xfl & SIN & SOUT).
  eapply evt_cut.
  { apply (pcf_two lfa_ret_d1 lfa_ret_d2 lfa_dtab 64 pca_mid_d ltac:(unfold lfa_ret_d1; lia) ltac:(reflexivity)
             ltac:(unfold lfa_ret_d2; lia) ltac:(reflexivity) ltac:(lia) gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             SP0 S1 FR lo 7 P N m rest xin G ltac:(lia) CUR ltac:(lia) ST KA ZC); [eapply rwc_eq; [exact SIN| lia]| exact MI]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & CUR1 & VIN1 & PR1 & PR2 & MU1 & WM1 & MI1).
  set (V1 := U_rt_piece.piece_val (firstn 3 rest) 65536) in *.
  set (V2 := U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536) in *.
  set (P2 := P + Z.min N 3 + Z.min (N - Z.min N 3) 3) in *.
  set (N2 := N - Z.min N 3 - Z.min (N - Z.min N 3) 3) in *.
  assert (EP2 : P2 = P + Z.min N 3 + Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (EN2 : N2 = N - Z.min N 3 - Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (W1L : Forall (wokF lo FR) [(S1 - 48, S1); (S1 + 72, S1 + 88);
                  (FR + 1072 + 64 + 24 * 7 + -16, FR + 1072 + 64 + 24 * 7 + -8)])
    by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
  destruct (pcf_low SP0 S1 FR lo m m1 _ G W1L MU1 KA ZC) as ((SC1 & TB1) & ZC1).
  pose proof TB1 as (_ & T2 & _).
  pose proof (pca_stk_wmono m m1 lo SP0 ST WM1) as ST1.
  pose proof (pca_stk_wmono m m1 FR (FR + 1568) STP WM1) as STP1.
  assert (SOUT1 : rw_cells psegs m1 (FR + 1072 + 64 + 24 * 7 + -8) [C8 xout; C4 xfl])
    by (eapply rw_cells_transport; [eapply rwc_eq; [exact SOUT| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]).
  destruct (pca_stk_c4 m1 FR (FR + 1568) (FR + 1072 + 40) STP1 ltac:(lia) ltac:(lia)) as [xni NI1].
  assert (L56 : ro_cells psegs m1 (S1 + 56) [C8 (wz (FR + 1072))]).
  { pose proof (pcf_loc56 m S1 FR LOC) as H. eapply ro_cells_transport; [exact H| exact MU1| cbn [cells_size csize]; dj]. }
  pose proof CUR1 as (CURC1 & DAT1 & LEN1 & HP1 & HN1 & HPN1 & AC1).
  change (8 - 7)%nat with 1%nat in STEPS.
  rewrite U_rt_plan_chain.steps_step in STEPS. cbn [steps_of fst snd] in STEPS.
  assert (MUm1 : munch (WRF S1 FR) m0 m1) by (eapply U_rt_plan_chain.munch_step; [exact MU| exact MU1| sfpf]).
  assert (DD7 : forall (ds : list rt_step) (fl : Z) (m2 : mem),
            ds = done ++ [mkStep V1 V2 fl] ->
            rw_cells psegs m2 (FR + 1072 + 64 + 24 * 7 + -8) [C8 (wz V2); C4 (wz fl)] ->
            munch [(S1 + 72, S1 + 88); (FR + 1072 + 64 + 24 * 7 + -8, FR + 1072 + 64 + 24 * 7 + 4);
                   (FR + 1072 + 40, FR + 1072 + 44)] m1 m2 -> wmono psegs m1 m2 ->
            forall k, (0 <= k < 8)%nat ->
              rw_cells psegs m2 (FR + 1072 + 48 + 24 * Z.of_nat k)
                (U_rt_plan_chain.step_cells (nth k ds U_rt_plan_chain.dflt_step))).
  { intros ds fl m2 -> FL2 MU2 WM2 k Hk. destruct (Nat.eq_dec k 7) as [->|NE].
    - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step 7 LD). change (Z.of_nat 7) with 7.
      apply pca_step_cells.
      + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
      + eapply rwc_eq; [exact FL2| lia].
    - rewrite app_nth1 by lia. xpt2F (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
  assert (CASES : 2 <= N2 \/ N2 = 1 \/ N2 = 0) by lia.
  destruct CASES as [C2|[C1|C0]].
  - (* two or more bytes left: the flush byte and ni *)
    destruct (skipn 3 (skipn 3 rest)) as [|b [|b' rest4]] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; try lia.
    cbn [rd8 map fst snd] in STEPS.
    pose proof lfa_s4i2_proof as S4. unfold lfa_s4i2_stmt in S4.
    destruct (pca_ro_c1 m1 P2 b (b' :: rest4) DAT1) as [RB DR3].
    destruct (pca_ro_c1 m1 (P2 + 1) b' rest4 DR3) as [RB' DR4'].
    assert (RBB : ro_cells psegs m1 P2 [C1 b; C1 b']).
    { change [C1 b; C1 b'] with ([C1 b] ++ [C1 b']). apply roc_app. split; [exact RB| exact RB']. }
    pose proof (pcf_shl SP0 S1 FR lo G P2 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SHP2.
    pose proof (pcf_shk SP0 S1 FR lo G P2 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SKP2.
    pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as B5.
    pose proof (pcf_shl_img SP0 S1 FR lo G (lfa_dtab + 4 * (bv_unsigned b mod 5)) 3 ltac:(unfold lfa_dtab; lia) ltac:(lia)
                  ltac:(unfold lfa_dtab, rta_shadow_dyn; lia)) as (SHT & SKT).
    eapply evt_cut.
    { apply (S4 (wz lfa_ret_d2) (wz S1) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz FR) t3' t4' t5' t6' xout xfl xni
               b b' S1 FR (FR + 1072 + 64 + 24 * 7) V2 P2 N2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia| (eapply acc_sub; [exact AC1| lia| lia])|
               (eapply acc_sub; [exact T2| unfold lfa_dtab, rta_dflush_tbl; lia| unfold lfa_dtab, rta_dflush_tbl; lia])]. }
    intros ms2 (a2s & a3s & m2 & -> & CUR2 & FL2 & NI2 & MU2 & WM2 & MI2).
    apply evt_done.
    assert (DR4 : ro_cells psegs m1 (P2 + 2) (map C1 rest4)) by (eapply roc_eq; [exact DR4'| lia]).
    assert (W2L : Forall (wokF lo FR) [(S1 + 72, S1 + 88);
                    (FR + 1072 + 64 + 24 * 7 + -8, FR + 1072 + 64 + 24 * 7 + 4); (FR + 1072 + 40, FR + 1072 + 44)])
      by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
    destruct (pcf_cur_xport SP0 S1 FR lo m1 m2 _ (P2 + 2) (N2 - 2) rest4 G ltac:(lia) W2L MU2 DR4 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(eapply acc_sub; [exact AC1| lia| lia])) as [DR5 AC5].
    apply pcf_i0 with (P := P2 + 2) (N := N2 - 2) (rest := rest4) (st := st) (mb := mb) (bd := bd) (c3 := c3)
      (ds := done ++ [mkStep V1 V2 (dflush_of (bv_unsigned b))])
      (c4 := bv_unsigned b' :: map (fun b => bv_unsigned b) rest4) (bi := bv_unsigned b')
      (c5 := map (fun b => bv_unsigned b) rest4).
    + split; [exact CUR2|]. split; [exact DR5|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact AC5].
    + lia.
    + lia.
    + exact PF.
    + rewrite STEPS. reflexivity.
    + reflexivity.
    + reflexivity.
    + xpt2F SET MU1 WM1 MU2 WM2.
    + xpt2F PL MU1 WM1 MU2 WM2.
    + eapply rwc_eq; [exact NI2| lia].
    + apply (DD7 _ (dflush_of (bv_unsigned b)) m2 eq_refl); [rewrite U_rt_plan_chain.dflush_lf; exact FL2| exact MU2| exact WM2].
    + xpt2F LOC MU1 WM1 MU2 WM2.
    + eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpf].
    + eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2].
    + exact MI2.
  - (* one byte left: the flush byte; ni = 1 *)
    destruct (skipn 3 (skipn 3 rest)) as [|b [|b' rest4]] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; try lia.
    cbn [rd8 map fst snd] in STEPS.
    pose proof lfa_s4i1_proof as S4. unfold lfa_s4i1_stmt in S4.
    destruct (pca_ro_c1 m1 P2 b [] DAT1) as [RB _].
    rewrite C1 in CURC1.
    pose proof (pcf_shl0 SP0 S1 FR lo G P2 ltac:(lia)) as SHP2.
    pose proof (pcf_shk SP0 S1 FR lo G P2 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SKP2.
    pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as B5.
    pose proof (pcf_shl_img SP0 S1 FR lo G (lfa_dtab + 4 * (bv_unsigned b mod 5)) 3 ltac:(unfold lfa_dtab; lia) ltac:(lia)
                  ltac:(unfold lfa_dtab, rta_shadow_dyn; lia)) as (SHT & SKT).
    eapply evt_cut.
    { apply (S4 (wz lfa_ret_d2) (wz S1) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz FR) t3' t4' t5' t6' xout xfl xni
               b S1 FR (FR + 1072 + 64 + 24 * 7) V2 P2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia| (eapply acc_sub; [exact AC1| lia| lia])|
               (eapply acc_sub; [exact T2| unfold lfa_dtab, rta_dflush_tbl; lia| unfold lfa_dtab, rta_dflush_tbl; lia])]. }
    intros ms2 (a2s & a3s & m2 & -> & CUR2 & FL2 & NI2 & MU2 & WM2 & MI2).
    apply evt_done.
    apply pcf_i0 with (P := P2 + 1) (N := 0) (rest := []) (st := st) (mb := mb) (bd := bd) (c3 := c3)
      (ds := done ++ [mkStep V1 V2 (dflush_of (bv_unsigned b))]) (c4 := []) (bi := 0) (c5 := []).
    + split; [exact CUR2|]. split; [apply pca_roc_nil; lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. intros i Hi. lia.
    + lia.
    + lia.
    + exact PF.
    + rewrite STEPS. reflexivity.
    + reflexivity.
    + reflexivity.
    + xpt2F SET MU1 WM1 MU2 WM2.
    + xpt2F PL MU1 WM1 MU2 WM2.
    + eapply rwc_eq; [exact NI2| lia].
    + apply (DD7 _ (dflush_of (bv_unsigned b)) m2 eq_refl); [rewrite U_rt_plan_chain.dflush_lf; exact FL2| exact MU2| exact WM2].
    + xpt2F LOC MU1 WM1 MU2 WM2.
    + eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpf].
    + eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2].
    + exact MI2.
  - (* no byte left: flush 0, ni = 1 *)
    destruct (skipn 3 (skipn 3 rest)) as [|b rest4] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; try lia.
    cbn [rd8 map fst snd] in STEPS.
    pose proof lfa_s4iz_proof as S4. unfold lfa_s4iz_stmt in S4.
    rewrite C0 in CURC1.
    pose proof (pcf_shl_img SP0 S1 FR lo G lfa_dtab 3 ltac:(unfold lfa_dtab; lia) ltac:(lia) ltac:(unfold lfa_dtab, rta_shadow_dyn; lia))
      as (SHT & SKT).
    eapply evt_cut.
    { apply (S4 (wz lfa_ret_d2) (wz S1) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz FR) t3' t4' t5' t6' xout xfl xni
               S1 FR (FR + 1072 + 64 + 24 * 7) V2 P2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia|
               (eapply acc_sub; [exact T2| unfold lfa_dtab, rta_dflush_tbl; lia| unfold lfa_dtab, rta_dflush_tbl; lia])]. }
    intros ms2 (a2s & m2 & -> & FL2 & NI2 & MU2 & WM2 & MI2).
    apply evt_done.
    apply pcf_i0 with (P := P2) (N := 0) (rest := []) (st := st) (mb := mb) (bd := bd) (c3 := c3)
      (ds := done ++ [mkStep V1 V2 (dflush_of 0)]) (c4 := []) (bi := 0) (c5 := []).
    + split; [eapply rw_cells_transport; [exact CURC1| exact MU2| exact WM2| cbn [cells_size csize]; dj]|].
      split; [apply pca_roc_nil; lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. intros i Hi. lia.
    + lia.
    + lia.
    + exact PF.
    + rewrite STEPS. reflexivity.
    + reflexivity.
    + reflexivity.
    + xpt2F SET MU1 WM1 MU2 WM2.
    + xpt2F PL MU1 WM1 MU2 WM2.
    + eapply rwc_eq; [exact NI2| lia].
    + apply (DD7 _ 0 m2 eq_refl); [exact FL2| eapply munch_weaken; [| exact MU2]; sfp| exact WM2].
    + xpt2F LOC MU1 WM1 MU2 WM2.
    + eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpf].
    + eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2].
    + exact MI2.
Qed.

(** ** 10. Round the inflate steps' loop *)

Theorem pcf_iloop : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE (J : nat) ms,
  pgeoF SP0 S1 FR lo -> stk psegs m0 lo SP0 -> stk psegs m0 FR (FR + 1568) -> (CE <= FR \/ FR + 1568 <= CD) ->
  kA m0 -> zshR psegs m0 (S1 + 72) 2 ->
  (J < 7)%nat ->
  iinvF gp tp Fr fc SP0 S1 FR lo m0 c CD CE J ms ->
  evt psegs (iinvF gp tp Fr fc SP0 S1 FR lo m0 c CD CE (S J)) ms.
Proof.
  intros until ms. intros G ST0 STP0 IFR KA0 ZC0 HJ INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   ds & c4 & bi & c5 & done & -> & HJ7 & CUR & CDP & CEP & PF & DS & RI & STEPS & LD & SET & PL & NI &
                   DD & DONE & LOC & MU & WM & MI).
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & SHG & UT & FR0 & FRM & FRI & FRS).
  pose proof (pcf_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  destruct (pcf_fix SP0 S1 FR lo m0 m G ST0 KA0 ZC0 MU WM) as (ST & KA & ZC).
  pose proof (pca_stk_wmono m0 m FR (FR + 1568) STP0 WM) as STP.
  pose proof CUR as (CUR0 & DAT & LEN & HP & HN & HPN & AC).
  set (Jz := Z.of_nat J) in *.
  assert (EJz : Jz = Z.of_nat J) by reflexivity.
  destruct (pca_stk_slot m FR (FR + 1568) (FR + 1072 + 240 + 24 * Jz) STP ltac:(lia) ltac:(lia)) as (xin & xout & xfl & SIN & SOUT).
  eapply evt_cut.
  { apply (pcf_two lfa_ret_i1 lfa_ret_i2 lfa_itab 256 pca_mid_i ltac:(unfold lfa_ret_i1; lia) ltac:(reflexivity)
             ltac:(unfold lfa_ret_i2; lia) ltac:(reflexivity) ltac:(lia) gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             SP0 S1 FR lo Jz P N m rest xin G ltac:(lia) CUR ltac:(lia) ST KA ZC); [eapply rwc_eq; [exact SIN| lia]| exact MI]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & CUR1 & VIN1 & PR1 & PR2 & MU1 & WM1 & MI1).
  set (V1 := U_rt_piece.piece_val (firstn 3 rest) 65536) in *.
  set (V2 := U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536) in *.
  set (P2 := P + Z.min N 3 + Z.min (N - Z.min N 3) 3) in *.
  set (N2 := N - Z.min N 3 - Z.min (N - Z.min N 3) 3) in *.
  assert (EP2 : P2 = P + Z.min N 3 + Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (EN2 : N2 = N - Z.min N 3 - Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (W1L : Forall (wokF lo FR) [(S1 - 48, S1); (S1 + 72, S1 + 88);
                  (FR + 1072 + 256 + 24 * Jz + -16, FR + 1072 + 256 + 24 * Jz + -8)])
    by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
  destruct (pcf_low SP0 S1 FR lo m m1 _ G W1L MU1 KA ZC) as ((SC1 & TB1) & ZC1).
  pose proof TB1 as (_ & _ & T3).
  assert (SOUT1 : rw_cells psegs m1 (FR + 1072 + 256 + 24 * Jz + -8) [C8 xout; C4 xfl])
    by (eapply rw_cells_transport; [eapply rwc_eq; [exact SOUT| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]).
  pose proof CUR1 as (CURC1 & DAT1 & LEN1 & HP1 & HN1 & HPN1 & AC1).
  replace (8 - J)%nat with (S (7 - J)) in STEPS by lia.
  rewrite U_rt_plan_chain.steps_step in STEPS.
  assert (MUm1 : munch (WRF S1 FR) m0 m1) by (eapply U_rt_plan_chain.munch_step; [exact MU| exact MU1| sfpf]).
  assert (CASES : 1 <= N2 \/ N2 = 0) by lia.
  destruct CASES as [C1|C0].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [lia|].
    pose proof lfa_s6l_proof as S6. unfold lfa_s6l_stmt in S6.
    destruct (pca_ro_c1 m1 P2 b rest3 DAT1) as [RB DR3].
    pose proof (pcf_shl0 SP0 S1 FR lo G P2 ltac:(lia)) as SHP2.
    pose proof (pcf_shk SP0 S1 FR lo G P2 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SKP2.
    pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as B5.
    pose proof (pcf_shl_img SP0 S1 FR lo G (lfa_itab + 4 * (bv_unsigned b mod 5)) 3 ltac:(unfold lfa_itab; lia) ltac:(lia)
                  ltac:(unfold lfa_itab, rta_shadow_dyn; lia)) as (SHT & SKT).
    eapply evt_cut.
    { apply (S6 (wz lfa_ret_i2) (wz S1) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz FR) t3' t4' t5' t6' xout xfl b
               S1 FR Jz (FR + 1072 + 256 + 24 * Jz) V2 P2 N2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia| (eapply acc_sub; [exact AC1| lia| lia])|
               (eapply acc_sub; [exact T3| unfold lfa_itab, rta_iflush_tbl; lia| unfold lfa_itab, rta_iflush_tbl; lia])]. }
    intros ms2 (a2s & a3s & m2 & -> & CUR2 & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold iinvF.
    assert (W2L : Forall (wokF lo FR) [(S1 + 72, S1 + 88);
                    (FR + 1072 + 256 + 24 * Jz + -8, FR + 1072 + 256 + 24 * Jz + 4)])
      by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
    destruct (pcf_cur_xport SP0 S1 FR lo m1 m2 _ (P2 + 1) (N2 - 1) rest3 G ltac:(lia) W2L MU2 DR3 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(eapply acc_sub; [exact AC1| lia| lia])) as [DR4 AC4].
    exists t0', t1', t2', a2s, a3s, a4', a5', a6', a7', t3', t4', t5', t6', m2, (P2 + 1), (N2 - 1), rest3, st, mb, bd, c3,
      ds, c4, bi, c5, (done ++ [mkStep V1 V2 (iflush_of (bv_unsigned b))]).
    rewrite Nat2Z.inj_succ. unfold Z.succ. fold Jz.
    split; [replace (FR + 1072 + 256 + 24 * (Jz + 1)) with (FR + 1072 + 256 + 24 * Jz + 24) by lia;
            replace (8 - (Jz + 1)) with (7 - Jz) by lia; reflexivity|].
    split; [lia|].
    split; [split; [exact CUR2|]; split; [exact DR4|]; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia| exact AC4]|].
    split; [lia|]. split; [lia|]. split; [exact PF|]. split; [exact DS|]. split; [exact RI|].
    split; [rewrite STEPS; cbn [rd8 map fst snd]; rewrite <- app_assoc; reflexivity|].
    split; [rewrite length_app; cbn [length]; lia|].
    split; [xpt2F SET MU1 WM1 MU2 WM2|].
    split; [xpt2F PL MU1 WM1 MU2 WM2|].
    split; [xpt2F NI MU1 WM1 MU2 WM2|].
    split; [intros k Hk; xpt2F (DD k Hk) MU1 WM1 MU2 WM2|].
    split.
    { intros k Hk. destruct (Nat.eq_dec k J) as [->|NE].
      - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step J LD). fold Jz.
        rewrite U_rt_plan_chain.iflush_lf. apply pca_step_cells.
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
        + eapply rwc_eq; [exact FL2| lia].
      - rewrite app_nth1 by lia. xpt2F (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
    split; [xpt2F LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpf]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [|lia].
    pose proof lfa_s6lz_proof as S6. unfold lfa_s6lz_stmt in S6.
    rewrite C0 in CURC1.
    pose proof (pcf_shl_img SP0 S1 FR lo G lfa_itab 3 ltac:(unfold lfa_itab; lia) ltac:(lia) ltac:(unfold lfa_itab, rta_shadow_dyn; lia))
      as (SHT & SKT).
    eapply evt_cut.
    { apply (S6 (wz lfa_ret_i2) (wz S1) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz FR) t3' t4' t5' t6' xout xfl
               S1 FR Jz (FR + 1072 + 256 + 24 * Jz) V2 P2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia|
               (eapply acc_sub; [exact T3| unfold lfa_itab, rta_iflush_tbl; lia| unfold lfa_itab, rta_iflush_tbl; lia])]. }
    intros ms2 (a2s & m2 & -> & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold iinvF.
    exists t0', t1', t2', a2s, a3', a4', a5', a6', a7', t3', t4', t5', t6', m2, P2, 0, [], st, mb, bd, c3,
      ds, c4, bi, c5, (done ++ [mkStep V1 V2 (iflush_of 0)]).
    rewrite Nat2Z.inj_succ. unfold Z.succ. fold Jz.
    split; [replace (FR + 1072 + 256 + 24 * (Jz + 1)) with (FR + 1072 + 256 + 24 * Jz + 24) by lia;
            replace (8 - (Jz + 1)) with (7 - Jz) by lia; reflexivity|].
    split; [lia|].
    split; [split; [eapply rw_cells_transport; [exact CURC1| exact MU2| exact WM2| cbn [cells_size csize]; dj]|];
            split; [apply pca_roc_nil; lia|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; split; [lia|];
            intros i Hi; lia|].
    split; [lia|]. split; [lia|]. split; [exact PF|]. split; [exact DS|]. split; [exact RI|].
    split; [rewrite STEPS; cbn [rd8 map fst snd]; rewrite <- app_assoc; reflexivity|].
    split; [rewrite length_app; cbn [length]; lia|].
    split; [xpt2F SET MU1 WM1 MU2 WM2|].
    split; [xpt2F PL MU1 WM1 MU2 WM2|].
    split; [xpt2F NI MU1 WM1 MU2 WM2|].
    split; [intros k Hk; xpt2F (DD k Hk) MU1 WM1 MU2 WM2|].
    split.
    { intros k Hk. destruct (Nat.eq_dec k J) as [->|NE].
      - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step J LD). fold Jz.
        change (iflush_of 0) with 0. apply pca_step_cells.
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
        + eapply rwc_eq; [exact FL2| lia].
      - rewrite app_nth1 by lia. xpt2F (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
    split; [xpt2F LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpf]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
Qed.

(** ** 11. The last inflate step: on to the mode dispatch *)

(** At the mode dispatch (lfa_dispatch        ): the frame holds [plan_decode c]'s plan, the cursor its rest; the
    locals at S1; the writes since [m0] in [WRF] *)
Definition dpostF (gp tp : word) (Fr : bvmap 5 word) (fc : bv 32) (SP0 S1 FR lo : Z) (m0 : mem) (c : list Z)
    (CD CE : Z) (ms : machine_state) : Prop :=
  exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (pl : rt_plan),
    ms = MS (mkR ra (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FR)
                 (wz SHB) (wz (FR + 32)) s7 s8 s9 (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
            Fr (wz lfa_dispatch) fc None m (seg_rom psegs)
    /\ plan_decode c = (pl, map (fun b => bv_unsigned b) rest)
    /\ curA m S1 lo P N rest /\ CD <= P /\ P + N = CE
    /\ plan_cellsA m (FR + 1072) pl
    /\ rw_cells psegs m (S1 + 8) (locF FR)
    /\ munch (WRF S1 FR) m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

Theorem pcf_ilast : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE ms,
  pgeoF SP0 S1 FR lo -> stk psegs m0 lo SP0 -> stk psegs m0 FR (FR + 1568) -> (CE <= FR \/ FR + 1568 <= CD) ->
  kA m0 -> zshR psegs m0 (S1 + 72) 2 ->
  iinvF gp tp Fr fc SP0 S1 FR lo m0 c CD CE 7 ms ->
  evt psegs (dpostF gp tp Fr fc SP0 S1 FR lo m0 c CD CE) ms.
Proof.
  intros until ms. intros G ST0 STP0 IFR KA0 ZC0 INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   ds & c4 & bi & c5 & done & -> & HJ7 & CUR & CDP & CEP & PF & DS & RI & STEPS & LD & SET & PL & NI &
                   DD & DONE & LOC & MU & WM & MI).
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & SHG & UT & FR0 & FRM & FRI & FRS).
  pose proof (pcf_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  destruct (pcf_fix SP0 S1 FR lo m0 m G ST0 KA0 ZC0 MU WM) as (ST & KA & ZC).
  pose proof (pca_stk_wmono m0 m FR (FR + 1568) STP0 WM) as STP.
  pose proof CUR as (CUR0 & DAT & LEN & HP & HN & HPN & AC).
  rewrite U_rt_plan_chain.fm_odd, U_rt_plan_chain.fl_odd, U_rt_plan_chain.n8_nat in PL.
  rewrite U_rt_plan_chain.n8_nat in NI.
  change (Z.of_nat 7) with 7 in *.
  destruct (pca_stk_slot m FR (FR + 1568) (FR + 1072 + 240 + 24 * 7) STP ltac:(lia) ltac:(lia)) as (xin & xout & xfl & SIN & SOUT).
  eapply evt_cut.
  { apply (pcf_two lfa_ret_i1 lfa_ret_i2 lfa_itab 256 pca_mid_i ltac:(unfold lfa_ret_i1; lia) ltac:(reflexivity)
             ltac:(unfold lfa_ret_i2; lia) ltac:(reflexivity) ltac:(lia) gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             SP0 S1 FR lo 7 P N m rest xin G ltac:(lia) CUR ltac:(lia) ST KA ZC); [eapply rwc_eq; [exact SIN| lia]| exact MI]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & CUR1 & VIN1 & PR1 & PR2 & MU1 & WM1 & MI1).
  set (V1 := U_rt_piece.piece_val (firstn 3 rest) 65536) in *.
  set (V2 := U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536) in *.
  set (P2 := P + Z.min N 3 + Z.min (N - Z.min N 3) 3) in *.
  set (N2 := N - Z.min N 3 - Z.min (N - Z.min N 3) 3) in *.
  assert (EP2 : P2 = P + Z.min N 3 + Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (EN2 : N2 = N - Z.min N 3 - Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (W1L : Forall (wokF lo FR) [(S1 - 48, S1); (S1 + 72, S1 + 88);
                  (FR + 1072 + 256 + 24 * 7 + -16, FR + 1072 + 256 + 24 * 7 + -8)])
    by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
  destruct (pcf_low SP0 S1 FR lo m m1 _ G W1L MU1 KA ZC) as ((SC1 & TB1) & ZC1).
  pose proof TB1 as (_ & _ & T3).
  assert (SOUT1 : rw_cells psegs m1 (FR + 1072 + 256 + 24 * 7 + -8) [C8 xout; C4 xfl])
    by (eapply rw_cells_transport; [eapply rwc_eq; [exact SOUT| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]).
  pose proof CUR1 as (CURC1 & DAT1 & LEN1 & HP1 & HN1 & HPN1 & AC1).
  change (8 - 7)%nat with 1%nat in STEPS.
  rewrite U_rt_plan_chain.steps_step in STEPS. cbn [steps_of fst snd] in STEPS.
  assert (MUm1 : munch (WRF S1 FR) m0 m1) by (eapply U_rt_plan_chain.munch_step; [exact MU| exact MU1| sfpf]).
  (* the plan's cells after the last step's out / flush store *)
  assert (PC : forall (fl : Z) (m2 : mem),
            rw_cells psegs m2 (FR + 1072 + 256 + 24 * 7 + -8) [C8 (wz V2); C4 (wz fl)] ->
            munch [(S1 + 72, S1 + 88); (FR + 1072 + 256 + 24 * 7 + -8, FR + 1072 + 256 + 24 * 7 + 4)] m1 m2 ->
            wmono psegs m1 m2 ->
            plan_cellsA m2 (FR + 1072)
              (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds (S (Z.to_nat (bi mod 8)))
                      (done ++ [mkStep V1 V2 fl]))).
  { intros fl m2 FL2 MU2 WM2. unfold plan_cellsA. cbn [p_set p_file p_finlast p_nd p_ni p_d p_i].
    split; [xpt2F SET MU1 WM1 MU2 WM2|].
    split; [xpt2F PL MU1 WM1 MU2 WM2|].
    split; [xpt2F NI MU1 WM1 MU2 WM2|].
    split; [intros k Hk; xpt2F (DD k Hk) MU1 WM1 MU2 WM2|].
    intros k Hk. destruct (Nat.eq_dec k 7) as [->|NE].
    - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step 7 LD). change (Z.of_nat 7) with 7.
      apply pca_step_cells.
      + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
      + eapply rwc_eq; [exact FL2| lia].
    - rewrite app_nth1 by lia. xpt2F (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
  assert (CASES : 1 <= N2 \/ N2 = 0) by lia.
  destruct CASES as [C1|C0].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [lia|].
    cbn [rd8 map fst snd] in STEPS.
    pose proof lfa_s6x_proof as S6. unfold lfa_s6x_stmt in S6.
    destruct (pca_ro_c1 m1 P2 b rest3 DAT1) as [RB DR3].
    pose proof (pcf_shl0 SP0 S1 FR lo G P2 ltac:(lia)) as SHP2.
    pose proof (pcf_shk SP0 S1 FR lo G P2 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SKP2.
    pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as B5.
    pose proof (pcf_shl_img SP0 S1 FR lo G (lfa_itab + 4 * (bv_unsigned b mod 5)) 3 ltac:(unfold lfa_itab; lia) ltac:(lia)
                  ltac:(unfold lfa_itab, rta_shadow_dyn; lia)) as (SHT & SKT).
    eapply evt_cut.
    { apply (S6 (wz lfa_ret_i2) (wz S1) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz FR) t3' t4' t5' t6' xout xfl b
               S1 FR (FR + 1072 + 256 + 24 * 7) V2 P2 N2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia| (eapply acc_sub; [exact AC1| lia| lia])|
               (eapply acc_sub; [exact T3| unfold lfa_itab, rta_iflush_tbl; lia| unfold lfa_itab, rta_iflush_tbl; lia])]. }
    intros ms2 (a0s & a1s & a2s & a3s & m2 & -> & CUR2 & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold dpostF.
    assert (W2L : Forall (wokF lo FR) [(S1 + 72, S1 + 88);
                    (FR + 1072 + 256 + 24 * 7 + -8, FR + 1072 + 256 + 24 * 7 + 4)])
      by (repeat constructor; unfold wokF; cbn [fst snd]; lia).
    destruct (pcf_cur_xport SP0 S1 FR lo m1 m2 _ (P2 + 1) (N2 - 1) rest3 G ltac:(lia) W2L MU2 DR3 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(eapply acc_sub; [exact AC1| lia| lia])) as [DR4 AC4].
    exists (wz lfa_ret_i2), t0', t1', t2', a0s, a1s, a2s, a3s, a4', a5', a6', a7', (wz (FR + 1072 + 256 + 24 * 7 + 24)),
      (wz 0), (wz 205), (wz lfa_itab), t3', t4', t5', t6', m2, (P2 + 1), (N2 - 1), rest3,
      (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds (S (Z.to_nat (bi mod 8)))
              (done ++ [mkStep V1 V2 (iflush_of (bv_unsigned b))])).
    split; [reflexivity|].
    split; [eapply U_rt_plan_chain.plan_of; [exact PF| exact DS| exact RI| exact STEPS]|].
    split; [split; [exact CUR2|]; split; [exact DR4|]; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia| exact AC4]|].
    split; [lia|]. split; [lia|].
    split; [apply PC; [rewrite U_rt_plan_chain.iflush_lf; exact FL2| exact MU2| exact WM2]|].
    split; [xpt2F LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpf]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [|lia].
    cbn [rd8 map fst snd] in STEPS.
    pose proof lfa_s6xz_proof as S6. unfold lfa_s6xz_stmt in S6.
    rewrite C0 in CURC1.
    pose proof (pcf_shl_img SP0 S1 FR lo G lfa_itab 3 ltac:(unfold lfa_itab; lia) ltac:(lia) ltac:(unfold lfa_itab, rta_shadow_dyn; lia))
      as (SHT & SKT).
    eapply evt_cut.
    { apply (S6 (wz lfa_ret_i2) (wz S1) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz FR) t3' t4' t5' t6' xout xfl
               S1 FR (FR + 1072 + 256 + 24 * 7) V2 P2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia|
               (eapply acc_sub; [exact T3| unfold lfa_itab, rta_iflush_tbl; lia| unfold lfa_itab, rta_iflush_tbl; lia])]. }
    intros ms2 (a0s & a1s & a2s & m2 & -> & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold dpostF.
    exists (wz lfa_ret_i2), t0', t1', t2', a0s, a1s, a2s, a3', a4', a5', a6', a7', (wz (FR + 1072 + 256 + 24 * 7 + 24)),
      (wz 0), (wz 205), (wz lfa_itab), t3', t4', t5', t6', m2, P2, 0, [],
      (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds (S (Z.to_nat (bi mod 8)))
              (done ++ [mkStep V1 V2 (iflush_of 0)])).
    split; [reflexivity|].
    split; [eapply U_rt_plan_chain.plan_of; [exact PF| exact DS| exact RI| exact STEPS]|].
    split; [split; [eapply rw_cells_transport; [exact CURC1| exact MU2| exact WM2| cbn [cells_size csize]; dj]|];
            split; [apply pca_roc_nil; lia|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; split; [lia|];
            intros i Hi; lia|].
    split; [lia|]. split; [lia|].
    split; [apply PC; [exact FL2| eapply munch_weaken; [| exact MU2]; sfp| exact WM2]|].
    split; [xpt2F LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpf]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
Qed.

(** ** 12. The tail: from rt_settings_decode's call to the mode dispatch *)

Theorem pcf_tail : forall (gp tp t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word)
    (fc : bv 32) (SP0 S1 FR lo D SZ : Z) (m : mem) (bs jf jA jg : list byte) (sv : list cell),
  rta_settings_decode_stmtF ->
  pgeoF SP0 S1 FR lo -> 0 < D -> 0 <= SZ -> D + SZ + 8 <= lo -> (D + SZ <= FR \/ FR + 1568 <= D) ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> acc psegs m D SZ ->
  stk psegs m lo SP0 -> kA m -> zshR psegs m (S1 + 72) 2 -> zshR psegs m (FR + 1072) 54 ->
  rw_cells psegs m FR ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1544 jf]) ->
  rw_cells psegs m S1 (lfa_top_mid (SP0 - 192 - S1) jA (wz (FR + 1072)) (wz FR) (wz D) (wz SZ) jg sv) ->
  mem_inv psegs m ->
  evt psegs (dpostF gp tp Fr fc SP0 S1 FR lo m (map (fun b => bv_unsigned b) bs) D (D + SZ))
    (MS (mkR (wz lfa_ret_sd) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz (FR + 1072)) (wz (-13))
             (wz lfa_entry_pc) (wz (-15)) a5 a6 a7 (wz SZ) (wz (shad FR)) (wz FR) (wz SHB) (wz D) s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz rta_settings_decode_entry) fc None m (seg_rom psegs)).
Proof.
  intros until sv. intros SD G HD HSZ HDL IFR DAT LEN AC ST KA ZC ZP FRH TM MI.
  assert (STP : stk psegs m FR (FR + 1568)) by (apply (pca_stk_of _ _ _ _ FRH); cbn [app cells_size csize]; lia).
  set (c := map (fun b => bv_unsigned b) bs).
  assert (DL : forall n ms, (n <= 7)%nat -> dinvF gp tp Fr fc SP0 S1 FR lo m c D (D + SZ) (7 - n) ms ->
                 evt psegs (dinvF gp tp Fr fc SP0 S1 FR lo m c D (D + SZ) 7) ms).
  { induction n as [|n IH]; intros ms Hn H.
    - apply evt_done. exact H.
    - eapply evt_cut; [apply pcf_dloop with (K := (7 - S n)%nat); [exact G| exact ST| exact STP| exact IFR| exact KA| exact ZC| lia| exact H]|].
      intros ms' H'. apply IH; [lia|]. replace (7 - n)%nat with (S (7 - S n)) by lia. exact H'. }
  assert (IL : forall n ms, (n <= 7)%nat -> iinvF gp tp Fr fc SP0 S1 FR lo m c D (D + SZ) (7 - n) ms ->
                 evt psegs (iinvF gp tp Fr fc SP0 S1 FR lo m c D (D + SZ) 7) ms).
  { induction n as [|n IH]; intros ms Hn H.
    - apply evt_done. exact H.
    - eapply evt_cut; [apply pcf_iloop with (J := (7 - S n)%nat); [exact G| exact ST| exact STP| exact IFR| exact KA| exact ZC| lia| exact H]|].
      intros ms' H'. apply IH; [lia|]. replace (7 - n)%nat with (S (7 - S n)) by lia. exact H'. }
  eapply evt_cut; [eapply pcf_prefix; [exact SD| exact G| exact HD| exact HSZ| exact HDL| exact IFR| exact DAT| exact LEN|
                                         exact AC| exact ST| exact KA| exact ZC| exact ZP| exact FRH| exact TM| exact MI]|].
  intros ms0 H0.
  eapply evt_cut; [apply (DL 7%nat); [lia| exact H0]|]. intros ms1 H1.
  eapply evt_cut; [eapply pcf_dlast; [exact G| exact ST| exact STP| exact IFR| exact KA| exact ZC| exact H1]|]. intros ms2 H2.
  eapply evt_cut; [apply (IL 7%nat); [lia| exact H2]|]. intros ms3 H3.
  eapply pcf_ilast; [exact G| exact ST| exact STP| exact IFR| exact KA| exact ZC| exact H3].
Qed.

(** ** 4. The fake arm's composition: UA_rt_plan_chainA.pca_fake_obl *)

(** the free stack lies in user space: its bytes are mapped, and mem_inv maps nothing at or above UTOP *)
Lemma pcf_stk_utop : forall (m : mem) lo hi, stk psegs m lo hi -> mem_inv psegs m -> lo < hi -> hi <= UTOP.
Proof.
  intros m lo hi (H0 & H1 & H) MI Hlt.
  destruct (H (hi - 1) ltac:(lia)) as [W _].
  destruct (Z_lt_le_dec (hi - 1) 0x5fc000) as [L|L]; [unfold UTOP; lia|].
  destruct (m (wa (hi - 1))) as [b|] eqn:E.
  - assert (U : bv_unsigned (wa (hi - 1)) < UTOP) by (eapply mem_inv_ov_below; [exact MI| exact E]).
    rewrite wa_unsigned in U by lia. lia.
  - exfalso. apply W. unfold wview. rewrite E. rewrite wa_unsigned by lia. rewrite (pca_find_none _ L). reflexivity.
Qed.

(** r9: the shadow byte of a byte below sp outside the fake frame misses __asan_stack_malloc's footprint (the
    frame's real_stack word and its 196 shadow bytes) *)
Lemma pcf_sh_out : forall SP0 S1 FR lo x, pgeoF SP0 S1 FR lo -> 0 < FR -> FR mod 32 = 0 -> 0 <= x < SP0 ->
  (x < FR \/ FR + 1568 <= x) -> outside [(FR + 24, FR + 32); (shad FR, shad FR + 196)] (shad x).
Proof.
  intros SP0 S1 FR lo x G F0 M Hx Ho. pose proof (pcf_shx SP0 S1 FR lo G x Hx) as SX. cbn [outside].
  split; [lia|]. split; [| exact I]. clear SX G. unfold shad. Z.div_mod_to_equations. lia.
Qed.

Section PCF.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
(** r12: the slot's runtime cells, the slot held, and the laws that carry and place them (LF8, LF9) *)
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Hypothesis LF8 : law_ffheld_frame env frame ffcells ffheld.
Hypothesis LF9 : law_ffcells_apart env client ffr ffcells.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_csub : forall c s sp A n A2 n2, client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  client c s sp A2 n2.
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis LSE : law_sha_env env.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSP : law_sha_place env client.
Hypothesis LSFREE : law_sha_free env frame.
Hypothesis LSOWN : law_sha_own env frame ffr.
Hypothesis LFP : law_ff_place env ffr.
Hypothesis LFC : law_ff_client client ffr.
(** rt_settings_decode with the plan below lo (          's variant, to be proved by its c0-c6 re-walk) *)
Hypothesis SDF : rta_settings_decode_stmtF.

Lemma pcf_shl_env : forall c s m (sp tp : word) lo, env c s m [] sp tp lo -> 0 <= lo < bv_unsigned sp ->
  forall x, 0 <= x < bv_unsigned sp -> shad x < lo.
Proof.
  intros c s m sp tp lo E HL x Hx.
  pose proof LAWS as (L_mi & _ & _ & _ & _ & L_push & _).
  pose proof (bv_unsigned_in_range 64 sp) as SR. unfold bv_modulus in SR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
  assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
  assert (EL : env c s m [] (wz lo) tp lo).
  { eapply L_push; [exact E| rewrite UL; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E]. }
  assert (CL : client c s (wz lo) lo (bv_unsigned sp - lo)) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
  destruct (Z_lt_ge_dec x lo) as [Hl|Hl].
  - pose proof (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) lo EL CL ltac:(lia)) as H.
    pose proof (pca_shad_mono x lo ltac:(lia)). lia.
  - exact (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) x EL CL ltac:(lia)).
Qed.

(** The fake arm, from the fake-stack call's return with a0 = FF: segment 1f, then the tail, to the plan's post. *)
(* r12: FSM's footprint names the slot's cells and its hand-out holds the slot (the last premise); the post's
   footprint names the cells, and the slot is still held at the dispatch (LF8 over segment 1f and the tail, whose
   writes lie in the frame and its shadow; LF9 places the cells apart) *)
Theorem pcf_fake : pca_fake_obl env frame client ffr ffrel ffcells ffheld.
Proof.
  unfold pca_fake_obl.
  intros A k Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s lo D SZ bs jx m1 s' m2 FF
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc E0 SPB LO0 LOSP HD HSZ HDL DAT LEN CLI AC ZF K TOPI MU1 WM1 MI1
    FRM E2 FR2 FF0 FFB FFM FFR2 [jf FFC] [jsh FFS] FFa FFd FFb FFc HLD.
  (* r12: the cells lie below lo, apart from the shadow of user space and from every client range at or above lo *)
  assert (OC : forall a, (lo <= a \/ (exists x, 0 <= x < UTOP /\ a = shad x)
                          \/ (exists (sp' : word) A n, lo <= bv_unsigned sp' /\ client c s' sp' A n /\ A <= a < A + n)) ->
                 outside (ffcells c FF) a).
  { intros a Ha. eapply (ffcells_out env client ffr ffcells LF9); [exact E2| exact FFR2|].
    destruct Ha as [H|[H|H]]; [right; right; left; exact H| right; right; right; right; exact H|
                               right; right; right; left; exact H]. }
  set (S1 := Z.land (bv_unsigned sp - 192) (-32)) in *.
  assert (ES1 : S1 = Z.land (bv_unsigned sp - 192) (-32)) by reflexivity.
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof CLAWS as (L_cfr & L_ckeep & L_cstk).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (lfa_land32 (bv_unsigned sp - 192)) as PB. rewrite <- ES1 in PB.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (LOS : lo <= S1 - 4096) by lia.
  pose proof (pcf_shl_env c s m sp tp lo E0 ltac:(lia)) as SHL.
  destruct (LSE _ _ _ _ _ _ _ E2) as (SC2 & DYN).
  destruct (LFP _ _ _ _ _ _ _ _ E2 FFR2) as (FFL & FFSL & FFSB).
  assert (UT : bv_unsigned sp <= UTOP)
    by (apply (pcf_stk_utop m lo (bv_unsigned sp)); [exact (L_stk _ _ _ _ _ _ _ E0)| exact (L_mi _ _ _ _ _ _ _ E0)| lia]).
  unfold rta_ff_size, rta_ff_sh in *.
  assert (G : pgeoF (bv_unsigned sp) S1 FF lo).
  { unfold pgeoF. split; [exact ES1|]. split; [lia|]. split; [exact LO0|]. split; [lia|]. split; [lia|].
    split; [exact DYN|]. split; [exact SHL|]. split; [exact UT|]. split; [exact FF0|]. split; [exact FFM|].
    split; [exact FFb| exact FFc]. }
  pose proof (pcf_geo _ _ _ _ G) as (M32 & SR & FM & GEO & SHF).
  pose proof (pcf_shff FF FF0 FFc) as SFF.
  assert (SHFF0 : 0x5fc000 <= shad FF) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  (* segment 1's writes keep env at sp; env at S1; the call's return, popped back to sp *)
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr []) m m1) by (eapply munch_weaken; [| exact MU1]; sfp).
  destruct (L_own c s m m1 [] sp tp lo E0 MU1' WM1 MI1) as [E1 F01].
  assert (E1S : env c s m1 [] (wz S1) tp lo) by (eapply L_push; [exact E0| rewrite US1; lia| exact MU1'| exact WM1| exact MI1]).
  assert (SZT : Z.of_nat (cells_size (lfa_top_in (bv_unsigned sp - 192 - S1) jx
                                        (lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))) = bv_unsigned sp - S1)
    by (unfold lfa_top_in, lfa_saves; cbn [cells_size csize]; lia).
  assert (STU1 : stk psegs m1 S1 (bv_unsigned sp)).
  { pose proof (stk_of_rw_cells psegs m1 S1 _ TOPI) as H. rewrite SZT in H.
    replace (S1 + (bv_unsigned sp - S1)) with (bv_unsigned sp) in H by lia. exact H. }
  assert (AB : forall a, S1 <= a < bv_unsigned sp -> m2 (wa a) = m1 (wa a)).
  { intros a Ha. apply (L_above c s s' m1 m2 (wz S1) _ (wa a) FR2); [rewrite US1, wa_unsigned by lia; lia|].
    rewrite wa_unsigned by lia. apply outside_app_fs; [cbn [outside]; split; [lia| split; [lia| exact I]]|].
    apply OC. left. lia. }
  assert (STU2 : stk psegs m2 S1 (bv_unsigned sp)) by exact (pca_stk_agree m1 m2 S1 (bv_unsigned sp) AB STU1).
  assert (E2' : env c s' m2 [] sp tp lo)
    by (eapply L_pop; [exact E2| exact E0| rewrite US1; lia| rewrite US1; exact STU2]).
  set (XF := [sha_of FF 1568; (FF, FF + 1568)]).
  (* r12: FSM's footprint names the cells: the frame from the entry carries them (XF2) *)
  set (XF2 := XF ++ ffcells c FF).
  assert (FRC : frame c s s' m1 m2 sp XF2).
  { eapply L_fmono; [exact FR2| rewrite US1; lia|]. intros x Hx. unfold XF2 in Hx.
    destruct (outside_app_fs_inv _ _ _ Hx) as [Hx1 Hx2]. apply outside_app_fs; [| exact Hx2].
    unfold XF, sha_of in Hx1; cbn [outside] in Hx1 |- *; destruct Hx1 as (H1 & H2 & _);
      pose proof (pca_shad_add8 FF 195) as S8; pose proof (pca_shad_mono (FF + 8 * 195) (FF + 1568 - 1) ltac:(lia)) as SM;
      split; [lia| split; [lia| exact I]]. }
  assert (UP : forall (sa sb : St) (ma mb : mem), frame c sa sb ma mb sp XF -> frame c sa sb ma mb sp XF2).
  { intros sa sb ma mb H. eapply L_fmono; [exact H| lia|]. intros x Hx. exact (proj1 (outside_app_fs_inv _ _ _ Hx)). }
  assert (STK2 : stk psegs m2 lo S1) by (pose proof (L_stk _ _ _ _ _ _ _ E2) as H; rewrite US1 in H; exact H).
  assert (TOP2 : rw_cells psegs m2 S1 (lfa_top_in (bv_unsigned sp - 192 - S1) jx
                                         (lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))).
  { apply (pca_rw_agree m1 m2 S1 _); [| exact TOPI]. intros i Hi. rewrite SZT in Hi. apply AB. lia. }
  pose proof (L_mi _ _ _ _ _ _ _ E2) as MI2.
  assert (P0 : lfa_p0 D = D) by (unfold lfa_p0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
  assert (N0 : lf_n0 D SZ = SZ) by (unfold lf_n0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
  (* segment 1f and the tail, as one evt *)
  eapply (implM_evt psegs _ s' Q (fun ms4 => exists (jf' jA jg : list byte) (m3 : mem),
      rw_cells psegs m3 (shad FF) lfa_sh_cells
      /\ rw_cells psegs m3 FF ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1544 jf'])
      /\ rw_cells psegs m3 S1 (lfa_top_mid (bv_unsigned sp - 192 - S1) jA (wz (FF + 1072)) (wz FF) (wz D) (wz SZ) jg
                                (lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
      /\ stk psegs m3 lo S1
      /\ munch [(FF, FF + 24); (shad FF, shad FF + 196); (S1 + 56, S1 + 88)] m2 m3
      /\ wmono psegs m2 m3 /\ mem_inv psegs m3
      /\ dpostF gp tp F fc (bv_unsigned sp) S1 FF lo m3 (map (fun b => bv_unsigned b) bs) D (D + SZ) ms4)).
  { eapply evt_cut.
    { eapply evt_eq; [| apply (lfa_arm_s1f_proof (wz lfa_ret_fsm) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9
                                 s10 s11 t3 t4 t5 t6 lo D SZ S1 (bv_unsigned sp) FF F fc m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                                 s9 s10 s11 jx jsh jf);
                         first [exact STK2| exact ES1| exact TOP2| exact FFC| exact FFS| exact MI2| lia| apart_lia]].
      rewrite Z_to_bv_bv_unsigned. reflexivity. }
    intros ms3 (jf' & jA & jg & m3 & -> & SH3 & HD3 & TM3 & ST3 & MU3 & WM3 & MI3).
    rewrite P0, N0 in *.
    (* what the tail reads, at m3: the input and its shadow, the constants and tables, the cursor's shadow *)
    assert (DAT1 : ro_cells psegs m1 D (map C1 bs))
      by (eapply ro_cells_transport; [exact DAT| exact MU1| rewrite pca_cs_c1; dj]).
    assert (DAT2 : ro_cells psegs m2 D (map C1 bs)).
    { apply (pca_ro_agree m1 m2 D _); [| exact DAT1]. intros i Hi. rewrite pca_cs_c1 in Hi.
      eapply (L_ckeep c s s' m1 m2 (wz S1) _ D SZ (wa (D + i)) FR2);
        [eapply L_cmono; [exact CLI| rewrite US1; lia]| rewrite wa_unsigned by lia; lia|].
      rewrite wa_unsigned by lia. apply outside_app_fs; [cbn [outside]; split; [lia| split; [lia| exact I]]|].
      (* r12: an input byte is a client byte of a call at S1 >= lo *)
      apply OC. right. right. exists (wz S1), D, SZ. split; [rewrite US1; lia|].
      split; [eapply L_cfr; [exact FR2| eapply L_cmono; [exact CLI| rewrite US1; lia]]| lia]. }
    assert (DAT3 : ro_cells psegs m3 D (map C1 bs)).
    { eapply ro_cells_transport; [exact DAT2| exact MU3| rewrite pca_cs_c1]. dj. }
    assert (AC3 : acc psegs m3 D SZ).
    { assert (AC1 : acc psegs m1 D SZ).
      { eapply acc_munch_lo; [exact MU1| | | exact AC]; [intros x Hx; apply SHL; lia| repeat constructor; cbn; lia]. }
      assert (AC2 : acc psegs m2 D SZ).
      { apply (pca_acc_agree m1 m2 D SZ); [| exact AC1]. intros x Hx.
        apply (LSF c s s' m1 m2 (wz S1) _ D SZ x FR2); [eapply L_cmono; [exact CLI| rewrite US1; lia]| lia|].
        apply outside_app_fs; [exact (pcf_sh_out _ _ _ _ x G FF0 FFM ltac:(lia) ltac:(lia))|].
        apply OC. right. left. exists x. split; [lia| reflexivity]. }
      eapply acc_munch; [exact MU3| | exact AC2]. intros i Hi.
      pose proof (SHL (D + i) ltac:(lia)) as H1.
      pose proof (pcf_shx _ _ _ _ G (D + i) ltac:(lia)) as H2.
      assert (H3 : shad (D + i) + 1 <= shad FF \/ shad FF + 196 <= shad (D + i)).
      { clear - FFa FFM Hi HSZ. unfold shad. Z.div_mod_to_equations. lia. }
      cbn [disjoint_from]. repeat split; lia. }
    assert (STA : stk psegs m3 lo (bv_unsigned sp)).
    { assert (S3 : stk psegs m3 S1 (bv_unsigned sp)).
      { apply (pca_stk_of _ _ _ _ TM3). unfold lfa_top_mid, lfa_saves. cbn [cells_size csize]. lia. }
      eapply stk_merge; [exact ST3| exact S3| lia]. }
    assert (KA3 : kA m3).
    { destruct SC2 as ((G1 & G2) & _ & TB2).
      split; [split|].
      - eapply ro_cells_transport; [exact G1| exact MU3|].
        unfold rta_got_shadow, rta_shadow_dyn, rta_img_lo, rta_img_hi in *. cbn [cells_size csize]. dj.
      - eapply ro_cells_transport; [exact G2| exact MU3|].
        unfold rta_shadow_dyn, rta_img_lo, rta_img_hi in *. cbn [cells_size csize]. dj.
      - eapply (sha_tables_1f m2 m3 FF S1 lo); [exact TB2| exact MU3| exact FFb| exact FFc| | lia].
        apply SHL. unfold rta_strategy_tbl, rta_shadow_dyn in *. lia. }
    assert (ZC3 : zshR psegs m3 (S1 + 72) 2).
    { assert (Z0 : zshR psegs m (S1 + 72) 2).
      { apply pca_zsh_run; [Z.div_mod_to_equations; lia| lia| |].
        - pose proof (SHL (S1 + 72) ltac:(lia)). change (Z.of_nat 2) with 2. lia.
        - intros i Hi. change (Z.of_nat 2) with 2 in Hi. apply ZF; [lia| lia| Z.div_mod_to_equations; lia]. }
      assert (Z1 : zshR psegs m1 (S1 + 72) 2).
      { eapply zshR_munch; [exact Z0| exact MU1|].
        pose proof (pcf_shl _ _ _ _ G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)).
        change (Z.of_nat 2) with 2. dj. }
      assert (Z2 : zshR psegs m2 (S1 + 72) 2).
      { apply (pca_zshR_agree m1 m2 (S1 + 72) 2); [| exact Z1]. intros i Hi. change (Z.of_nat 2) with 2 in Hi.
        rewrite <- (pca_shad_add8 (S1 + 72) i).
        apply (LSF c s s' m1 m2 (wz S1) _ (S1 + 72) 16 (S1 + 72 + 8 * i) FR2);
          [eapply L_cown; [exact E0| rewrite US1; lia| lia]| lia|].
        apply outside_app_fs; [exact (pcf_sh_out _ _ _ _ (S1 + 72 + 8 * i) G FF0 FFM ltac:(lia) ltac:(lia))|].
        apply OC. right. left. exists (S1 + 72 + 8 * i). split; [lia| reflexivity]. }
      eapply zshR_munch; [exact Z2| exact MU3|].
      pose proof (pcf_shl _ _ _ _ G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)).
      pose proof (pcf_shk _ _ _ _ G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)).
      assert (H3 : shad FF + 196 <= shad (S1 + 72)).
      { clear - FFL LOS FFM. unfold shad. Z.div_mod_to_equations. lia. }
      change (Z.of_nat 2) with 2. dj. }
    pose proof (pca_plan_sh m3 FF SH3) as ZP3.
    eapply evt_mono.
    { apply (pcf_tail gp tp t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 F fc (bv_unsigned sp) S1 FF lo D SZ m3 bs jf'
               jA jg (lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) SDF G HD HSZ HDL FFa DAT3 LEN AC3 STA KA3
               ZC3 ZP3 HD3 TM3 MI3). }
    intros ms4 H4. exists jf', jA, jg, m3.
    split; [exact SH3|]. split; [exact HD3|]. split; [exact TM3|]. split; [exact ST3|]. split; [exact MU3|].
    split; [exact WM3|]. split; [exact MI3| exact H4]. }
  intros ms4 (jf' & jA & jg & m3 & SH3 & HD3 & TM3 & ST3 & MU3 & WM3 & MI3 & DP).
  destruct DP as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s7' & s8' & s9' & t3' &
                  t4' & t5' & t6' & m4 & P & N & rest & pl & -> & EPD & CUR4 & CDP & CEP & PLC & LOC4 & MU4 & WM4 & MI4).
  (* env across segment 1f: the header (client memory by LF2), the frame's shadow (LA6's fake case), the locals *)
  assert (SOF : sha_of FF 1568 = (shad FF, shad FF + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  assert (MU3s : munch ([(FF, FF + 24)] ++ [(shad FF, shad FF + 196)] ++ [(S1 + 56, S1 + 88)]) m2 m3)
    by (eapply munch_weaken; [| exact MU3]; cbn [app]; sfp).
  destruct (pca_munch_split _ _ m2 m3 MU3s WM3 MI2 MI3) as (mx & MUa & MUb & WMa & WMb & MIx).
  destruct (pca_munch_split _ _ mx m3 MUb WMb MIx MI3) as (my & MUc & MUd & WMc & WMd & MIy).
  assert (CLH : client c s' sp FF 24) by (apply (LFC c s' sp FF FF 24 FFR2); unfold rta_ff_size; lia).
  destruct (L_cwr c s' m2 mx [] sp tp lo FF 24 E2' CLH MUa WMa MIx) as [Ex Fx].
  assert (OWNF : (lo <= FF /\ FF + 1568 <= bv_unsigned sp) \/ (ffr c s' FF /\ 1568 = rta_ff_size))
    by (right; split; [exact FFR2| reflexivity]).
  destruct (LSOWN c s' mx my [] sp tp lo FF 1568 [(shad FF, shad FF + 196)] Ex ltac:(lia) OWNF
              MUc ltac:(rewrite SOF; sfp) WMc MIy) as [Ey Fy].
  destruct (L_own c s' my m3 [] sp tp lo Ey ltac:(eapply munch_weaken; [| exact MUd]; sfp) WMd MI3) as [E3 F3].
  (* env across the tail: the plan (client memory by LF2), the callees' frames and the locals *)
  assert (MU4s : munch ([(FF + 1072, FF + 1072 + 432)] ++ [(S1 - 48, S1); (S1 + 8, S1 + 88)]) m3 m4)
    by (eapply munch_weaken; [| exact MU4]; cbn [app]; sfpf).
  destruct (pca_munch_split _ _ m3 m4 MU4s WM4 MI3 MI4) as (mz & MUe & MUf & WMe & WMf & MIz).
  assert (CLP : client c s' sp (FF + 1072) 432) by (apply (LFC c s' sp FF (FF + 1072) 432 FFR2); unfold rta_ff_size; lia).
  destruct (L_cwr c s' m3 mz [] sp tp lo (FF + 1072) 432 E3 CLP MUe WMe MIz) as [Ez Fz].
  destruct (L_own c s' mz m4 [] sp tp lo Ez ltac:(eapply munch_weaken; [| exact MUf]; sfp) WMf MI4) as [E4 F4].
  assert (G01 : frame c s s m m1 sp XF) by (eapply L_fmono; [exact F01| lia| intros x _; exact I]).
  assert (Gx : frame c s' s' m2 mx sp XF).
  { eapply L_fmono; [exact Fx| lia|]. intros x Hx. unfold XF in Hx. rewrite SOF in Hx. cbn [outside] in *.
    split; [lia| exact I]. }
  assert (Gy : frame c s' s' mx my sp XF).
  { eapply L_fmono; [exact Fy| lia|]. intros x Hx. unfold XF in Hx. rewrite SOF in Hx. cbn [outside] in *.
    split; [exact (proj1 Hx)| exact I]. }
  assert (G3 : frame c s' s' my m3 sp XF) by (eapply L_fmono; [exact F3| lia| intros x _; exact I]).
  assert (Gz : frame c s' s' m3 mz sp XF).
  { eapply L_fmono; [exact Fz| lia|]. intros x Hx. unfold XF in Hx. rewrite SOF in Hx. cbn [outside] in *.
    split; [lia| exact I]. }
  assert (G4 : frame c s' s' mz m4 sp XF) by (eapply L_fmono; [exact F4| lia| intros x _; exact I]).
  (* r12: segment 1f and the tail, from FSM's return to the dispatch: one frame in the slot's frame and shadow *)
  assert (GT : frame c s' s' m2 m4 sp XF).
  { eapply L_ftr; [eapply L_ftr; [eapply L_ftr; [eapply L_ftr; [exact Gx| exact Gy]| exact G3]| exact Gz]| exact G4]. }
  assert (FALL : frame c s s' m m4 sp XF2).
  { eapply L_ftr; [eapply L_ftr; [exact (UP _ _ _ _ G01)| exact FRC]| exact (UP _ _ _ _ GT)]. }
  (* r12: the slot is still held at the dispatch (LF8 over GT, LF9 placing the cells apart from it) *)
  assert (HLD4 : ffheld c s' m4 FF).
  { eapply (ffheld_carry env frame client ffr ffcells ffheld LF8 LF9); [exact E2'| exact E4| exact FFR2| exact HLD|
      exact GT|].
    intros x Hx. unfold XF. rewrite SOF. unfold rta_ff_size, rta_ff_sh in Hx. cbn [outside] in Hx |- *.
    destruct Hx as (H1 & H2 & _). split; [exact H2| split; [exact H1| exact I]]. }
  (* the free stack's shadow below S1 stays zero *)
  assert (ZF4 : zfree m4 lo S1).
  { intros a Ha1 Ha2 Ha3.
    pose proof (SHL a ltac:(lia)) as H1.
    pose proof (pcf_shx _ _ _ _ G a ltac:(lia)) as H2.
    assert (H3 : shad FF + 196 <= shad a) by (clear - FFL Ha1 FFM; unfold shad; Z.div_mod_to_equations; lia).
    assert (Z1 : zshR psegs m1 a 1).
    { eapply zshR_munch; [exact (ZF a ltac:(lia) ltac:(lia) Ha3)| exact MU1|]. change (Z.of_nat 1) with 1. dj. }
    assert (Z2 : zshR psegs m2 a 1).
    { eapply (LSFREE c s s' m1 m2 [] (wz S1) tp lo _ a); [exact E1S| exact FR2| lia| rewrite US1; lia| exact Ha3|
      | exact Z1].
      apply outside_app_fs; [exact (pcf_sh_out _ _ _ _ a G FF0 FFM ltac:(lia) ltac:(lia))|].
      apply OC. right. left. exists a. split; [lia| reflexivity]. }
    assert (Z3 : zshR psegs m3 a 1) by (eapply zshR_munch; [exact Z2| exact MU3| change (Z.of_nat 1) with 1; dj]).
    eapply zshR_munch; [exact Z3| exact MU4|]. unfold WRF. change (Z.of_nat 1) with 1. dj. }
  (* the post at the dispatch *)
  rewrite EPD.
  apply (K s' _ pl rest EPD).
  destruct (pca_top_split m3 S1 _ _ _ _ _ _ _ _ TM3) as (T24 & T56 & TC & TR).
  pose proof (rwc_cut m3 S1 56 jA 0 8 T24 ltac:(lia)) as T24'. replace (S1 + Z.of_nat 0) with S1 in T24' by lia.
  assert (HDs : rw_cells psegs m3 FF [C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)]
                /\ rw_cells psegs m3 (FF + 24) [CB 1544 jf']).
  { apply rwc_app in HD3. destruct HD3 as [H1 H2]. split; [exact H1| eapply rwc_eq; [exact H2| cbn [cells_size csize]; lia]]. }
  destruct HDs as [HH HB].
  pose proof (rwc_cut m3 (FF + 24) 1544 jf' 0 1048 HB ltac:(lia)) as HJF.
  replace (FF + 24 + Z.of_nat 0) with (FF + 24) in HJF by lia.
  pose proof (rwc_cut m3 (FF + 24) 1544 jf' 1480 56 HB ltac:(lia)) as HJT.
  replace (FF + 24 + Z.of_nat 1480) with (FF + 1504) in HJT by lia.
  pose proof CUR4 as (CUR4c & DAT4 & LEN4 & HP4 & HN4 & HPN4 & AC4).
  assert (T24m : rw_cells psegs m4 S1 [CB 8 (firstn 8 (skipn 0 jA))])
    by (eapply rw_cells_transport; [exact T24'| exact MU4| exact WM4| unfold WRF; cbn [cells_size csize]; dj]).
  assert (TRm : rw_cells psegs m4 (S1 + 88) (CB (Z.to_nat (bv_unsigned sp - 192 - S1)) jg
                                               :: lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { eapply rw_cells_transport; [exact TR| exact MU4| exact WM4|]. unfold WRF, lfa_saves. cbn [cells_size csize]. dj. }
  assert (HHm : rw_cells psegs m4 FF ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1048 (firstn 1048 (skipn 0 jf'))])).
  { eapply rwc_join; [| | cbn [cells_size csize]; reflexivity].
    - eapply rw_cells_transport; [exact HH| exact MU4| exact WM4| unfold WRF; cbn [cells_size csize]; dj].
    - eapply rw_cells_transport; [eapply rwc_eq; [exact HJF| lia]| exact MU4| exact WM4|]. unfold WRF. cbn [cells_size csize].
      dj. }
  assert (HTm : rw_cells psegs m4 (FF + 1504) [CB 56 (firstn 56 (skipn 1480 jf'))])
    by (eapply rw_cells_transport; [exact HJT| exact MU4| exact WM4| unfold WRF; cbn [cells_size csize]; dj]).
  assert (SHm : rw_cells psegs m4 (shad FF) lfa_sh_cells).
  { eapply rw_cells_transport; [exact SH3| exact MU4| exact WM4|]. unfold WRF, lfa_sh_cells. rewrite lfa_c1_size.
    change (length lfa_sh_in) with 196%nat. dj. }
  assert (CLI4 : client c s' sp P N).
  { assert (C2 : client c s' sp D SZ) by (eapply L_cfr; [exact FRC| exact CLI]).
    eapply L_csub; [exact C2| lia| lia| lia]. }
  unfold plan_postA.
  exists ra', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', s2', s7', s8', s9', t3', t4', t5', t6', F, fc, m4,
    S1, FF, FF, P, N, (firstn 8 (skipn 0 jA)), jg, (firstn 1048 (skipn 0 jf')), (firstn 56 (skipn 1480 jf')).
  cbv zeta. replace (if FF =? 0 then FF else S1) with S1 by (destruct (Z.eqb_spec FF 0); [lia| reflexivity]).
  (* r12: the fake arm's footprint names the slot's cells *)
  replace (fcellsA ffcells c FF FF) with (ffcells c FF) by (unfold fcellsA; destruct (Z.eqb_spec FF 0); [lia| reflexivity]).
  split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
  split; [exact FRM|]. split; [exact EPD|]. split; [exact ES1|]. split; [lia|]. split; [exact GEO|].
  split; [right; split; [reflexivity| split; [exact FF0| split; [exact FFR2| unfold rta_ff_size in FFc; lia]]]|].
  split; [apply pca_top_end; [exact T24m| exact LOC4| exact CUR4c| exact TRm]|].
  split; [exact HHm|]. split; [exact PLC|]. split; [exact HTm|]. split; [exact SHm|].
  split; [exact DAT4|]. split; [exact LEN4|]. split; [clear - CDP HD; lia|]. split; [exact HN4|]. split; [exact HPN4|].
  split; [exact AC4|]. split; [exact CLI4|]. split; [exact E4|]. split; [exact FALL|]. split; [exact ZF4|].
  split; [exact (pca_stk_wmono m3 m4 lo S1 ST3 WM4)|].
  (* r12: the slot is held at the dispatch *)
  split; [exact MI4| right; exact HLD4].
Qed.

End PCF.
