(* SPDX-License-Identifier: MIT *)
(** * GzU.URApi — U4, on the UBSan image ([usegs]), ported from GzR.RApi — gzread, gzfread, gzgetc and gzgetc_ (zlib 1.3.1 gzread.c) on gzio_fuzzer's image: the
    machine segments

    gzread at 0x1f390 (frame 32: s1, s0, ra): NULL, a state not reading or with a fatal error give -1
    ([gzr_null], [gzr_notread]); otherwise gz_read(state, buf, len) ([gzr_to_read]) and its result, or -1
    if it read nothing after a fatal error ([gzr_after]).  [len] is below 2^31, so the (int)len < 0 arm never
    runs.
    gzfread at 0x1f68c (frame 16: s0, ra): NULL, not reading or a fatal error give 0 ([gzf_null],
    [gzf_notread]); [size * nitems] (below 2^31, so the overflow test passes) 0 gives 0 ([gzf_zero]);
    otherwise gz_read(state, buf, size * nitems) ([gzf_to_read]) and got / size ([gzf_after]).
    gzgetc at 0x1886c, gzgetc_ at 0x18910 (the same code): NULL, not reading or a fatal error give -1
    ([ggc_notread]); a byte pending in out is returned at once ([ggc_fast]); otherwise gz_read(state, cell, 1)
    on a stack cell ([ggc_to_read]) and, nothing read, -1 ([ggc_after]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import RLook RFetch RRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap UGiPcs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_RDAPI : Z := 0x18748.
Definition PC_GZR_RET : Z := 0x187d8.    (* return from gz_read in gzread *)
Definition GZ_FREAD : Z := 0x18ab0.
Definition PC_GZF_GO : Z := 0x18b3c.

Definition PC_GZF_RET : Z := 0x18b88.    (* return from gz_read in gzfread *)
Definition GZ_GETC : Z := 0x18bb8.
Definition GZ_GETC_ : Z := 0x18c9c.      (* gzgetc_: the same code *)

Definition api_refused (mode err ag have : Z) : Prop :=
  mode <> 7247 \/ (err <> 0 /\ err <> -5 /\ ag = 0 /\ have = 0).

(** 64-bit divu of in-range values. *)
Lemma rap_divu : forall a b : Z, 0 <= a < 2^64 -> 0 < b < 2^64 -> mul_div M_DIVU (wz a) (wz b) = wz (a / b).
Proof.
  intros a b Ha Hb. unfold mul_div. rewrite (unsigned_lit b) by lia.
  replace (b =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  assert (H1 : 0 <= a / b) by (apply Z.div_pos; lia).
  assert (H2 : a / b <= a) by (apply Z.div_le_upper_bound; nia).
  apply bv_eq. rewrite bv_divu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

(** mulhu of a product below 2^31: no overflow. *)
Lemma rap_mulhu0 : forall a b, 0 <= a -> 0 <= b -> a * b < 2^31 -> Z.b2z (0 <? Z.shiftr (a * b) 64) = 0.
Proof.
  intros a b Ha Hb Hab. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by nia. reflexivity.
Qed.

(** All ones or anything: all ones. *)
Lemma rap_lor_m1 : forall c x, c = 18446744073709551615 -> 0 <= x < 2^64 -> wz (Z.lor c x) = wz (-1).
Proof.
  intros c x -> Hx.
  assert (E : Z.lor 18446744073709551615 x = 18446744073709551615).
  { change 18446744073709551615 with (Z.ones 64).
    apply Z.bits_inj'. intros n Hn. rewrite Z.lor_spec.
    destruct (Z_lt_le_dec n 64) as [L|L].
    - rewrite Z.ones_spec_low by lia. reflexivity.
    - rewrite Z.ones_spec_high by lia. cbn [orb].
      destruct (Z.eq_dec x 0) as [->|Nx]; [apply Z.testbit_0_l|].
      apply Z.bits_above_log2; [lia|].
      pose proof (proj1 (Z.log2_lt_pow2 x 64 ltac:(lia)) (proj2 Hx)). lia. }
  rewrite E. apply bv_eq. vm_compute. reflexivity.
Qed.

(** gzgetc's frame cell: the byte gz_read gets at 7(sp) apart. *)
Lemma rap_split8 : forall m a j (r : word), rw_cells usegs m a [CB 8 j; C8 r] ->
  exists j1 b, rw_cells usegs m a [CB 7 j1; C1 b; C8 r].
Proof.
  intros m a j r [[Hwf Hb] Hw]. cbn in Hwf. destruct Hwf as [Hl _].
  destruct j as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 j]]]]]]]]]; try discriminate Hl.
  exists [b0; b1; b2; b3; b4; b5; b6], b7. split; [split|].
  - cbn. split; [reflexivity| split; [exact I| split; exact I]].
  - exact Hb.
  - exact Hw.
Qed.

(** mulhu's high part of a product below 2^31. *)
Lemma rap_mulhi0 : forall a b, 0 <= a -> 0 <= b -> a * b < 2^31 -> Z.shiftr (a * b) 64 = 0.
Proof. intros a b Ha Hb H. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. Qed.

Lemma rap_mland : forall a b, 0 <= a -> 0 <= b -> a * b < 2 ^ 31 ->
  Z.land a 18446744073709551615 * Z.land b 18446744073709551615 = a * b.
Proof.
  intros a b Ha Hb Hab. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  destruct (Z.eq_dec b 0) as [E|N].
  - subst. rewrite Z.mod_0_l by lia. lia.
  - destruct (Z.eq_dec a 0) as [Ea|Na]; [subst; rewrite Z.mod_0_l by lia; lia|].
    assert (a < 2 ^ 31) by nia. assert (b < 2 ^ 31) by nia.
    rewrite (Z.mod_small a), (Z.mod_small b) by lia. reflexivity.
Qed.

(** gzgetc's frame cell: the byte gz_read gets at 15(sp) apart. *)
Lemma rap_split16 : forall m a j (r0 r : word), rw_cells usegs m a [CB 16 j; C8 r0; C8 r] ->
  exists j1 b, rw_cells usegs m a [CB 15 j1; C1 b; C8 r0; C8 r].
Proof.
  intros m a j r0 r [[Hwf Hb] Hw]. cbn in Hwf. destruct Hwf as [Hl _].
  destruct j as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 j]]]]]]]]]]]]]]]]];
    try discriminate Hl.
  exists [b0; b1; b2; b3; b4; b5; b6; b7; b8; b9; b10; b11; b12; b13; b14], b15. split; [split|].
  - cbn. split; [reflexivity| split; [exact I| split; [exact I| split; exact I]]].
  - exact Hb.
  - exact Hw.
Qed.

Section Api.
Variables (A lo : Z).
Variables (fd path size want inp outp direct jk how start eof past level strategy reset skip msg : Z).
Variables (pa pd pad1 : list byte).

Local Notation hd have nxt pos mode ag err :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err msg
          pa pd pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x3fae0 <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2^63.
Local Ltac br_trap := let K := fresh "K" in if_cases K; br_norm K; [utrap_close K | clear K].
(* ------------------------------------------------------------------------- *)

Lemma gzr_null : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RDAPI) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold GZ_RDAPI. carve_frame 48%nat STK.
  do 8 zs. br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** Refused by 1.4's entry test: -1. *)
Lemma gzr_refused : forall (have nxt pos mode ag err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos mode ag err) -> - 2^31 <= mode < 2^31 -> - 2^31 <= err < 2^31 ->
  - 2^31 <= ag < 2^31 -> 0 <= have < 2^31 -> api_refused mode err ag have -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RDAPI) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HAal STK LO1 SP63 GH Hm He Hg Hh HN MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_RDAPI. carve_frame 48%nat STK.
  do 8 zs. br_false. do 3 zs. br_trap. do 4 zs.
  destruct (Z.eq_dec mode 7247) as [Em|Em].
  - destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]. subst ag have.
    br_false. do 3 zs. br_false. zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
    do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
  - br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** Past the test with no stall: the frame pushed, gz_read(state, buf, len). *)
Lemma gzr_toread : forall (len buf have nxt pos err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos 7247 0 err) -> - 2^31 <= err < 2^31 -> 0 <= have < 2^31 ->
  (err = 0 \/ err = -5 \/ have <> 0) -> 0 <= len < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' j,
               ms' = MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) (wz (-1)) (wz A) (wz buf)
                             (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_RD) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
               /\ stk usegs m' lo (bv_unsigned sp + -48)
               /\ rw_cells usegs m' A (hd have nxt pos 7247 0 err)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RDAPI) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HAal STK LO1 SP63 GH He Hh Hok HL MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_RDAPI, PC_GZR_RET, GZ_RD. carve_frame 48%nat STK.
  do 8 zs. br_false. do 3 zs. br_trap. do 4 zs. br_false. do 3 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5]; [br_true|br_false; zs; destruct (Z.eq_dec err 0) as [E0|N0];
    [br_true| assert (Hh0 : have <> 0) by (destruct Hok as [E|[E|E]]; [contradiction| contradiction| exact E]);
              br_false; do 2 zs; br_false; do 2 zs; br_false]].
  all: do 2 zs; br_true; zs; br_false_s; do 2 zs.
  all: apply evt_done; do 14 eexists; split; [reflexivity|].
  all: split; [exact FR|]; split; [exact STK|]; split; [unfold glk_hd; exact GH|].
  all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** gz_read returned [got <> 0]: gzread returns it. *)
Lemma gzr_got : forall (got : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1' x18 x19 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  0 < got < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz got) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) s1' (wz got) a1 a2 a3 a4 a5 a6 a7
             x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZR_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 HG MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GZR_RET. do 3 zs. br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** gz_read returned 0 with no stall: 0, or -1 after a serious error. *)
Lemma gzr_got0 : forall (have nxt pos err : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1' x18 x19 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos 7247 0 err) -> - 2^31 <= err < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (if (err =? 0) || (err =? -5) then 0 else -1))
                             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) s1' (wz 0) a1 a2 a3 a4 a5 a6 a7
             x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZR_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH He MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GZR_RET. do 3 zs. br_false. do 2 zs.
  destruct (Z.eq_dec err 0) as [E0|N0].
  - subst err. br_true. do 2 zs. br_true. do 9 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
  - br_false. do 3 zs. destruct (Z.eq_dec err (-5)) as [E5|N5].
    + subst err. br_false. do 2 zs. br_true. do 9 zs. release_frame FR STK (bv_unsigned sp). zs.
      apply evt_done. do 15 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
    + br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
      rewrite (proj2 (Z.eqb_neq err 0) N0), (proj2 (Z.eqb_neq err (-5)) N5). cbn [orb].
      apply evt_done. do 15 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** gz_read returned 0 with err Z_OK / Z_BUF_ERROR and a stall: __errno_location. *)
(* ------------------------------------------------------------------------- *)
(* gzfread                                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma gzf_null : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (wz 0) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_FREAD) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold GZ_FREAD. carve_frame 48%nat STK.
  do 7 zs. br_true. first [ (do 3 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK]) | (do 4 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK]) | (do 5 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK]) | (do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK]) | (do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK]) | (do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK]) | (do 9 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK]) | (do 10 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK]) | (do 11 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK]) ].
Qed.

(** Refused by 1.4's entry test: 0. *)
Lemma gzf_refused : forall (have nxt pos mode ag err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos mode ag err) -> - 2^31 <= mode < 2^31 -> - 2^31 <= err < 2^31 ->
  - 2^31 <= ag < 2^31 -> 0 <= have < 2^31 -> api_refused mode err ag have -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (wz A) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_FREAD) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HAal STK LO1 SP63 GH Hm He Hg Hh HN MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_FREAD. carve_frame 48%nat STK.
  do 7 zs. br_false.
  first [ (do 2 zs; br_trap; do 3 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 2 zs; br_trap; do 3 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 2 zs; br_trap; do 3 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 2 zs; br_trap; do 4 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 2 zs; br_trap; do 4 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 2 zs; br_trap; do 4 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 2 zs; br_trap; do 5 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 2 zs; br_trap; do 5 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 2 zs; br_trap; do 5 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 3 zs; br_trap; do 3 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 3 zs; br_trap; do 3 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 3 zs; br_trap; do 3 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 3 zs; br_trap; do 4 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 3 zs; br_trap; do 4 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 3 zs; br_trap; do 4 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 3 zs; br_trap; do 5 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 6 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 3 zs; br_trap; do 5 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 7 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) | (do 3 zs; br_trap; do 5 zs; destruct (Z.eq_dec mode 7247) as [Em|Em]; [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have; br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] | br_true; do 8 zs; release_frame FR STK (bv_unsigned sp); zs; apply evt_done; do 15 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK] ]) ].
Qed.


(** Past 1.4's entry test with no stall: frame pushed, at the size tests. *)
Lemma gzf_togo : forall (buf sz ni have nxt pos err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos 7247 0 err) -> - 2^31 <= err < 2^31 -> 0 <= have < 2^31 ->
  (err = 0 \/ err = -5 \/ have <> 0) -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a4 a5 m' j,
               ms' = MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0 s1 (wz buf) (wz sz) (wz ni) (wz A)
                             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GZF_GO) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
               /\ stk usegs m' lo (bv_unsigned sp + -48)
               /\ rw_cells usegs m' A (hd have nxt pos 7247 0 err)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz buf) (wz sz) (wz ni) (wz A) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_FREAD) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HAal STK LO1 SP63 GH He Hh Hok MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_FREAD, PC_GZF_GO. carve_frame 48%nat STK.
  do 7 zs. br_false. do 2 zs. br_trap. do 4 zs. br_false. do 3 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5]; [br_true|br_false; zs; destruct (Z.eq_dec err 0) as [E0|N0];
    [br_true| assert (Hh0 : have <> 0) by (destruct Hok as [E|[E|E]]; [contradiction| contradiction| exact E]);
              br_false; do 2 zs; br_false; do 2 zs; br_false]].
  all: do 2 zs; br_true.
  all: apply evt_done; do 4 eexists; split; [reflexivity|].
  all: split; [exact FR|]; split; [exact STK|]; split; [unfold glk_hd; exact GH|].
  all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

Local Ltac mfix := repeat first
  [ rewrite rap_mland by lia | rewrite rap_mulhi0 by lia | rewrite rap_mulhu0 by lia
  | rewrite unsigned_lit by lia ].

(** The size tests with [size * nitems = 0]: 0. *)
Lemma gzf_none : forall (buf sz ni : Z) (j : list byte)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 s0' s1' a4 a5 a6 a7 s2 s3 s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  0 <= sz < 2^31 -> 0 <= ni < 2^31 -> sz * ni = 0 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR ra' (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0' s1' (wz buf) (wz sz) (wz ni) (wz A) a4 a5 a6 a7 s2' s3'
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZF_GO) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 HS HN HZ MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GZF_GO.
  zs. zs. mfix. br_true. zs. mfix. zs. mfix. rewrite ?HZ. br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** The size tests with [0 < size * nitems < 2^31]: gz_read(state, buf, size * nitems), s0 = size. *)
Lemma gzf_toread : forall (buf sz ni : Z)
    (ra' sp gp tp t0 t1 t2 s0' s1' a4 a5 a6 a7 s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 < sz < 2^31 -> 0 < ni < 2^31 -> sz * ni < 2^31 ->
  evt usegs (fun ms' => exists a4,
               ms' = MS (mkR (wz PC_GZF_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz sz) s1' (wz A) (wz buf)
                             (wz (sz * ni)) (wz A) a4 a5 a6 a7 s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_RD) fc None m (seg_rom usegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0' s1' (wz buf) (wz sz) (wz ni) (wz A) a4 a5 a6 a7 s2' s3'
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZF_GO) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HS HN HP.
  unfold PC_GZF_GO, PC_GZF_RET, GZ_RD.
  zs. zs. mfix. br_true. zs. mfix. zs. mfix. br_false. do 5 zs. mfix.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_read returned [got]: gzfread returns got / size. *)
Lemma gzf_after : forall (got sz : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 s1' a1 a2 a3 a4 a5 a6 a7 s2 s3 s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  0 <= got < 2^31 -> 0 < sz < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (got / sz)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GZF_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz sz) s1' (wz got) a1 a2 a3 a4 a5 a6 a7
             s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZF_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 HG HS MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GZF_RET. zs. first [br_false | br_false_s]. zs. rewrite ?rap_divu by lia. zs. do 6 zs.
  release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.


(* ------------------------------------------------------------------------- *)
(* gzgetc, gzgetc_ (gzgetc_ is a jump to gzgetc); frame 32 pushed first      *)
(* ------------------------------------------------------------------------- *)

Lemma ggc_null : forall (B : Z) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  B = GZ_GETC \/ B = GZ_GETC_ ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz B) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HB STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  carve_frame 32%nat STK.
  destruct HB as [-> | ->]; unfold GZ_GETC, GZ_GETC_; [|zs].
  all: do 5 zs; br_true; do 4 zs; release_frame FR STK (bv_unsigned sp); zs.
  all: apply evt_done; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK].
Qed.

Lemma ggc_refused : forall (B have nxt pos mode ag err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  B = GZ_GETC \/ B = GZ_GETC_ ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos mode ag err) -> - 2^31 <= mode < 2^31 -> - 2^31 <= err < 2^31 ->
  - 2^31 <= ag < 2^31 -> 0 <= have < 2^31 -> api_refused mode err ag have -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz B) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HAal HB STK LO1 SP63 GH Hm He Hg Hh HN MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  carve_frame 32%nat STK.
  destruct HB as [-> | ->]; unfold GZ_GETC, GZ_GETC_; [|zs].
  all: do 5 zs; br_false; do 2 zs; br_trap; do 4 zs.
  all: destruct (Z.eq_dec mode 7247) as [Em|Em];
    [ destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN Em)|]; subst ag have;
      br_false; do 3 zs; br_false; zs; br_false; do 2 zs; br_false; do 2 zs; br_true
    | br_true ].
  all: do 4 zs; release_frame FR STK (bv_unsigned sp); zs.
  all: apply evt_done; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK].
Qed.

(** A byte pending in out: it is returned, x.have/next/pos stepped. *)
Lemma ggc_fast : forall (B have nxt pos err : Z) (b : byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  B = GZ_GETC \/ B = GZ_GETC_ ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos 7247 0 err) -> - 2^31 <= err < 2^31 -> 0 < have < 2^31 ->
  rw_cells usegs m nxt [C1 b] -> (nxt + 1 <= A \/ A + GZ_STATE_SIZE <= nxt) ->
  (nxt + 1 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= nxt) ->
  0 < nxt < 2^63 -> - 2^62 <= pos < 2^62 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a1 a2 a3 a4 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                             s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (hd (have - 1) (nxt + 1) (pos + 1) GZ_READ 0 err)
               /\ munch [(lo, bv_unsigned sp); (A, A + 128)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz B) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HAal HB STK LO1 SP63 GH He Hh Hb Hd Hds HN HP MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (A, A + 128)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63, Hd.
  carve_frame 32%nat STK.
  destruct HB as [-> | ->]; unfold GZ_GETC, GZ_GETC_; [|zs].
  all: do 5 zs; br_false; do 2 zs; br_trap; do 4 zs; br_false; do 3 zs.
  all: destruct (Z.eq_dec err (-5)) as [E5|N5]; [br_true|br_false; zs; destruct (Z.eq_dec err 0) as [E0|N0];
    [br_true| br_false; do 2 zs; br_false; do 2 zs; br_false]].
  all: do 2 zs; br_true; do 2 zs; br_false; do 5 zs; br_trap; do 5 zs; br_trap; do 6 zs.
  all: release_frame FR STK (bv_unsigned sp); zs.
  all: rewrite ?(Z.mod_small (have - 1) 4294967296) in GH by lia; rewrite ?(Z.mod_small (have + -1) 4294967296) in GH by lia.
  all: apply evt_done; do 5 eexists; split; [reflexivity|].
  all: split; [unfold glk_hd; exact GH|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK].
Qed.

Definition PC_GGC_RET : Z := 0x18c78.

(** Nothing pending in out: gz_read(state, sp + 15, 1). *)
Lemma ggc_to_read : forall (B nxt pos err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  B = GZ_GETC \/ B = GZ_GETC_ ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd 0 nxt pos 7247 0 err) -> (err = 0 \/ err = -5) -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a3 a4 m' j,
               ms' = MS (mkR (wz PC_GGC_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (wz A)
                             (wz (bv_unsigned sp + -32 + 15)) (wz 1)
                             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_RD) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -32) [CB 16 j; C8 s0; C8 ra]
               /\ stk usegs m' lo (bv_unsigned sp + -32)
               /\ rw_cells usegs m' A (hd 0 nxt pos 7247 0 err)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz B) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HAal HB STK LO1 SP63 GH Herr MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GGC_RET, GZ_RD. carve_frame 32%nat STK.
  destruct HB as [-> | ->]; unfold GZ_GETC, GZ_GETC_; [|zs].
  all: do 5 zs; br_false; do 2 zs; br_trap; do 4 zs; br_false; do 3 zs.
  all: destruct Herr as [-> | ->]; [br_false; zs; br_true| br_true].
  all: do 2 zs; br_true; do 2 zs; br_true; do 3 zs.
  all: apply evt_done; do 4 eexists; split; [reflexivity|].
  all: split; [exact FR|]; split; [exact STK|]; split; [unfold glk_hd; exact GH|].
  all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** gz_read returned 0 (nothing read): -1. *)
Lemma ggc_after : forall (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 16 j; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a1 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GGC_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GGC_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR0 STK LO1 SP63 MI.
  destruct (rap_split16 m _ j s0 ra FR0) as (j1 & b & FR). clear FR0.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GGC_RET.
  do 7 zs; release_frame FR STK (bv_unsigned sp); zs.
  all: match goal with |- context [Z.lor ?c ?x] =>
         rewrite (rap_lor_m1 c x);
           [| vm_compute; reflexivity| pose proof (bv_unsigned_in_range _ b); unfold bv_modulus in *; cbn in *; lia]
       end.
  all: apply evt_done; do 2 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [eassumption| exact STK].
Qed.

End Api.
