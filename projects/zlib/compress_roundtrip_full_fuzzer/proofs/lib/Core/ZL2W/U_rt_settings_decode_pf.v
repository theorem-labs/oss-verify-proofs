(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.U_rt_settings_decode_pf — the proof of U_rt_settings_decode's statement (plain image)

      rt_settings_decode reads up to six bytes, one after the other, and fills a record of seven integers.  The
      proof walks each stretch of its code once, between these joins (offsets from the function's start):

        0x000 sd_all   nothing read; level
        0x05c sd_s2    one byte read; strategy
        0x0a8 sd_s3    two bytes read; format and window byte
        0x104, 0x108   sd_e1, sd_e2: the input ends here, the fields left are those of zero bytes
        0x114 sd_j3z   four bytes read, zlib format: window
        0x22c sd_j3w   four bytes read, raw or gzip format: window
        0x130 sd_j4    window and window bits known; memory level and the last byte
        0x19c sd_j5    all six read; the least window that inflate may use
        0x1b4 sd_iw_raw, sd_iw_nr: inflate's window

      The state at a join is [sd_mem]: only the cursor and the record are written, the cursor stands after
      [min n k] of the n bytes, and the record holds the fields so far as functions of the bytes read, which are
      variables.  A byte past the end counts as 0 ([bb], hypothesis [Zer]).  Each lemma goes from its join to the
      return and uses the lemmas of the later joins.  The compiler's multiplications for [b % k] are checked by
      computation over the 256 values of one byte ([fb]), the last step over window and remainder ([enumxy]).
      What the walks of this function in all four programs need stands in RtSettingsKit.v. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.U_rt_settings_decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_run_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtSettingsKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma byte_rng : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. change (2 ^ Z.of_N 8) with 256 in *.
lia. Qed.
Lemma cons_eq : forall (A : Type) (a b : A) l1 l2, a = b -> l1 = l2 -> a :: l1 = b :: l2.
Proof. intros; subst; reflexivity. Qed.

Lemma C4_eq : forall x y, x = y -> C4 x = C4 y.
Proof. intros; subst; reflexivity. Qed.
Lemma C8_eq : forall x y, x = y -> C8 x = C8 y.
Proof. intros; subst; reflexivity. Qed.

Lemma tbl_ro : forall m k, mem_inv psegs m -> 0 <= k < 5 -> ro_cells psegs m ((symaddr Symbols.Plain.s_strategy_of_s)
    + Z.shiftl k 2) [C4 (wz k)].
Proof.
  intros m k HI Hk. assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4) as KK by lia.
  destruct KK as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ];
  (let A := match goal with |- ro_cells _ _ ?A _ => A end in
   let k := match goal with |- ro_cells _ _ _ [C4 (wz ?k)] => k end in
   pose proof (ro_cells_image psegs m A (le4 (wz k)) HI ltac:(vm_compute; reflexivity) ltac:(vm_compute; intro;
       discriminate) ltac:(vm_compute; intro; discriminate)) as R;
   destruct R as [_ Hb]; split; [cbn; tauto | exact Hb]).
Qed.

(** a cell list of the memory, given up to equal cell values *)
Ltac ceq := first [ reflexivity | f_equal; f_equal; lia ].
Ltac cells_done tac :=
  lazymatch goal with |- rw_cells ?sg ?m ?A _ => lazymatch goal with H : rw_cells _ _ A ?x |- _ =>
    refine (@eq_ind _ x (fun c => rw_cells sg m A c) H _ _);
    repeat (apply cons_eq; [first [ reflexivity | apply C8_eq; ceq | apply C4_eq; first [ ceq | tac ] ]|]);
        reflexivity end end.

(** the end of a stretch: the memory part of a join from the facts at hand, cells up to equal values *)
Ltac mem_done tac :=
  split; [assumption|split; [assumption|split; [assumption|split; cells_done tac]]].

(** the bounds of the two objects, from their cells *)
Ltac bounds :=
  repeat match goal with H : rw_cells _ _ ?A _ |- _ =>
    lazymatch goal with _ : 0 <= A /\ A + Z.of_nat _ <= 2 ^ 64 |- _ => fail | _ => idtac end;
    let BD := fresh "BD" in pose proof (rw_cells_bound _ _ _ _ H) as BD; cbn [cells_size csize Nat.add] in BD end.

(** a branch whose untaken arms go by lia; the condition stays as a fact between integers *)
Ltac brkz := let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; lia).

Section SD.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m0 : word -> option byte) (C S p n : Z) (bb : Z -> byte).

Notation st pc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m :=
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F pc fc None m (seg_rom psegs)) (only parsing).

(** the memory part of every join: what is written, the cursor and the record *)
Definition sd_mem (pC nC : Z) (cs : list cell) (m : word -> option byte) : Prop :=
  munch [(C, C + 16); (S, S + 28)] m0 m /\ wmono psegs m0 m /\ mem_inv psegs m
  /\ rw_cells psegs m C [C8 (wz pC); C8 (wz nC)] /\ rw_cells psegs m S cs.

Definition sd_post (pC nC : Z) (cs : list cell) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
    ms' = st (ret_pc ra) t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' /\ sd_mem pC nC cs m'.

Hypothesis Hp : 0 <= p.
Hypothesis Hp6 : p + 6 < 2 ^ 64.
Hypothesis Hn : 0 <= n < 2 ^ 64.
Hypothesis D1 : C + 16 <= p \/ p + 6 <= C.
Hypothesis D2 : S + 28 <= p \/ p + 6 <= S.
Hypothesis D3 : C + 16 <= S \/ S + 28 <= C.
Hypothesis Dat : forall k, 0 <= k < Z.min n 6 -> ro_cells psegs m0 (p + k) [C1 (bb k)].
Hypothesis Zer : forall k, Z.min n 6 <= k -> bv_unsigned (bb k) = 0.

Lemma sd_rd : forall m k, munch [(C, C + 16); (S, S + 28)] m0 m -> 0 <= k < Z.min n 6 -> ro_cells psegs m (p + k) [C1
    (bb k)].
Proof.
  intros m k MU Hk. eapply ro_cells_transport; [exact (Dat k Hk)|exact MU|].
  cbn [disjoint_from cells_size csize Nat.add]. change (Z.of_nat 1) with 1. lia.
Qed.

(** raw format, from 0x1b4 *)
Lemma sd_iw_raw : forall t0 t1 t2 a2 a3 a6 t3 t4 t5 t6 m pC nC c0 c1 c2 c3 c4 c5 junk w b5,
  9 <= w < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz (iwbits_of 1 w b5))])
    (st (wz (symaddr (Symbols.Plain.s_rt_settings_decode + 0x1b4))) t0 t1 t2 (wz w) (wz S) a2 a3 (wz w) (wz 1) a6 (wz
        b5) t3 t4 t5 t6 m).
Proof.
  intros until b5. intros Hw Hb (MU & WM & MI & CUR & SC).
  zstep. zstep. zstep. brkz.
  zstep. replace (Z.land (16 - w) 255) with (16 - w) by (enum w Hw).
  zstep. rewrite sd_remuw_z by lia.
  pose proof (Z.mod_pos_bound b5 (16 - w) ltac:(lia)) as HB.
  remember (b5 mod (16 - w)) as r eqn:Er.
  do 5 zstep.
  apply evt_done. do 16 eexists. split; [reflexivity|]. mem_done ltac:(change (iwbits_of 1 w b5) with (- (w + b5 mod
      (16 - w))); rewrite <- Er; apply wz_eq_of; apply Z.eqb_eq; Z.div_mod_to_equations; lia).
Qed.

(** zlib or gzip, from 0x1b4 *)
Lemma sd_iw_nr : forall t0 t1 t2 a3 a4 a6 t3 t4 t5 t6 m pC nC c0 c1 c2 c3 c4 c5 junk fmt W w b5,
  fmt = 0 \/ fmt = 2 -> w = (if (fmt =? 0) && (W <? 9) then 9 else W) ->
  9 <= w < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz (iwbits_of fmt W b5))])
    (st (wz (symaddr (Symbols.Plain.s_rt_settings_decode + 0x1b4))) t0 t1 t2 (wz w) (wz S) (wz (if fmt =? 2 then 16
        else 0)) a3 a4 (wz 0) a6 (wz b5) t3 t4 t5 t6 m).
Proof.
  intros until b5. intros Hf Ew Hw Hb (MU & WM & MI & CUR & SC).
  remember (if fmt =? 2 then 16 else 0) as B eqn:EB.
  zstep. zstep. zstep. brkz.
  zstep. zstep. zstep. zstep. fb w Hw (2 * (17 - w)).
  zstep. rewrite sd_remuw_z by lia.
  pose proof (Z.mod_pos_bound b5 (2 * (17 - w)) ltac:(lia)) as Hk.
  remember (b5 mod (2 * (17 - w))) as k eqn:Ek.
  assert (Hk' : 0 <= k < 16) by lia.
  pose proof (sd_iw_eq fmt W w b5 k Hf Ew Ek) as V. rewrite <- EB in V.
  zstep.
  destruct (Z.ltb_spec (16 - w) k) as [Lk|Lk].
  - assert (KL : (16 - w <? k) = true) by (apply Z.ltb_lt; lia).
    zstep. zstep. fb w Hw (17 - w). zstep. brkz. do 11 zstep.
    apply evt_done. do 16 eexists. split; [reflexivity|].
    mem_done ltac:(rewrite V; revert KL; enumxy w Hw k Hk').
  - assert (KL : (16 - w <? k) = false) by (apply Z.ltb_ge; lia).
    do 3 zstep. brkz. do 10 zstep.
    apply evt_done. do 16 eexists. split; [reflexivity|].
    mem_done ltac:(rewrite V; revert KL; assert (HB : B = 0 \/ B = 16) by (rewrite EB; destruct (fmt =? 2); lia);
      clear EB V; destruct HB; subst B; enumxy w Hw k Hk').
Qed.

(** from 0x19c: every choice is made but inflate's window *)
Lemma sd_j5 : forall t0 t1 t2 a0 a3 t3 t4 t5 t6 m pC nC c0 c1 c2 c3 c4 c5 junk fmt W b5,
  0 <= fmt < 3 -> (if fmt =? 0 then 8 else 9) <= W < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz (iwbits_of fmt W b5))])
    (st (wz (symaddr (Symbols.Plain.s_rt_settings_decode + 0x19c))) t0 t1 t2 a0 (wz S) (wz (if fmt =? 2 then 16 else
        0)) a3 (wz W)
        (wz (if fmt =? 1 then 1 else 0)) (wz (if fmt =? 0 then 1 else 0)) (wz b5) t3 t4 t5 t6 m).
Proof.
  intros until b5. intros Hf HW Hb SM.
  assert (FF : fmt = 0 \/ fmt = 1 \/ fmt = 2) by lia.
  destruct FF as [ -> |[ -> | -> ]]; cbn [Z.eqb Pos.eqb] in *.
  - do 3 zstep. brkz; do 2 (try zstep); try brkz.
    all: eapply (sd_iw_nr _ _ _ _ _ _ _ _ _ _ m pC nC c0 c1 c2 c3 c4 c5 junk 0 W); [lia| |lia|exact Hb|exact SM]; cbn
        [Z.eqb andb].
    all: destruct (Z.ltb_spec W 9); lia.
  - do 3 zstep. brkz; do 3 (try zstep); try brkz; try zstep.
    all: eapply sd_iw_raw; [lia|exact Hb|exact SM].
  - do 3 zstep. brkz; do 3 (try zstep); try brkz; try zstep.
    all: eapply (sd_iw_nr _ _ _ _ _ _ _ _ _ _ m pC nC c0 c1 c2 c3 c4 c5 junk 2 W); [lia|reflexivity|lia|exact
        Hb|exact SM].
Qed.
Notation B4 := (bv_unsigned (bb 4)).
Notation B5 := (bv_unsigned (bb 5)).
(** the record at the end, from the first three fields, the format and the window *)
Definition sd_fin (c0 c1 c2 : word) (fmt W : Z) : list cell :=
  [C4 c0; C4 c1; C4 c2; C4 (wz W); C4 (wz (wbits_of fmt W)); C4 (wz (1 + B4 mod 9)); C4 (wz (iwbits_of fmt W B5))].

(** from 0x130, the fourth join: window and format are known, four bytes are read *)
Lemma sd_j4 : forall t0 t1 t2 t3 t4 t5 t6 m c0 c1 c2 junk fmt W,
  0 <= fmt < 3 -> (if fmt =? 0 then 8 else 9) <= W < 16 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; C4 c1; C4 c2; C4 (wz W); CB 12 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 c2 fmt W))
    (st (wz (symaddr (Symbols.Plain.s_rt_settings_decode + 0x130))) t0 t1 t2 (wz C) (wz S) (wz (if fmt =? 2 then 16
        else 0))
        (wz (n - Z.min n 4)) (wz W) (wz (if fmt =? 1 then 1 else 0)) (wz (if fmt =? 0 then 1 else 0)) (wz (wbits_of
            fmt W)) t3 t4 t5 t6 m).
Proof.
  intros until W. intros Hf HW (MU & WM & MI & CUR & SC). unfold sd_fin.
  bounds.
  remember (wz (if fmt =? 2 then 16 else 0)) as f2 eqn:E2. remember (wz (if fmt =? 1 then 1 else 0)) as f1 eqn:E1.
  remember (wz (if fmt =? 0 then 1 else 0)) as f0 eqn:E0. remember (wz (wbits_of fmt W)) as wb eqn:Ewb.
  pose proof (byte_rng (bb 4)) as Hb4. pose proof (byte_rng (bb 5)) as Hb5.
  destruct (Z_lt_le_dec 4 n) as [N4|N4].
  - replace (Z.min n 4) with 4 in * by lia. zstep. zstep. brkz.
    pose proof (sd_rd _ 4 MU ltac:(lia)) as RB.
    zstep. zstep. zstep. zstep. clear RB. cbv beta.
    revert Hb4. generalize (bv_unsigned (bb 4)). intros b Hb4.
    do 5 zstep. fb b Hb4 (b / 9). do 2 zstep. fb b Hb4 (b - b / 9). zstep. fb b Hb4 (b mod 9).
    do 2 zstep. fb b Hb4 (1 + b mod 9). do 2 zstep. brkz.
    + (* five bytes *)
      assert (E : n - 4 + -1 = 0) by lia. rewrite E in CUR |- *. clear E. rewrite (Zer 5) by lia. subst f0 f1 f2 wb.
      eapply sd_j5; [exact Hf|exact HW|lia|]. mem_done idtac.
    + pose proof (sd_rd _ 5 MU ltac:(lia)) as RB.
      zstep. cbv beta. clear RB. do 5 zstep. subst f0 f1 f2 wb.
      eapply sd_j5; [exact Hf|exact HW|exact Hb5|]. mem_done idtac.
  - assert (E : n - Z.min n 4 = 0) by lia. rewrite E in CUR |- *. clear E. zstep. zstep. brkz. do 3 zstep.
    rewrite (Zer 4) by lia. rewrite (Zer 5) by lia. subst f0 f1 f2 wb.
    eapply sd_j5; [exact Hf|exact HW|lia|]. mem_done idtac.
Qed.

(** from 0x114: zlib format *)
Lemma sd_j3z : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m c0 c1 c2 junk b3,
  a3 = wz (n - Z.min n 4) -> a4 = wz b3 -> 0 <= b3 < 256 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; C4 c1; C4 c2; CB 16 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 c2 0 (window_of 0 b3)))
    (st (wz (symaddr (Symbols.Plain.s_rt_settings_decode + 0x114))) t0 t1 t2 (wz C) (wz S) a2
        a3 a4 a5 a6 a7 t3 t4 t5 t6 m).
Proof.
  intros until b3. intros -> -> Hb (MU & WM & MI & CUR & SC). bounds. change (window_of 0 b3) with (8 + b3 mod 8).
  pose proof (Z.mod_pos_bound b3 8 ltac:(lia)) as HW.
  do 4 zstep. fb b3 Hb (8 + b3 mod 8). do 3 zstep.
  eapply (sd_j4 _ _ _ _ _ _ _ _ c0 c1 c2 _ 0 (8 + b3 mod 8)); [lia|cbn [Z.eqb]; lia|]. mem_done idtac.
Qed.

(** from 0x22c: raw or gzip *)
Lemma sd_j3w : forall t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m c0 c1 c2 junk fmt b3,
  a3 = wz (n - Z.min n 4) -> a4 = wz b3 -> fmt = 1 \/ fmt = 2 -> 0 <= b3 < 256 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; C4 c1; C4 c2; CB 16 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 c2 fmt (window_of fmt b3)))
    (st (wz (symaddr (Symbols.Plain.s_rt_settings_decode + 0x22c))) t0 t1 t2 (wz C) (wz S) (wz fmt)
        a3 a4 a5 a6 a7 t3 t4 t5 t6 m).
Proof.
  intros until b3. intros -> -> Hf Hb (MU & WM & MI & CUR & SC). bounds.
  replace (window_of fmt b3) with (9 + b3 mod 7) by (destruct Hf; subst fmt; reflexivity).
  pose proof (Z.mod_pos_bound b3 7 ltac:(lia)) as HW.
  do 3 zstep. fb b3 Hb (b3 * 37 / 256). zstep. fb b3 Hb (b3 - b3 * 37 / 256). do 2 zstep.
  fb b3 Hb ((b3 - b3 * 37 / 256) / 2).
  do 2 zstep. fb b3 Hb (b3 / 7). do 3 zstep. fb b3 Hb (b3 mod 7). do 2 zstep. fb b3 Hb (9 + b3 mod 7).
  do 2 zstep. destruct Hf; subst fmt; zstep; brkz; do 4 zstep; [|zstep].
  - fb b3 Hb (wbits_of 1 (9 + b3 mod 7)). eapply (sd_j4 _ _ _ _ _ _ _ _ c0 c1 c2 _ 1 (9 + b3 mod 7)); [lia|cbn [Z.eqb
      Pos.eqb]; lia|]. mem_done idtac.
  - fb b3 Hb (wbits_of 2 (9 + b3 mod 7)). eapply (sd_j4 _ _ _ _ _ _ _ _ c0 c1 c2 _ 2 (9 + b3 mod 7)); [lia|cbn [Z.eqb
      Pos.eqb]; lia|]. mem_done idtac.
Qed.

(** the input ends before the format byte: the rest of the settings are those of zeros.  From 0x108 ([sd_e2]) and
    from 0x104 ([sd_e1]) *)
Lemma sd_e2 : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m c0 c1 junk,
  n <= 2 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; C4 c1; CB 20 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 (wz 0) 0 (window_of 0 0)))
    (st (wz (symaddr (Symbols.Plain.s_rt_settings_decode + 0x108))) t0 t1 t2 (wz C) (wz S) a2 a3 a4 a5 a6 a7 t3 t4 t5
        t6 m).
Proof.
  intros until junk. intros N2 (MU & WM & MI & CUR & SC). bounds.
  do 3 zstep. eapply sd_j3z; [f_equal; lia|reflexivity|lia|]. mem_done idtac.
Qed.

Lemma sd_e1 : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m c0 junk,
  n <= 1 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; CB 24 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 (wz 0) (wz 0) 0 (window_of 0 0)))
    (st (wz (symaddr (Symbols.Plain.s_rt_settings_decode + 0x104))) t0 t1 t2 (wz C) (wz S) a2 a3 a4 a5 a6 a7 t3 t4 t5
        t6 m).
Proof.
  intros until junk. intros N1 (MU & WM & MI & CUR & SC). bounds.
  zstep. eapply sd_e2; [lia|]. mem_done idtac.
Qed.

(** from 0x0a8, three bytes or more: format and window byte *)
Lemma sd_s3 : forall t0 t1 t2 a2 a4 a5 a6 a7 t3 t4 t5 t6 m c0 c1 junk,
  3 <= n ->
  sd_mem (p + 2) (n - 2) [C4 c0; C4 c1; CB 20 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6)
      (sd_fin c0 c1 (wz (bv_unsigned (bb 2) mod 3)) (bv_unsigned (bb 2) mod 3) (window_of (bv_unsigned (bb 2) mod 3)
          (bv_unsigned (bb 3)))))
    (st (wz (symaddr (Symbols.Plain.s_rt_settings_decode + 0xa8))) t0 t1 t2 (wz C) (wz S) a2 (wz n) a4 a5 a6 a7 t3 t4
        t5 t6 m).
Proof.
  intros until junk. intros N3 (MU & WM & MI & CUR & SC). bounds.
  pose proof (byte_rng (bb 2)) as Hb. pose proof (byte_rng (bb 3)) as Hb3.
  pose proof (sd_rd _ 2 MU ltac:(lia)) as RB.
  do 5 zstep. cbv beta. clear RB. revert Hb. generalize (bv_unsigned (bb 2)). intros b Hb.
  do 4 zstep. fb b Hb (b / 3). do 3 zstep. fb b Hb (b mod 3).
  pose proof (Z.mod_pos_bound b 3 ltac:(lia)) as Hf. revert Hf. generalize (b mod 3). intros fmt Hf.
  do 2 zstep. brkz.
  - rewrite (Zer 3) by lia. do 2 zstep. brkz.
    + assert (fmt = 0) by lia. subst fmt.
      eapply sd_j3z; [f_equal; lia|f_equal; lia|lia|]. mem_done idtac.
    + eapply sd_j3w; [f_equal; lia|f_equal; lia|lia|lia|]. mem_done idtac.
  - pose proof (sd_rd _ 3 MU ltac:(lia)) as RB. zstep. cbv beta. clear RB. do 5 zstep. brkz.
    + assert (fmt = 0) by lia. subst fmt.
      eapply sd_j3z; [f_equal; lia|f_equal; lia|lia|]. mem_done idtac.
    + zstep. eapply sd_j3w; [f_equal; lia|f_equal; lia|lia|lia|]. mem_done idtac.
Qed.

(** from 0x05c, two bytes or more: strategy *)
Lemma sd_s2 : forall t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m c0 junk,
  2 <= n ->
  sd_mem (p + 1) (n - 1) [C4 c0; CB 24 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6)
      (sd_fin c0 (wz (strategy_of (bv_unsigned (bb 1)))) (wz (bv_unsigned (bb 2) mod 3)) (bv_unsigned (bb 2) mod 3)
          (window_of (bv_unsigned (bb 2) mod 3) (bv_unsigned (bb 3)))))
    (st (wz (symaddr (Symbols.Plain.s_rt_settings_decode + 0x5c))) t0 t1 t2 (wz C) (wz S) (wz p) (wz n) a4 a5 a6 a7
        t3 t4 t5 t6 m).
Proof.
  intros until junk. intros N2 (MU & WM & MI & CUR & SC). bounds.
  pose proof (byte_rng (bb 1)) as Hb.
  pose proof (sd_rd _ 1 MU ltac:(lia)) as RB.
  zstep. cbv beta. clear RB. revert Hb. generalize (bv_unsigned (bb 1)). intros b Hb.
  do 5 zstep. fb b Hb (b / 5). zstep. fb b Hb (b - b / 5). do 2 zstep. fb b Hb (b mod 5). zstep. fb b Hb (b mod 5).
  do 3 zstep.
  pose proof (tbl_ro _ (b mod 5) MI (Z.mod_pos_bound b 5 ltac:(lia))) as TB.
  revert TB. generalize ((symaddr Symbols.Plain.s_strategy_of_s) + Z.shiftl (b mod 5) 2). intros Q TB.
  zstep. clear TB Q. rewrite U_run_init.ri_sx32_small by (pose proof (Z.mod_pos_bound b 5 ltac:(lia)); lia).
  do 5 zstep. brkz.
  - rewrite (Zer 2), (Zer 3) by lia. eapply sd_e2; [lia|]. mem_done idtac.
  - eapply sd_s3; [lia|]. mem_done idtac.
Qed.

(** the whole function *)
Lemma sd_all : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 junk,
  mem_inv psegs m0 -> rw_cells psegs m0 C [C8 (wz p); C8 (wz n)] -> rw_cells psegs m0 S [CB 28 junk] ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6)
      (sd_fin (wz (level_of (bv_unsigned (bb 0)))) (wz (strategy_of (bv_unsigned (bb 1)))) (wz (bv_unsigned (bb 2)
          mod 3))
         (bv_unsigned (bb 2) mod 3) (window_of (bv_unsigned (bb 2) mod 3) (bv_unsigned (bb 3)))))
    (st (wz (symaddr Symbols.Plain.s_rt_settings_decode)) t0 t1 t2 (wz C) (wz S) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m0).
Proof.
  intros until junk. intros MI CUR SC.
  pose proof (munch_refl [(C, C + 16); (S, S + 28)]%Z m0) as MU. pose proof (wmono_refl psegs m0) as WM.
  bounds.
  zstep. zstep. brkz.
  - (* no byte *)
    rewrite (Zer 0), (Zer 1), (Zer 2), (Zer 3) by lia. do 2 zstep.
    eapply sd_e1; [lia|]. mem_done idtac.
  - pose proof (byte_rng (bb 0)) as Hb.
    pose proof (sd_rd _ 0 MU ltac:(lia)) as RB. rewrite Z.add_0_r in RB.
    do 4 zstep. cbv beta. clear RB. revert Hb. generalize (bv_unsigned (bb 0)). intros b Hb.
    do 5 zstep. fb b Hb (b * 117 / 256). zstep. fb b Hb (b - b * 117 / 256). do 2 zstep.
    fb b Hb ((b - b * 117 / 256) / 2).
    zstep. zstep. fb b Hb (b / 11). do 3 zstep. fb b Hb (b mod 11). zstep. fb b Hb (b mod 11). zstep.
    fb b Hb (level_of b). do 2 zstep. brkz.
    + rewrite (Zer 1), (Zer 2), (Zer 3) by lia. eapply sd_e1; [lia|]. mem_done idtac.
    + eapply sd_s2; [lia|]. mem_done idtac.
Qed.
End SD.

(** the model's record from the six bytes *)
Lemma sd_fin_eq : forall bs : list byte, let bb := fun k => nth (Z.to_nat k) bs (Z_to_bv 8 0) in
  settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs))) =
  sd_fin bb (wz (level_of (bv_unsigned (bb 0)))) (wz (strategy_of (bv_unsigned (bb 1)))) (wz (bv_unsigned (bb 2) mod 3))
    (bv_unsigned (bb 2) mod 3) (window_of (bv_unsigned (bb 2) mod 3) (bv_unsigned (bb 3))).
Proof. intros bs. destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 bs]]]]]]; reflexivity. Qed.

Theorem rt_settings_decode_proof_h : rt_settings_decode_stmt.
Proof.
  unfold rt_settings_decode_stmt. intros until junk. intros -> -> CUR DAT LEN SC Hp Hp6 Hn D1 D2 D3 MI.
  rewrite sd_fin_eq.
  eapply evt_mono; [eapply (sd_all ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m C S p n
                              (fun k => nth (Z.to_nat k) bs (Z_to_bv 8 0))); try eassumption|].
  - intros k Hk. pose proof (sd_ro_nth m p bs (Z.to_nat k) DAT ltac:(lia)) as R. rewrite Z2Nat.id in R by lia. exact R.
  - intros k Hk. rewrite nth_overflow by lia. reflexivity.
  - intros ms' (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & E & SM). do 16 eexists.
  split; [exact E|exact SM].
Qed.
