(*        (E12, 2026-10-30): EXTRA's code (inflate + 0x14b8) without the header crc. FEXTRA clear: length := 0, mode := NAME,
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
   into NAME's code at + 0x17a4 (ex_skip). FEXTRA set: s10 := copy = min(length, have) (`lw` length, `bltu`); copy = 0:
   length <> 0 leaves (+ 0x2590; ex_zleave), length = 0 goes to NAME (ex_zname); copy <> 0 (head NULL): to + 0x1720
   (ex_pre), FHCRC or wrap & 4 clear: straight to + 0x1754 (ex_nocrc); then have -= copy, length -= copy (stored),
   a1 := flush, a3 := s0, and length <> 0 leaves (ex_post_leave), length = 0 goes to NAME (ex_post_name). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflA_Check1 InflGzHcrc2 InflGzExtM.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Lemma land_mod32_m : forall a m, 0 <= m < 2 ^ 32 -> Z.land (a mod 2 ^ 32) m = Z.land a m.
Proof.
  intros a m Hm. rewrite <- (Z.land_ones a 32) by lia. rewrite <- Z.land_assoc, (Z.land_comm (Z.ones 32) m), Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** `lw` sign-extends the 32-bit length; its 64-bit value, as `bltu` / `bnez` see it *)
Lemma szwrap32_hi : forall L, 2 ^ 31 <= L < 2 ^ 32 -> szwrap 32 L = L - 2 ^ 32.
Proof.
  intros L H. unfold szwrap. replace (32 - 1) with 31 by lia.
  replace (L + 2 ^ 31) with ((L - 2 ^ 31) + 1 * 2 ^ 32) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.
Lemma sz32_cases : forall L, 0 <= L < 2 ^ 32 ->
  (szwrap 32 L mod 2 ^ 64 = L /\ L < 2 ^ 31) \/ (szwrap 32 L mod 2 ^ 64 = L - 2 ^ 32 + 2 ^ 64 /\ 2 ^ 31 <= L).
Proof.
  intros L H. destruct (Z.ltb_spec L (2 ^ 31)) as [Lo | Hi].
  - left. rewrite szwrap32_small by lia. rewrite Z.mod_small by lia. lia.
  - right. rewrite szwrap32_hi by lia. split; [|lia].
    rewrite <- (Z.mod_add (L - 2 ^ 32) 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Definition ilEx : cfg := ilSx [(addr! (AddrU.f_inflate + 0x1714)); (addr! (AddrU.f_inflate + 0x1748))] [].

Section ExtW.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).

  (** the registers at + 0x1720 / + 0x1754 (after the head check), s10 = copy *)
  Definition EXR (r : iregs) (copy : Z) (R : bvmap 5 word) : Prop :=
    LFIXa v R
    /\ getr R 23 = zw (ir_have r) /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r) /\ getr R 27 = zw copy.
  Definition exr_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209);
     (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
     (26, EAdd (EVar 43%nat) (EVar 44%nat)); (27, EVar 45%nat)].

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "EX REG" GG end ] end
          | match goal with |- ?GG => idtac "EX CLOSE LEFT" GG end ].

  (** FEXTRA clear: + 0x14b8 .. + 0x1794 .. + 0x17a4 (length := 0, mode := NAME) *)
  Lemma ex_skip : forall s c r R M,
    Z.land (is_flags s) 1024 = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1798)))
           (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16186)) s6u_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M Hf HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 = 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symex ilS 12%nat [false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXS LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** FEXTRA set, have = 0, length <> 0: the leave (+ 0x2590) *)
  Lemma ex_zleave : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 -> ir_have r = 0 -> is_length s <> 0 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
      /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros s c r R M Hf Hh Hl Hlr HM HRC HF HV RI. pose proof (sz32_cases _ Hlr) as SZ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24. pose proof (is6_length_h _ _ _ _ Msc) as C92.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symex ilS 16%nat [true; false; true; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 64)] v r [is_flags s mod 2 ^ 32; is_length s; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXZL LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** FEXTRA set, length = 0: + 0x14b8 .. + 0x1794 .. + 0x17a4 (length := 0, mode := NAME) *)
  Lemma ex_zname : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 -> is_length s = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1798)))
           (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16186)) s6u_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M Hf Hl HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24. pose proof (is6_length_h _ _ _ _ Msc) as C92. rewrite Hl in C92.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    destruct (Z.eq_dec (ir_have r) 0) as [H0 | H1].
    - arm_symex ilS 16%nat [true; false; true; false] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXZN0 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
    - arm_symex ilS 16%nat [true; true; true; false] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXZN1 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** FEXTRA set, copy <> 0: + 0x14b8 .. + 0x1720 (head NULL), s10 = copy, a2 = the flags word *)
  Lemma ex_pre : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v = 0 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1714))) M s6u_rom)
      /\ EXR r (ex_copy s r) R1 /\ getr R1 12 = zw (is_flags s mod 2 ^ 32).
  Proof.
    intros s c r R M Hf Hc Hhd Hlr HM HF HV RI. pose proof (sz32_cases _ Hlr) as SZ.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24. pose proof (is6_length_h _ _ _ _ Msc) as C92.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    unfold ex_copy in *.
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [LT | GE].
    - (* copy = have: `bltu length, have` not taken *)
      arm_symex ilEx 16%nat [true; false; false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32; is_length s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXP0 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold EXR, LFIXa, INF_FRAME. reg_close HR1 Hfr.
    - destruct (Z.eq_dec (is_length s) (ir_have r)) as [EQ | NE].
      + (* copy = length = have: not taken *)
        arm_symex ilEx 16%nat [true; false; false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0)] (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32; is_length s] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
        all: try arm_side.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXP1 LEFT" G end.
        exists R1. split; [by_run Hms|].
        unfold EXR, LFIXa, INF_FRAME. reg_close HR1 Hfr.
      + (* copy = length < have: taken *)
        arm_symex ilEx 16%nat [true; true; false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0)] (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32; is_length s] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
        all: try arm_side.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXP2 LEFT" G end.
        exists R1. split; [by_run Hms|].
        unfold EXR, LFIXa, INF_FRAME. reg_close HR1 Hfr.
  Qed.
End ExtW.
End FXG.
