(*         (P2-C, 2026-10-30): the P twin of J6U/InflGzCom2.v (      , E12). COMMENT after its byte loop on the dsl plain
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   image (inflate + 0x12f0). Without the header crc (FHCRC clear or wrap & 4 clear) straight to + 0x1338 (cmx_nocrc);
   then a nonzero last byte leaves (+ 0x1b68: have -= copy, next := s0, the leave tail at + 0x1b70; cmx_leave), a zero
   one reloads 16209 into s3 from 72(sp), sets mode := HCRC and falls into HCRC's code at + 0x1350 with the whole LFIX
   (cmx_hcrc). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflGzCom1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition ilCx : cfg := ilSx [(addr! (AddrP.f_inflate + 0x1330))] [].

(* the registers after the loop: CMLx's without a2 and s10 (dead here: both exits set s10 := s0, and the crc path
   keeps left in s10 across the call), plus s3 = the last byte *)
Definition cmx_pins : list (Z * expr) :=
  [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (11, EVar 35%nat); (22, EAdd (EVar 33%nat) (ELit 168));
   (31, ELit (-16180)); (29, ELit 30); (25, ELit AddrP.a_inflate_1);
   (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (1, EVar 39%nat); (23, EVar 40%nat); (24, EVar 41%nat);
   (9, EAdd (EVar 43%nat) (EVar 45%nat)); (26, EVar 46%nat); (20, EVar 47%nat)].

Section ComExit.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixc HF :=
    let X := fresh in pose proof HF as X; unfold LFIXc, INF_FRAME in X;
    destruct X as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G3 & G4).

  Definition CMX (r : iregs) (copy len : Z) (R : bvmap 5 word) : Prop :=
    LFIXc v R
    /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 1 = zw (ir_left r)
    /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r)
    /\ getr R 9 = zw (cv_I0 v + (ir_next r + copy)) /\ getr R 26 = zw copy /\ getr R 20 = zw len.

  (** the flags' second byte, read by `lbu 25(s9)` *)
  Lemma cm_flags_b1 : forall s M, cell DPImg.psegs M (cv_S v + 28) 4 (is_flags s) ->
    cell DPImg.psegs M (cv_S v + 29) 1 ((is_flags s / 256) mod 256).
  Proof.
    intros s M C24. replace (cv_S v + 29) with (cv_S v + 28 + 1) by lia.
    apply (cell_mod DPImg.psegs M _ 1 (is_flags s / 256)); [exact (cell_b1_4 _ _ _ C24)|].
    change (2 ^ (8 * Z.of_nat 1)) with 256. apply Z.mod_mod. lia.
  Qed.

  Ltac cmx_close Hfr :=
    unfold CMX, LFIXc, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | match goal with |- ?GG => idtac "CMX CLOSE LEFT" GG end ].

  (** no header crc: + 0x12f0 straight to + 0x1338 *)
  Lemma cmx_nocrc : forall s c r copy len R M,
    hcrc_on s = false -> 0 < copy <= ir_have r -> 0 <= len < 256 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> 0 <= is_wrap s < 8 ->
    CMLx v r copy R -> getr R 20 = zw len ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x12e8))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1330))) M s6p_rom)
      /\ CMX r copy len R1.
  Proof.
    intros s c r copy len R M Hon Hc Hl HM RI Hwr HL H19.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G12 & G8 & G27). open_fixc HF.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (cm_flags_b1 s M (is6p_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 = 0) by (apply (proj2 (flagb1_bit (is_flags s) 1 ltac:(lia))); exact F0).
      remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
      arm_symexP cmx_pins ilCx 10%nat [true] [RVal (EVar 48%nat)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 256); (48%nat, 256)] v r
        [ir_next r + copy; copy; len; fb] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x12e8))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CMX0 LEFT" G end.
      exists R1. split; [by_run Hms|]. cmx_close Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0).
      { intros E. apply F1. apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))). exact E. }
      remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
      arm_symexP cmx_pins ilCx 10%nat [false; true] [RVal (EVar 48%nat); RVal (EVar 49%nat)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 256); (48%nat, 256); (49%nat, 8)] v r
        [ir_next r + copy; copy; len; fb; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x12e8))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CMX1 LEFT" G end.
      exists R1. split; [by_run Hms|]. cmx_close Hfr.
  Qed.

  (** the last byte is not 0 (the comment goes on in the next call): leave with have -= copy, next += copy *)
  Lemma cmx_leave : forall s c r copy len R M,
    0 < copy <= ir_have r -> 0 < len < 256 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CMX r copy len R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1330))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
      /\ LREG_leave v (mkW s c (irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy))) R1.
  Proof.
    intros s c r copy len R M Hc Hl HM HRC RI HL.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G8 & G27 & G19). open_fixc HF.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. unfold mapped in *.
    arm_symexP cmx_pins ilCx 10%nat [true] [RVal (EVar 48%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 256); (48%nat, 2 ^ 64)] v r
      [ir_next r + copy; copy; len; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1330))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CMXL LEFT" G end.
    exists R1. split; [by_run Hms|].
    set (r1 := irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy)).
    assert (E9 : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity. rewrite wrap32_id in E9 by lia.
    assert (E26 : ir_next r1 = ir_next r + copy) by reflexivity.
    assert (E18 : ir_put r1 = ir_put r) by reflexivity. assert (E1 : ir_left r1 = ir_left r) by reflexivity.
    assert (E22 : ir_hold r1 = ir_hold r) by reflexivity.
    assert (E23 : ir_bits r1 = ir_bits r) by reflexivity. assert (Er : ir_ret r1 = ir_ret r) by reflexivity.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. rewrite E9, E26, E18, E1, E22, E23, Er.
    repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ =>
                let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
                first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "CMXL REG" GG end ] end
            | match goal with |- ?GG => idtac "CMXL CLOSE LEFT" GG end ].
  Qed.

  (** the last byte is 0: have -= copy, s3 := 16209 (72(sp)), mode := HCRC, s10 := s0, into HCRC's code *)
  Lemma cmx_hcrc : forall s c r copy R M,
    0 < copy <= ir_have r ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CMX r copy 0 R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1330))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1348))) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c (irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy))) R1.
  Proof.
    intros s c r copy R M Hc HM RI HL.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G8 & G27 & G19). open_fixc HF.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP cmx_pins ilCx 10%nat [false] [RVal (ELit 16209)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 256)] v r
      [ir_next r + copy; copy; 0] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1330))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CMXH LEFT" G end.
    exists R1. split; [by_run Hms|].
    set (r1 := irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy)).
    assert (E9 : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity. rewrite wrap32_id in E9 by lia.
    assert (E26 : ir_next r1 = ir_next r + copy) by reflexivity.
    assert (E18 : ir_put r1 = ir_put r) by reflexivity. assert (E1 : ir_left r1 = ir_left r) by reflexivity.
    assert (E22 : ir_hold r1 = ir_hold r) by reflexivity.
    assert (E23 : ir_bits r1 = ir_bits r) by reflexivity.
    unfold LVARS, LFIX, INF_FRAME; cbn [w_r]. rewrite E9, E26, E18, E1, E22, E23.
    repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ =>
                let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
                first [ reflexivity | f_equal; lia | match goal with |- ?GG => idtac "CMXH REG" GG end ] end
            | match goal with |- ?GG => idtac "CMXH CLOSE LEFT" GG end ].
  Qed.
End ComExit.
End FXG.
