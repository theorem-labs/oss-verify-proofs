(*        (E12, 2026-10-30): EXTRA after its head check (inflate + 0x1720): no header crc -> + 0x1754 (ex_nocrc); then
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
   have -= copy, length -= copy (stored at S + 92), a1 := flush, a3 := s0; length <> 0 leaves via + 0x2590
   (ex_post_leave); length = 0: length := 0, mode := NAME, into NAME's code at + 0x17a4 (ex_post_name). *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflA_Check1 InflGzHcrc2 InflGzExtM InflGzExt1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section ExtPost.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "EXP REG" GG end ] end
          | match goal with |- ?GG => idtac "EXP CLOSE LEFT" GG end ].

  (** no header crc: + 0x1720 straight to + 0x1754 *)
  Lemma ex_nocrc : forall s c r copy R M,
    hcrc_on s = false -> LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> 0 <= is_wrap s < 8 -> 0 < copy < 2 ^ 31 ->
    EXR v r copy R -> getr R 12 = zw (is_flags s mod 2 ^ 32) ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1714))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1748))) M s6u_rom)
      /\ EXR v r copy R1.
  Proof.
    intros s c r copy R M Hon HM RI Hwr Hc HL G12.
    destruct HL as (HF & G24 & G9 & G22 & G18 & G25 & G26). open_fixa HF.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (F0' : Z.land (is_flags s mod 2 ^ 32) 512 = 0) by (rewrite land_mod32_m by lia; exact F0).
      arm_symexP exr_pins ilEx 8%nat [true] (@nil (option expr)) [(12, EVar 46%nat)] [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32)] v r
        [copy; is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1714))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXN0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold EXR, LFIXa, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (F1' : Z.land (is_flags s mod 2 ^ 32) 512 <> 0) by (rewrite land_mod32_m by lia; exact F1).
      arm_symexP exr_pins ilEx 8%nat [false; true] [RVal (EVar 47%nat)] [(12, EVar 46%nat)] [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32); (47%nat, 8)] v r
        [copy; is_flags s mod 2 ^ 32; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1714))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXN1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold EXR, LFIXa, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** + 0x1754, length - copy <> 0: the leave *)
  Lemma ex_post_leave : forall s c r copy R M,
    0 < copy <= ir_have r -> copy < is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> EXR v r copy R ->
    exists R1 M1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1748))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M1 s6u_rom)
      /\ M1 = wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (is_length s - copy))
      /\ LREG_leave v (mkW s c (irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy))) R1.
  Proof.
    intros s c r copy R M Hc Hl HM HRC RI HL. pose proof (sz32_cases (is_length s) ltac:(lia)) as SZ.
    pose proof (sz32_cases (is_length s - copy) ltac:(lia)) as SZ2.
    destruct HL as (HF & G24 & G9 & G22 & G18 & G25 & G26). open_fixa HF.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. unfold mapped in *.
    pose proof (is6_length_h _ _ _ _ Msc) as C92.
    arm_symexP exr_pins ilS 20%nat [true; true; true; true] [RVal (EVar 46%nat); RVal (EVar 35%nat); RVal (EVar 47%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32); (47%nat, 2 ^ 64)] v r [copy; is_length s; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1748))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXPL LEFT" G end.
    match type of Hms with msteps _ _ (mkst _ _ ?Mx _) => exists R1, Mx end.
    split; [by_run Hms|]. split.
    { f_equal. rewrite <- (SymExec.Z_to_le_bytes_mod 4 (szwrap 32 (is_length s - copy))), <- (SymExec.Z_to_le_bytes_mod 4 (is_length s - copy)).
      f_equal. change (8 * Z.of_nat 4) with 32. apply szwrap32_mod. }
    set (r1 := irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy)).
    assert (E24 : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity. rewrite wrap32_id in E24 by lia.
    assert (E25 : ir_next r1 = ir_next r + copy) by reflexivity.
    assert (E9 : ir_put r1 = ir_put r) by reflexivity. assert (E22 : ir_hold r1 = ir_hold r) by reflexivity.
    assert (E18 : ir_bits r1 = ir_bits r) by reflexivity. assert (Er : ir_ret r1 = ir_ret r) by reflexivity.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. rewrite E24, E25, E9, E22, E18, Er.
    reg_close HR1 Hfr.
  Qed.

  (** + 0x1754, length - copy = 0: length := 0, mode := NAME, into NAME's code at + 0x17a4 with LFIX restored *)
  Lemma ex_post_name : forall s c r copy R M,
    0 < copy <= ir_have r -> is_length s = copy ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> EXR v r copy R ->
    exists R1 M1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1748))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1798))) M1 s6u_rom)
      /\ M1 = wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16186)
      /\ LFIX v R1 /\ LVARS v (mkW s c (irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy))) R1.
  Proof.
    intros s c r copy R M Hc Hl HM RI HL.
    assert (Z0 : szwrap 32 (is_length s - copy) mod 2 ^ 64 = 0) by (rewrite Hl, Z.sub_diag; reflexivity).
    destruct HL as (HF & G24 & G9 & G22 & G18 & G25 & G26). open_fixa HF.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6_length_h _ _ _ _ Msc) as C92.
    arm_symexP exr_pins ilS 20%nat [true; true; true; false] [RVal (EVar 46%nat); RVal (EVar 35%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32)] v r [copy; is_length s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1748))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXPN LEFT" G end.
    match type of Hms with msteps _ _ (mkst _ _ ?Mx _) => exists R1, Mx end.
    split; [by_run Hms|]. split.
    { rewrite Hl, Z.sub_diag. reflexivity. }
    set (r1 := irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy)).
    assert (E24 : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity. rewrite wrap32_id in E24 by lia.
    assert (E25 : ir_next r1 = ir_next r + copy) by reflexivity.
    assert (E9 : ir_put r1 = ir_put r) by reflexivity. assert (E22 : ir_hold r1 = ir_hold r) by reflexivity.
    assert (E18 : ir_bits r1 = ir_bits r) by reflexivity.
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. rewrite E24, E25, E9, E22, E18.
    reg_close HR1 Hfr.
  Qed.
End ExtPost.
End FXG.
