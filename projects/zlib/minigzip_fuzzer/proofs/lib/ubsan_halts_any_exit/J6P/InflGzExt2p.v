(*         (P2-C, 2026-10-30): the P twin of J6U/InflGzExt2.v (      , E12). EXTRA after its head check on the dsl plain
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   image (inflate + 0x1114): no header crc -> + 0x1158 (ex_nocrc); then next += copy, have -= copy, length -= copy
   (stored at S + 92); length <> 0 leaves via + 0x1174 -> + 0x1b70 (ex_post_leave); length = 0: length := 0,
   mode := NAME, into NAME's code at + 0x1184 (ex_post_name). LFIX holds throughout. *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflGzCom1p InflGzExtMp InflGzExt1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section ExtPost.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "EXP REG" GG end ] end
          | match goal with |- ?GG => idtac "EXP CLOSE LEFT" GG end ].

  (** no header crc: + 0x1114 straight to + 0x1158 *)
  Lemma ex_nocrc : forall s c r copy R M,
    hcrc_on s = false -> LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> 0 <= is_wrap s < 8 -> 0 < copy < 2 ^ 31 ->
    EXR v r copy R -> getr R 12 = zw (is_flags s mod 2 ^ 32) ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom)
      /\ EXR v r copy R1.
  Proof.
    intros s c r copy R M Hon HM RI Hwr Hc HL G12.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G27). open_fix HF.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (F0' : Z.land (is_flags s mod 2 ^ 32) 512 = 0) by (rewrite land_mod32_m by lia; exact F0).
      arm_symexP (exr_pins) ilEx 8%nat [true] (@nil (option expr)) [(12, EVar 46%nat)] [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32)] v r
        [copy; is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXN0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold EXR, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (F1' : Z.land (is_flags s mod 2 ^ 32) 512 <> 0) by (rewrite land_mod32_m by lia; exact F1).
      arm_symexP (exr_pins) ilEx 8%nat [false; true] [RVal (EVar 47%nat)] [(12, EVar 46%nat)] [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32); (47%nat, 8)] v r
        [copy; is_flags s mod 2 ^ 32; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXN1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold EXR, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** + 0x1158, length - copy <> 0: the leave *)
  Lemma ex_post_leave : forall s c r copy R M,
    0 < copy <= ir_have r -> copy < is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> EXR v r copy R ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M1 s6p_rom)
      /\ M1 = wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (is_length s - copy))
      /\ LREG_leave v (mkW s c (irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy))) R1.
  Proof.
    intros s c r copy R M Hc Hl HM HRC RI HL. pose proof (sz32_cases (is_length s) ltac:(lia)) as SZ.
    pose proof (sz32_cases (is_length s - copy) ltac:(lia)) as SZ2.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G27). open_fix HF.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. unfold mapped in *.
    pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    arm_symexP (exr_pins) ilS 12%nat [true] [RVal (EVar 46%nat); RVal (EVar 47%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32); (47%nat, 2 ^ 64)] v r [copy; is_length s; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXPL LEFT" G end.
    match type of Hms with msteps _ _ (mkst _ _ ?Mx _) => exists R1, Mx end.
    split; [by_run Hms|]. split.
    { f_equal. rewrite <- (SymExec.Z_to_le_bytes_mod 4 (szwrap 32 (is_length s - copy))), <- (SymExec.Z_to_le_bytes_mod 4 (is_length s - copy)).
      f_equal. change (8 * Z.of_nat 4) with 32. apply szwrap32_mod. }
    set (r1 := irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy)).
    assert (E9 : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity. rewrite wrap32_id in E9 by lia.
    assert (E26 : ir_next r1 = ir_next r + copy) by reflexivity.
    assert (E18 : ir_put r1 = ir_put r) by reflexivity. assert (E1 : ir_left r1 = ir_left r) by reflexivity.
    assert (E22 : ir_hold r1 = ir_hold r) by reflexivity.
    assert (E23 : ir_bits r1 = ir_bits r) by reflexivity. assert (Er : ir_ret r1 = ir_ret r) by reflexivity.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. rewrite E9, E26, E18, E1, E22, E23, Er.
    reg_close HR1 Hfr.
  Qed.

  (** + 0x1158, length - copy = 0: length := 0, mode := NAME, into NAME's code at + 0x1184 *)
  Lemma ex_post_name : forall s c r copy R M,
    0 < copy <= ir_have r -> is_length s = copy ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> EXR v r copy R ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M1 s6p_rom)
      /\ M1 = wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16186)
      /\ LFIX v R1 /\ LVARS v (mkW s c (irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy))) R1.
  Proof.
    intros s c r copy R M Hc Hl HM RI HL.
    assert (Z0 : szwrap 32 (is_length s - copy) mod 2 ^ 64 = 0) by (rewrite Hl, Z.sub_diag; reflexivity).
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G27). open_fix HF.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    arm_symexP (exr_pins) ilS 12%nat [false] [RVal (EVar 46%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32)] v r [copy; is_length s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXPN LEFT" G end.
    match type of Hms with msteps _ _ (mkst _ _ ?Mx _) => exists R1, Mx end.
    split; [by_run Hms|]. split.
    { rewrite Hl, Z.sub_diag. reflexivity. }
    set (r1 := irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy)).
    assert (E9 : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity. rewrite wrap32_id in E9 by lia.
    assert (E26 : ir_next r1 = ir_next r + copy) by reflexivity.
    assert (E18 : ir_put r1 = ir_put r) by reflexivity. assert (E1 : ir_left r1 = ir_left r) by reflexivity.
    assert (E22 : ir_hold r1 = ir_hold r) by reflexivity.
    assert (E23 : ir_bits r1 = ir_bits r) by reflexivity.
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. rewrite E9, E26, E18, E1, E22, E23.
    reg_close HR1 Hfr.
  Qed.
End ExtPost.
End FXG.
