(*        (E12, 2026-10-30): EXLEN's NEEDBITS(16) (inflate + 0x454; FEXTRA set). Entry: bits >= 16 jumps to + 0x1470,
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
   else + 0x1410 copies s9 / s2 / s8 into a3 = a5 / a7 / a1 and runs the byte loop at + 0x1420; its exit + 0x1460 writes
   s9 / s8 back, reloads a1 := flush, a3 := s0, and goes on at + 0x1470. The flags word stays in a2 (EXLEN's tail reads
   FHCRC from it). OS's code also enters at + 0x1410 (with bits = 0), so the loop part starts there (exl_need0). *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflA_Check1 InflGzExt1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac symex_read_hook ::= p4c_hook.   (* P4c: the cells4 read branch (InflArmLib6) *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition ilXl : cfg := ilSx [(addr! (AddrU.f_inflate + 0x1414)); (addr! (AddrU.f_inflate + 0x1464))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section ExlLoop.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).

  (* at + 0x1420: a2 = the flags word, a1 = have, a3 = a5 = next pointer, a7 = bits; s8 / s9 / s2 keep the entry's *)
  Definition ELJS (fl h0 n0 b0 : Z) (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXa v R /\ getr R 12 = zw fl /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r)
    /\ getr R 11 = zw (ir_have r) /\ getr R 13 = zw (cv_I0 v + ir_next r) /\ getr R 15 = zw (cv_I0 v + ir_next r)
    /\ getr R 17 = zw (ir_bits r)
    /\ getr R 23 = zw h0 /\ getr R 26 = zw (cv_I0 v + n0) /\ getr R 19 = zw b0
    /\ ir_have r + ir_next r = h0 + n0 /\ ir_bits r = b0 + 8 * (ir_next r - n0) /\ 0 <= h0 < 2 ^ 31 /\ 0 <= b0 /\ 0 <= n0.
  (* at + 0x1470: LFIX again, a2 = the flags word, s8 / s9 = have / next (s2 is not written back: INITBITS follows) *)
  Definition ELJE (fl : Z) (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ getr R 12 = zw fl /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r)
    /\ getr R 23 = zw (ir_have r) /\ getr R 26 = zw (cv_I0 v + ir_next r).

  Ltac open_eljs HJ :=
    let X := fresh in pose proof HJ as X; unfold ELJS in X;
    destruct X as (HF & G12 & G9 & G22 & G11 & G13 & G15 & G17 & G24 & G25 & G18 & E1 & E2 & Hh0 & Hb0 & Hn00); open_fixa HF.

  Definition eljs_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (12, EVar 48%nat);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
     (11, EVar 36%nat); (13, EAdd (EVar 43%nat) (EVar 44%nat)); (15, EAdd (EVar 43%nat) (EVar 44%nat)); (17, EVar 41%nat);
     (23, EVar 45%nat); (26, EAdd (EVar 43%nat) (EVar 46%nat)); (19, EVar 47%nat)].

  Ltac lfixa_close Hfr HR :=
    unfold LFIXa, LFIX, INF_FRAME;
    repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- getr _ ?n = _ =>
      first [ rewrite (Hfr n eq_refl); assumption
            | let G := fresh "G" in symex_reg HR n as G; rewrite G; first [ reflexivity | assumption | apply zw_neg_mod | f_equal; lia ]
            | match goal with |- ?G => idtac "ELJ LFIX LEFT" G end ]
    end.

  Ltac elj_close HR Hfr c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00 :=
    let Q22 := fresh in
    symex_reg HR (25%bv : reg) as Q22;
    cbn [famA] in Q22; rewrite bmod_get in Q22 by exact Hby;
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q22;
      [| clear - Hby; lia | clear - Rbits Hb; lia
       | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia];
    unfold ELJS, ELJE, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- LFIXa _ _ => lfixa_close Hfr HR end
          | lazymatch goal with |- LFIX _ _ => lfixa_close Hfr HR end
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite Q22; f_equal; lia
          | clear - E1 E2 Hh0 Hb0 Hn00; lia
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR n as G; rewrite G; rewrite ?szwrap32_small by (clear - Hh Rnh Rnx0 CI0; lia);
              first [ reflexivity | assumption | f_equal; lia ] end
          | match goal with |- ?G => idtac "ELJ LEFT" G end ].

  Lemma exl_step_H : forall fl h0 n0 b0 s c r R M,
    0 <= fl < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> ELJS fl h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < 16 -> 0 < ir_have r -> 4 <= ir_next r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1414))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1414))) M s6u_rom)
               /\ ELJS fl h0 n0 b0 c (pull1 c r) R1.
  Proof.
    intros fl h0 n0 b0 s c r R M Hfl HM HJ RI CI Hb Hh HN4. open_eljs HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells4_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP eljs_pins ilXl 22%nat [true; true; true] (@nil (option expr)) (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64); (48%nat, 2 ^ 32)] v r [h0; n0; b0; fl] NoVals
      (famA c s) (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1414))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ELH LEFT" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb; lia).
    elj_close HR1 Hfr c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00.
  Qed.

  Lemma exl_step_E : forall fl h0 n0 b0 s c r R M,
    0 <= fl < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> ELJS fl h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 16 -> 16 <= ir_bits r + 8 -> 0 < ir_have r -> 4 <= ir_next r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1414))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom)
               /\ ELJE fl c (pull1 c r) R1.
  Proof.
    intros fl h0 n0 b0 s c r R M Hfl HM HJ RI CI Hb Hb8 Hh HN4. open_eljs HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells4_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP eljs_pins ilXl 22%nat [true; true; false] [RVal (EVar 35%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64); (48%nat, 2 ^ 32)] v r [h0; n0; b0; fl] NoVals
      (famA c s) (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1414))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ELE LEFT" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb; lia).
    elj_close HR1 Hfr c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00.
  Qed.

  (* no input left: + 0x2400 commits the entry's have / next / bits plus what the loop took, and leaves *)
  Lemma exl_dry : forall fl h0 n0 b0 s c r R M,
    0 <= fl < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> ELJS fl h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 16 -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1414))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
               /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros fl h0 n0 b0 s c r R M Hfl HM HRC HJ RI CI Hb Hh. open_eljs HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP eljs_pins ilXl 16%nat [false] [RVal (EVar 49%nat); RVal (EVar 35%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64); (48%nat, 2 ^ 32); (49%nat, 2 ^ 64)] v r
      [h0; n0; b0; fl; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1414))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ELD LEFT" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (27%bv : reg) as Q26. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (26%bv : reg) as Q25. symex_reg HR1 (23%bv : reg) as Q24.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | rewrite Q26; apply zw_neg_mod
            | rewrite Q24; f_equal; clear - Hh; lia
            | rewrite Q18; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - E1 E2 Hh Hh0; lia
            | rewrite Q25; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - E1 E2 Hh Hh0; lia
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption] end
            | match goal with |- ?G => idtac "ELD CLOSE LEFT" G end ].
  Qed.

  (* + 0x1410 .. + 0x1420: the loop registers from s9 / s2 / s8 *)
  Lemma exl_pre : forall s c r R M,
    LMEM v (mkW s c r) M -> LFIXa v R -> LVARS v (mkW s c r) R -> getr R 12 = zw (is_flags s mod 2 ^ 32) -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1404))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1414))) M s6u_rom)
               /\ ELJS (is_flags s mod 2 ^ 32) (ir_have r) (ir_next r) (ir_bits r) c r R1.
  Proof.
    intros s c r R M HM HF HV G12 RI.
    open_ictx C. open_lmem HM. open_fixa HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    arm_symexP [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (12, EVar 45%nat);
                (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
                (26, EAdd (EVar 43%nat) (EVar 44%nat))]
      ilXl 8%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1404))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ELP LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold ELJS. split; [lfixa_close Hfr HR1|].
    repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | lia
            | match goal with |- ?G => idtac "ELP CLOSE LEFT" G end ].
  Qed.
End ExlLoop.
End FXG.
