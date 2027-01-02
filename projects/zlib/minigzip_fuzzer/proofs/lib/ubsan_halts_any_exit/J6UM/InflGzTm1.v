(*        (E12, 2026-10-30): TIME's NEEDBITS(32) (inflate + 0x354). Entry: s3 := s8, s10 := s9 (the entry's have and
   next pointer), bits >= 32 jumps to + 0x1234, else + 0x11e0 copies s10 / s2 / s10 into a2 / a6 / a5 and runs the byte
   loop at + 0x11ec, which writes s9 / s8 / s6 back on every byte (bits stays in a6; INITBITS follows) and reloads
   a1 := flush, a3 := s0 on every byte; its exit falls into + 0x1234 with LFIX. FLAGS's code also enters at + 0x11e0
   (with bits = 0, s8 = s3 = have and s10 = the next pointer, s9 stale): s9 is not part of the loop invariant (the loop
   only writes it), so the loop part starts there (tm_need0). *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflA_Check1 InflGzExt1 InflGzOs1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac symex_read_hook ::= p4c_hook.   (* P4c: the cells4 read branch (InflArmLib6) *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition ilTm : cfg := ilSx [(addr! (AddrU.f_inflate + 0x11e0)); (addr! (AddrU.f_inflate + 0x1228))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section TmLoop.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* at + 0x11e0: LFIX, s8 / s6 / s1 / s2 current, s10 = the next pointer, s3 = have (s9 is not used) *)
  Definition TLJ0 (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 23 = zw (ir_have r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 27 = zw (cv_I0 v + ir_next r) /\ getr R 20 = zw (ir_have r).
  (* at + 0x11ec: LFIX, s8 / s6 / s1 current, a2 = a5 = the next pointer, a6 = bits; s3 / s10 / s2 keep the entry's
     have / next pointer / bits *)
  Definition TLJS (h0 n0 b0 : Z) (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r)
    /\ getr R 23 = zw (ir_have r) /\ getr R 12 = zw (cv_I0 v + ir_next r) /\ getr R 15 = zw (cv_I0 v + ir_next r)
    /\ getr R 16 = zw (ir_bits r)
    /\ getr R 20 = zw h0 /\ getr R 27 = zw (cv_I0 v + n0) /\ getr R 19 = zw b0
    /\ ir_have r + ir_next r = h0 + n0 /\ ir_bits r = b0 + 8 * (ir_next r - n0) /\ 0 <= h0 < 2 ^ 31 /\ 0 <= b0 /\ 0 <= n0.

  Ltac open_tljs HJ :=
    let X := fresh in pose proof HJ as X; unfold TLJS in X;
    destruct X as (HF & G9 & G22 & G24 & G12 & G15 & G16 & G19 & G26 & G18 & E1 & E2 & Hh0 & Hb0 & Hn00); open_fix HF.

  Definition tljs_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (11, EVar 35%nat); (1, ELit 16209);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (23, EVar 36%nat);
     (12, EAdd (EVar 43%nat) (EVar 44%nat)); (15, EAdd (EVar 43%nat) (EVar 44%nat)); (16, EVar 41%nat);
     (20, EVar 45%nat); (27, EAdd (EVar 43%nat) (EVar 46%nat)); (19, EVar 47%nat)].

  Ltac tlj_close HR Hfr c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00 :=
    let Q22 := fresh in
    symex_reg HR (25%bv : reg) as Q22;
    cbn [famA] in Q22; rewrite bmod_get in Q22 by exact Hby;
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q22;
      [| clear - Hby; lia | clear - Rbits Hb; lia
       | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia];
    unfold TLJS, OLJE, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite Q22; f_equal; lia
          | clear - E1 E2 Hh0 Hb0 Hn00; lia
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR n as G; rewrite G; rewrite ?szwrap32_small by (clear - Hh Rnh Rnx0 CI0; lia);
              first [ reflexivity | assumption | apply zw_neg_mod | f_equal; lia ] end
          | match goal with |- ?G => idtac "TLJ LEFT" G end ].

  Ltac lfix_close Hfr HR :=
    unfold LFIX, INF_FRAME;
    repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- getr _ ?n = _ =>
      first [ rewrite (Hfr n eq_refl); assumption
            | let G := fresh "G" in symex_reg HR n as G; rewrite G; first [ reflexivity | assumption | apply zw_neg_mod | f_equal; lia ]
            | match goal with |- ?G => idtac "TLJ LFIX LEFT" G end ]
    end.

  Lemma tm_step_H : forall h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> TLJS h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < 32 -> 0 < ir_have r -> 4 <= ir_next r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11e0))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11e0))) M s6u_rom)
               /\ TLJS h0 n0 b0 c (pull1 c r) R1.
  Proof.
    intros h0 n0 b0 s c r R M HM HJ RI CI Hb Hh HN4. open_tljs HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells4_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP tljs_pins ilTm 22%nat [true; true; true] [RVal (EVar 35%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64)] v r [h0; n0; b0] NoVals
      (famA c s) (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11e0))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMH LEFT" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb; lia).
    split; [lfix_close Hfr HR1|].
    tlj_close HR1 Hfr c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00.
  Qed.

  Lemma tm_step_E : forall h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> TLJS h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 32 -> 32 <= ir_bits r + 8 -> 0 < ir_have r -> 4 <= ir_next r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11e0))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1228))) M s6u_rom)
               /\ OLJE v c (pull1 c r) R1.
  Proof.
    intros h0 n0 b0 s c r R M HM HJ RI CI Hb Hb8 Hh HN4. open_tljs HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells4_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP tljs_pins ilTm 22%nat [true; true; false] [RVal (EVar 35%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64)] v r [h0; n0; b0] NoVals
      (famA c s) (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11e0))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TME LEFT" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb; lia).
    split; [lfix_close Hfr HR1|].
    tlj_close HR1 Hfr c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00.
  Qed.

  (* no input left: + 0x2490 commits the entry's next / bits plus what the loop took, and leaves *)
  Lemma tm_dry : forall h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> TLJS h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 32 -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11e0))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
               /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros h0 n0 b0 s c r R M HM HRC HJ RI CI Hb Hh. open_tljs HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP tljs_pins ilTm 16%nat [false] [RVal (EVar 48%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64)] v r
      [h0; n0; b0; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11e0))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMD LEFT" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (27%bv : reg) as Q26. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (26%bv : reg) as Q25.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | rewrite Q26; apply zw_neg_mod
            | rewrite Q18; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - E1 E2 Hh Hh0; lia
            | rewrite Q25; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - E1 E2 Hh Hh0; lia
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption] end
            | match goal with |- ?G => idtac "TMD CLOSE LEFT" G end ].
  Qed.

  (* + 0x11e0 .. + 0x11ec: the loop registers *)
  Lemma tm_pre : forall s c r R M,
    LMEM v (mkW s c r) M -> TLJ0 c r R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11d4))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11e0))) M s6u_rom)
               /\ TLJS (ir_have r) (ir_next r) (ir_bits r) c r R1.
  Proof.
    intros s c r R M HM HJ RI.
    destruct HJ as (HF & G9 & G22 & G24 & G18 & G26 & G19).
    open_ictx C. open_lmem HM. open_fix HF. open_rinv RI. unfold mapped in *.
    arm_symexP [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (11, EVar 35%nat); (1, ELit 16209);
                (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (23, EVar 36%nat); (19, EVar 41%nat);
                (27, EAdd (EVar 43%nat) (EVar 44%nat)); (20, EVar 36%nat)]
      ilTm 6%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11d4))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMP LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold TLJS. split; [lfix_close Hfr HR1|].
    repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | lia
            | match goal with |- ?G => idtac "TMP CLOSE LEFT" G end ].
  Qed.
End TmLoop.
End FXG.
