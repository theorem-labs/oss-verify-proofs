(*        (E12, 2026-10-30): TIME's code around its NEEDBITS(32) loop (InflGzTm1) and after it:
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
   + 0x354 (s3 := s8, s10 := s9; bits >= 32: `j + 0x1234`, else + 0x11e0); the loop from + 0x11e0 (tm_need0, FLAGS's code
   enters there too); + 0x1234 head NULL, FHCRC / wrap & 4 tests, then either straight to + 0x12dc (tm_tail_off) or hold's
   four bytes at sp + 148 .. 151 and `jal crc32` (tm_tc_call; the call itself is InflGzCrcB.gz_crc_call), back at
   + 0x12c4: ra := 16209, check := the result, a1 := flush, a3 := s0 (tm_tc_post); + 0x12dc INITBITS, mode := OS, into OS's
   loop at + 0x12ec (tm_init). *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflA_Check1 InflGzHcrc2 InflGzExt1 InflGzCom1 InflGzCom2 InflGzCrcB InflGzOs1 InflGzOs2 InflGzTm1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section TmTail.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_olje HJ :=
    let X := fresh in pose proof HJ as X; unfold OLJE in X;
    destruct X as (HF & G9 & G22 & G24 & G25); open_fix HF.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "TM REG" GG end ] end
          | lia
          | match goal with |- ?GG => idtac "TM CLOSE LEFT" GG end ].

  (** bits >= 32: + 0x354 .. `j + 0x1234` *)
  Lemma tm_hi : forall s c r R M, 32 <= ir_bits r ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x354))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1228))) M s6u_rom)
               /\ OLJE v c r R1.
  Proof.
    intros s c r R M Hb HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    arm_symex ilTm 8%nat [false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x354))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMHI LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** bits < 32: + 0x354 .. + 0x11e0 *)
  Lemma tm_lo : forall s c r R M, ir_bits r < 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x354))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11d4))) M s6u_rom)
               /\ TLJ0 v c r R1.
  Proof.
    intros s c r R M Hb HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    arm_symex (ilSx [(addr! (AddrU.f_inflate + 0x11d4))] []) 8%nat [true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x354))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMLO LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold TLJ0, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** NEEDBITS(32) from + 0x11e0 (bits < 32): the loop *)
  Lemma tm_need0 : forall s c r R M,
    ir_bits r < 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> TLJ0 v c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    match NEEDBITS 32 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11d4))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1228))) M s6u_rom)
        /\ OLJE v c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 32 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11d4))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end.
  Proof.
    intros s c r R M Hb HM HRC HJ RI CI HN4.
    pose proof RI as RI'. open_rinv RI'.
    destruct (tm_pre v C s c r R M HM HJ RI) as (R1 & Hms1 & HJS1).
    pose proof (need_loop v 32 (addr! (AddrU.f_inflate + 0x11e0)) (addr! (AddrU.f_inflate + 0x1228))
                  (TLJS v (ir_have r) (ir_next r) (ir_bits r)) (OLJE v) C ltac:(lia)
                  (fun s0 c0 r0 R0 M0 => tm_step_H v C _ _ _ s0 c0 r0 R0 M0) (fun s0 c0 r0 R0 M0 => tm_step_E v C _ _ _ s0 c0 r0 R0 M0)
                  (fun s0 c0 r0 R0 M0 => tm_dry v C _ _ _ s0 c0 r0 R0 M0)
                  8%nat s c r R1 M HM HRC HJS1 RI CI Hb ltac:(cbn; clear - Hb Rbits; lia) HN4) as NL.
    change (NEEDBITS_k 8 32) with (NEEDBITS 32) in NL.
    destruct (NEEDBITS 32 (mkW s c r)) as [[] w1 | w1 | rc w1]; [| | exact NL].
    - destruct NL as (r1 & R2 & E & Hms2 & HJE2 & RI1 & S5 & Hb1 & _). exists r1, R2.
      split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HJE2|]. split; [exact RI1|]. split; [exact S5 | clear - Hb1; lia].
    - destruct NL as (r1 & R2 & E & Hms2 & HL & RI1 & S5 & _). exists r1, R2.
      split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL|]. split; [exact RI1 | exact S5].
  Qed.

  (** NEEDBITS(32) from TIME's entry *)
  Lemma tm_need : forall s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    match NEEDBITS 32 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x354))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1228))) M s6u_rom)
        /\ OLJE v c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 32 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x354))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end.
  Proof.
    intros s c r R M HM HRC HF HV RI CI HN4.
    destruct (Z.leb_spec 32 (ir_bits r)) as [GE|LT].
    - destruct (tm_hi s c r R M GE HM HF HV RI) as (R1 & Hms1 & HJE1).
      unfold NEEDBITS. rewrite NEEDBITS_k_done by (cbn; exact GE).
      exists r, R1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HJE1|]. split; [exact RI|]. split; [apply same5_refl | exact GE].
    - destruct (tm_lo s c r R M LT HM HF HV RI) as (R1 & Hms1 & HJ1).
      pose proof (tm_need0 s c r R1 M LT HM HRC HJ1 RI CI HN4) as NL.
      destruct (NEEDBITS 32 (mkW s c r)) as [[] w1 | w1 | rc w1]; [| | exact NL].
      + destruct NL as (r1 & R2 & E & Hms2 & HJE2 & RI1 & S5 & Hb1). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HJE2|]. split; [exact RI1|]. split; [exact S5 | exact Hb1].
      + destruct NL as (r1 & R2 & E & Hms2 & HL & RI1 & S5). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL|]. split; [exact RI1 | exact S5].
  Qed.

  (** the header crc off: + 0x1234 .. + 0x12dc *)
  Lemma tm_tail_off : forall s c r R M,
    hcrc_on s = false -> cv_hd v = 0 -> 0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1228))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x12d0))) M s6u_rom)
               /\ OLJE v c r R1.
  Proof.
    intros s c r R M Hon Hhd Hwr HM RI HJ. open_olje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (cm_flags_b1 v s M (is6_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 = 0) by (apply (proj2 (flagb1_bit (is_flags s) 1 ltac:(lia))); exact F0).
      remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
      arm_symexP olje_pins (ilSx [(addr! (AddrU.f_inflate + 0x12d0))] []) 10%nat [true; true] [RVal (ELit 0); RVal (EVar 45%nat)] (@nil (Z * expr))
        [(45%nat, 256)] v r [fb] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1228))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMTO0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0).
      { intros E. apply F1. apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))). exact E. }
      remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
      arm_symexP olje_pins (ilSx [(addr! (AddrU.f_inflate + 0x12d0))] []) 12%nat [true; false; true] [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat)]
        (@nil (Z * expr)) [(45%nat, 256); (46%nat, 8)] v r [fb; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1228))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMTO1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** the header crc on: + 0x1234 .. `jal crc32` with hold's four bytes at sp + 148 .. 151 *)
  Lemma tm_tc_call : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1228))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 AddrU.f_crc32)
           (wbytes (wbytes (wbytes (wbytes M (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 (ir_hold r)))
              (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)))
              (zw (cv_sp v - 256 + 150)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 16)))
              (zw (cv_sp v - 256 + 151)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 24))) s6u_rom)
      /\ CCALL v (addr! (AddrU.f_inflate + 0x12b8)) (is_check s) 4 R1 /\ OCALL v r R1.
  Proof.
    intros s c r R M Hon Hhd Hwr Hck HM RI HJ. open_olje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6_check_h _ _ _ _ Msc) as C32.
    pose proof (cm_flags_b1 v s M (is6_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0).
    { intros E. apply F1. apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))). exact E. }
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symexP olje_pins ilS 28%nat [true; false; false; true; true; true] [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
      (@nil (Z * expr)) [(45%nat, 256); (46%nat, 8); (47%nat, 2 ^ 64)] v r [fb; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1228))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMTC LEFT" G end.
    exists R1. split; [by_run Hms1|].
    unfold CCALL, OCALL. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | match goal with |- ?GG => idtac "TMTC CLOSE LEFT" GG end ].
  Qed.

  (** back at + 0x12c4: ra := 16209, check := the result, a1 := flush, a3 := s0 .. + 0x12dc *)
  Lemma tm_tc_post : forall s c r R2 mem3 A,
    LMEM v (mkW s c r) mem3 -> RINV (cv_NI v) (cv_NO v) r -> 0 <= A < 2 ^ 32 ->
    getr R2 10 = zw A -> getr R2 2 = zw (cv_sp v - 256) -> OCALL v r R2 ->
    exists R3,
      msteps s6u_segs (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x12b8))) mem3 s6u_rom)
        (mkst R3 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x12d0))) (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) s6u_rom)
      /\ OLJE v c r R3.
  Proof.
    intros s c r R2 mem3 A HM3 RI HA B10 B2 HO.
    destruct HO as (P27 & P8 & P3 & P4 & P9 & P22 & P24 & P25).
    open_ictx C. pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (10, EVar 45%nat);
                (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat))]
      (ilSx [(addr! (AddrU.f_inflate + 0x12d0))] []) 10%nat (@nil bool) [RVal (ELit 16209); RVal (EVar 35%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x12b8))) mem3 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMTP LEFT" G end.
    exists R3. split; [by_run Hms3|].
    unfold OLJE, LFIX, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G; reflexivity end
            | match goal with |- ?GG => idtac "TMTP CLOSE LEFT" GG end ].
  Qed.

  (** + 0x12dc: INITBITS, mode := OS, into OS's loop at + 0x12ec *)
  Lemma tm_init : forall s c r R M,
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x12d0))) M s6u_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x12e0))) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16183)) s6u_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1.
  Proof.
    intros s c r R M HM RI HJ. open_olje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    arm_symexP olje_pins (ilSx [(addr! (AddrU.f_inflate + 0x12e0))] []) 8%nat (@nil bool) (@nil (option expr))
      (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x12d0))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMI LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.
End TmTail.
End FXG.
