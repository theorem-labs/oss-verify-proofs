(*        (E12, 2026-10-30): OS's code around its NEEDBITS(16) loop (InflGzOs1) and after it:
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
   + 0x448 (bits >= 16: `j + 0x1348`, else + 0x12ec); the loop from + 0x12ec (os_need0, TIME's code enters there too);
   + 0x1348 head NULL, FHCRC / wrap & 4 tests, then either straight to + 0x13d0 (os_tail_off) or hold's two bytes at
   sp + 148 / 149 and `jal crc32` (os_tc_call; the call itself is InflGzCrcB.gz_crc_call), back at + 0x13b8: ra := 16209,
   check := the result, a1 := flush, a3 := s0 (os_tc_post); + 0x13d0 INITBITS, mode := EXLEN and the FEXTRA test, into
   EXLEN's code at + 0x1410 (os_init_lo, a2 = the flags word) or + 0x13ec (os_init_clear). *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflA_Check1 InflGzHcrc2 InflGzExt1 InflGzCom1 InflGzCom2 InflGzCrcB InflGzOs1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition olje_pins : list (Z * expr) :=
  [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (11, EVar 35%nat); (1, ELit 16209);
   (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat))].

Section OsTail.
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
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "OS REG" GG end ] end
          | lia
          | match goal with |- ?GG => idtac "OS CLOSE LEFT" GG end ].

  (** the callee-saved registers OS's code needs back from crc32 *)
  Definition OCALL (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 23 = zw (ir_have r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r).

  (** bits >= 16: + 0x448 .. `j + 0x1348` *)
  Lemma os_hi : forall s c r R M, 16 <= ir_bits r ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x448))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x133c))) M s6u_rom)
               /\ OLJE v c r R1.
  Proof.
    intros s c r R M Hb HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    arm_symex ilOs 6%nat [false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x448))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSHI LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** bits < 16: + 0x448 .. + 0x12ec *)
  Lemma os_lo : forall s c r R M, ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x448))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x12e0))) M s6u_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M Hb HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    arm_symex (ilSx [(addr! (AddrU.f_inflate + 0x12e0))] []) 6%nat [true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x448))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSLO LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** NEEDBITS(16) from + 0x12ec (bits < 16): the loop *)
  Lemma os_need0 : forall s c r R M,
    ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x12e0))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x133c))) M s6u_rom)
        /\ OLJE v c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x12e0))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end.
  Proof.
    intros s c r R M Hb HM HRC HF HV RI CI HN4.
    pose proof RI as RI'. open_rinv RI'.
    destruct (os_pre v C s c r R M HM HF HV RI) as (R1 & Hms1 & HJS1).
    pose proof (need_loop v 16 (addr! (AddrU.f_inflate + 0x12f4)) (addr! (AddrU.f_inflate + 0x133c))
                  (OLJS v (ir_have r) (ir_next r) (ir_bits r)) (OLJE v) C ltac:(lia)
                  (fun s0 c0 r0 R0 M0 => os_step_H v C _ _ _ s0 c0 r0 R0 M0) (fun s0 c0 r0 R0 M0 => os_step_E v C _ _ _ s0 c0 r0 R0 M0)
                  (fun s0 c0 r0 R0 M0 => os_dry v C _ _ _ s0 c0 r0 R0 M0)
                  8%nat s c r R1 M HM HRC HJS1 RI CI Hb ltac:(cbn; clear - Hb Rbits; lia) HN4) as NL.
    change (NEEDBITS_k 8 16) with (NEEDBITS 16) in NL.
    destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1]; [| | exact NL].
    - destruct NL as (r1 & R2 & E & Hms2 & HJE2 & RI1 & S5 & Hb1 & _). exists r1, R2.
      split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HJE2|]. split; [exact RI1|]. split; [exact S5 | clear - Hb1; lia].
    - destruct NL as (r1 & R2 & E & Hms2 & HL & RI1 & S5 & _). exists r1, R2.
      split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL|]. split; [exact RI1 | exact S5].
  Qed.

  (** NEEDBITS(16) from OS's entry *)
  Lemma os_need : forall s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x448))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x133c))) M s6u_rom)
        /\ OLJE v c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x448))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end.
  Proof.
    intros s c r R M HM HRC HF HV RI CI HN4.
    destruct (Z.leb_spec 16 (ir_bits r)) as [GE|LT].
    - destruct (os_hi s c r R M GE HM HF HV RI) as (R1 & Hms1 & HJE1).
      unfold NEEDBITS. rewrite NEEDBITS_k_done by (cbn; exact GE).
      exists r, R1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HJE1|]. split; [exact RI|]. split; [apply same5_refl | exact GE].
    - destruct (os_lo s c r R M LT HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
      pose proof (os_need0 s c r R1 M LT HM HRC HF1 HV1 RI CI HN4) as NL.
      destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1]; [| | exact NL].
      + destruct NL as (r1 & R2 & E & Hms2 & HJE2 & RI1 & S5 & Hb1). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HJE2|]. split; [exact RI1|]. split; [exact S5 | exact Hb1].
      + destruct NL as (r1 & R2 & E & Hms2 & HL & RI1 & S5). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL|]. split; [exact RI1 | exact S5].
  Qed.

  (** the header crc off: + 0x1348 .. + 0x13d0 *)
  Lemma os_tail_off : forall s c r R M,
    hcrc_on s = false -> cv_hd v = 0 -> 0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x133c))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13c4))) M s6u_rom)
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
      arm_symexP olje_pins (ilSx [(addr! (AddrU.f_inflate + 0x13c4))] []) 10%nat [true; true] [RVal (ELit 0); RVal (EVar 45%nat)] (@nil (Z * expr))
        [(45%nat, 256)] v r [fb] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x133c))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSTO0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0).
      { intros E. apply F1. apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))). exact E. }
      remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
      arm_symexP olje_pins (ilSx [(addr! (AddrU.f_inflate + 0x13c4))] []) 12%nat [true; false; true] [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat)]
        (@nil (Z * expr)) [(45%nat, 256); (46%nat, 8)] v r [fb; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x133c))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSTO1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** the header crc on: + 0x1348 .. `jal crc32` with hold's two bytes at sp + 148 / 149 *)
  Lemma os_tc_call : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x133c))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 AddrU.f_crc32)
           (wbytes (wbytes M (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) s6u_rom)
      /\ CCALL v (addr! (AddrU.f_inflate + 0x13ac)) (is_check s) 2 R1 /\ OCALL r R1.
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
    arm_symexP olje_pins ilS 24%nat [true; false; false; true] [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
      (@nil (Z * expr)) [(45%nat, 256); (46%nat, 8); (47%nat, 2 ^ 64)] v r [fb; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x133c))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSTC LEFT" G end.
    exists R1. split; [by_run Hms1|].
    unfold CCALL, OCALL. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | match goal with |- ?GG => idtac "OSTC CLOSE LEFT" GG end ].
  Qed.

  (** back at + 0x13b8: ra := 16209, check := the result, a1 := flush, a3 := s0 .. + 0x13d0 *)
  Lemma os_tc_post : forall s c r R2 mem3 A,
    LMEM v (mkW s c r) mem3 -> RINV (cv_NI v) (cv_NO v) r -> 0 <= A < 2 ^ 32 ->
    getr R2 10 = zw A -> getr R2 2 = zw (cv_sp v - 256) -> OCALL r R2 ->
    exists R3,
      msteps s6u_segs (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13ac))) mem3 s6u_rom)
        (mkst R3 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13c4))) (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) s6u_rom)
      /\ OLJE v c r R3.
  Proof.
    intros s c r R2 mem3 A HM3 RI HA B10 B2 HO.
    destruct HO as (P27 & P8 & P3 & P4 & P9 & P22 & P24 & P25).
    open_ictx C. pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (10, EVar 45%nat);
                (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat))]
      (ilSx [(addr! (AddrU.f_inflate + 0x13c4))] []) 10%nat (@nil bool) [RVal (ELit 16209); RVal (EVar 35%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13ac))) mem3 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSTP LEFT" G end.
    exists R3. split; [by_run Hms3|].
    unfold OLJE, LFIX, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G; reflexivity end
            | match goal with |- ?GG => idtac "OSTP CLOSE LEFT" GG end ].
  Qed.

  (** + 0x13d0: INITBITS, mode := EXLEN, FEXTRA set: into EXLEN's code at + 0x1410 (a2 = the flags word) *)
  Lemma os_init_lo : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13c4))) M s6u_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1404))) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16184)) s6u_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1 /\ getr R1 12 = zw (is_flags s mod 2 ^ 32).
  Proof.
    intros s c r R M Hf HM RI HJ. open_olje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symexP olje_pins (ilSx [(addr! (AddrU.f_inflate + 0x1404)); (addr! (AddrU.f_inflate + 0x13e0))] []) 10%nat [true] [RVal (EVar 45%nat)]
      (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13c4))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSIL LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** the same, FEXTRA clear: into EXLEN's code at + 0x13ec *)
  Lemma os_init_clear : forall s c r R M,
    Z.land (is_flags s) 1024 = 0 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13c4))) M s6u_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13e0))) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16184)) s6u_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1.
  Proof.
    intros s c r R M Hf HM RI HJ. open_olje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 = 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symexP olje_pins (ilSx [(addr! (AddrU.f_inflate + 0x1404)); (addr! (AddrU.f_inflate + 0x13e0))] []) 10%nat [false] [RVal (EVar 45%nat)]
      (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13c4))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSIC LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.
End OsTail.
End FXG.
