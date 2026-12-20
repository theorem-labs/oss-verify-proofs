(*        (E12, 2026-10-30): EXLEN's entry (inflate + 0x454) and its NEEDBITS(16), from the entry (exl_need) and from
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
   + 0x1410 where OS's code enters (exl_need0); the FEXTRA-clear path + 0x13ec .. + 0x14b8 (exl_clear). *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflA_Check1 InflGzExt1 InflGzExl1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section ExlEntry.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "EXL REG" GG end ] end
          | lia
          | match goal with |- ?GG => idtac "EXL CLOSE LEFT" GG end ].

  (** FEXTRA set, bits >= 16: + 0x454 .. `j + 0x1470` *)
  Lemma exl_hi : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 -> 16 <= ir_bits r ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x454))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom)
               /\ ELJE v (is_flags s mod 2 ^ 32) c r R1.
  Proof.
    intros s c r R M Hf Hb HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symex ilXl 8%nat [false; false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x454))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLH LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold ELJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** FEXTRA set, bits < 16: + 0x454 .. + 0x1410 (the a2 = flags word, as OS's code leaves it) *)
  Lemma exl_lo : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 -> ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x454))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1404))) M s6u_rom)
               /\ LFIXa v R1 /\ LVARS v (mkW s c r) R1 /\ getr R1 12 = zw (is_flags s mod 2 ^ 32).
  Proof.
    intros s c r R M Hf Hb HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symex (ilSx [(addr! (AddrU.f_inflate + 0x1404))] []) 8%nat [false; true] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r
      [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x454))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLL LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIXa, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** NEEDBITS(16) from + 0x1410 (bits < 16): the loop *)
  Lemma exl_need0 : forall s c r R M,
    ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIXa v R -> LVARS v (mkW s c r) R -> getr R 12 = zw (is_flags s mod 2 ^ 32) ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1404))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom)
        /\ ELJE v (is_flags s mod 2 ^ 32) c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1404))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end.
  Proof.
    intros s c r R M Hb HM HRC HF HV G12 RI CI HN4.
    pose proof RI as RI'. open_rinv RI'.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    destruct (exl_pre v C s c r R M HM HF HV G12 RI) as (R1 & Hms1 & HJS1).
    pose proof (need_loop v 16 (addr! (AddrU.f_inflate + 0x1414)) (addr! (AddrU.f_inflate + 0x1464))
                  (ELJS v (is_flags s mod 2 ^ 32) (ir_have r) (ir_next r) (ir_bits r)) (ELJE v (is_flags s mod 2 ^ 32)) C ltac:(lia)
                  (fun s0 c0 r0 R0 M0 => exl_step_H v C _ _ _ _ s0 c0 r0 R0 M0 Hflr) (fun s0 c0 r0 R0 M0 => exl_step_E v C _ _ _ _ s0 c0 r0 R0 M0 Hflr)
                  (fun s0 c0 r0 R0 M0 => exl_dry v C _ _ _ _ s0 c0 r0 R0 M0 Hflr)
                  8%nat s c r R1 M HM HRC HJS1 RI CI Hb ltac:(cbn; clear - Hb Rbits; lia) HN4) as NL.
    change (NEEDBITS_k 8 16) with (NEEDBITS 16) in NL.
    destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1]; [| | exact NL].
    - destruct NL as (r1 & R2 & E & Hms2 & HJE2 & RI1 & S5 & Hb1 & _). exists r1, R2.
      split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HJE2|]. split; [exact RI1|]. split; [exact S5 | clear - Hb1; lia].
    - destruct NL as (r1 & R2 & E & Hms2 & HL & RI1 & S5 & _). exists r1, R2.
      split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL|]. split; [exact RI1 | exact S5].
  Qed.

  (** NEEDBITS(16) from EXLEN's entry, FEXTRA set *)
  Lemma exl_need : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x454))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom)
        /\ ELJE v (is_flags s mod 2 ^ 32) c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x454))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end.
  Proof.
    intros s c r R M Hf HM HRC HF HV RI CI HN4.
    destruct (Z.leb_spec 16 (ir_bits r)) as [GE|LT].
    - destruct (exl_hi s c r R M Hf GE HM HF HV RI) as (R1 & Hms1 & HJE1).
      unfold NEEDBITS. rewrite NEEDBITS_k_done by (cbn; exact GE).
      exists r, R1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HJE1|]. split; [exact RI|]. split; [apply same5_refl | exact GE].
    - destruct (exl_lo s c r R M Hf LT HM HF HV RI) as (R1 & Hms1 & HF1 & HV1 & G12).
      pose proof (exl_need0 s c r R1 M LT HM HRC HF1 HV1 G12 RI CI HN4) as NL.
      destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1]; [| | exact NL].
      + destruct NL as (r1 & R2 & E & Hms2 & HJE2 & RI1 & S5 & Hb1). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HJE2|]. split; [exact RI1|]. split; [exact S5 | exact Hb1].
      + destruct NL as (r1 & R2 & E & Hms2 & HL & RI1 & S5). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL|]. split; [exact RI1 | exact S5].
  Qed.

  (** FEXTRA clear, from + 0x13ec (OS's code enters here too): head NULL, mode := EXTRA, into EXTRA's code *)
  Lemma exl_clear : forall s c r R M,
    cv_hd v = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13e0))) M s6u_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6u_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M Hhd HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    arm_symex ilS 8%nat [true] [RVal (ELit 0)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13e0))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLC LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** FEXTRA clear from EXLEN's entry: + 0x454 .. + 0x13ec *)
  Lemma exl_skip : forall s c r R M,
    Z.land (is_flags s) 1024 = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x454))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13e0))) M s6u_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M Hf HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 = 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symex (ilSx [(addr! (AddrU.f_inflate + 0x13e0))] []) 8%nat [true] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r
      [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x454))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLS LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.
End ExlEntry.
End FXG.
