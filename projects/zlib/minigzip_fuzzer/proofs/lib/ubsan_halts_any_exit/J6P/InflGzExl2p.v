(*         (P2-C, 2026-10-30): the P twin of J6U/InflGzExl2.v (      , E12). EXLEN's entry on the dsl plain image
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   (inflate + 0x3b8) and its NEEDBITS(16): bits >= 16 jumps to the exit + 0xef8 (exl_hi), else to + 0xec0 (exl_lo) and
   the loop of InflGzExl1p (exl_need0); both composed in exl_need. FEXTRA clear: + 0x3b8 .. + 0xeb0 (exl_skip), then head
   NULL, mode := EXTRA, into EXTRA's code at + 0xf74 (exl_clear). *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflGzExt1p InflGzExl1p.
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

  (** FEXTRA set, bits >= 16: + 0x3b8 .. `bltu` to + 0xef8 *)
  Lemma exl_hi : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 -> 16 <= ir_bits r ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3b8))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom)
               /\ ELJE v (is_flags s mod 2 ^ 32) c r R1.
  Proof.
    intros s c r R M Hf Hb HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symex ilXl 8%nat [false; true] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3b8))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLH LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold ELJE, LVR. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|]. reg_close HR1 Hfr.
  Qed.

  (** FEXTRA set, bits < 16: + 0x3b8 .. `j` to + 0xec0, the flags word in a2 *)
  Lemma exl_lo : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 -> ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3b8))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xeb8))) M s6p_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c r) R1 /\ getr R1 12 = zw (is_flags s mod 2 ^ 32).
  Proof.
    intros s c r R M Hf Hb HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symex (ilSx [(addr! (AddrP.f_inflate + 0xeb8))] []) 8%nat [false; false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r
      [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3b8))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLL LEFT" G end.
    exists R1. split; [by_run Hms|]. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
    unfold LVARS; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** NEEDBITS(16) from + 0xec0 (bits < 16): the loop *)
  Lemma exl_need0 : forall s c r R M,
    ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> getr R 12 = zw (is_flags s mod 2 ^ 32) ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xeb8))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom)
        /\ ELJE v (is_flags s mod 2 ^ 32) c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xeb8))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end.
  Proof.
    intros s c r R M Hb HM HRC HF HV G12 RI CI HN4.
    pose proof RI as RI'. open_rinv RI'.
    destruct (exl_pre v C _ s c r R M HM HF HV G12 RI) as (R1 & Hms1 & HJS1).
    pose proof (need_loop v 16 (addr! (AddrP.f_inflate + 0xec0)) (addr! (AddrP.f_inflate + 0xef0))
                  (ELJS v (is_flags s mod 2 ^ 32)) (ELJE v (is_flags s mod 2 ^ 32)) C ltac:(lia)
                  (exl_step_H v C (is_flags s mod 2 ^ 32)) (exl_step_E v C (is_flags s mod 2 ^ 32)) (exl_dry v C (is_flags s mod 2 ^ 32))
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
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3b8))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom)
        /\ ELJE v (is_flags s mod 2 ^ 32) c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3b8))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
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

  (** FEXTRA clear, from + 0xeb0: head NULL, mode := EXTRA (s3 - 24), into EXTRA's code *)
  Lemma exl_clear : forall s c r R M,
    cv_hd v = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xea8))) M s6p_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6p_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M Hhd HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    arm_symex ilS 8%nat [true] [RVal (ELit 0)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xea8))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLC LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** FEXTRA clear from EXLEN's entry: + 0x3b8 .. + 0xeb0 *)
  Lemma exl_skip : forall s c r R M,
    Z.land (is_flags s) 1024 = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3b8))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xea8))) M s6p_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M Hf HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 = 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symex (ilSx [(addr! (AddrP.f_inflate + 0xea8))] []) 8%nat [true] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r
      [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3b8))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLS LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.
End ExlEntry.
End FXG.
