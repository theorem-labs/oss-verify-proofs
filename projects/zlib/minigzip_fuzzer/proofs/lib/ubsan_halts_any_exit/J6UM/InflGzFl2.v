(*        (E12, 2026-10-30): FLAGS's code after its NEEDBITS(16) (InflGzFl1), from + 0x7b4: flags := hold (`sw s6,
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
   24(s11)`), a1 := flush, the method test (hold's low byte = 8, else + 0xe1c: msg, mode := BAD, s9 := s10, s8 := s3,
   s2 := a2, `j + 0x170`: fl_bad1), the reserved-flags test (hold & 0xe000 = 0, else + 0x7d4 .. + 0xe24 the same: fl_bad2),
   then + 0x114c head NULL, FHCRC (hold & 512) / wrap & 4, and either straight to + 0x11cc (fl_off) or hold's two bytes at
   sp + 148 / 149 and `jal crc32` (fl_tc_call; the call itself is InflGzCrcB.gz_crc_call), back at + 0x11b4: ra := 16209,
   check := the result, a1 := flush, a3 := s0 (fl_tc_post); + 0x11cc INITBITS, mode := TIME, s8 := s3, into TIME's loop
   at + 0x11e0 (fl_init). *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflA_Check1 InflGzHcrc2 InflGzExt1 InflGzCrcB InflGzFlM InflGzFl1 InflGzTm1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require InflA_Dist3 InflA_Distext3.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Lemma land_swrap32 : forall h m, 0 <= m < 2 ^ 32 -> Z.land (swrap32 h) m = Z.land h m.
Proof.
  intros h m Hm. rewrite <- (land_mod32_m (swrap32 h) m Hm), InflA_Dist3.swrap32_mod32. exact (land_mod32_m h m Hm).
Qed.
(* the range of (int) hold: ZIface.swrap32_range *)

Definition flje_pins : list (Z * expr) :=
  [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (13, EVar 34%nat);
   (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (20, EVar 36%nat); (27, EAdd (EVar 43%nat) (EVar 44%nat)); (12, EVar 41%nat)].
Definition fljm_pins : list (Z * expr) :=
  [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (11, EVar 35%nat); (1, ELit 16209);
   (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (20, EVar 36%nat); (27, EAdd (EVar 43%nat) (EVar 44%nat))].

Section FlTail.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_flje HJ :=
    let X := fresh in pose proof HJ as X; unfold FLJE in X;
    destruct X as (HF & G13 & G9 & G22 & G19 & G26 & G12); open_fixa HF.

  (* at + 0x11cc: LFIX, s3 = have, s10 = the next pointer (s8 / s9 / s2 stale) *)
  Definition FLJM (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r)
    /\ getr R 20 = zw (ir_have r) /\ getr R 27 = zw (cv_I0 v + ir_next r).
  Ltac open_fljm HJ :=
    let X := fresh in pose proof HJ as X; unfold FLJM in X;
    destruct X as (HF & G9 & G22 & G19 & G26); open_fix HF.
  (** the callee-saved registers FLAGS's code needs back from crc32 *)
  Definition FCALL (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 20 = zw (ir_have r)
    /\ getr R 27 = zw (cv_I0 v + ir_next r).

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "FL REG" GG end ] end
          | lia
          | match goal with |- ?GG => idtac "FL CLOSE LEFT" GG end ].

  (** `sw s6, 24(s11)`: flags := hold *)
  Lemma fl_flags_mem : forall s c r M h, RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M ->
    LMEM v (mkW (fl_s1 s h) c r) (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 h))
    /\ RETC v (mkW (fl_s1 s h) c r) (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 h))
    /\ MFRAME v (ir_put r) (ir_put r) M (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 h)).
  Proof.
    intros s c r M h RI HM HRC.
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    split.
    { rewrite <- (InflA_Distext3.InflA_Distext2.le4_swrap32 h). unfold fl_s1.
      apply (LMEM_store_scalar v C s c r _ M 28 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_flags_h M (cv_S v) _ s (swrap32 h) (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | reflexivity]|].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  (** the method is not 8: + 0x7b4 .. + 0xe1c .. `j + 0x170` *)
  Lemma fl_bad1_run : forall s c r R M,
    Z.land (ir_hold r) 255 <> 8 -> LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 pc6_disp)
           (wbytes (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_6))
              (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) s6u_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M Hm HM RI HJ. open_flje HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    assert (Hm' : ir_hold r mod 256 <> 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    arm_symexP flje_pins ilS 16%nat [true] [RVal (EVar 35%nat)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLB1 LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** the reserved flags are set: + 0x7b4 .. + 0x7d4 .. + 0xe24 .. `j + 0x170` *)
  Lemma fl_bad2_run : forall s c r R M,
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 <> 0 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 pc6_disp)
           (wbytes (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_2))
              (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) s6u_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M Hm Hf HM RI HJ. open_flje HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    assert (Hm' : ir_hold r mod 256 = 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    arm_symexP flje_pins ilS 18%nat [false; false] [RVal (EVar 35%nat)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLB2 LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** method 8, no reserved flags, the header crc off: + 0x7b4 .. + 0x11cc *)
  Lemma fl_off : forall s c r R M,
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 = 0 ->
    Z.land (ir_hold r) 512 = 0 \/ Z.land (is_wrap s) 4 = 0 -> cv_hd v = 0 -> 0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11c0))) (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) s6u_rom)
      /\ FLJM r R1.
  Proof.
    intros s c r R M Hm Hf Hoff Hhd Hwr HM RI HJ. open_flje HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    assert (Hm' : ir_hold r mod 256 = 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    destruct (Z.eq_dec (Z.land (ir_hold r) 512) 0) as [F0 | F1].
    - arm_symexP flje_pins (ilSx [(addr! (AddrU.f_inflate + 0x11c0))] []) 20%nat [false; true; true; true] [RVal (EVar 35%nat); RVal (ELit 0)]
        (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLO0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold FLJM, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0) by (destruct Hoff as [E|E]; [contradiction | exact E]).
      arm_symexP flje_pins (ilSx [(addr! (AddrU.f_inflate + 0x11c0))] []) 22%nat [false; true; true; false; true] [RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 45%nat)]
        (@nil (Z * expr)) [(45%nat, 8)] v r [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLO1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold FLJM, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** the header crc on: + 0x7b4 .. `jal crc32` with hold's two bytes at sp + 148 / 149 *)
  Lemma fl_tc_call : forall s c r R M,
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 = 0 ->
    Z.land (ir_hold r) 512 <> 0 -> Z.land (is_wrap s) 4 <> 0 -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 AddrU.f_crc32)
           (wbytes (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) s6u_rom)
      /\ CCALL v (addr! (AddrU.f_inflate + 0x11a8)) (is_check s) 2 R1 /\ FCALL r R1.
  Proof.
    intros s c r R M Hm Hf F1 W1 Hhd Hwr Hck HM RI HJ. open_flje HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6_check_h _ _ _ _ Msc) as C32.
    assert (Hm' : ir_hold r mod 256 = 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    arm_symexP flje_pins ilS 30%nat [false; true; true; false; false; true] [RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat)]
      (@nil (Z * expr)) [(45%nat, 8); (46%nat, 2 ^ 64)] v r [is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLTC LEFT" G end.
    exists R1. split; [by_run Hms1|].
    unfold CCALL, FCALL. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | match goal with |- ?GG => idtac "FLTC CLOSE LEFT" GG end ].
  Qed.

  (** back at + 0x11b4: ra := 16209, check := the result, a1 := flush, a3 := s0 .. + 0x11cc *)
  Lemma fl_tc_post : forall s c r R2 mem3 A,
    LMEM v (mkW s c r) mem3 -> RINV (cv_NI v) (cv_NO v) r -> 0 <= A < 2 ^ 32 ->
    getr R2 10 = zw A -> getr R2 2 = zw (cv_sp v - 256) -> FCALL r R2 ->
    exists R3,
      msteps s6u_segs (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11a8))) mem3 s6u_rom)
        (mkst R3 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11c0))) (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) s6u_rom)
      /\ FLJM r R3.
  Proof.
    intros s c r R2 mem3 A HM3 RI HA B10 B2 HO.
    destruct HO as (P27 & P8 & P3 & P4 & P9 & P22 & P19 & P26).
    open_ictx C. pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (10, EVar 45%nat);
                (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (20, EVar 36%nat); (27, EAdd (EVar 43%nat) (EVar 44%nat))]
      (ilSx [(addr! (AddrU.f_inflate + 0x11c0))] []) 10%nat (@nil bool) [RVal (ELit 16209); RVal (EVar 35%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11a8))) mem3 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLTP LEFT" G end.
    exists R3. split; [by_run Hms3|].
    unfold FLJM, LFIX, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G; reflexivity end
            | match goal with |- ?GG => idtac "FLTP CLOSE LEFT" GG end ].
  Qed.

  (** + 0x11cc: INITBITS, mode := TIME, s8 := s3, into TIME's loop at + 0x11e0 *)
  Lemma fl_init : forall s c r R M,
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJM r R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11c0))) M s6u_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11d4))) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16182)) s6u_rom)
               /\ TLJ0 v c (irset_bits (irset_hold r 0) 0) R1.
  Proof.
    intros s c r R M HM RI HJ. open_fljm HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    arm_symexP fljm_pins (ilSx [(addr! (AddrU.f_inflate + 0x11d4))] []) 8%nat (@nil bool) (@nil (option expr))
      (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11c0))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLI LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold TLJ0, LFIX, INF_FRAME; cbn [ir_have ir_put ir_hold ir_bits ir_next irset_bits irset_hold]. reg_close HR1 Hfr.
  Qed.
End FlTail.
End FXG.
