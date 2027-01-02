(*         (P2-C, 2026-10-30): the P twin of J6U/InflGzFl2.v (      , E12). FLAGS's code on the dsl plain image after its
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   NEEDBITS(16) (InflGzFl1p), from + 0x384: flags := hold (`sw s6, 24(s9)`), the method test (hold's low byte = 8, else
   + 0xa84: msg, + 0x1918 strm->msg / mode := BAD, `j + 0x168`, s11 := s10, the dispatch: fl_bad1_run), the reserved-flags
   test (hold & 0xe000 = 0, else + 0x3a0 .. + 0x1918 the same: fl_bad2_run), then + 0xcc4 head NULL, FHCRC (hold & 512) /
   wrap & 4, and either straight to + 0xd28 (fl_off) or hold's two bytes at sp + 116 / 117, s0 := ra (left) and
   `jal crc32` (fl_tc_call; the call is InflGzCrcBp.gz_crc_call), back at + 0xd0c: t4 / t6 / ra / a1 / a0 reloaded,
   check := the result (fl_tc_post); + 0xd28 INITBITS, mode := TIME, into TIME's loop pre at + 0xd38 (fl_init). LFIX
   holds throughout. *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflGzCom1p InflGzExt1p InflGzFl1p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6cp InflGzLibp InflGzCrcBp InflGzFlMp.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* J6S's InflA_Dist3 / InflA_Distext2 lemmas, image-free; restated here so FLAGS does not load a match arm *)
Lemma swrap32_mod32 : forall x, swrap32 x mod 2 ^ 32 = x mod 2 ^ 32.
Proof.
  intros x. unfold swrap32, two31. rewrite wrap32_mod.
  rewrite <- Zminus_mod_idemp_l. change (2^32) with 4294967296. rewrite Z.mod_mod by lia.
  rewrite Zminus_mod_idemp_l. f_equal. lia.
Qed.
Lemma le4_swrap32 : forall x, Z_to_le_bytes 4 (swrap32 x) = Z_to_le_bytes 4 x.
Proof. intros x. apply le4_eqm. unfold swrap32, two31. rewrite wrap32_mod. rewrite Zminus_mod_idemp_l. f_equal. lia. Qed.

Lemma land_swrap32 : forall h m, 0 <= m < 2 ^ 32 -> Z.land (swrap32 h) m = Z.land h m.
Proof.
  intros h m Hm. rewrite <- (land_mod32_m (swrap32 h) m Hm), swrap32_mod32. exact (land_mod32_m h m Hm).
Qed.

Section FlTail.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_flje HJ :=
    let X := fresh in pose proof HJ as X; unfold FLJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G26); open_fix HF.

  (* at + 0xd28: the same registers as at + 0x384 (P keeps have / next / bits in their own registers) *)
  Definition FLJM (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ LVR v r R /\ getr R 27 = zw (cv_I0 v + ir_next r).
  Ltac open_fljm HJ :=
    let X := fresh in pose proof HJ as X; unfold FLJM, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G26); open_fix HF.
  (** the callee-saved registers FLAGS's code needs back from crc32 (s0 holds left across the call) *)
  Definition FCALL (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 8 = zw (cv_S v) /\ getr R 9 = zw (ir_left r) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 22 = zw (cv_S v + 168) /\ getr R 25 = zw A6P_JTAB /\ getr R 20 = zw 16209
    /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r)
    /\ getr R 27 = zw (cv_I0 v + ir_next r).

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia
                    | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity
                    | match goal with |- ?GG => idtac "FL REG" GG end ] end
          | lia
          | match goal with |- ?GG => idtac "FL CLOSE LEFT" GG end ].

  (** `sw s6, 24(s9)`: flags := hold *)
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
    { rewrite <- (le4_swrap32 h). unfold fl_s1.
      apply (LMEM_store_scalar v C s c r _ M 28 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_flags_h M (cv_S v) _ s (swrap32 h) (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | reflexivity]|].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  (** the method is not 8: + 0x384 .. + 0xa84 .. + 0x1918 .. `j + 0x168` .. the dispatch, s11 = the next pointer *)
  Lemma fl_bad1_run : forall s c r R M,
    Z.land (ir_hold r) 255 <> 8 -> LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x384))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 pc6p_disp)
           (wbytes (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrP.a_inflate_7))
              (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1 /\ getr R1 26 = zw (cv_I0 v + ir_next r).
  Proof.
    intros s c r R M Hm HM RI HJ. open_flje HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    assert (Hm' : ir_hold r mod 256 <> 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    arm_symex (ilSx [pc6p_disp] []) 16%nat [true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x384))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLB1 LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** the reserved flags are set: + 0x384 .. + 0x3a0 .. + 0x1918 .. `j + 0x168` .. the dispatch *)
  Lemma fl_bad2_run : forall s c r R M,
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 <> 0 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x384))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 pc6p_disp)
           (wbytes (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrP.a_inflate_2))
              (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1 /\ getr R1 26 = zw (cv_I0 v + ir_next r).
  Proof.
    intros s c r R M Hm Hf HM RI HJ. open_flje HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    assert (Hm' : ir_hold r mod 256 = 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    arm_symex (ilSx [pc6p_disp] []) 18%nat [false; false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x384))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLB2 LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** method 8, no reserved flags, the header crc off: + 0x384 .. + 0xd28 *)
  Lemma fl_off : forall s c r R M,
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 = 0 ->
    Z.land (ir_hold r) 512 = 0 \/ Z.land (is_wrap s) 4 = 0 -> cv_hd v = 0 -> 0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x384))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd20))) (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) s6p_rom)
      /\ FLJM r R1.
  Proof.
    intros s c r R M Hm Hf Hoff Hhd Hwr HM RI HJ. open_flje HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    assert (Hm' : ir_hold r mod 256 = 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    destruct (Z.eq_dec (Z.land (ir_hold r) 512) 0) as [F0 | F1].
    - arm_symex (ilSx [(addr! (AddrP.f_inflate + 0xd20))] []) 20%nat [false; true; true; true] [RVal (ELit 0)]
        (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x384))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLO0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold FLJM, LVR, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0) by (destruct Hoff as [E|E]; [contradiction | exact E]).
      arm_symex (ilSx [(addr! (AddrP.f_inflate + 0xd20))] []) 22%nat [false; true; true; false; true] [RVal (ELit 0); RVal (EVar 45%nat)]
        (@nil (Z * expr)) [(45%nat, 8)] v r [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x384))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLO1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold FLJM, LVR, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** the header crc on: + 0x384 .. `jal crc32` with hold's two bytes at sp + 116 / 117 *)
  Lemma fl_tc_call : forall s c r R M,
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 = 0 ->
    Z.land (ir_hold r) 512 <> 0 -> Z.land (is_wrap s) 4 <> 0 -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x384))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 AddrP.f_crc32)
           (wbytes (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) s6p_rom)
      /\ CCALL v (addr! (AddrP.f_inflate + 0xd04)) (is_check s) 2 R1 /\ FCALL r R1.
  Proof.
    intros s c r R M Hm Hf F1 W1 Hhd Hwr Hck HM RI HJ. open_flje HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
    assert (Hm' : ir_hold r mod 256 = 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    arm_symex (ilSx [AddrP.f_crc32] []) 30%nat [false; true; true; false; false] [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat)]
      (@nil (Z * expr)) [(45%nat, 8); (46%nat, 2 ^ 64)] v r [is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x384))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLTC LEFT" G end.
    exists R1. split; [by_run Hms1|].
    unfold CCALL, FCALL. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | match goal with |- ?GG => idtac "FLTC CLOSE LEFT" GG end ].
  Qed.

  (** back at + 0xd0c: t4 := 30, t6 := 88(sp), ra := s0, a1 := flush, a0 := ZP, check := the result .. + 0xd28 *)
  Lemma fl_tc_post : forall s c r R2 mem3 A,
    LMEM v (mkW s c r) mem3 -> RINV (cv_NI v) (cv_NO v) r -> 0 <= A < 2 ^ 32 ->
    getr R2 10 = zw A -> getr R2 2 = zw (cv_sp v - 224) -> FCALL r R2 ->
    exists R3,
      msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd04))) mem3 s6p_rom)
        (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd20))) (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) s6p_rom)
      /\ FLJM r R3.
  Proof.
    intros s c r R2 mem3 A HM3 RI HA B10 B2 HO.
    destruct HO as (P25 & P8 & P3 & P4 & P21 & P24 & P19 & P9 & P18 & P22 & P23 & P26).
    open_ictx C. pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP [(2, EVar 32%nat); (8, EVar 33%nat); (9, EVar 39%nat); (10, EVar 45%nat); (22, EAdd (EVar 33%nat) (ELit 168));
                (25, ELit AddrP.a_inflate_1); (20, ELit 16209);
                (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (23, EVar 40%nat); (24, EVar 41%nat); (27, EAdd (EVar 43%nat) (EVar 44%nat))]
      (ilSx [(addr! (AddrP.f_inflate + 0xd20))] []) 10%nat (@nil bool) [RVal (ELit 18446744073709535436); RVal (EVar 35%nat); RVal (EVar 34%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32)] v r [A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd04))) mem3 s6p_rom) R3 HR3 Hfr3 Hms3.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLTP LEFT" G end.
    exists R3. split; [by_run Hms3|].
    unfold FLJM, LVR, LFIX, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G;
                first [ reflexivity | f_equal; lia
                      | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity ] end
            | match goal with |- ?GG => idtac "FLTP CLOSE LEFT" GG end ].
  Qed.

  (** + 0xd28: INITBITS, mode := TIME, into TIME's loop pre at + 0xd38 *)
  Lemma fl_init : forall s c r R M,
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJM r R ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd20))) M s6p_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd30))) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16182)) s6p_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1.
  Proof.
    intros s c r R M HM RI HJ. open_fljm HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    arm_symex (ilSx [(addr! (AddrP.f_inflate + 0xd30))] []) 8%nat (@nil bool) (@nil (option expr))
      (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd20))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLI LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.
End FlTail.
End FXG.
