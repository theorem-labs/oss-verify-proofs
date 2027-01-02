(*         (P2-C, 2026-10-30): the P twin of J6U/InflGzHd1.v (      , E12). HEAD under a gzip-capable wrap (2 / 3 / 6 / 7)
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   on the dsl plain image, part 1: the model (J6U's text: arm_HEAD on the gzip header 1f 8b, and on an even wrap without
   it), the crc32(0, NULL, 0) call generic over its return address (gz_crcn_call), + 0xb40 .. + 0xc18 past the gzip test
   (hd_to_c18), and the even wrap's BAD from + 0xc18 (hd_bad0_ok: + 0xc60 "incorrect header check", + 0x1428 strm->msg /
   mode := BAD, `j + 0x16c`). *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Callee6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p InflDisp6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6cp InflA_Head3ap.
Import InflA_Head3ap.InflA_Head1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** the state after HEAD's gzip header: wbits := 15 when 0, check := crc32(0, 1f 8b) *)
Definition hd_gz (s : inflate_state) : inflate_state :=
  iset_check (iset_check (if is_wbits s =? 0 then iset_wbits s 15 else s) icrc32_init)
    (icrc32_upd icrc32_init [wrap8 35615; wrap8 (Z.shiftr 35615 8)]).

Lemma arm_HEAD_gz : forall s c r r1, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 2 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> ir_hold r1 = 35615 ->
  arm_HEAD ivar_ref (mkW s c r) = ARun tt (mkW (iset_mode (hd_gz s) FLAGS) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 Hw W2 HN Hh. unfold arm_HEAD. mstep1 (@gs_eq inflate_state).
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia).
  rewrite abind_run, HN. mstep1 HOLD_eq. rewrite Hh.
  replace (negb (Z.land (is_wrap s) 2 =? 0) && (35615 =? 35615)) with true by (rewrite (proj2 (Z.eqb_neq _ _) W2); reflexivity).
  unfold hd_gz. destruct (is_wbits s =? 0).
  - mstep1 us_eq. mstep1 us_eq. unfold CRC2. mstep1 us_eq. mstep1 INITBITS_eq. rewrite set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). mstep1 us_eq. unfold CRC2. mstep1 us_eq. mstep1 INITBITS_eq. rewrite set_mode_eq. reflexivity.
Qed.

Lemma arm_HEAD_bad0 : forall s c r r1, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 = 0 ->
  (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_HEAD ivar_ref (mkW s c r) = ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1).
Proof.
  intros s c r r1 Hw W1 Hng HN. unfold arm_HEAD. mstep1 (@gs_eq inflate_state).
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia).
  rewrite abind_run, HN. mstep1 HOLD_eq.
  replace (negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r1 =? 35615)) with false
    by (clear - Hng; destruct Hng as [E|E]; [rewrite E; reflexivity | rewrite (proj2 (Z.eqb_neq _ _) E), andb_false_r; reflexivity]).
  mstep1 BITS_eq. rewrite W1. cbn [Z.eqb orb]. rewrite go_bad_eq. reflexivity.
Qed.

(* HJE's registers (P: LFIX, LVR, a2 = the wrap word, s10 = s11 = the next pointer); var 45 = wrap *)
Definition hd_pins : list (Z * expr) := arm_pins ++ [(26, EAdd (EVar 43%nat) (EVar 44%nat)); (12, EVar 45%nat)].

Section GzHead1.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26 & G27); open_fix HF.

  (** crc32(0, NULL, 0): a0 := 0, the callee-saved registers and everything outside the scratch kept *)
  Lemma gz_crcn_call : forall s c r R1 M ret, ret_ok (zw ret) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r ->
    getr R1 1 = zw ret -> getr R1 2 = zw (cv_sp v - 224) -> getr R1 11 = zw 0 ->
    exists R2 mem3,
      msteps DPImg.psegs (mkst R1 (Z_to_bv 64 AddrP.f_crc32) M s6p_rom) (mkst R2 (Z_to_bv 64 ret) mem3 s6p_rom)
      /\ getr R2 10 = zw 0 /\ getr R2 2 = zw (cv_sp v - 224)
      /\ (forall q : reg, reg_in q Callee6p.c_clob = false -> getr R2 q = getr R1 q)
      /\ LMEM v (mkW s c r) mem3 /\ RETC v (mkW s c r) mem3 /\ MFRAME v (ir_put r) (ir_put r) M mem3.
  Proof.
    intros s c r R1 M ret Hret HM HRC RI A1 A2 A11.
    open_ictx C. pose proof HM as HM0. open_lmem HM0. pose proof RI as RI0. open_rinv RI0. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (CRCN M R1 (cv_sp v - 224) (zw ret)) as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { unfold CRC_FR6pJ; clear - Csp; lia. }
    { clear - Csp; lia. }
    { intros x Hx. apply Mmap_f. unfold CRC_FR6pJ in Hx. clear - Hx. lia. }
    { apply ROMok. exact Mrod. }
    { exact Hret. }
    { exact A1. }
    { exact A2. }
    { exact A11. }
    change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) M mem3).
    { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *. cbn in Hx |- *. clear - Hx. lia. }
    exists R2, mem3. split; [exact Hms2|]. split; [exact B10|]. split; [exact B2|]. split; [exact Hfr2|].
    split; [exact (LMEM_agree_scratch v C s c r M mem3 HM Hput AG' Hgrow)|].
    split; [exact (RETC_agree_scratch v C (mkW s c r) M mem3 HRC AG')|].
    split; [lia|]. split; [exact Hgrow|].
    intros x N1 N2 N3 N4. rewrite (AG x) by (unfold in_franges, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity.
  Qed.

  (** + 0xb40 .. + 0xc18 when there is no gzip header (wrap & 2 = 0, or hold is not 1f 8b) *)
  Lemma hd_to_c18 : forall s c r1 R M, 0 < is_wrap s < 8 -> (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    LMEM v (mkW s c r1) M -> RINV (cv_NI v) (cv_NO v) r1 -> HJE v (is_wrap s) c r1 R ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb3c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc10))) M s6p_rom)
               /\ HJE v (is_wrap s) c r1 R1.
  Proof.
    intros s c r1 R M Hw Hng HM RI HJ. open_hje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    destruct (Z.eq_dec (Z.land (is_wrap s) 2) 0) as [W0 | W1].
    - arm_symexP hd_pins (ilSx [(addr! (AddrP.f_inflate + 0xc10))] []) 6%nat [true] (@nil (option expr))
        (@nil (Z * expr)) [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb3c))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HC18a LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold HJE, LVR. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
      repeat match goal with |- _ /\ _ => split end; lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end.
    - assert (Hh : ir_hold r1 <> 35615) by (destruct Hng as [E|E]; [contradiction | exact E]).
      arm_symexP hd_pins (ilSx [(addr! (AddrP.f_inflate + 0xc10))] []) 8%nat [false; true] (@nil (option expr))
        (@nil (Z * expr)) [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb3c))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HC18b LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold HJE, LVR. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
      repeat match goal with |- _ /\ _ => split end; lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end.
  Qed.

  (** an even wrap (2 / 6) without a gzip header: + 0xc18 .. + 0xc60 .. + 0x1428: "incorrect header check", mode := BAD,
      `j + 0x16c` *)
  Lemma hd_bad0_ok : forall s c r1 R M,
    is_mode s = HEAD -> (is_wrap s = 2 \/ is_wrap s = 6) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc10))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1)) R' M' pc'.
  Proof.
    intros s c r1 R M Hmode Hw Hhd HM HRC HX HJ RI. open_hje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_frame Mfr. unfold mapped in *.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia).
    assert (Hw1 : Z.land (is_wrap s) 1 = 0) by (clear - Hw; destruct Hw as [-> | ->]; reflexivity).
    assert (Hw1' : is_wrap s mod 2 = 0) by (clear - Hw; destruct Hw as [-> | ->]; reflexivity).
    arm_symexP hd_pins (ilSx [pc6p_disp] []) 30%nat [true; true] [RVal (ELit 0)]
      (@nil (Z * expr)) [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc10))) M s6p_rom) R' HR' Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "HBAD0 LEFT" G end.
    set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrP.a_inflate_11)) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
    set (c' := icset_msg c MSG_incorrect_header_check).
    assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_incorrect_header_check HM Hput)).
    assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
    { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof (icset_msg_facts c MSG_incorrect_header_check) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    arm_disp C HM2 Hfr R2 Hms2 G8' Hfr2.
    exists R2, M2, (arm6p_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
    + split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
      * unfold LX; cbn [w_s w_c w_r]. subst c'. rewrite E11. replace (is_wrap (iset_mode s BAD)) with (is_wrap s) by (destruct s; reflexivity).
        replace (is_wbits (iset_mode s BAD)) with (is_wbits s) by (destruct s; reflexivity). replace (is_flags (iset_mode s BAD)) with (is_flags s) by (destruct s; reflexivity).
        replace (is_mode (iset_mode s BAD)) with BAD by (destruct s; reflexivity).
        replace (is_havedict (iset_mode s BAD)) with (is_havedict s) by (destruct s; reflexivity).
        refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun _ => or_intror eq_refl)) (conj _ (conj _ (conj Xin (conj Xret (conj _ (conj Xhd (conj _ _))))))))); [live_mode_tac | | unfold MSG_incorrect_header_check; lia | bk_side | fg_side].
        destruct Xflags as [X0 | [(X1 & _ & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; destruct Hw as [E|E]; rewrite E in Xr0; discriminate Xr0
        | right; right; right; exact Xg4].
        split; [exact X1|]. split; [right; reflexivity | exact XO].
      * unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G8'].
        regs_via2 Hfr2 Hfr; first [ assumption
                                  | lazymatch goal with |- getr ?R2 27 = _ =>
                                      match goal with H : getr R2 27 = getr _ 26 |- _ => rewrite H, (Hfr (26%bv : reg) eq_refl); assumption end end
                                  | match goal with |- ?G => idtac "HBAD0 REG LEFT" G end].
    + subst M2 M1.
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
  Qed.
End GzHead1.
End FXG.
