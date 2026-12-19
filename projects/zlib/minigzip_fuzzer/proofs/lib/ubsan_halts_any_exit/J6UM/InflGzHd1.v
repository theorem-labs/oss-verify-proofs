(*        (E12, 2026-10-30): HEAD under a gzip-capable wrap (2 / 3 / 6 / 7), part 1: the model (arm_HEAD on the gzip
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
   header 1f 8b, and on an even wrap without it), the crc32(0, NULL, 0) call generic over its return address
   (gz_crcn_call), + 0xf18 .. + 0x1044 past the gzip test (hd_to_1044), and the even wrap's BAD from + 0x1044
   (hd_bad0_ok: "incorrect header check"). *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import Callee6c InflA_Head3.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Callee6u.
Import InflA_Head3.InflA_Head1.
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

Definition hd_pins : list (Z * expr) :=
  [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209);
   (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
   (20, EAdd (EVar 43%nat) (EVar 44%nat)); (27, EVar 36%nat); (12, EVar 41%nat)].

Section GzHead1.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6_clear M -> ROM M.
  Hypothesis CRCN : crc32_null_run6j ROM.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE in X;
    destruct X as (HF & G9 & G22 & G14 & G19 & G26 & G12); open_fixa HF.
  Ltac lfixa_close Hfr HR :=
    unfold LFIXa, INF_FRAME;
    repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- getr _ ?n = _ =>
      first [ rewrite (Hfr n eq_refl); assumption
            | let G := fresh "G" in symex_reg HR n as G; rewrite G; first [ reflexivity | assumption | apply zw_neg_mod | f_equal; lia ]
            | match goal with |- ?G => idtac "HD LFIXa LEFT" G end ]
    end.

  (** crc32(0, NULL, 0): a0 := 0, the callee-saved registers and everything outside the scratch kept *)
  Lemma gz_crcn_call : forall s c r R1 M ret, ret_ok (zw ret) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r ->
    getr R1 1 = zw ret -> getr R1 2 = zw (cv_sp v - 256) -> getr R1 11 = zw 0 ->
    exists R2 mem3,
      msteps s6u_segs (mkst R1 (Z_to_bv 64 AddrU.f_crc32) M s6u_rom) (mkst R2 (Z_to_bv 64 ret) mem3 s6u_rom)
      /\ getr R2 10 = zw 0 /\ getr R2 2 = zw (cv_sp v - 256)
      /\ (forall q : reg, reg_in q Callee6u.c_clob = false -> getr R2 q = getr R1 q)
      /\ LMEM v (mkW s c r) mem3 /\ RETC v (mkW s c r) mem3 /\ MFRAME v (ir_put r) (ir_put r) M mem3.
  Proof.
    intros s c r R1 M ret Hret HM HRC RI A1 A2 A11.
    open_ictx C. pose proof HM as HM0. open_lmem HM0. pose proof RI as RI0. open_rinv RI0. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (CRCN M R1 (cv_sp v - 256) (zw ret)) as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { unfold CRC_FR6J; clear - Csp; lia. }
    { clear - Csp; lia. }
    { intros x Hx. apply Mmap_f. unfold CRC_FR6J in Hx. clear - Hx. lia. }
    { apply ROMok. exact Mrod. }
    { exact Hret. }
    { exact A1. }
    { exact A2. }
    { exact A11. }
    change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) M mem3).
    { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6J in *. cbn in Hx |- *. clear - Hx. lia. }
    exists R2, mem3. split; [exact Hms2|]. split; [exact B10|]. split; [exact B2|]. split; [exact Hfr2|].
    split; [exact (LMEM_agree_scratch v C s c r M mem3 HM Hput AG' Hgrow)|].
    split; [exact (RETC_agree_scratch v C (mkW s c r) M mem3 HRC AG')|].
    split; [lia|]. split; [exact Hgrow|].
    intros x N1 N2 N3 N4. rewrite (AG x) by (unfold in_franges, CRC_FR6J, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity.
  Qed.

  (** + 0xf18 .. + 0x1044 when there is no gzip header (wrap & 2 = 0, or hold is not 1f 8b) *)
  Lemma hd_to_1044 : forall s c r1 R M, 0 < is_wrap s < 8 -> (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    LMEM v (mkW s c r1) M -> RINV (cv_NI v) (cv_NO v) r1 -> HJE v (is_wrap s) c r1 R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf0c))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1038))) M s6u_rom)
               /\ HJE v (is_wrap s) c r1 R1.
  Proof.
    intros s c r1 R M Hw Hng HM RI HJ. open_hje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    destruct (Z.eq_dec (Z.land (is_wrap s) 2) 0) as [W0 | W1].
    - arm_symexP hd_pins (ilSx [(addr! (AddrU.f_inflate + 0x1038))] []) 6%nat [true] (@nil (option expr))
        [(14, EVar 45%nat)] [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf0c))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "H1044a LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold HJE. split; [lfixa_close Hfr HR1|].
      repeat match goal with |- _ /\ _ => split end; lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end.
    - assert (Hh : ir_hold r1 <> 35615) by (destruct Hng as [E|E]; [contradiction | exact E]).
      arm_symexP hd_pins (ilSx [(addr! (AddrU.f_inflate + 0x1038))] []) 8%nat [false; true] (@nil (option expr))
        [(14, EVar 45%nat)] [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf0c))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "H1044b LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold HJE. split; [lfixa_close Hfr HR1|].
      repeat match goal with |- _ /\ _ => split end; lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end.
  Qed.

  (** an even wrap (2 / 6) without a gzip header: + 0x1044 .. + 0x10a4: "incorrect header check", mode := BAD .. + 0x170 *)
  Lemma hd_bad0_ok : forall s c r1 R M,
    is_mode s = HEAD -> (is_wrap s = 2 \/ is_wrap s = 6) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1038))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1)) R' M' pc'.
  Proof.
    intros s c r1 R M Hmode Hw Hhd HM HRC HX HJ RI. open_hje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_frame Mfr. unfold mapped in *.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia).
    assert (Hw1 : Z.land (is_wrap s) 1 = 0) by (clear - Hw; destruct Hw as [-> | ->]; reflexivity).
    assert (Hw1' : is_wrap s mod 2 = 0) by (clear - Hw; destruct Hw as [-> | ->]; reflexivity).
    arm_symexP hd_pins ilS 30%nat [true; true] [RVal (ELit 0); RVal (EVar 35%nat)]
      [(14, EVar 45%nat)] [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1038))) M s6u_rom) R' HR' Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "HBAD0 LEFT" G end.
    set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_11)) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
    set (c' := icset_msg c MSG_incorrect_header_check).
    assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_incorrect_header_check HM Hput)).
    assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
    { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof (icset_msg_facts c MSG_incorrect_header_check) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
    exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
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
      * symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (26%bv : reg) as G25'. symex_reg HR' (23%bv : reg) as G24'.
        unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
        regs_via2 Hfr2 Hfr; first [exact G18' | exact G25' | exact G24' | match goal with |- ?G => idtac "HBAD0 REG LEFT" G end].
    + subst M2 M1.
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
  Qed.
End GzHead1.
End FXG.
