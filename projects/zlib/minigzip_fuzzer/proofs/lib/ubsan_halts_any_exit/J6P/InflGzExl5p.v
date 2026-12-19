(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/InflGzExl5.v (md5 cddff91c), by rename (                  --pname --mod FlGen6u=J6P.FlGen6p --mod FlInf6u=J6P.FlInf6p --mod IS6=DP.Zi.IS6P --mod ISLayout=J6S.ISLayout --mod IfShape=J6S.IfShape --mod IfSpec=J6S.IfSpec --mod InfcClPinvU=J6P.InfcClPinvP --mod InfcFfOk=J6S.InfcFfOk --mod InfcLlU=J6P.InfcLlP --mod InffastClPinvU=J6P.InffastClPinvP --mod InffastCtx=J6S.InffastCtx --mod InffastFastOk=J6S.InffastFastOk --mod InffastFfOk=J6S.InffastFfOk --mod InffastFrame=J6S.InffastFrame --mod InffastGfastOb=J6S.InffastGfastOb --mod InffastModel=J6S.InffastModel --mod InffastSafe=J6S.InffastSafe --mod InflCallC=J6U.InflCallC --mod InflDict6m=J6U.InflDict6m --mod InflInvC=J6U.InflInvC --mod InflMem=J6S.InflMem --mod InflWb0=J6U.InflWb0). NEW. *)
(* symoff: moved to the 1.4 link (zl14-85kb) *)
(*        (E12, 2026-10-30): the EXLEN arm (inflate + 0x454), and its pieces from + 0x1410 / + 0x13ec where OS's code enters
   (arm_EXLEN_core_lo / arm_EXLEN_core_clear). EXLEN's code falls into EXTRA's at + 0x14b8 with LFIX restored, so the rest
   is InflGzExt4.arm_EXTRA_core. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun InflateInvC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6cp InflGzHcrc3p InflGzExt4p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflGzExl1p InflGzExl2p InflGzExlMp InflGzExl3p InflGzExl4p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmN6p.   (* P4c: the N-forms *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Lemma el_s1_facts : forall s h,
  is_wrap (el_s1 s h) = is_wrap s /\ is_wbits (el_s1 s h) = is_wbits s /\ is_flags (el_s1 s h) = is_flags s
  /\ is_mode (el_s1 s h) = is_mode s /\ is_havedict (el_s1 s h) = is_havedict s /\ is_back (el_s1 s h) = is_back s
  /\ is_head (el_s1 s h) = is_head s /\ is_length (el_s1 s h) = wrap32 h
  /\ is_self_blk (el_s1 s h) = is_self_blk s /\ is_window_blk (el_s1 s h) = is_window_blk s.
Proof. intros s h. unfold el_s1. destruct (hcrc_on s); repeat split; reflexivity. Qed.


Section ArmEXLEN.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** after NEEDBITS(16): + 0x1470 .. EXTRA's code .. *)
  Lemma exl_tail_core : forall v s c r R M, ictx v ->
    is_mode s = EXLEN -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> 16 <= ir_bits r ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> ELJE v (is_flags s mod 2 ^ 32) c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0))) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hhd Hck Hb HM HRC HX HJ RI CI HN4.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    set (r2 := irset_bits (irset_hold r 0) 0).
    assert (RI2 : RINV (cv_NI v) (cv_NO v) r2).
    { clear - RI. destruct RI as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11). subst r2. destruct r; cbn in *.
      unfold RINV; cbn; repeat split; lia. }
    set (s2 := iset_mode (el_s1 s (ir_hold r)) EXTRA).
    pose proof (el_s1_facts s (ir_hold r)) as (Ew & Eb & Ef & Em & Eh & Ek & Ed & El & Esb & Ewb).
    assert (HX2 : LX v (mkW s2 c r2)).
    { apply (LX_step0 v s c r s2 c r2 HX NH NB); subst s2;
        first [ exact Ew | exact Eb | exact Ef | live_mode_tac | reflexivity | exact Xret | exact Xmsg | exact Eh
              | (change (bk_ok EXTRA (is_back (el_s1 s (ir_hold r)))); rewrite Ek; bk_side) ]. }
    assert (SB2 : same_blocks s s2).
    { subst s2. unfold same_blocks. change (is_self_blk (iset_mode (el_s1 s (ir_hold r)) EXTRA)) with (is_self_blk (el_s1 s (ir_hold r))).
      change (is_window_blk (iset_mode (el_s1 s (ir_hold r)) EXTRA)) with (is_window_blk (el_s1 s (ir_hold r))).
      change (is_wbits (iset_mode (el_s1 s (ir_hold r)) EXTRA)) with (is_wbits (el_s1 s (ir_hold r))).
      rewrite Esb, Ewb, Eb. split; [reflexivity | split; reflexivity]. }
    pose proof Hhd as Hhd2.
    assert (Hl2 : 0 <= is_length s2 < 2 ^ 32) by (subst s2; change (0 <= is_length (el_s1 s (ir_hold r)) < 2 ^ 32); rewrite El; apply wrap32_range).
    destruct (hcrc_on s) eqn:Hon.
    - destruct (exl_tail_crc v C ROM ROMok CRC s c r R M Hon Hhd Hwr Hck HM HRC RI CI HJ) as (R1 & M1 & Hms1 & HF1 & HV1 & HM1 & HRC1 & HFr1 & Hck1).
      destruct (arm_EXTRA_core ROM ROMok CRC CRCN v s2 c r2 R1 M1 C eq_refl Hhd2 Hck1 Hl2 HM1 HRC1 HX2 HF1 HV1 RI2 CI
                  ltac:(subst r2; irnorm; exact HN4))
        as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_chain v (mkW s c r) (mkW s2 c r2) M M1); [exact SB2 | exact HFr1 | exact HP].
    - destruct (exl_tail_nocrc v C s c r R M Hon Hhd Hwr HM RI HJ) as (R1 & Hms1 & HF1 & HV1).
      assert (Es1 : el_s1 s (ir_hold r) = iset_length s (wrap32 (ir_hold r))) by (unfold el_s1; rewrite Hon; reflexivity).
      set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))) in *.
      set (M1 := wbytes Ma (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) in *.
      assert (HMa : LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) Ma).
      { unfold Ma. rewrite exl_le4_wrap32.
        apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_length_h M (cv_S v) _ s (wrap32 (ir_hold r)) (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM1 : LMEM v (mkW s2 c r2) M1).
      { apply (LMEM_regs v s2 c r c r2 M1); [| reflexivity ..]. subst s2. rewrite Es1.
        apply (LMEM_store_scalar v C _ c r _ Ma 8 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_mode_h Ma (cv_S v) _ _ EXTRA (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HRC1 : RETC v (mkW s2 c r2) M1) by (subst M1 Ma; retc_tower C HRC).
      assert (Hck1 : 0 <= is_check s2 < 2 ^ 64) by (subst s2; rewrite Es1; exact Hck).
      destruct (arm_EXTRA_core ROM ROMok CRC CRCN v s2 c r2 R1 M1 C eq_refl Hhd2 Hck1 Hl2 HM1 HRC1 HX2 HF1 HV1 RI2 CI
                  ltac:(subst r2; irnorm; exact HN4))
        as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_chain v (mkW s c r) (mkW s2 c r2) M M1); [exact SB2 | | exact HP].
      cbn [w_r]. subst M1 Ma. change (ir_put r2) with (ir_put r).
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  (** the NEEDBITS result, from wherever the caller's walk reached (+ 0x454 or + 0x1410) *)
  Lemma exl_from_need : forall v s c r R M pc0, ictx v ->
    is_mode s = EXLEN -> Z.land (is_flags s) 1024 <> 0 -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom)
        /\ ELJE v (is_flags s mod 2 ^ 32) c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_EXLEN (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M pc0 C Hmode Hf Hhd Hck HM HRC HX RI CI HN HN4.
    pose proof HX as HX0. open_lx HX0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
    - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb16).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (arm_EXLEN_run s c r r1 Hf EN).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
      destruct (exl_tail_core v s c r1 R1 M C Hmode Hhd Hck Hb16 HM1 HRC1 HX1 HJE RI1 CI
                  ltac:(pose proof (NEEDBITS_next _ _ _ _ _ _ EN) as Nx; cbn [w_r] in Nx; lia)) as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HP].
    - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (arm_EXLEN_leave s c r _ Hf EN).
      exists R1, M, pc6p_leave. split; [exact Hms1|].
      cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
      split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
      split; [| split; [apply same_blocks_refl | exact HL1]].
      apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.

  (** OS's code enters at + 0x1410 (FEXTRA set; bits = 0 there) *)
  Lemma arm_EXLEN_core_lo : forall v s c r R M, ictx v ->
    is_mode s = EXLEN -> Z.land (is_flags s) 1024 <> 0 -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    getr R 12 = zw (is_flags s mod 2 ^ 32) -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xeb8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_EXLEN (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hf Hhd Hck Hb HM HRC HX HF HV G12 RI CI HN4.
    exact (exl_from_need v s c r R M _ C Hmode Hf Hhd Hck HM HRC HX RI CI (exl_need0 v C s c r R M Hb HM HRC HF HV G12 RI CI HN4) HN4).
  Qed.

  (** FEXTRA clear from + 0x13ec (OS's code enters here too) *)
  Lemma arm_EXLEN_core_clear : forall v s c r R M, ictx v ->
    is_mode s = EXLEN -> Z.land (is_flags s) 1024 = 0 -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xea8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_EXLEN (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hf Hhd Hck Hlr HM HRC HX HF HV RI CI HN4.
    pose proof HX as HX0. open_lx HX0. open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    rewrite (arm_EXLEN_skip_run s c r Hf).
    destruct (exl_clear v C s c r R M Hhd HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
    set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) in *.
    assert (HM1 : LMEM v (mkW (iset_mode s EXTRA) c r) M1).
    { apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M (cv_S v) _ s EXTRA (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HRC1 : RETC v (mkW (iset_mode s EXTRA) c r) M1) by (subst M1; retc_tower C HRC).
    assert (HX1 : LX v (mkW (iset_mode s EXTRA) c r)).
    { apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
    destruct (arm_EXTRA_core ROM ROMok CRC CRCN v (iset_mode s EXTRA) c r R1 M1 C eq_refl Hhd Hck Hlr HM1 HRC1 HX1 HF1 HV1 RI CI HN4)
      as (R' & M' & pc' & Hms2 & HP).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    apply (arm_post_chain v (mkW s c r) (mkW (iset_mode s EXTRA) c r) M M1); [apply same_blocks_mode | | exact HP].
    cbn [w_r]. subst M1.
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  Lemma arm_EXLEN_core : forall v s c r R M, ictx v ->
    is_mode s = EXLEN -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3b8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_EXLEN (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hhd Hck Hlr HM HRC HX HF HV RI CI HN4.
    destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [F0 | F1].
    - destruct (exl_skip v C s c r R M F0 HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
      destruct (arm_EXLEN_core_clear v s c r R1 M C Hmode F0 Hhd Hck Hlr HM HRC HX HF1 HV1 RI CI HN4) as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HP].
    - exact (exl_from_need v s c r R M _ C Hmode F1 Hhd Hck HM HRC HX RI CI (exl_need v C s c r R M F1 HM HRC HF HV RI CI HN4) HN4).
  Qed.

  Theorem arm_EXLEN_sim : arm_stmt0N EXLEN.   (* P4c: the N-form *)
  Proof.
    intros v w R M (HN4 & _) HD0 C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode. cbn [w_r] in HN4.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) EXLEN) with arm_EXLEN.
    change (arm6p_pc EXLEN) with (addr! (AddrP.f_inflate + 0x3b8)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (arm_EXLEN_core v s c r R M C Hmode HD0 (hc_sr_check s SR) (hc_sr_length s SR) HM HRC HX HF HV RI CI HN4).
  Qed.
End ArmEXLEN.
End FXG.
