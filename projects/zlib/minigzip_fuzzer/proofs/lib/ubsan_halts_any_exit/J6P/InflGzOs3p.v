(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/InflGzOs3.v (md5 b7ce2913), by rename (                  --pname --mod FlGen6u=J6P.FlGen6p --mod FlInf6u=J6P.FlInf6p --mod IS6=DP.Zi.IS6P --mod ISLayout=J6S.ISLayout --mod IfShape=J6S.IfShape --mod IfSpec=J6S.IfSpec --mod InfcClPinvU=J6P.InfcClPinvP --mod InfcFfOk=J6S.InfcFfOk --mod InfcLlU=J6P.InfcLlP --mod InffastClPinvU=J6P.InffastClPinvP --mod InffastCtx=J6S.InffastCtx --mod InffastFastOk=J6S.InffastFastOk --mod InffastFfOk=J6S.InffastFfOk --mod InffastFrame=J6S.InffastFrame --mod InffastGfastOb=J6S.InffastGfastOb --mod InffastModel=J6S.InffastModel --mod InffastSafe=J6S.InffastSafe --mod InflCallC=J6U.InflCallC --mod InflDict6m=J6U.InflDict6m --mod InflInvC=J6U.InflInvC --mod InflMem=J6S.InflMem --mod InflWb0=J6U.InflWb0). NEW. *)
(* symoff: moved to the 1.4 link (zl14-85kb) *)
(*        (E12, 2026-10-30): the OS arm (inflate + 0x448), and its piece from + 0x12ec where TIME's code enters
   (arm_OS_core0). OS's code falls into EXLEN's at + 0x1410 / + 0x13ec with mode = EXLEN, so the rest is
   InflGzExl5.arm_EXLEN_core_lo / arm_EXLEN_core_clear. The crc branch keeps the crc value a variable (A): the kernel
   never meets a concrete crc. *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6cp InflGzLibp InflGzExl3p InflGzHcrc3p InflGzExt4p InflGzExl5p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflGzCrcBp InflGzOsMp InflGzOs1p InflGzOs2p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmN6p.   (* P4c: the N-forms *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section ArmOS.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** + 0x13d0 .. EXLEN's code, for the state s1 the field left (check maybe updated), mode := EXLEN *)
  Lemma os_init_core : forall v s s1 c r R M1, ictx v ->
    is_mode s = OS -> cv_hd v = 0 -> 0 <= is_check s1 < 2 ^ 64 -> 0 <= is_length s1 < 2 ^ 32 ->
    is_wrap s1 = is_wrap s -> is_wbits s1 = is_wbits s -> is_flags s1 = is_flags s -> is_havedict s1 = is_havedict s ->
    is_self_blk s1 = is_self_blk s -> is_window_blk s1 = is_window_blk s ->
    LMEM v (mkW s1 c r) M1 -> RETC v (mkW s1 c r) M1 -> LX v (mkW s c r) -> OLJE v c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xe8c))) M1 s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s1 c r) M1 (arm_EXLEN (mkW (iset_mode s1 EXLEN) c (irset_bits (irset_hold r 0) 0))) R' M' pc'.
  Proof.
    intros v s s1 c r R M1 C Hmode Hhd Hck Hlr Ew Eb Ef Eh Esb Ewb HM HRC HX HJ RI CI HN4.
    pose proof HX as HX0. open_lx HX0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    set (r2 := irset_bits (irset_hold r 0) 0).
    assert (RI2 : RINV (cv_NI v) (cv_NO v) r2).
    { clear - RI. destruct RI as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11). subst r2. destruct r; cbn in *.
      unfold RINV; cbn; repeat split; lia. }
    set (s2 := iset_mode s1 EXLEN).
    assert (HX2 : LX v (mkW s2 c r2)).
    { apply (LX_step0 v s c r s2 c r2 HX NH NB); subst s2;
        first [ exact Ew | exact Eb | exact Ef | live_mode_tac | reflexivity | exact Xret | exact Xmsg | exact Eh | bk_side ]. }
    destruct (gz_mode_mem v C s1 c r M1 EXLEN RI HM HRC) as (HM2 & HRC2 & HF2).
    change (Z_to_le_bytes 4 EXLEN) with (Z_to_le_bytes 4 16184) in HM2, HRC2, HF2.
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16184)) in *.
    assert (SB : same_blocks s1 s2) by (subst s2; apply same_blocks_mode).
    assert (Hf2 : is_flags s2 = is_flags s) by (subst s2; exact Ef).
    destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [F0 | F1].
    - destruct (os_init_clear v C s1 c r R M1 ltac:(rewrite Ef; exact F0) HM RI HJ) as (R1 & Hms1 & HF1 & HV1).
      destruct (arm_EXLEN_core_clear ROM ROMok CRC CRCN v s2 c r2 R1 M2 C eq_refl ltac:(rewrite Hf2; exact F0) Hhd Hck Hlr HM2 HRC2 HX2 HF1 HV1 RI2 CI
                  ltac:(subst r2; irnorm; exact HN4))
        as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_chain v (mkW s1 c r) (mkW s2 c r2) M1 M2); [exact SB | exact HF2 | exact HP].
    - destruct (os_init_lo v C s1 c r R M1 ltac:(rewrite Ef; exact F1) HM RI HJ) as (R1 & Hms1 & HF1 & HV1 & G12).
      destruct (arm_EXLEN_core_lo ROM ROMok CRC CRCN v s2 c r2 R1 M2 C eq_refl ltac:(rewrite Hf2; exact F1) Hhd Hck ltac:(subst r2; cbn; lia)
                  HM2 HRC2 HX2 HF1 HV1 G12 RI2 CI ltac:(subst r2; irnorm; exact HN4))
        as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_chain v (mkW s1 c r) (mkW s2 c r2) M1 M2); [exact SB | exact HF2 | exact HP].
  Qed.

  (** after NEEDBITS(16): + 0x1348 .. EXLEN's code *)
  Lemma os_tail_core : forall v s c r R M, ictx v ->
    is_mode s = OS -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> OLJE v c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xe20))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_EXLEN (mkW (iset_mode (os_s1 s (ir_hold r)) EXLEN) c (irset_bits (irset_hold r 0) 0))) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hhd Hck Hlr HM HRC HX HJ RI CI HN4.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    destruct (hcrc_on s) eqn:Hon.
    - assert (E1 : os_s1 s (ir_hold r) = iset_check s (icrc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)]))
        by (unfold os_s1; rewrite Hon; reflexivity).
      rewrite E1. clear E1.
      destruct (os_tc_call v C s c r R M Hon Hhd Hwr Hck HM RI HJ) as (R1 & Hms1 & HC & HO).
      open_ictx C. pose proof RI as RI0. open_rinv RI0.
      set (Mb := wbytes (wbytes M (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) in *.
      assert (AGb : agree_out (HOLE v) M Mb)
        by (unfold Mb; apply (hole_wbytes v C); [apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia] | lia | cbn; lia]).
      assert (Gb : forall x, M x <> None -> Mb x <> None) by (intros x Hx; unfold Mb; apply wbytes_grows; apply wbytes_grows; exact Hx).
      assert (D0 : cell DPImg.psegs Mb (cv_sp v - 224 + 116) 1 (ir_hold r))
        by (unfold Mb; apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | cbn; lia | cbn; lia]).
      assert (D1 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 1) 1 (ir_hold r / 2 ^ 8))
        by (replace (cv_sp v - 224 + 116 + 1) with (cv_sp v - 224 + 117) by lia; unfold Mb; apply cell_write_same; lia).
      pose proof (rdn2_cells Mb (cv_sp v - 224 + 116) (ir_hold r) (ir_hold r / 2 ^ 8) ltac:(lia) ltac:(lia) D0 D1) as Hrdn.
      remember (Z_to_le_bytes 1 (ir_hold r) ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)) as d eqn:Ed in Hrdn.
      assert (Hlen : length d = 2%nat) by (rewrite Ed; reflexivity).
      assert (Emap : map bv_unsigned d = [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
        by (rewrite Ed, bytes2_val, !wrap8_mod, Z.shiftr_div_pow2 by lia; reflexivity).
      rewrite <- Hlen in Hrdn.
      assert (HCC : CCALL v (addr! (AddrP.f_inflate + 0xe70)) (is_check s) (Z.of_nat (length d)) R1) by (rewrite Hlen; exact HC).
      assert (Hret : ret_ok (zw (addr! (AddrP.f_inflate + 0xe70)))) by (apply ret_ok_lit; [lia | reflexivity]).
      destruct (gz_crc_call v C ROM ROMok CRC s c r R1 M Mb d _ (is_check s) Hck ltac:(rewrite Hlen; lia) Hret HM HRC RI AGb Gb Hrdn HCC)
        as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & HM3 & HRC3 & HF3 & HA).
      rewrite Emap in B10, HA.
      remember (icrc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)]) as A eqn:EA.
      assert (HO2 : OCALL v r R2).
      { unfold OCALL in HO |- *.
        repeat match goal with |- context [getr R2 ?k] => rewrite (Hfr2 k eq_refl) end.
        exact HO. }
      destruct (os_tc_post v C s c r R2 mem3 A HM3 RI HA B10 B2 HO2) as (R3 & Hms3 & HJ3).
      destruct (gz_check_mem v C s c r mem3 A RI HM3 HRC3) as (HMc & HRCc & HFc).
      destruct (os_init_core v s (iset_check s A) c r R3 _ C Hmode Hhd ltac:(cbn; lia) Hlr
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl HMc HRCc HX HJ3 RI CI HN4)
        as (R' & M' & pc' & Hms4 & HP).
      exists R', M', pc'. split.
      { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
      apply (arm_post_chain v (mkW s c r) (mkW (iset_check s A) c r) M (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A))); [split; [reflexivity | split; reflexivity] | | exact HP].
      exact (MFRAME_trans v _ _ _ _ _ _ HF3 HFc).
    - assert (E1 : os_s1 s (ir_hold r) = s) by (unfold os_s1; rewrite Hon; reflexivity).
      rewrite E1. clear E1.
      destruct (os_tail_off v C s c r R M Hon Hhd Hwr HM RI HJ) as (R1 & Hms1 & HJ1).
      destruct (os_init_core v s s c r R1 M C Hmode Hhd Hck Hlr eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl HM HRC HX HJ1 RI CI HN4)
        as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HP].
  Qed.

  (** the NEEDBITS result, from wherever the caller's walk reached (+ 0x448 or + 0x12ec) *)
  Lemma os_from_need : forall v s c r R M pc0, ictx v ->
    is_mode s = OS -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xe20))) M s6p_rom)
        /\ OLJE v c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_OS (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M pc0 C Hmode Hhd Hck Hlr HM HRC HX RI CI HN HN4.
    pose proof HX as HX0. open_lx HX0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
    - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb16).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (arm_OS_run s c r r1 EN).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
      destruct (os_tail_core v s c r1 R1 M C Hmode Hhd Hck Hlr HM1 HRC1 HX1 HJE RI1 CI
                  ltac:(pose proof (NEEDBITS_next _ _ _ _ _ _ EN) as Nx; cbn [w_r] in Nx; lia)) as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HP].
    - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (arm_OS_leave s c r _ EN).
      exists R1, M, pc6p_leave. split; [exact Hms1|].
      cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
      split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
      split; [| split; [apply same_blocks_refl | exact HL1]].
      apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.

  (** TIME's code enters at + 0x12ec (bits = 0 there) *)
  Lemma arm_OS_core0 : forall v s c r R M, ictx v ->
    is_mode s = OS -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 -> ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xde8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_OS (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hhd Hck Hlr Hb HM HRC HX HF HV RI CI HN4.
    exact (os_from_need v s c r R M _ C Hmode Hhd Hck Hlr HM HRC HX RI CI (os_need0 v C s c r R M Hb HM HRC HF HV RI CI HN4) HN4).
  Qed.

  Lemma arm_OS_core : forall v s c r R M, ictx v ->
    is_mode s = OS -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3ac))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_OS (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hhd Hck Hlr HM HRC HX HF HV RI CI HN4.
    exact (os_from_need v s c r R M _ C Hmode Hhd Hck Hlr HM HRC HX RI CI (os_need v C s c r R M HM HRC HF HV RI CI HN4) HN4).
  Qed.

  (* P4c: the N-form (next past the pad) *)
  Theorem arm_OS_sim : arm_stmt0N OS.
  Proof.
    intros v w R M (HN4 & _) HD0 C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode. cbn [w_r] in HN4.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) OS) with arm_OS.
    change (arm6p_pc OS) with (addr! (AddrP.f_inflate + 0x3ac)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (arm_OS_core v s c r R M C Hmode HD0 (hc_sr_check s SR) (hc_sr_length s SR) HM HRC HX HF HV RI CI HN4).
  Qed.
End ArmOS.
End FXG.
