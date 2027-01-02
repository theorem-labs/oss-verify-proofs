(*            (P2-E13,           ): the P twin of                 (          , E13), from        's rename draft
   (                  ), by                     the OS arm with a gz_header (cv_hd v = H <> 0) on the dsl plain
   image, + 0x3ac, and its piece from + 0xdf0 where TIME's code enters (os_core0_h, InflHdTm2p's OS0h word for word).
   After NEEDBITS(16) (       's InflGzOs1p loop): the xflags and os stores (InflHdOs1p.osh_head), the crc when on,
   INITBITS, mode := EXLEN, into EXLEN's code at + 0xec0 / + 0xeb0 (InflHdExl4p.exlen_core_lo_h / exlen_core_clear_h,
   under their EXTRAh). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzLibp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHcrc3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzCrcBp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzOsMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzOs1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzOs2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzOs3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdCom3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdTm1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdFl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExl2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExl3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExl4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdOs1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdOs2p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section ArmOSh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis EXTRAh : forall v s c r R M hb g, ictx v ->
    is_mode s = EXTRA -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_EXTRA (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.

  (** + 0xe94 .. EXLEN's code, for the state s1 the field left, mode := EXLEN, a header g1 *)
  Lemma osh_init_core : forall v s s1 c r R M1 hb g1, ictx v ->
    is_mode s = OS -> cv_hd v <> 0 -> hctx6 v hb g1 -> hrep6 M1 (cv_hd v) hb g1 -> is_head s1 = 0 ->
    0 <= is_check s1 < 2 ^ 64 -> 0 <= is_length s1 < 2 ^ 32 ->
    is_wrap s1 = is_wrap s -> is_wbits s1 = is_wbits s -> is_flags s1 = is_flags s -> is_havedict s1 = is_havedict s ->
    is_self_blk s1 = is_self_blk s -> is_window_blk s1 = is_window_blk s ->
    LMEM v (mkW s1 c r) M1 -> RETC v (mkW s1 c r) M1 -> LX v (mkW s c r) -> OLJE v c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xe8c))) M1 s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s1 c r) hb g1 M1
           (harm_EXLEN (mkW (iset_head (iset_mode s1 EXLEN) (cv_hd v)) c (irset_bits (irset_hold r 0) 0), g1)) R' M' pc'.
  Proof.
    intros v s s1 c r R M1 hb g1 C Hmode Hhd HC HR Hh0 Hck Hlr Ew Eb Ef Eh Esb Ewb HM HRC HX HJ RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof RI as RI0. open_rinv RI0.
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
    pose proof (hrep6_mframe v hb g1 (ir_put r) (ir_put r) M1 M2 HC HR ltac:(clear - Rpt0; lia) ltac:(clear - Rpl Rlf0; lia) HF2) as HR2.
    assert (SB : same_blocks s1 s2) by (subst s2; apply same_blocks_mode).
    assert (Hf2 : is_flags s2 = is_flags s) by (subst s2; exact Ef).
    assert (Hh2 : is_head s2 = 0) by (subst s2; apply is_head_m; exact Hh0).
    destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [F0 | F1].
    - destruct (os_init_clear v C s1 c r R M1 ltac:(rewrite Ef; exact F0) HM RI HJ) as (R1 & Hms1 & HF1 & HV1).
      destruct (exlen_core_clear_h EXTRAh v s2 c r2 R1 M2 hb g1 C eq_refl ltac:(rewrite Hf2; exact F0) Hhd HC HR2 Hh2
                  Hck Hlr HM2 HRC2 HX2 HF1 HV1 RI2 CI) as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (harm_post_chain v (mkW s1 c r) (mkW s2 c r2) hb g1 g1 M1 M2);
        [exact SB | exact (MFRAMEH_of_MFRAME_x v hb g1 _ _ M1 M2 HF2) | intros x Hx; exact Hx | exact HP | chp_t ..].
    - destruct (os_init_lo v C s1 c r R M1 ltac:(rewrite Ef; exact F1) HM RI HJ) as (R1 & Hms1 & HF1 & HV1 & G12).
      destruct (exlen_core_lo_h ROM ROMok CRC EXTRAh v s2 c r2 R1 M2 hb g1 C eq_refl ltac:(rewrite Hf2; exact F1) Hhd HC HR2 Hh2 Hck
                  ltac:(subst r2; cbn; lia) HM2 HRC2 HX2 HF1 HV1 G12 RI2 CI)
        as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (harm_post_chain v (mkW s1 c r) (mkW s2 c r2) hb g1 g1 M1 M2);
        [exact SB | exact (MFRAMEH_of_MFRAME_x v hb g1 _ _ M1 M2 HF2) | intros x Hx; exact Hx | exact HP | chp_t ..].
  Qed.

  (** after NEEDBITS(16): + 0xe28 .. the xflags / os stores .. EXLEN's code *)
  Lemma osh_tail_core : forall v s c r R M hb g, ictx v ->
    is_mode s = OS -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> OLJE v c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xe20))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M
           (harm_EXLEN (mkW (iset_head (iset_mode (os_s1 s (ir_hold r)) EXLEN) (cv_hd v)) c (irset_bits (irset_hold r 0) 0),
                        gzh_set_os (gzh_set_xflags g (Z.land (ir_hold r) 255)) (swrap32 (Z.shiftr (ir_hold r) 8)))) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX HJ RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    pose proof C as C0. open_ictx C0. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (osh_head v C s c r R M hb g Hhd HC HR HM RI HJ) as (R0 & Hms0 & HJ0).
    destruct (osh_mem_facts v C s c r M hb g HC HR HM HRC Hput ltac:(clear - Rhold64; lia)) as (HM0 & HRC0 & HR0 & HMF0).
    set (M0 := wbytes (wbytes M (zw (cv_hd v + 16)) (Z_to_le_bytes 4 (ir_hold r mod 256))) (zw (cv_hd v + 20))
                 (Z_to_le_bytes 4 (ir_hold r / 256))) in *.
    set (g1 := gzh_set_os (gzh_set_xflags g (Z.land (ir_hold r) 255)) (swrap32 (Z.shiftr (ir_hold r) 8))) in *.
    pose proof (hctx6_set_xos v hb g (Z.land (ir_hold r) 255) (swrap32 (Z.shiftr (ir_hold r) 8)) HC) as HC1. fold g1 in HC1.
    pose proof (os_s1_facts s (ir_hold r)) as (Ew & Eb & Ef & Em & Eh & Ek & Ed & El & Esb & Ewb).
    assert (REST : exists R' M' pc',
      msteps DPImg.psegs (mkst R0 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xe38))) M0 s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g1 M0
           (harm_EXLEN (mkW (iset_head (iset_mode (os_s1 s (ir_hold r)) EXLEN) (cv_hd v)) c (irset_bits (irset_hold r 0) 0), g1)) R' M' pc').
    { destruct (hcrc_on s) eqn:Hon.
      - assert (E1 : os_s1 s (ir_hold r) = iset_check s (icrc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)]))
          by (unfold os_s1; rewrite Hon; reflexivity).
        rewrite E1. clear E1.
        destruct (osh_tc_call v C s c r R0 M0 Hon Hwr Hck HM0 RI HJ0) as (R1 & Hms1 & HCC0 & HO).
        set (Mb := wbytes (wbytes M0 (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) in *.
        assert (AGb : agree_out (HOLE v) M0 Mb)
          by (unfold Mb; apply (hole_wbytes v C); [apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia] | lia | cbn; lia]).
        assert (Gb : forall x, M0 x <> None -> Mb x <> None) by (intros x Hx; unfold Mb; apply wbytes_grows; apply wbytes_grows; exact Hx).
        assert (D0 : cell DPImg.psegs Mb (cv_sp v - 224 + 116) 1 (ir_hold r))
          by (unfold Mb; apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | cbn; lia | cbn; lia]).
        assert (D1 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 1) 1 (ir_hold r / 2 ^ 8))
          by (replace (cv_sp v - 224 + 116 + 1) with (cv_sp v - 224 + 117) by lia; unfold Mb; apply cell_write_same; lia).
        pose proof (rdn2_cells Mb (cv_sp v - 224 + 116) (ir_hold r) (ir_hold r / 2 ^ 8) ltac:(lia) ltac:(lia) D0 D1) as Hrdn.
        remember (Z_to_le_bytes 1 (ir_hold r) ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)) as d eqn:Ed2 in Hrdn.
        assert (Hlen : length d = 2%nat) by (rewrite Ed2; reflexivity).
        assert (Emap : map bv_unsigned d = [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
          by abstract (rewrite Ed2, bytes2_val, !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.wrap8_mod, Z.shiftr_div_pow2 by lia; reflexivity).
        rewrite <- Hlen in Hrdn.
        assert (HCC : CCALL v (addr! (AddrP.f_inflate + 0xe70)) (is_check s) (Z.of_nat (length d)) R1) by (rewrite Hlen; exact HCC0).
        assert (Hret : ret_ok (zw (addr! (AddrP.f_inflate + 0xe70)))) by (apply ret_ok_lit; [lia | reflexivity]).
        destruct (gz_crc_call v C ROM ROMok CRC s c r R1 M0 Mb d _ (is_check s) Hck ltac:(rewrite Hlen; lia) Hret HM0 HRC0 RI AGb Gb Hrdn HCC)
          as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & HM3 & HRC3 & HF3 & HA).
        rewrite Emap in B10, HA.
        remember (icrc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)]) as A eqn:EA.
        assert (HO2 : OCALL v r R2).
        { unfold OCALL in HO |- *.
          repeat match goal with |- context [getr R2 ?k] => rewrite (Hfr2 k eq_refl) end.
          exact HO. }
        destruct (os_tc_post v C s c r R2 mem3 A HM3 RI HA B10 B2 HO2) as (R3 & Hms3 & HJ3).
        destruct (gz_check_mem v C s c r mem3 A RI HM3 HRC3) as (HMc & HRCc & HFc).
        pose proof (hrep6_mframe v hb g1 (ir_put r) (ir_put r) M0 mem3 HC1 HR0 ltac:(clear - Hput; lia) ltac:(clear - Hput; lia) HF3) as HR3.
        pose proof (hrep6_mframe v hb g1 (ir_put r) (ir_put r) mem3 _ HC1 HR3 ltac:(clear - Hput; lia) ltac:(clear - Hput; lia) HFc) as HRc.
        destruct (osh_init_core v s (iset_check s A) c r R3 _ hb g1 C Hmode Hhd HC1 HRc ltac:(cbn; exact Hh0) ltac:(cbn; lia) Hlr
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl HMc HRCc HX HJ3 RI CI)
          as (R' & M' & pc' & Hms4 & HP).
        exists R', M', pc'. split.
        { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
        apply (harm_post_chain v (mkW s c r) (mkW (iset_check s A) c r) hb g1 g1 M0 (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)));
          [split; [reflexivity | split; reflexivity] | | intros x Hx; exact Hx | exact HP | chp_t ..].
        exact (MFRAMEH_of_MFRAME_x v hb g1 _ _ _ _ (MFRAME_trans v _ _ _ _ _ _ HF3 HFc)).
      - assert (E1 : os_s1 s (ir_hold r) = s) by (unfold os_s1; rewrite Hon; reflexivity).
        rewrite E1. clear E1.
        destruct (osh_tail_off v C s c r R0 M0 Hon Hwr HM0 RI HJ0) as (R1 & Hms1 & HJ1).
        destruct (osh_init_core v s s c r R1 M0 hb g1 C Hmode Hhd HC1 HR0 Hh0 Hck Hlr eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                    HM0 HRC0 HX HJ1 RI CI) as (R' & M' & pc' & Hms2 & HP).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HP]. }
    destruct REST as (R' & M' & pc' & Hms1 & HP).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms0 | exact Hms1]|].
    apply (harm_post_chain v (mkW s c r) (mkW s c r) hb g g1 M M0); [apply same_blocks_refl | exact HMF0 | intros x Hx; exact Hx | exact HP | chp_t ..].
  Qed.

  (** the NEEDBITS result, from wherever the caller's walk reached (+ 0x3ac or + 0xdf0) *)
  Lemma osh_from_need : forall v s c r R M pc0 hb g, ictx v ->
    is_mode s = OS -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xe20))) M s6p_rom)
        /\ OLJE v c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_OS (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M pc0 hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX RI CI HN.
    pose proof HX as HX0. open_lx HX0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof RI as RI0. open_rinv RI0.
    destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
    - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb16).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (harm_OS_run_h s c r g (cv_hd v) Hhd r1 EN).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
      destruct (osh_tail_core v s c r1 R1 M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM1 HRC1 HX1 HJE RI1 CI) as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (harm_post_chain v (mkW s c r) (mkW s c r1) hb g g M M); [apply same_blocks_refl | | intros x Hx; exact Hx | exact HP | chp_t ..].
      cbn [w_r]. rewrite Q1. apply MFRAMEH_refl.
    - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (harm_OS_leave_h s c r g (cv_hd v) _ EN).
      exists R1, M, pc6p_leave. split; [exact Hms1|].
      apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r1)) M R1 M pc6p_leave HC Hh0 ltac:(cbn; lia)
               ltac:(cbn; rewrite Q1; lia) HR).
      cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
      split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
      split; [| split; [apply same_blocks_refl | exact HL1]].
      apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.

  (** TIME's code enters at + 0xdf0 (bits < 16 there): InflHdTm2p's OS0h, word for word *)
  Lemma os_core0_h : forall v s c r R M hb g, ictx v ->
    is_mode s = OS -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 -> ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xde8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_OS (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr Hb HM HRC HX HF HV RI CI.
    exact (osh_from_need v s c r R M _ hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX RI CI (os_need0 v C s c r R M Hb HM HRC HF HV RI CI)).
  Qed.

  Lemma os_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = OS -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3ac))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_OS (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX HF HV RI CI.
    exact (osh_from_need v s c r R M _ hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX RI CI (os_need v C s c r R M HM HRC HF HV RI CI)).
  Qed.

  Lemma dispatch_h_OS : forall v s c r g, is_mode s = OS ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_OS (mkW (iset_head s (cv_hd v)) c r, g).
  Proof.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with OS by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_OS_sim : harm_stmt OS.
  Proof.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_OS by exact Hmode.
    change (arm6p_pc OS) with (addr! (AddrP.f_inflate + 0x3ac)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (os_core_h v s c r R M hb g C Hmode Hhd HC HR (hc_sr_head s SR) (hc_sr_check s SR) (hc_sr_length_h s SR) HM HRC HX
             HF HV RI CI).
  Qed.
End ArmOSh.
End FXG.
