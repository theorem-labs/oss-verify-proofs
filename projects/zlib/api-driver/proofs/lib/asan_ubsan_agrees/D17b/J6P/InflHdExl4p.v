(*         (P2-E13,           ): the P twin of                  (                            over        's rename
   draft): the arm at + 0x3b8, OS's entries + 0xec0 (FEXTRA set) / + 0xeb0 (clear), the tail + 0xef8, EXTRA's code + 0xf74;
   EXTRAh is InflHdExt5p.ext_core_h's P text (discharged by InflHdXsimp.extra_core_h). *)
(* E13 remainder (          ): the EXLEN arm with a gz_header, assembled (E12's InflGzExl5 with the header), under the
   Section hypothesis EXTRAh (         's ext_core_h text). F3 (          , 10-31): the chain points carry harm_post's
   CLRS (InflHd3.chp); the FEXTRA-clear one by chp_clear (the extra buffer keeps its bytes past head->extra := NULL). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Check1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzChkp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHcrc2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHcrc3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzLibp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExt1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExl2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExlMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExl3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExl4p.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExl2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExl3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflHdOrd.   (* F3 (          , 10-31): hkp_EXTRA *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section ArmEXLENh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  (** EXTRA with a header from + 0xf74: InflHdExt5p.ext_core_h (         's InflHdExt5.ext_core_h on P), word for word *)
  Hypothesis EXTRAh : forall v s c r R M hb g, ictx v ->
    is_mode s = EXTRA -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_EXTRA (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.

  (** after NEEDBITS(16): + 0xef8 .. EXTRA's code, a header *)
  Lemma exlh_tail_core : forall v s c r R M hb g, ictx v ->
    is_mode s = EXLEN -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 16 <= ir_bits r ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> ELJE v (is_flags s mod 2 ^ 32) c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M
           (harm_EXTRA (mkW (iset_head (iset_mode (el_s1 s (ir_hold r)) EXTRA) (cv_hd v)) c (irset_bits (irset_hold r 0) 0),
                        gzh_set_extra_len g (wrap32 (ir_hold r)))) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hb HM HRC HX HJ RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof C as C0. open_ictx C0. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    set (r2 := irset_bits (irset_hold r 0) 0).
    assert (RI2 : RINV (cv_NI v) (cv_NO v) r2).
    { clear - RI. destruct RI as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11). subst r2. destruct r; cbn in *.
      unfold RINV; cbn; repeat split; lia. }
    set (s2 := iset_mode (el_s1 s (ir_hold r)) EXTRA).
    set (g1 := gzh_set_extra_len g (wrap32 (ir_hold r))).
    pose proof (hctx6_set_extra_len v hb g (wrap32 (ir_hold r)) HC) as HC1. fold g1 in HC1.
    pose proof (exlh_el_s1_facts s (ir_hold r)) as (Ew & Eb & Ef & Em & Eh & Ek & Ed & El & Esb & Ewb).
    assert (HX2 : LX v (mkW s2 c r2)).
    { apply (LX_step0 v s c r s2 c r2 HX NH NB); subst s2;
        first [ exact Ew | exact Eb | exact Ef | live_mode_tac | reflexivity | exact Xret | exact Xmsg | exact Eh
              | (change (bk_ok EXTRA (is_back (el_s1 s (ir_hold r)))); rewrite Ek; bk_side) ]. }
    assert (SB2 : same_blocks s s2).
    { subst s2. unfold same_blocks. change (is_self_blk (iset_mode (el_s1 s (ir_hold r)) EXTRA)) with (is_self_blk (el_s1 s (ir_hold r))).
      change (is_window_blk (iset_mode (el_s1 s (ir_hold r)) EXTRA)) with (is_window_blk (el_s1 s (ir_hold r))).
      change (is_wbits (iset_mode (el_s1 s (ir_hold r)) EXTRA)) with (is_wbits (el_s1 s (ir_hold r))).
      rewrite Esb, Ewb, Eb. split; [reflexivity | split; reflexivity]. }
    assert (Hl2 : 0 <= is_length s2 < 2 ^ 32) by (subst s2; change (0 <= is_length (el_s1 s (ir_hold r)) < 2 ^ 32); rewrite El; apply wrap32_range).
    assert (Hh2 : is_head s2 = 0) by (subst s2; apply is_head_m, is_head_el_s1; exact Hh0).
    destruct (hcrc_on s) eqn:Hon.
    - (* the header crc *)
      destruct (exlh_tc_call v C s c r R M hb g Hon Hhd HC HR Hwr Hck HM RI HJ) as (R1 & Hms1 & HCl).
      change (wbytes (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v + 32)) (Z_to_le_bytes 4 (ir_hold r)))
                (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)))
        with (exlh_mb v M (ir_hold r)) in Hms1.
      destruct (exlh_tc_crc v C ROM ROMok CRC s c r R1 M hb g Hck HC HR HM HRC RI HCl)
        as (R2 & mem3 & Hms2 & B10 & B2 & P25 & P8 & P3 & P4 & P21 & P24 & P19 & P9 & P18 & P22 & P23 & P26 & HM3 & HRC3 & HR3 & HMF3 & HA).
      destruct (exl_tc_post v C s c r R2 mem3 _ HM3 RI HA B10 B2 P25 P8 P3 P4 P21 P24 P19 P9 P18 P26) as (R3 & Hms3 & HF3 & HV3).
      destruct (exl_tail_mem v C _ _ c r mem3 mem3 HA RI HM3 HRC3 (MFRAME_refl v _ mem3)) as (HMd & HRCd & HFd).
      set (M4 := wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 (exl_crc2 s (ir_hold r)))) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) in *.
      assert (Es2 : s2 = iset_mode (iset_check (iset_length s (wrap32 (ir_hold r))) (exl_crc2 s (ir_hold r))) EXTRA)
        by (subst s2; rewrite (el_s1_on s (ir_hold r) Hon); reflexivity).
      assert (HM4 : LMEM v (mkW s2 c r2) M4) by (rewrite Es2; exact HMd).
      assert (HRC4 : RETC v (mkW s2 c r2) M4) by (rewrite Es2; exact HRCd).
      pose proof (hrep6_mframe v hb g1 (ir_put r) (ir_put r) mem3 M4 HC1 HR3 ltac:(clear - Hput; lia) ltac:(clear - Hput; lia) HFd) as HR4.
      assert (Hck4 : 0 <= is_check s2 < 2 ^ 64).
      { rewrite Es2. change (is_check (iset_mode (iset_check (iset_length s (wrap32 (ir_hold r))) (exl_crc2 s (ir_hold r))) EXTRA))
          with (exl_crc2 s (ir_hold r)). clear - HA. lia. }
      destruct (EXTRAh v s2 c r2 R3 M4 hb g1 C eq_refl Hhd HC1 HR4 Hh2 Hck4 Hl2 HM4 HRC4 HX2 HF3 HV3 RI2 CI)
        as (R' & M' & pc' & Hms4 & HP).
      exists R', M', pc'. split.
      { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
      apply (harm_post_chain v (mkW s c r) (mkW s2 c r2) hb g g1 M M4); [exact SB2 | | intros x Hx; exact Hx | exact HP | chp_t ..].
      cbn [w_r]. change (ir_put r2) with (ir_put r).
      exact (MFRAMEH_trans v hb g g _ _ _ M mem3 M4 HMF3 (MFRAMEH_of_MFRAME_x v hb g _ _ mem3 M4 HFd) (fun x Hx => Hx)).
    - (* no header crc *)
      destruct (exlh_tail_nocrc v C s c r R M hb g Hon Hhd HC HR Hwr HM RI HJ) as (R1 & Hms1 & HF1 & HV1).
      destruct (exlh_nocrc_facts v C s c r M hb g HC HR HM HRC Hput) as (HM1 & HRC1 & HR1 & HMF1).
      assert (Es1 : el_s1 s (ir_hold r) = iset_length s (wrap32 (ir_hold r))) by (unfold el_s1; rewrite Hon; reflexivity).
      assert (Es2 : s2 = iset_mode (iset_length s (wrap32 (ir_hold r))) EXTRA) by (subst s2; rewrite Es1; reflexivity).
      rewrite <- Es2 in HM1, HRC1.
      assert (Hck1 : 0 <= is_check s2 < 2 ^ 64) by (rewrite Es2; exact Hck).
      destruct (EXTRAh v s2 c r2 R1 _ hb g1 C eq_refl Hhd HC1 HR1 Hh2 Hck1 Hl2 HM1 HRC1 HX2 HF1 HV1 RI2 CI)
        as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (harm_post_chain v (mkW s c r) (mkW s2 c r2) hb g g1 M
               (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v + 32)) (Z_to_le_bytes 4 (ir_hold r)))
                       (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)));
        [exact SB2 | cbn [w_r]; change (ir_put r2) with (ir_put r); exact HMF1 | intros x Hx; exact Hx | exact HP | chp_t ..].
  Qed.

  (** the NEEDBITS result, from wherever the caller's walk reached (+ 0x3b8 or + 0xec0) *)
  Lemma exlh_from_need : forall v s c r R M pc0 hb g, ictx v ->
    is_mode s = EXLEN -> Z.land (is_flags s) 1024 <> 0 -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom)
        /\ ELJE v (is_flags s mod 2 ^ 32) c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_EXLEN (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M pc0 hb g C Hmode Hf Hhd HC HR Hh0 Hck HM HRC HX RI CI HN.
    pose proof HX as HX0. open_lx HX0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof RI as RI0. open_rinv RI0.
    destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
    - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb16).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (harm_EXLEN_run_h s c r g (cv_hd v) Hhd r1 Hf EN).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
      destruct (exlh_tail_core v s c r1 R1 M hb g C Hmode Hhd HC HR Hh0 Hck Hb16 HM1 HRC1 HX1 HJE RI1 CI) as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (harm_post_chain v (mkW s c r) (mkW s c r1) hb g g M M); [apply same_blocks_refl | | intros x Hx; exact Hx | exact HP | chp_t ..].
      cbn [w_r]. rewrite Q1. apply MFRAMEH_refl.
    - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (harm_EXLEN_leave_h s c r g (cv_hd v) _ Hf EN).
      exists R1, M, pc6p_leave. split; [exact Hms1|].
      apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r1)) M R1 M pc6p_leave HC Hh0 ltac:(cbn; lia)
               ltac:(cbn; rewrite Q1; lia) HR).
      cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
      split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
      split; [| split; [apply same_blocks_refl | exact HL1]].
      apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.

  (** OS's code enters at + 0xec0 (FEXTRA set; bits < 16 there) *)
  Lemma exlen_core_lo_h : forall v s c r R M hb g, ictx v ->
    is_mode s = EXLEN -> Z.land (is_flags s) 1024 <> 0 -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    getr R 12 = zw (is_flags s mod 2 ^ 32) -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xeb8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_EXLEN (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hf Hhd HC HR Hh0 Hck Hb HM HRC HX HF HV G12 RI CI.
    exact (exlh_from_need v s c r R M _ hb g C Hmode Hf Hhd HC HR Hh0 Hck HM HRC HX RI CI (exl_need0 v C s c r R M Hb HM HRC HF HV G12 RI CI)).
  Qed.

  (** FEXTRA clear from + 0xeb0 (OS's code enters here too) *)
  Lemma exlen_core_clear_h : forall v s c r R M hb g, ictx v ->
    is_mode s = EXLEN -> Z.land (is_flags s) 1024 = 0 -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xea8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_EXLEN (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hf Hhd HC HR Hh0 Hck Hlr HM HRC HX HF HV RI CI.
    pose proof HX as HX0. open_lx HX0. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    rewrite (harm_EXLEN_skip_h s c r g (cv_hd v) Hhd Hf).
    destruct (exlh_clear v C s c r R M hb g Hhd HC HR HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
    destruct (exlh_clear_facts v C s c r M hb g HC HR HM HRC Hput) as (HM1 & HRC1 & HR1 & HMF1).
    assert (HX1 : LX v (mkW (iset_mode s EXTRA) c r)).
    { apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
    destruct (EXTRAh v (iset_mode s EXTRA) c r R1 _ hb (gzh_set_extra g None) C eq_refl Hhd (hctx6_extra_null v hb g HC) HR1
                (is_head_m s _ Hh0) Hck Hlr HM1 HRC1 HX1 HF1 HV1 RI CI) as (R' & M' & pc' & Hms2 & HP).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    apply (harm_post_chain v (mkW s c r) (mkW (iset_mode s EXTRA) c r) hb g (gzh_set_extra g None) M
             (wbytes (wbytes M (zw (cv_hd v + 24)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)));
      [apply same_blocks_mode | exact HMF1 | intros x Hx; exact (hfp6_extra_null _ hb g x Hx) | exact HP | exact HC
      | | left; reflexivity | left; reflexivity].
    (* F3: the extra buffer, cleared by the struct store, keeps its bytes *)
    pose proof (hrep6_obufs v M hb g HR) as (Bx0 & _ & _). pose proof HR as (HH0 & _ & HH80 & _).
    pose proof (ic_S _ C) as CS.
    apply (chp_clear v hb g _ [(cv_hd v + 24, 8); (cv_S v + 8, 4)] M);
      [ exact HC | exact Bx0 | apply obuf_x_hfp | intros x Hx; exact (proj1 (hfp6_clear_x v hb g x HC Hx))
      | agree_wb_t | intros x Hx; apply wbytes_grows, wbytes_grows, Hx
      | intros x Hx; cbn in Hx; lia | intros x Hx; exact (proj2 (hfp6_clear_x v hb g x HC Hx))
      | exact (InflHdOrd.hkp_EXTRA (mkW (iset_head (iset_mode s EXTRA) (cv_hd v)) c r, gzh_set_extra g None)) ].
  Qed.

  Lemma exlen_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = EXLEN -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3b8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_EXLEN (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX HF HV RI CI.
    destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [F0 | F1].
    - destruct (exl_skip v C s c r R M F0 HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
      destruct (exlen_core_clear_h v s c r R1 M hb g C Hmode F0 Hhd HC HR Hh0 Hck Hlr HM HRC HX HF1 HV1 RI CI) as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HP].
    - exact (exlh_from_need v s c r R M _ hb g C Hmode F1 Hhd HC HR Hh0 Hck HM HRC HX RI CI (exl_need v C s c r R M F1 HM HRC HF HV RI CI)).
  Qed.

  Lemma dispatch_h_EXLEN : forall v s c r g, is_mode s = EXLEN ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_EXLEN (mkW (iset_head s (cv_hd v)) c r, g).
  Proof.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with EXLEN by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_EXLEN_sim : harm_stmt EXLEN.
  Proof.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_EXLEN by exact Hmode.
    change (arm6p_pc EXLEN) with (addr! (AddrP.f_inflate + 0x3b8)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (exlen_core_h v s c r R M hb g C Hmode Hhd HC HR (hc_sr_head s SR) (hc_sr_check s SR) (hc_sr_length_h s SR) HM HRC HX
             HF HV RI CI).
  Qed.
End ArmEXLENh.
End FXG.
