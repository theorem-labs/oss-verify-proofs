(*            (P2-E13,           ): the P twin of                 (          , E13), from        's rename draft
   (                  ), by                     the FLAGS arm with a gz_header on the dsl plain image, assembled
   (       's InflGzFl3p with the header): method 8 and no reserved flag (flh_ok_core: flags and text stores, the crc
   when on, TIME), the two BAD paths (InflGzFl3p's, no header store), the leave; flags_core_h from + 0x340 and
   harm_FLAGS_sim, both under InflHdTm2p's OS0h. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzTm1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzTm2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzFlMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzFl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzFl2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzFl3p.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdTm2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdFl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdFl2p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma is_head_fl_s1 : forall s h, is_head s = 0 -> is_head (fl_s1 s h) = 0. Proof. intros [] h E; exact E. Qed.

Section ArmFLAGSh3.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis OS0h : forall v s c r R M hb g, ictx v ->
    is_mode s = OS -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 -> ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xde8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_OS (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.

  (** method 8, no reserved flags: + 0x384 .. TIME's loop, a header *)
  Lemma flh_ok_core : forall v s c r R M hb g, ictx v ->
    is_mode s = FLAGS -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 = 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> FLJE v c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x384))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M
           (harm_TIME (mkW (iset_head (iset_mode (fl_s2 s (ir_hold r)) TIME) (cv_hd v)) c (irset_bits (irset_hold r 0) 0),
                       gzh_set_text g (Z.land (Z.shiftr (ir_hold r) 8) 1))) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr Hm Hf HM HRC HX HJ RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    destruct (flh_mem_facts v C s c r M hb g HC HR HM HRC RI) as (HM1 & HRC1 & HR1 & HMF1).
    set (M1 := wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v))
                 (Z_to_le_bytes 4 (ir_hold r mod 2 ^ 9 / 2 ^ 8))) in *.
    set (g1 := gzh_set_text g (Z.land (Z.shiftr (ir_hold r) 8) 1)) in *.
    pose proof (hctx6_set_text v hb g (Z.land (Z.shiftr (ir_hold r) 8) 1) HC) as HC1. fold g1 in HC1.
    assert (SB1 : same_blocks s (fl_s1 s (ir_hold r))) by (split; [reflexivity | split; reflexivity]).
    assert (Hon : hcrc_on (fl_s1 s (ir_hold r)) = negb (Z.land (ir_hold r) 512 =? 0) && negb (Z.land (is_wrap s) 4 =? 0)).
    { unfold hcrc_on. change (is_flags (fl_s1 s (ir_hold r))) with (swrap32 (ir_hold r)).
      change (is_wrap (fl_s1 s (ir_hold r))) with (is_wrap s). rewrite land_swrap32 by lia. reflexivity. }
    assert (Hh1 : is_head (fl_s1 s (ir_hold r)) = 0) by (apply is_head_fl_s1; exact Hh0).
    pose proof C as C0. open_ictx C0. pose proof RI as RI0. open_rinv RI0.
    destruct (Z.eq_dec (Z.land (ir_hold r) 512) 0) as [F0 | F1];
      [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0 | W1]].
    1, 2: assert (E1 : fl_s2 s (ir_hold r) = fl_s1 s (ir_hold r))
            by (unfold fl_s2; rewrite Hon; first [rewrite (proj2 (Z.eqb_eq _ _) F0) | rewrite (proj2 (Z.eqb_eq _ _) W0), andb_false_r]; reflexivity);
          rewrite E1; clear E1;
          destruct (flh_off v C s c r R M hb g Hm Hf ltac:(first [left; exact F0 | right; exact W0]) Hhd HC HR Hwr HM RI HJ)
            as (R1 & Hms1 & HJ1);
          destruct (flh_init_core ROM ROMok CRC OS0h v s (fl_s1 s (ir_hold r)) c r R1 M1 hb g1 C Hmode Hhd HC1 HR1 Hh1 Hck Hlr
                      eq_refl eq_refl (swrap32_range (ir_hold r)) eq_refl HM1 HRC1 HX HJ1 RI CI) as (R' & M' & pc' & Hms2 & HP);
          exists R', M', pc'; split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|];
          apply (harm_post_chain v (mkW s c r) (mkW (fl_s1 s (ir_hold r)) c r) hb g g1 M M1);
            [exact SB1 | exact HMF1 | intros x Hx; exact Hx | exact HP | chp_t ..].
    (* the header crc on *)
    assert (E1 : fl_s2 s (ir_hold r) = iset_check (fl_s1 s (ir_hold r)) (icrc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)]))
      by (unfold fl_s2; rewrite Hon, (proj2 (Z.eqb_neq _ _) F1), (proj2 (Z.eqb_neq _ _) W1); reflexivity).
    rewrite E1. clear E1.
    destruct (flh_tc_call v C s c r R M hb g Hm Hf F1 W1 Hhd HC HR Hwr Hck HM RI HJ) as (R1 & Hms1 & HCC0 & HO).
    set (Mb := wbytes (wbytes M1 (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) in *.
    assert (AGb : agree_out (HOLE v) M1 Mb)
      by (unfold Mb; apply (hole_wbytes v C); [apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia] | lia | cbn; lia]).
    assert (Gb : forall x, M1 x <> None -> Mb x <> None) by (intros x Hx; unfold Mb; apply wbytes_grows; apply wbytes_grows; exact Hx).
    assert (D0 : cell DPImg.psegs Mb (cv_sp v - 224 + 116) 1 (ir_hold r))
      by (unfold Mb; apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | cbn; lia | cbn; lia]).
    assert (D1 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 1) 1 (ir_hold r / 2 ^ 8))
      by (replace (cv_sp v - 224 + 116 + 1) with (cv_sp v - 224 + 117) by lia; unfold Mb; apply cell_write_same; lia).
    pose proof (rdn2_cells Mb (cv_sp v - 224 + 116) (ir_hold r) (ir_hold r / 2 ^ 8) ltac:(lia) ltac:(lia) D0 D1) as Hrdn.
    remember (Z_to_le_bytes 1 (ir_hold r) ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)) as d eqn:Ed in Hrdn.
    assert (Hlen : length d = 2%nat) by (rewrite Ed; reflexivity).
    assert (Emap : map bv_unsigned d = [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
      by (rewrite Ed, bytes2_val, !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.wrap8_mod, Z.shiftr_div_pow2 by lia; reflexivity).
    rewrite <- Hlen in Hrdn.
    assert (HCC : CCALL v (addr! (AddrP.f_inflate + 0xd04)) (is_check s) (Z.of_nat (length d)) R1) by (rewrite Hlen; exact HCC0).
    assert (Hret : ret_ok (zw (addr! (AddrP.f_inflate + 0xd04)))) by (apply ret_ok_lit; [lia | reflexivity]).
    destruct (gz_crc_call v C ROM ROMok CRC (fl_s1 s (ir_hold r)) c r R1 M1 Mb d _ (is_check s) Hck ltac:(rewrite Hlen; lia) Hret HM1 HRC1 RI AGb Gb Hrdn HCC)
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & HM3 & HRC3 & HF3 & HA).
    rewrite Emap in B10, HA.
    remember (icrc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)]) as A eqn:EA.
    assert (HO2 : FCALL v r R2).
    { unfold FCALL in HO |- *.
      repeat match goal with |- context [getr R2 ?k] => rewrite (Hfr2 k eq_refl) end.
      exact HO. }
    destruct (fl_tc_post v C (fl_s1 s (ir_hold r)) c r R2 mem3 A HM3 RI HA B10 B2 HO2) as (R3 & Hms3 & HJ3).
    destruct (gz_check_mem v C (fl_s1 s (ir_hold r)) c r mem3 A RI HM3 HRC3) as (HMc & HRCc & HFc).
    pose proof (hrep6_mframe v hb g1 (ir_put r) (ir_put r) M1 mem3 HC1 HR1 ltac:(lia) ltac:(lia) HF3) as HR3.
    pose proof (hrep6_mframe v hb g1 (ir_put r) (ir_put r) mem3 _ HC1 HR3 ltac:(lia) ltac:(lia) HFc) as HRc.
    destruct (flh_init_core ROM ROMok CRC OS0h v s (iset_check (fl_s1 s (ir_hold r)) A) c r R3 _ hb g1 C Hmode Hhd HC1 HRc
                ltac:(cbn; exact Hh0) ltac:(cbn; lia) Hlr eq_refl eq_refl (swrap32_range (ir_hold r)) eq_refl HMc HRCc HX HJ3 RI CI)
      as (R' & M' & pc' & Hms4 & HP).
    exists R', M', pc'. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
    apply (harm_post_chain v (mkW s c r) (mkW (iset_check (fl_s1 s (ir_hold r)) A) c r) hb g g1 M
             (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)));
      [split; [reflexivity | split; reflexivity] | | intros x Hx; exact Hx | exact HP | chp_t ..].
    exact (MFRAMEH_trans v hb g g1 _ _ _ M M1 _ HMF1 (MFRAMEH_of_MFRAME v hb g1 _ _ _ _ (MFRAME_trans v _ _ _ _ _ _ HF3 HFc))
             (fun x Hx => Hx)).
  Qed.

  Lemma flags_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = FLAGS -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x340))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_FLAGS (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX HF HV RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof RI as RI0. open_rinv RI0.
    pose proof (fl_need v C s c r R M HM HRC HF HV RI CI) as HN.
    destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
    - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb16).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
      destruct (Z.eq_dec (Z.land (ir_hold r1) 255) 8) as [Hm | Hm].
      + destruct (Z.eq_dec (Z.land (ir_hold r1) 57344) 0) as [Hf | Hf].
        * rewrite (harm_FLAGS_run_h s c r g (cv_hd v) Hhd r1 EN ltac:(rewrite land_swrap32 by lia; exact Hm)
                     ltac:(rewrite land_swrap32 by lia; exact Hf)).
          destruct (flh_ok_core v s c r1 R1 M hb g C Hmode Hhd HC HR Hh0 Hck Hlr Hm Hf HM1 HRC1 HX1 HJE RI1 CI)
            as (R' & M' & pc' & Hms2 & HP).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
          apply (harm_post_chain v (mkW s c r) (mkW s c r1) hb g g M M); [apply same_blocks_refl | | intros x Hx; exact Hx | exact HP | chp_t ..].
          cbn [w_r]. rewrite Q1. apply MFRAMEH_refl.
        * rewrite (harm_FLAGS_bad_h s c r g (cv_hd v) r1 MSG_unknown_header_flags_set EN
                     ltac:(right; split; [rewrite land_swrap32 by lia; exact Hm | split; [rewrite land_swrap32 by lia; exact Hf | reflexivity]])).
          destruct (fl_bad2_run v C s c r1 R1 M Hm Hf HM1 RI1 HJE) as (R2 & Hms2 & HF2 & HV2 & H27).
          destruct (fl_bad_post v s c r1 R2 M (ir_hold r1) MSG_unknown_header_flags_set C Hmode ltac:(unfold MSG_unknown_header_flags_set; lia)
                      HM1 HRC1 HX1 RI1 HF2 HV2 H27) as (R3 & Hms3 & HP).
          exists R3, (fl_mbad v M (ir_hold r1) MSG_unknown_header_flags_set), (arm6p_pc BAD).
          split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
          apply (harm_post_of0 v hb g (mkW s c r) (ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_header_flags_set) r1)) M R3 (fl_mbad v M (ir_hold r1) MSG_unknown_header_flags_set) (arm6p_pc BAD) HC ltac:(cbn [ares_w w_s]; apply is_head_m, is_head_fl_s1; exact Hh0)
                   ltac:(cbn; lia) ltac:(cbn; rewrite Q1; lia) HR).
          apply (arm_post_rebase v _ c r c r1); [symmetry; exact Q1 | exact HP].
      + rewrite (harm_FLAGS_bad_h s c r g (cv_hd v) r1 MSG_unknown_compression_method EN
                   ltac:(left; split; [rewrite land_swrap32 by lia; exact Hm | reflexivity])).
        destruct (fl_bad1_run v C s c r1 R1 M Hm HM1 RI1 HJE) as (R2 & Hms2 & HF2 & HV2 & H27).
        destruct (fl_bad_post v s c r1 R2 M (ir_hold r1) MSG_unknown_compression_method C Hmode ltac:(unfold MSG_unknown_compression_method; lia)
                    HM1 HRC1 HX1 RI1 HF2 HV2 H27) as (R3 & Hms3 & HP).
        exists R3, (fl_mbad v M (ir_hold r1) MSG_unknown_compression_method), (arm6p_pc BAD).
        split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
        apply (harm_post_of0 v hb g (mkW s c r) (ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_compression_method) r1)) M R3 (fl_mbad v M (ir_hold r1) MSG_unknown_compression_method) (arm6p_pc BAD) HC ltac:(cbn [ares_w w_s]; apply is_head_m, is_head_fl_s1; exact Hh0)
                 ltac:(cbn; lia) ltac:(cbn; rewrite Q1; lia) HR).
        apply (arm_post_rebase v _ c r c r1); [symmetry; exact Q1 | exact HP].
    - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (harm_FLAGS_leave_h s c r g (cv_hd v) _ EN).
      exists R1, M, pc6p_leave. split; [exact Hms1|].
      apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r1)) M R1 M pc6p_leave HC Hh0 ltac:(cbn; lia)
               ltac:(cbn; rewrite Q1; lia) HR).
      cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
      split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
      split; [| split; [apply same_blocks_refl | exact HL1]].
      apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.

  Lemma dispatch_h_FLAGS : forall v s c r g, is_mode s = FLAGS ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_FLAGS (mkW (iset_head s (cv_hd v)) c r, g).
  Proof.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with FLAGS by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_FLAGS_sim : harm_stmt FLAGS.
  Proof.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_FLAGS by exact Hmode.
    change (arm6p_pc FLAGS) with (addr! (AddrP.f_inflate + 0x340)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (flags_core_h v s c r R M hb g C Hmode Hhd HC HR (hc_sr_head s SR) (hc_sr_check s SR) (hc_sr_length_h s SR) HM HRC HX
             HF HV RI CI).
  Qed.
End ArmFLAGSh3.
End FXG.
