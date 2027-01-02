(*         (P2-E13,           ): the P twin of                  (                            over        's rename
   draft): the model and the store facts, address-free; exlh_el_s1_facts is InflGzExl5.el_s1_facts's text. The U text's
   comment follows (on P the arm is at + 0x3b8, OS's code enters at + 0xec0 / + 0xeb0 and EXTRA's code is + 0xf74). *)
(* E13 remainder (          ): the EXLEN arm with a gz_header (cv_hd v = H <> 0), + 0x454, and its pieces from + 0x1410 /
   + 0x13ec where OS's code enters (exlen_core_lo_h / exlen_core_clear_h). FEXTRA clear: head->extra := NULL, mode :=
   EXTRA (InflHdExl1.exlh_clear); set: E12's NEEDBITS(16), then length := hold, head->extra_len := hold, the crc when
   on, INITBITS, mode := EXTRA. Every path falls into EXTRA's code at + 0x14b8: the Section hypothesis EXTRAh, the text
   of          's InflHdExt5.ext_core_h (discharged by InflHdXsim.extra_core_h). *)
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
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma is_head_length : forall s x, is_head (iset_length s x) = is_head s. Proof. intros [] x; reflexivity. Qed.
Lemma is_head_el_s1 : forall s h, is_head s = 0 -> is_head (el_s1 s h) = 0.
Proof. intros s h E. unfold el_s1. destruct (hcrc_on s); exact E. Qed.

(** InflGzExl5.el_s1_facts's text *)
Lemma exlh_el_s1_facts : forall s h,
  is_wrap (el_s1 s h) = is_wrap s /\ is_wbits (el_s1 s h) = is_wbits s /\ is_flags (el_s1 s h) = is_flags s
  /\ is_mode (el_s1 s h) = is_mode s /\ is_havedict (el_s1 s h) = is_havedict s /\ is_back (el_s1 s h) = is_back s
  /\ is_head (el_s1 s h) = is_head s /\ is_length (el_s1 s h) = wrap32 h
  /\ is_self_blk (el_s1 s h) = is_self_blk s /\ is_window_blk (el_s1 s h) = is_window_blk s.
Proof. intros s h. unfold el_s1. destruct (hcrc_on s); repeat split; reflexivity. Qed.

(** the model: EXLEN on the state with its head H <> 0 *)
Section M.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.
  Let HB : (H =? 0) = false. Proof. apply Z.eqb_neq. exact HH. Qed.

  Lemma harm_EXLEN_skip_h : Z.land (is_flags s) 1024 = 0 ->
    harm_EXLEN (mkW (iset_head s H) c r, g) = harm_EXTRA (mkW (iset_head (iset_mode s EXTRA) H) c r, gzh_set_extra g None).
  Proof.
    intros Hf. unfold harm_EXLEN, hbind, hgs, hret, head_upd, hus, hlift. hred.
    rewrite Hf. cbn [Z.eqb negb]. cbv beta iota. hred. rewrite HB. cbv beta iota.
    rewrite set_mode_eq. cbv beta iota. rewrite ih_mode. reflexivity.
  Qed.

  Lemma harm_EXLEN_run_h : forall r1, Z.land (is_flags s) 1024 <> 0 -> NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    harm_EXLEN (mkW (iset_head s H) c r, g)
    = harm_EXTRA (mkW (iset_head (iset_mode (el_s1 s (ir_hold r1)) EXTRA) H) c (irset_bits (irset_hold r1 0) 0),
                  gzh_set_extra_len g (wrap32 (ir_hold r1))).
  Proof.
    intros r1 Hf HN. pose proof (NEEDBITS_whd 16 s c r _ H HN) as HN'. unfold whd in HN'. cbn [w_s w_c w_r] in HN'.
    unfold harm_EXLEN, hbind, hgs, hret, head_upd, hus, hlift. hred.
    rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. cbv beta iota. rewrite HN'. cbv beta iota.
    rewrite HOLD_eq. cbv beta iota. rewrite us_eq. cbv beta iota. hred. rewrite is_head_length, ih_head, HB. cbv beta iota.
    rewrite hcrc_on_head. unfold el_s1. destruct (hcrc_on s).
    - unfold CRC2. rewrite us_eq. cbv beta iota. rewrite INITBITS_eq. cbv beta iota. rewrite set_mode_eq. cbv beta iota.
      rewrite !is_check_length, ih_check, ih_length, ih_check_c, ih_mode. reflexivity.
    - rewrite INITBITS_eq. cbv beta iota. rewrite set_mode_eq. cbv beta iota. rewrite ih_length, ih_mode. reflexivity.
  Qed.

  Lemma harm_EXLEN_leave_h : forall w1, Z.land (is_flags s) 1024 <> 0 -> NEEDBITS 16 (mkW s c r) = ALeave w1 ->
    harm_EXLEN (mkW (iset_head s H) c r, g) = HLeave (whd w1 H, g).
  Proof.
    intros w1 Hf HN. pose proof (NEEDBITS_whd_leave 16 s c r _ H HN) as HN'. cbn [whd w_s w_c w_r] in HN'.
    unfold harm_EXLEN, hbind, hgs, hret, head_upd, hus, hlift. hred.
    rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. cbv beta iota. rewrite HN'. reflexivity.
  Qed.
End M.

Section ExlMemH.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** the FEXTRA-clear stores: head->extra := NULL, mode := EXTRA *)
  Lemma exlh_clear_facts : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW (iset_mode s EXTRA) c r)
      (wbytes (wbytes M (zw (cv_hd v + 24)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))
    /\ RETC v (mkW (iset_mode s EXTRA) c r)
      (wbytes (wbytes M (zw (cv_hd v + 24)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))
    /\ hrep6 (wbytes (wbytes M (zw (cv_hd v + 24)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))
             (cv_hd v) hb (gzh_set_extra g None)
    /\ MFRAMEH v hb g (ir_put r) (ir_put r) M
         (wbytes (wbytes M (zw (cv_hd v + 24)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)).
  Proof.
    intros s c r M hb g HC HR HM HRC Hput.
    pose proof HR as HR'. destruct HR' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    pose proof C as C0. open_ictx C0.
    pose proof (hctx6_extra_null v hb g HC) as HC'. pose proof HC' as HC1. destruct HC1 as (HF' & _).
    set (M1 := wbytes M (zw (cv_hd v + 24)) (Z_to_le_bytes 8 0)).
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)).
    assert (Hag1 : agree_out [(cv_hd v + 24, 8)] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg1 : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
    assert (Hfar : far6 v [(cv_hd v + 24, 8)]).
    { apply (far6_hfp v hb g M _ HC HR).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    pose proof (LMEM_agree_far v C _ s c r M M1 HM Hput Hfar Hag1 Hg1) as HM1.
    pose proof (RETC_agree_far v C _ _ M M1 HRC Hfar Hag1) as HRC1.
    assert (HR1 : hrep6 M1 (cv_hd v) hb (gzh_set_extra g None))
      by (subst M1; exact (hrep6_null_extra M (cv_hd v) hb g HR (bufs_off_ctx v hb g HC))).
    split.
    { apply (LMEM_store_scalar v C s c r _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M1 (cv_S v) _ s EXTRA (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [subst M2; retc_tower C HRC1|].
    split.
    { assert (Hag2 : agree_out [(cv_S v + 8, 4)] M1 M2).
      { subst M2. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
      apply (hrep6_agree _ M1 M2 _ hb _ HR1 Hag2); [intros a Ha; subst M2; apply wbytes_grows, Ha|].
      intros x Hx Hfp. destruct (HF' x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
    subst M2 M1. apply MFRAMEH_wb; [apply MFRAMEH_wb; [apply MFRAMEH_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia
                                   | rewrite length_Z_to_le_bytes; cbn; lia |].
    - intros x Hx. right. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
    - intros x Hx. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
  Qed.

  (** the no-crc stores after NEEDBITS: length := hold, head->extra_len := hold, mode := EXTRA *)
  Lemma exlh_nocrc_facts : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW (iset_mode (iset_length s (wrap32 (ir_hold r))) EXTRA) c (irset_bits (irset_hold r 0) 0))
      (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v + 32)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))
    /\ RETC v (mkW (iset_mode (iset_length s (wrap32 (ir_hold r))) EXTRA) c (irset_bits (irset_hold r 0) 0))
      (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v + 32)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))
    /\ hrep6 (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v + 32)) (Z_to_le_bytes 4 (ir_hold r)))
                     (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) (cv_hd v) hb (gzh_set_extra_len g (wrap32 (ir_hold r)))
    /\ MFRAMEH v hb g (ir_put r) (ir_put r) M
         (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v + 32)) (Z_to_le_bytes 4 (ir_hold r)))
                 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)).
  Proof.
    intros s c r M hb g HC HR HM HRC Hput.
    pose proof C as C0. open_ictx C0. pose proof HC as HC1. destruct HC1 as (HF & _).
    set (L := wrap32 (ir_hold r)).
    set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))).
    set (Mh := wbytes Ma (zw (cv_hd v + 32)) (Z_to_le_bytes 4 (ir_hold r))).
    set (M2 := wbytes Mh (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)).
    assert (HMa : LMEM v (mkW (iset_length s L) c r) Ma).
    { unfold Ma. rewrite exl_le4_wrap32.
      apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_length_h M (cv_S v) _ s L (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HRCa : RETC v (mkW (iset_length s L) c r) Ma) by (unfold Ma; retc_tower C HRC).
    assert (HRa : hrep6 Ma (cv_hd v) hb g).
    { assert (Hag1 : agree_out [(cv_S v + 108, 4)] M Ma).
      { subst Ma. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
      apply (hrep6_agree _ M Ma _ hb _ HR Hag1); [intros a Ha; subst Ma; apply wbytes_grows, Ha|].
      intros x Hx Hfp. destruct (HF x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
    pose proof HRa as HRa'. destruct HRa' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    assert (Hagh : agree_out [(cv_hd v + 32, 4)] Ma Mh).
    { subst Mh. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Ggh : forall x, Ma x <> None -> Mh x <> None) by (intros x Hx; subst Mh; apply wbytes_grows, Hx).
    assert (Hfar : far6 v [(cv_hd v + 32, 4)]).
    { apply (far6_hfp v hb g Ma _ HC HRa).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    pose proof (LMEM_agree_far v C _ _ c r Ma Mh HMa Hput Hfar Hagh Ggh) as HMh.
    pose proof (RETC_agree_far v C _ _ Ma Mh HRCa Hfar Hagh) as HRCh.
    assert (HRh : hrep6 Mh (cv_hd v) hb (gzh_set_extra_len g L))
      by (subst Mh L; exact (hrep6_st_extra_len Ma (cv_hd v) hb g _ HRa (bufs_off_ctx v hb g HC))).
    pose proof (hctx6_set_extra_len v hb g L HC) as HCh. pose proof HCh as HCh1. destruct HCh1 as (HFh & _).
    split.
    { apply (LMEM_regs v _ c r c _ _); [| reflexivity ..].
      apply (LMEM_store_scalar v C _ c r _ Mh 8 _ HMh); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h Mh (cv_S v) _ _ EXTRA (lm_sc _ _ _ HMh)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [apply (RETC_regs v (mkW (iset_length s L) c r)); [subst M2; retc_tower C HRCh | reflexivity]|].
    split.
    { assert (Hag2 : agree_out [(cv_S v + 8, 4)] Mh M2).
      { subst M2. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
      apply (hrep6_agree _ Mh M2 _ hb _ HRh Hag2); [intros a Ha; subst M2; apply wbytes_grows, Ha|].
      intros x Hx Hfp. destruct (HFh x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
    clear - CS Hh0 Hh80. subst M2 Mh Ma.
    apply MFRAMEH_wb; [apply MFRAMEH_wb; [apply MFRAMEH_wb; [apply MFRAMEH_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |]
                                          | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    - intros x Hx. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
    - intros x Hx. right. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
    - intros x Hx. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
  Qed.
End ExlMemH.
End FXG.
