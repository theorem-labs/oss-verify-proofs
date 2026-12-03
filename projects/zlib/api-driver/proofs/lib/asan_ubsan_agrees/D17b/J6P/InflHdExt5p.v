(*         (P2-E13,           ): the P twin of                  (                            over        's rename
   draft): P's addresses and P's memcpy kit; the U text's comment follows, with P's addresses. *)
(*           (E13 remainder,           's piece of                  ): the EXTRA arm (inflate + 0xf74) with a gz_header
   (cv_hd v <> 0), ext_core_h, under the NAME core NAMEh (           proves it as name_core_h). E12's arm_EXTRA_core
   step for step: FEXTRA clear / nothing to take go to NAME's code at + 0x1184 (ex_skip / ex_zname); no input leaves
   (ex_zleave); bytes taken: InflHdExt4.exh_to1720 (the head branch and the memcpy into the extra buffer), the header
   crc (ex_crc_g / ex_nocrc_g), then E12's ex_post_leave / ex_post_name. NAME's harm_post is pulled back to EXTRA's
   entry by exh_harm_post_chain (the memcpy writes inside the header's footprint, the buffer keeps its length).
   F3 (          , 10-31): exh_harm_post_chain carries harm_post's CLRS (InflHd3.CLRS_chain); exh_to_name asks how the
   entry's header g0 relates to g (ex_g_kept: name and comment kept, extra kept or present, then kept by NAME). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHcrc3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExtMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExt1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExt2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExtMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExt1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExt2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExt3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExt4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflHd3p.   (* F3 (          , 10-31): chp, CLRS_chain *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflHdOrd.   (* F3: hkn_x_NAME *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Chain.
  Variable v : icv.

  Lemma exh_MFRAMEH_trans : forall hb g g1 p0 p1 p2 M0 M1 M2,
    MFRAMEH v hb g p0 p1 M0 M1 -> MFRAMEH v hb g1 p1 p2 M1 M2 ->
    (forall x, hfp6 (cv_hd v) hb g1 x -> hfp6 (cv_hd v) hb g x) -> MFRAMEH v hb g p0 p2 M0 M2.
  Proof.
    intros hb g g1 p0 p1 p2 M0 M1 M2 (Hp1 & G1 & E1) (Hp2 & G2 & E2) Hfp.
    split; [lia|]. split; [intros x Hx; apply G2, G1, Hx|].
    intros x N1 N2 N3 N4 N5.
    rewrite (E2 x N1 N2 N3 ltac:(lia) (fun Hx => N5 (Hfp _ Hx))).
    exact (E1 x N1 N2 N3 ltac:(lia) N5).
  Qed.

  (** a header arm's post from a later entry w1 (memory M1, header g1), pulled back to the entry w0 (M0, g); F3: with
      the buffers' chp across the chain point (InflHd3.CLRS_chain) *)
  Lemma exh_harm_post_chain : forall w0 w1 hb g g1 M0 M1 res R' M' pc',
    same_blocks (w_s w0) (w_s w1) -> ir_put (w_r w1) = ir_put (w_r w0) ->
    MFRAMEH v hb g (ir_put (w_r w0)) (ir_put (w_r w0)) M0 M1 ->
    (forall x, hfp6 (cv_hd v) hb g1 x -> hfp6 (cv_hd v) hb g x) ->
    harm_post v w1 hb g1 M1 res R' M' pc' ->
    hctx6 v hb g ->
    InflHd3p.chp v hb g1 M1 w1 res (hb_x hb) (gzh_extra g) (gzh_extra g1) (gzh_extra (snd (hres_w res))) ->
    InflHd3p.chp v hb g1 M1 w1 res (hb_n hb) (gzh_name g) (gzh_name g1) (gzh_name (snd (hres_w res))) ->
    InflHd3p.chp v hb g1 M1 w1 res (hb_c hb) (gzh_comment g) (gzh_comment g1) (gzh_comment (snd (hres_w res))) ->
    harm_post v w0 hb g M0 res R' M' pc'.
  Proof.
    intros w0 w1 hb g g1 M0 M1 res R' M' pc' HS Ep HF Hfp H HC Kx Kn Kc.
    destruct res as [u [w' g'] | [w' g'] | rc [w' g']]; cbn [harm_post hres_w fst snd] in *.
    - destruct H as (A & B & C0 & D & E & F & G). pose proof D as D0. rewrite Ep in D.
      split; [exact A|]. split; [exact B|]. split; [exact (same_blocks_trans _ _ _ HS C0)|].
      split; [exact (exh_MFRAMEH_trans _ _ _ _ _ _ _ _ _ HF D Hfp)|].
      split; [exact E | split; [exact F | exact (InflHd3p.CLRS_chain v hb g g1 g' M1 M' w1 (HRun u (w', g')) _ HC D0 eq_refl Kx Kn Kc G)]].
    - destruct H as (A & B & D & E & F & G). pose proof D as D0. rewrite Ep in D.
      split; [exact A|]. split; [exact (loop_post_reanchor' v w0 w1 _ _ _ _ HS B)|].
      split; [exact (exh_MFRAMEH_trans _ _ _ _ _ _ _ _ _ HF D Hfp)|].
      split; [exact E | split; [exact F | exact (InflHd3p.CLRS_chain v hb g g1 g' M1 M' w1 (HLeave (w', g')) _ HC D0 eq_refl Kx Kn Kc G)]].
    - destruct H as (A & B & D & E & F & G). pose proof D as D0. rewrite Ep in D.
      split; [exact A|]. split; [exact (loop_post_reanchor' v w0 w1 _ _ _ _ HS B)|].
      split; [exact (exh_MFRAMEH_trans _ _ _ _ _ _ _ _ _ HF D Hfp)|].
      split; [exact E | split; [exact F | exact (InflHd3p.CLRS_chain v hb g g1 g' M1 M' w1 (HRet rc (w', g')) _ HC D0 eq_refl Kx Kn Kc G)]].
  Qed.
End Chain.

(** F3: the memcpy's header keeps the name and comment, and the extra buffer or makes it present *)
Lemma ex_g_kept : forall s c r copy g,
  (gzh_extra (ex_g s c r copy g) = gzh_extra g \/ gzh_extra (ex_g s c r copy g) <> None)
  /\ gzh_name (ex_g s c r copy g) = gzh_name g /\ gzh_comment (ex_g s c r copy g) = gzh_comment g.
Proof.
  intros s c r copy g. unfold ex_g. destruct (gzh_extra g) as [l|] eqn:E; cbv zeta;
    [match goal with |- context [if ?b then _ else _] => destruct b end |];
    (split; [| split; reflexivity]); first [ (right; cbn; discriminate) | (left; rewrite ?E; reflexivity) ].
Qed.
Lemma ex_g_noclr : forall s c r copy g, NOCLR g (ex_g s c r copy g).
Proof.
  intros s c r copy g. destruct (ex_g_kept s c r copy g) as (Kx & Kn & Kc).
  split; [| split]; intros E.
  - destruct Kx as [K | K]; [rewrite <- K; exact E | contradiction].
  - rewrite <- Kn; exact E.
  - rewrite <- Kc; exact E.
Qed.

Lemma exh_head_ln : forall s m x, is_head (iset_mode (iset_length s x) m) = is_head s. Proof. intros [] m x; reflexivity. Qed.
Lemma exh_check_ln : forall s m x, is_check (iset_mode (iset_length s x) m) = is_check s. Proof. intros [] m x; reflexivity. Qed.
Lemma exh_length_ln : forall s m x, is_length (iset_mode (iset_length s x) m) = x. Proof. intros [] m x; reflexivity. Qed.
Lemma exh_mode_ln : forall s m x, is_mode (iset_mode (iset_length s x) m) = m. Proof. intros [] m x; reflexivity. Qed.

Section ArmEXTRAh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis MEMCPY : memcpy_run6p.
  Hypothesis NAMEh : forall v s c r R M hb g, ictx v ->
    is_mode s = NAME -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_NAME (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.

  (** length := 0, mode := NAME on (s, r) (the stores of + 0x1178), then NAMEh; pulled back to (s0, r0) at M0, header g0:
      Mh is M0 with header writes only, M is Mh with frame / state writes only *)
  Lemma exh_to_name : forall v s0 c0 r0 M0 g0 Mh s c r R M hb g, ictx v ->
    is_mode s = EXTRA -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 Mh (cv_hd v) hb g -> is_head s = 0 -> 0 <= is_check s < 2 ^ 64 ->
    same_blocks s0 s -> ir_put r = ir_put r0 ->
    (forall x : word, ~ hfp6 (cv_hd v) hb g0 (bv_unsigned x) -> Mh x = M0 x) -> (forall x, M0 x <> None -> Mh x <> None) ->
    MFRAME v (ir_put r0) (ir_put r0) Mh M -> (forall x, hfp6 (cv_hd v) hb g x -> hfp6 (cv_hd v) hb g0 x) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    (* F3: the entry's header g0 against g *)
    hctx6 v hb g0 -> (gzh_extra g = gzh_extra g0 \/ gzh_extra g <> None) -> gzh_name g = gzh_name g0 ->
    gzh_comment g = gzh_comment g0 ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c)))
                         (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16186)) s6p_rom)
        (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s0 c0 r0) hb g0 M0 (harm_NAME (mkW (iset_head (iset_mode (iset_length s 0) NAME) (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s0 c0 r0 M0 g0 Mh s c r R M hb g C Hmode Hhd HC HRh Hh0 Hck SB Ep E0 G0 HF0 Hfp HM HRC HX HF HV RI CI HC0 Kx0 Kn0 Kc0.
    pose proof HX as HX0. open_lx HX0. open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)).
    set (M1 := wbytes Ma (zw (cv_S v + 8)) (Z_to_le_bytes 4 16186)).
    set (sn := iset_mode (iset_length s 0) NAME).
    assert (HMa : LMEM v (mkW (iset_length s 0) c r) Ma).
    { apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_length_h M (cv_S v) _ s 0 (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM1 : LMEM v (mkW sn c r) M1).
    { apply (LMEM_store_scalar v C _ c r _ Ma 8 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h Ma (cv_S v) _ _ NAME (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HRC1 : RETC v (mkW sn c r) M1) by (subst M1 Ma; retc_tower C HRC).
    assert (HX1 : LX v (mkW sn c r)).
    { subst sn. apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
    assert (HF1 : MFRAME v (ir_put r0) (ir_put r0) Mh M1).
    { subst M1 Ma.
      apply (MFRAME_store v (ir_put r0) (ir_put r0) (ir_put r0)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r0) (ir_put r0) (ir_put r0)); [exact HF0 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
    assert (HR1 : hrep6 M1 (cv_hd v) hb g)
      by (apply (hrep6_mframe v hb g (ir_put r0) (ir_put r0) Mh M1 HC HRh); [lia | lia | exact HF1]).
    destruct (NAMEh v sn c r R M1 hb g C (exh_mode_ln s NAME 0) Hhd HC HR1 ltac:(subst sn; rewrite exh_head_ln; exact Hh0)
                ltac:(subst sn; rewrite exh_check_ln; exact Hck) ltac:(subst sn; rewrite exh_length_ln; lia) HM1 HRC1 HX1 HF HV RI CI)
      as (R' & M' & pc' & Hms & HP).
    exists R', M', pc'. split; [exact Hms|].
    apply (exh_harm_post_chain v (mkW s0 c0 r0) (mkW sn c r) hb g0 g M0 M1);
      [| cbn [w_r]; exact Ep | | exact Hfp | exact HP | exact HC0 | | left; exact Kn0 | left; exact Kc0].
    3: { (* F3: the extra buffer: the entry's, or present and kept by NAME *)
      destruct Kx0 as [K | K]; [left; exact K | right; right].
      exact (InflHdOrd.hkn_x_NAME (mkW (iset_head sn (cv_hd v)) c r, g) K). }
    { cbn [w_s]. unfold same_blocks in *. subst sn. change (is_self_blk (iset_mode (iset_length s 0) NAME)) with (is_self_blk s).
      change (is_window_blk (iset_mode (iset_length s 0) NAME)) with (is_window_blk s).
      change (is_wbits (iset_mode (iset_length s 0) NAME)) with (is_wbits s). exact SB. }
    cbn [w_r]. exact (MFRAMEH_comp v hb g0 _ _ M0 Mh M1 E0 G0 HF1).
  Qed.

  Lemma ext_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = EXTRA -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_EXTRA (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX HF HV RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [F0 | F1].
    - (* FEXTRA clear *)
      rewrite (harm_EXTRA_skip_h s c r g (cv_hd v)) by first [exact Hhd | exact F0].
      destruct (ex_skip v C s c r R M F0 HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
      destruct (exh_to_name v s c r M g M s c r R1 M hb g C Hmode Hhd HC HR Hh0 Hck (same_blocks_refl s) eq_refl
                  (fun x _ => eq_refl) (fun x H => H) (MFRAME_refl v _ M) (fun x H => H) HM HRC HX HF1 HV1 RI CI
                  HC (or_introl eq_refl) eq_refl eq_refl)
        as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HP].
    - destruct (Z.eq_dec (ex_copy s r) 0) as [K0 | K1].
      + rewrite (harm_EXTRA_zero_h s c r g (cv_hd v)) by first [exact Hhd | exact F1 | exact K0].
        destruct (Z.eq_dec (is_length s) 0) as [L0 | L1].
        * (* nothing to take, and the field is done: NAME *)
          rewrite L0. cbn [Z.eqb negb].
          destruct (ex_zname v C s c r R M F1 L0 HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
          destruct (exh_to_name v s c r M g M s c r R1 M hb g C Hmode Hhd HC HR Hh0 Hck (same_blocks_refl s) eq_refl
                      (fun x _ => eq_refl) (fun x H => H) (MFRAME_refl v _ M) (fun x H => H) HM HRC HX HF1 HV1 RI CI
                  HC (or_introl eq_refl) eq_refl eq_refl)
            as (R' & M' & pc' & Hms2 & HP).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HP].
        * (* no input: leave *)
          rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
          assert (H0 : ir_have r = 0) by (unfold ex_copy in K0; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
          destruct (ex_zleave v C s c r R M F1 H0 L1 Hlr HM HRC HF HV RI) as (R1 & Hms1 & HL1).
          exists R1, M, pc6p_leave. split; [exact Hms1|].
          apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r)) M R1 M pc6p_leave HC Hh0 ltac:(cbn; lia) ltac:(cbn; lia) HR).
          cbn [arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
          split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL1].
      + (* copy bytes taken *)
        rewrite (harm_EXTRA_copy_h s c r g (cv_hd v)) by first [exact Hhd | exact F1 | exact K1].
        assert (Hcp : 0 < ex_copy s r <= ir_have r /\ ex_copy s r <= is_length s)
          by (unfold ex_copy in *; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
        destruct (exh_to1720 v C MEMCPY s c r R M hb g F1 K1 Hhd HC HR Hlr HM HRC HF HV RI CI)
          as (R1 & M1 & F & Hms1 & HE1 & G12 & HFr & HF9 & HM1 & HRC1 & HR1 & HC1 & E1 & G1 & Hfp1).
        set (copy := ex_copy s r) in *.
        set (g1 := ex_g s c r copy g) in *.
        assert (Hc : 0 < copy <= ir_have r) by (clear - Hcp; lia).
        rewrite ex_s1_length, wrap32_id by lia.
        set (s1 := cm_s1 s c r copy). set (r1 := cm_r1 r copy).
        assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1h : is_havedict s1 = is_havedict s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1d : is_head s1 = is_head s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1l : is_length s1 = is_length s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (SB1 : same_blocks s s1) by (subst s1; unfold cm_s1, same_blocks; destruct (hcrc_on s); (split; [reflexivity | split; reflexivity])).
        assert (Ex : ex_s1 s c r copy = iset_length s1 (is_length s - copy)).
        { unfold ex_s1. change (cm_s1 s c r copy) with s1. rewrite Es1l, wrap32_id by lia. reflexivity. }
        rewrite Ex.
        assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
        assert (E1h : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity.
        rewrite wrap32_id in E1h by (clear - Hc Rhv0 Rnh Rnx0 CI0; lia).
        assert (RI1 : RINV (cv_NI v) (cv_NO v) r1).
        { unfold RINV. rewrite E1n, E1h. change (ir_put r1) with (ir_put r). change (ir_left r1) with (ir_left r).
          change (ir_in r1) with (ir_in r). change (ir_out r1) with (ir_out r). change (ir_bits r1) with (ir_bits r).
          change (ir_hold r1) with (ir_hold r). clear - Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Hc.
          repeat split; first [assumption | lia]. }
        assert (PRE : exists R2 M2,
                   msteps DPImg.psegs (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M1 s6p_rom) (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M2 s6p_rom)
                   /\ EXR v r copy R2 /\ LMEM v (mkW s1 c r) M2 /\ RETC v (mkW s1 c r) M2
                   /\ MFRAME v (ir_put r) (ir_put r) M1 M2 /\ 0 <= is_check s1 < 2 ^ 64).
        { destruct (hcrc_on s) eqn:Hon.
          - exact (ex_crc_g v C ROM ROMok CRC s c r copy R1 M1 F Hon Hc Hwr Hck HM1 HRC1 RI CI HE1 G12 HFr HF9).
          - destruct (ex_nocrc_g v C s c r copy R1 M1 F Hon HM1 RI Hwr ltac:(clear - Hc Rhv0 Rnh Rnx0 CI0; lia) HE1 G12 HFr HF9)
              as (R2 & Hms2 & HE2).
            assert (Es : s1 = s) by (subst s1; unfold cm_s1; rewrite Hon; reflexivity). rewrite Es.
            exists R2, M1. split; [exact Hms2|]. split; [exact HE2|]. split; [exact HM1|]. split; [exact HRC1|].
            split; [apply MFRAME_refl | exact Hck]. }
        destruct PRE as (R2 & M2 & Hms2 & HE2 & HM2 & HRC2 & HF2 & Hck2).
        assert (HM2r : LMEM v (mkW s1 c r1) M2) by (apply (LMEM_regs v s1 c r c r1 M2 HM2); reflexivity).
        assert (HX1 : LX v (mkW s1 c r1)).
        { apply (LX_step0 v s c r s1 c r1 HX NH NB);
            first [ exact Es1w | exact Es1b | exact Es1f | rewrite Es1m; exact Xlive | reflexivity | exact Xret | exact Xmsg
                  | exact Es1h | rewrite Es1m, Es1k; exact Xbk | (rewrite Es1m; reflexivity) ]. }
        destruct (Z.eq_dec (is_length s) copy) as [LE | LN].
        * (* the field is done: length := 0, NAME *)
          rewrite LE, Z.sub_diag. cbn [Z.eqb negb].
          destruct (ex_post_name v C s1 c r copy R2 M2 Hc ltac:(rewrite Es1l; exact LE) HM2 RI HE2) as (R3 & M3 & Hms3 & EM3 & HF3 & HV3).
          set (Ma := wbytes M2 (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) in *.
          assert (HMa : LMEM v (mkW (iset_length s1 0) c r1) Ma).
          { apply (LMEM_store_scalar v C s1 c r1 _ M2 108 _ HM2r); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6p_upd_length_h M2 (cv_S v) _ s1 0 (lm_sc _ _ _ HM2r)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          assert (HRCa : RETC v (mkW (iset_length s1 0) c r1) Ma) by (subst Ma; retc_tower C HRC2).
          assert (HXa : LX v (mkW (iset_length s1 0) c r1)).
          { apply (LX_step0 v s1 c r1 _ c r1 HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)); try reflexivity;
              first [exact Xret | exact Xmsg | (change (live_mode (is_mode s1)); rewrite Es1m; exact Xlive) | (change (bk_ok (is_mode s1) (is_back s1)); rewrite Es1m, Es1k; exact Xbk)]. }
          assert (HFa : MFRAME v (ir_put r) (ir_put r) M1 Ma).
          { subst Ma. apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF2 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
          assert (SBa : same_blocks s (iset_length s1 0)).
          { unfold same_blocks in *. change (is_self_blk (iset_length s1 0)) with (is_self_blk s1).
            change (is_window_blk (iset_length s1 0)) with (is_window_blk s1). change (is_wbits (iset_length s1 0)) with (is_wbits s1). exact SB1. }
          destruct (exh_to_name v s c r M g M1 (iset_length s1 0) c r1 R3 Ma hb g1 C
                      ltac:(change (is_mode s1 = EXTRA); rewrite Es1m; exact Hmode) Hhd HC1 HR1
                      ltac:(change (is_head s1 = 0); rewrite Es1d; exact Hh0) Hck2 SBa eq_refl E1 G1 HFa Hfp1
                      HMa HRCa HXa HF3 HV3 RI1 CI HC (proj1 (ex_g_kept s c r copy g))
                      (proj1 (proj2 (ex_g_kept s c r copy g))) (proj2 (proj2 (ex_g_kept s c r copy g))))
            as (R' & M' & pc' & Hms4 & HP).
          exists R', M', pc'. split; [|exact HP].
          eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [| exact Hms4].
          rewrite EM3 in Hms3. exact Hms3.
        * (* the field goes on: leave *)
          assert (LN' : is_length s - copy <> 0) by (clear - LN Hcp; lia).
          rewrite (proj2 (Z.eqb_neq _ _) LN'). cbn [negb].
          destruct (ex_post_leave v C s1 c r copy R2 M2 Hc ltac:(rewrite Es1l; clear - LN Hcp Hlr; lia) HM2 HRC2 RI HE2) as (R3 & M3 & Hms3 & EM3 & HL3).
          rewrite Es1l in EM3.
          assert (HM3 : LMEM v (mkW (iset_length s1 (is_length s - copy)) c r1) M3).
          { rewrite EM3. apply (LMEM_store_scalar v C s1 c r1 _ M2 108 _ HM2r); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6p_upd_length_h M2 (cv_S v) _ s1 (is_length s - copy) (lm_sc _ _ _ HM2r)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          exists R3, M3, pc6p_leave. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
          apply (harm_post_of v hb g g1 (mkW s c r) (ALeave (mkW (iset_length s1 (is_length s - copy)) c r1)) M M1 R3 M3 pc6p_leave
                   HC1 ltac:(cbn [ares_w w_s]; change (is_head s1 = 0); rewrite Es1d; exact Hh0) ltac:(cbn; lia) ltac:(cbn; lia) E1 G1 HR1); [| exact (ex_g_noclr s c r copy g)].   (* F3 *)
          cbn [arm_post w_r]. split; [reflexivity|]. split.
          -- split; [exact HM3|]. split.
             ++ apply (LX_step0 v s1 c r1 _ c r1 HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)); try reflexivity;
                  first [exact Xret | exact Xmsg | (change (live_mode (is_mode s1)); rewrite Es1m; exact Xlive) | (change (bk_ok (is_mode s1) (is_back s1)); rewrite Es1m, Es1k; exact Xbk)].
             ++ split; [| exact HL3].
                unfold same_blocks in *. cbn [w_s]. change (is_self_blk (iset_length s1 (is_length s - copy))) with (is_self_blk s1).
                change (is_window_blk (iset_length s1 (is_length s - copy))) with (is_window_blk s1).
                change (is_wbits (iset_length s1 (is_length s - copy))) with (is_wbits s1). exact SB1.
          -- rewrite EM3. change (ir_put r1) with (ir_put r).
             apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF2 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.
End ArmEXTRAh.
End FXG.
