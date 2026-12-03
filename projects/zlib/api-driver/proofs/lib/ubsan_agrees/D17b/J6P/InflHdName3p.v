(*         P2-E13: J6U/InflHdName3.v ported to the plain image by renames (                  ), then P's NAME arm
   (                      + 0x1184 / + 0x1208 / + 0x1250 / COMMENT at + 0x126c, the skip's head store). *)
(* E13 remainder (          ): the NAME arm with a gz_header (cv_hd v = H <> 0), + 0x17a4. FNAME clear: head->name :=
   Z_NULL (+ 0x17c4), state->length := 0, mode := COMMENT, COMMENT's code (nm_skip_h, then InflHdCom3.com_core_h);
   FNAME set and no input: E12's nm_dry; else E12's entry, the loop with the buffer stores (InflHdName2.nmh_loop),
   E12's exit (crc, leave or length := 0 / COMMENT) on the state with state->length := the scan's length.
   name_core_h is the NAMEh of                             (+ amend-1541),          's EXTRA hypothesis.
   F3 (          , 10-31): the chain points carry harm_post's CLRS; the FNAME-clear one by InflHd3.chp_clear, the
   scan's by InflHdOrd (COMMENT keeps the name; the scan keeps a present buffer present). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflA_Check1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflA_Check2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzChkp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzHcrc2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzHcrc3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzName1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzName2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzNameMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzName3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd4p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdHcrcp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdCom2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdCom3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdNameMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdName1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdName2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflHdOrd.   (* F3 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Lemma is_head_lm : forall s x m, is_head s = 0 -> is_head (iset_mode (iset_length s x) m) = 0.
Proof. intros [] x m H; exact H. Qed.

Section NameArmH.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia
                    | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity
                    | match goal with |- ?GG => idtac "NMSH REG" GG end ] end
          | match goal with |- ?GG => idtac "NMSH CLOSE LEFT" GG end ].

  (** FNAME clear, a header: + 0x1184 .. head->name := NULL (+ 0x1198) .. `j + 0x125c` .. length := 0, mode := COMMENT
      .. + 0x126c (COMMENT's code, LFIX restored) *)
  Lemma nm_skip_h : forall s c r R M hb g,
    Z.land (is_flags s) 2048 = 0 -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1264)))
           (wbytes (wbytes (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 108)) (Z_to_le_bytes 4 0))
                   (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M hb g Hf Hhd HC HH HM HF HV RI.
    open_ictx C. open_lmem HM. open_frame Mfr. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    pose proof (cm_flags_b1 v s M (is6p_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 8 = 0) by (apply (proj2 (flagb1_bit (is_flags s) 3 ltac:(lia))); exact Hf).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symex ilS 16%nat [false; false] [RVal (EVar 45%nat); RVal (EVar 46%nat)] (@nil (Z * expr))
      [(45%nat, 256); (46%nat, 2 ^ 63)] v r [fb; cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMSH LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** two stores in the state struct (length := 0 at + 92, mode := COMMENT at + 8): LMEM, RETC, hrep6, MFRAMEH *)
  Lemma nm_len_mode_facts : forall s c r M M0 hb g g0, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    MFRAMEH v hb g0 (ir_put r) (ir_put r) M0 M ->
    LMEM v (mkW (iset_mode (iset_length s 0) COMMENT) c r)
      (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187))
    /\ RETC v (mkW (iset_mode (iset_length s 0) COMMENT) c r)
      (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187))
    /\ hrep6 (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) (cv_hd v) hb g
    /\ MFRAMEH v hb g0 (ir_put r) (ir_put r) M0
         (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)).
  Proof.
    intros s c r M M0 hb g g0 HC HR HM HRC Hput HMF.
    pose proof C as C0. open_ictx C0. pose proof HC as HC1. destruct HC1 as (HF & _).
    set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)).
    set (M1 := wbytes Ma (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)).
    assert (HMa : LMEM v (mkW (iset_length s 0) c r) Ma).
    { apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_length_h M (cv_S v) _ s 0 (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split.
    { apply (LMEM_store_scalar v C _ c r _ Ma 8 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h Ma (cv_S v) _ _ COMMENT (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [subst M1 Ma; retc_tower C HRC|].
    assert (HRa : hrep6 Ma (cv_hd v) hb g).
    { assert (Hag1 : agree_out [(cv_S v + 108, 4)] M Ma).
      { subst Ma. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
      apply (hrep6_agree _ M Ma _ hb _ HR Hag1); [intros a Ha; subst Ma; apply wbytes_grows, Ha|].
      intros x Hx Hfp. destruct (HF x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
    split.
    { assert (Hag2 : agree_out [(cv_S v + 8, 4)] Ma M1).
      { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
      apply (hrep6_agree _ Ma M1 _ hb _ HRa Hag2); [intros a Ha; subst M1; apply wbytes_grows, Ha|].
      intros x Hx Hfp. destruct (HF x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
    subst M1 Ma. apply MFRAMEH_wb; [apply MFRAMEH_wb; [exact HMF | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia
                                   | rewrite length_Z_to_le_bytes; cbn; lia |];
      intros x Hx; left; rewrite length_Z_to_le_bytes in Hx; cbn in Hx; lia.
  Qed.

  (** the skip's head->name store: LMEM / RETC kept, the header with name = NULL, MFRAMEH *)
  Lemma nm_null_facts : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s c r) (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0))
    /\ RETC v (mkW s c r) (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0))
    /\ hrep6 (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0)) (cv_hd v) hb (gzh_set_name g None)
    /\ MFRAMEH v hb g (ir_put r) (ir_put r) M (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0)).
  Proof.
    intros s c r M hb g HC HR HM HRC Hput.
    pose proof HR as HR'. destruct HR' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    set (M1 := wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0)).
    assert (Hag1 : agree_out [(cv_hd v + 40, 8)] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg1 : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
    assert (Hfar : far6 v [(cv_hd v + 40, 8)]).
    { apply (far6_hfp v hb g M _ HC HR).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    split; [exact (LMEM_agree_far v C _ s c r M M1 HM Hput Hfar Hag1 Hg1)|].
    split; [exact (RETC_agree_far v C _ _ M M1 HRC Hfar Hag1)|].
    split.
    { subst M1. apply hrep6_null_name; [exact HR|]. intros a Ha. apply (hctx6_bufsep v hb g HC a).
      destruct Ha as [Ha | Ha]; [left | right; right]; exact Ha. }
    subst M1. apply MFRAMEH_wb; [apply MFRAMEH_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros x Hx. right. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
  Qed.
End NameArmH.

Section ArmNAMEh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** NAME's code from its entry, with a gz_header *)
  Lemma name_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = NAME -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_NAME (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX HF HV RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof C as C0. open_ictx C0. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z.eq_dec (Z.land (is_flags s) 2048) 0) as [F0 | F1].
    - (* FNAME clear *)
      rewrite (harm_NAME_skip_h s c r g (cv_hd v) Hhd F0).
      destruct (nm_skip_h v C s c r R M hb g F0 Hhd HC HR HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
      destruct (nm_null_facts v C s c r M hb g HC HR HM HRC Hput) as (HMn & HRCn & HRn & HMFn).
      pose proof (hctx6_name_kept v hb g None I HC) as HCn.
      destruct (nm_len_mode_facts v C s c r _ M hb (gzh_set_name g None) g HCn HRn HMn HRCn Hput HMFn)
        as (HM1 & HRC1 & HR1 & HMF1).
      assert (HX1 : LX v (mkW (iset_mode (iset_length s 0) COMMENT) c r)).
      { apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
      destruct (com_core_h ROM ROMok CRC CRCN v (iset_mode (iset_length s 0) COMMENT) c r R1 _ hb (gzh_set_name g None) C eq_refl
                  Hhd HCn HR1 (is_head_lm s 0 COMMENT Hh0) Hck ltac:(cbn; lia) HM1 HRC1 HX1 HF1 HV1 RI CI)
        as (R' & M' & pc' & Hms2 & HP2).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (harm_post_chain v (mkW s c r) (mkW (iset_mode (iset_length s 0) COMMENT) c r) hb g (gzh_set_name g None) M
               (wbytes (wbytes (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 108)) (Z_to_le_bytes 4 0))
                       (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)));
        [unfold same_blocks; cbn [w_s]; split; [reflexivity | split; reflexivity] | exact HMF1
        | intros x Hx; exact (hfp6_name_kept _ hb g None x I Hx) | exact HP2 | exact HC
        | left; reflexivity | | left; reflexivity].
      (* F3: the name buffer, cleared by the struct store, keeps its bytes *)
      pose proof (hrep6_obufs v M hb g HR) as (_ & Bn0 & _). pose proof HR as (HH0 & _ & HH80 & _).
      pose proof (ic_S _ C) as CSx.
      apply (chp_clear v hb g _ [(cv_hd v + 40, 8); (cv_S v + 108, 4); (cv_S v + 8, 4)] M);
        [ exact HC | exact Bn0 | apply obuf_n_hfp | intros x Hx; exact (proj1 (hfp6_clear_n v hb g x HC Hx))
        | agree_wb_t | intros x Hx; apply wbytes_grows, wbytes_grows, wbytes_grows, Hx
        | intros x Hx; cbn in Hx; lia | intros x Hx; exact (proj2 (hfp6_clear_n v hb g x HC Hx))
        | exact (InflHdOrd.hkp_COMMENT (mkW (iset_head (iset_mode (iset_length s 0) COMMENT) (cv_hd v)) c r, gzh_set_name g None)) ].
    - destruct (Z.eq_dec (ir_have r) 0) as [H0 | H1].
      + (* FNAME set, no input *)
        rewrite (harm_NAME_dry_h s c r g (cv_hd v) F1 H0).
        destruct (nm_dry v C s c r R M F1 H0 HM HRC HF HV RI) as (R1 & Hms1 & HL1).
        exists R1, M, pc6p_leave. split; [exact Hms1|].
        apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r)) M R1 M pc6p_leave HC Hh0 ltac:(cbn; lia) ltac:(cbn; lia) HR).
        cbn [arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
        split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL1].
      + (* the scan *)
        destruct (scan_store (ic_input c) (ir_next r) (ir_have r) true (is_length s) (gzh_name g) (gzh_name_max g))
          as [[[copy len] len'] buf'] eqn:Esc.
        (* F3: the scan keeps a present buffer present *)
        assert (Kbuf : gzh_name g <> None -> buf' <> None).
        { intros Hn. pose proof (InflHdOrd.scan_store_some (ic_input c) (ir_next r) (ir_have r) true (is_length s)
                                   (gzh_name g) (gzh_name_max g) Hn) as X. rewrite Esc in X. exact X. }
        rewrite (harm_NAME_scan_h s c r g (cv_hd v) Hhd copy len len' buf' F1 H1 Esc).
        destruct (nm_entry v C s c r R M F1 ltac:(lia) HM HF HV RI CI) as (R1 & Hms1 & HL1).
        rewrite scan_store_ss in Esc.
        destruct (nmh_loop v C (Z.to_nat (ir_have r)) s c r 0 0 (is_length s) (gzh_name g) R1 M M hb g copy len len' buf'
                    Hhd HC (obuf_kept_refl _) Hlr ltac:(rewrite iset_length_same; exact HM) HRC
                    ltac:(rewrite gzh_set_name_same; exact HR) (MFRAMEH_refl v hb g _ M) RI CI ltac:(lia) ltac:(lia) HL1
                    ltac:(rewrite Z.sub_0_r; exact Esc))
          as (R2 & M2 & Hms2 & HL2 & H23 & HM2 & HRC2 & HR2 & HMF2 & K2 & Hlr2 & Hcp & Hln).
        assert (Hc : 0 < copy <= ir_have r) by (clear - Hcp; lia).
        pose proof (hctx6_name_kept v hb g buf' K2 HC) as HC2.
        set (s' := iset_length s len') in *.
        set (s1 := cm_s1 s' c r copy). set (r1 := cm_r1 r copy).
        assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1h : is_havedict s1 = is_havedict s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1d : is_head s1 = is_head s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (SB1 : same_blocks s s1) by (subst s1 s'; unfold cm_s1, same_blocks; destruct (hcrc_on _); (split; [reflexivity | split; reflexivity])).
        assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
        assert (E1h : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity.
        rewrite wrap32_id in E1h by (clear - Hc Rhv0 Rnh Rnx0 CI0; lia).
        assert (RI1 : RINV (cv_NI v) (cv_NO v) r1).
        { unfold RINV. rewrite E1n, E1h. change (ir_put r1) with (ir_put r). change (ir_left r1) with (ir_left r).
          change (ir_in r1) with (ir_in r). change (ir_out r1) with (ir_out r). change (ir_bits r1) with (ir_bits r).
          change (ir_hold r1) with (ir_hold r). clear - Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Hc.
          repeat split; first [assumption | lia]. }
        assert (PRE : exists R3 M3,
                   msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1200))) M2 s6p_rom) (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1248))) M3 s6p_rom)
                   /\ CMX v r copy len R3 /\ LMEM v (mkW s1 c r) M3 /\ RETC v (mkW s1 c r) M3
                   /\ MFRAME v (ir_put r) (ir_put r) M2 M3 /\ 0 <= is_check s1 < 2 ^ 64).
        { destruct (hcrc_on s') eqn:Hon.
          - exact (nmx_crc v C ROM ROMok CRC s' c r copy len R2 M2 Hon Hc Hln Hwr Hck HM2 HRC2 RI CI HL2 H23).
          - destruct (nmx_nocrc v C s' c r copy len R2 M2 Hon Hc Hln HM2 RI Hwr HL2 H23) as (R3 & Hms3 & HX3).
            assert (Es : s1 = s') by (subst s1; unfold cm_s1; rewrite Hon; reflexivity). rewrite Es.
            exists R3, M2. split; [exact Hms3|]. split; [exact HX3|]. split; [exact HM2|]. split; [exact HRC2|].
            split; [apply MFRAME_refl | exact Hck]. }
        destruct PRE as (R3 & M3 & Hms3 & HX3 & HM3 & HRC3 & HF3 & Hck3).
        pose proof (hrep6_mframe v hb _ (ir_put r) (ir_put r) M2 M3 HC2 HR2 ltac:(lia) ltac:(lia) HF3) as HR3.
        assert (HMF3 : MFRAMEH v hb g (ir_put r) (ir_put r) M M3)
          by exact (MFRAMEH_trans v hb g g _ _ _ M M2 M3 HMF2 (MFRAMEH_of_MFRAME v hb g _ _ M2 M3 HF3) (fun x Hx => Hx)).
        assert (HM3r : LMEM v (mkW s1 c r1) M3) by (apply (LMEM_regs v s1 c r c r1 M3 HM3); reflexivity).
        assert (HRC3r : RETC v (mkW s1 c r1) M3) by exact HRC3.
        assert (HX1 : LX v (mkW s1 c r1)).
        { apply (LX_step0 v s c r s1 c r1 HX NH NB);
            first [ exact Es1w | exact Es1b | exact Es1f | rewrite Es1m; exact Xlive | reflexivity | exact Xret | exact Xmsg
                  | exact Es1h | rewrite Es1m, Es1k; exact Xbk | (rewrite Es1m; reflexivity) ]. }
        destruct (Z.eq_dec len 0) as [L0 | L1].
        * (* the name ends here: length := 0, COMMENT *)
          subst len. cbn [Z.eqb negb].
          destruct (nmx_ok v C s1 c r copy R3 M3 Hc HM3 RI HX3) as (R4 & Hms4 & HF4 & HV4).
          destruct (nm_len_mode_facts v C s1 c r1 M3 M hb (gzh_set_name g buf') g HC2 HR3 HM3r HRC3r Hput HMF3)
            as (HM4 & HRC4 & HR4 & HMF4).
          assert (HX4 : LX v (mkW (iset_mode (iset_length s1 0) COMMENT) c r1)).
          { apply (LX_step0 v s1 c r1 _ c r1 HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)); try reflexivity;
              first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
          destruct (com_core_h ROM ROMok CRC CRCN v (iset_mode (iset_length s1 0) COMMENT) c r1 R4 _ hb (gzh_set_name g buf') C
                      eq_refl Hhd HC2 HR4 (is_head_lm s1 0 COMMENT ltac:(rewrite Es1d; exact Hh0)) Hck3 ltac:(cbn; lia)
                      HM4 HRC4 HX4 HF4 HV4 RI1 CI) as (R' & M' & pc' & Hms5 & HP5).
          exists R', M', pc'. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
            eapply msteps_trans; [exact Hms4 | exact Hms5]. }
          apply (harm_post_chain v (mkW s c r) (mkW (iset_mode (iset_length s1 0) COMMENT) c r1) hb g (gzh_set_name g buf') M
                   (wbytes (wbytes M3 (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)));
            [| | | exact HP5 | exact HC | left; reflexivity | | left; reflexivity].
          { cbn [w_s]. unfold same_blocks in *. change (is_self_blk (iset_mode (iset_length s1 0) COMMENT)) with (is_self_blk s1).
            change (is_window_blk (iset_mode (iset_length s1 0) COMMENT)) with (is_window_blk s1).
            change (is_wbits (iset_mode (iset_length s1 0) COMMENT)) with (is_wbits s1). exact SB1. }
          { cbn [w_r]. change (ir_put r1) with (ir_put r). exact HMF4. }
          { intros x Hx. exact (hfp6_name_kept _ hb g buf' x K2 Hx). }
          { (* F3: the name buffer: kept present by COMMENT / HCRC, or absent all along *)
            destruct (gzh_name g) as [ln|] eqn:En.
            - right; right.
              pose proof (InflHdOrd.hkn_n_COMMENT (mkW (iset_head (iset_mode (iset_length s1 0) COMMENT) (cv_hd v)) c r1, gzh_set_name g buf'))
                as K. apply K. cbn [snd gzh_name gzh_set_name]. apply Kbuf. discriminate.
            - left. cbn [gzh_name gzh_set_name]. destruct buf' as [lb|]; [| reflexivity].
              destruct K2 as (l0 & E0 & _). discriminate E0. }
        * (* the name goes on: leave *)
          rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
          destruct (nmx_leave v C s1 c r copy len R3 M3 Hc ltac:(clear - Hln L1; lia) HM3 HRC3 RI HX3) as (R4 & Hms4 & HL4).
          exists R4, M3, pc6p_leave. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
          cbn [harm_post]. rewrite (whd_whd0 (mkW s1 c r1) (cv_hd v) ltac:(cbn [w_s]; rewrite Es1d; exact Hh0)).
          split; [reflexivity|]. split.
          { cbn [loop_post]. split; [exact HM3r|]. split; [exact HX1|]. split; [exact SB1 | exact HL4]. }
          split; [unfold whd; cbn [w_r]; change (ir_put r1) with (ir_put r); exact HMF3|].
          split; [unfold whd; cbn [w_s]; apply ih_head | split; [exact HR3|]].
          (* F3: no buffer cleared *)
          apply CLRS_noclr. split; [intros E; exact E | split; [| intros E; exact E]].
          intros E. cbn [gzh_name gzh_set_name] in E. destruct (gzh_name g) as [ln|] eqn:En; [| reflexivity].
          exfalso. exact (Kbuf ltac:(discriminate) E).
  Qed.

  Lemma dispatch_h_NAME : forall v s c r g, is_mode s = NAME ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_NAME (mkW (iset_head s (cv_hd v)) c r, g).
  Proof.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with NAME by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_NAME_sim : harm_stmt NAME.
  Proof.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_NAME by exact Hmode.
    change (arm6p_pc NAME) with (addr! (AddrP.f_inflate + 0x117c)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (name_core_h v s c r R M hb g C Hmode Hhd HC HR (hc_sr_head s SR) (hc_sr_check s SR) (hc_sr_length_h s SR) HM HRC HX
             HF HV RI CI).
  Qed.
End ArmNAMEh.
End FXG.
