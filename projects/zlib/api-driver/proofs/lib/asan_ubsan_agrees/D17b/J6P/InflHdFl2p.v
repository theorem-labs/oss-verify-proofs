(*            (P2-E13,           ): the P twin of                 (          , E13), from        's rename draft
   (                  ), by                     the FLAGS arm's model with a gz_header (cv_hd v = H <> 0), its two
   stores (flags, head->text) and its INITBITS piece on the dsl plain image: from + 0xd28, mode := TIME, into TIME's
   loop pre at + 0xd38 (InflHdTm2p.time_core0_h, which carries the OS0h Section hypothesis). *)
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
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma is_flags_set : forall s x, is_flags (iset_flags s x) = x. Proof. intros [] x; reflexivity. Qed.
Lemma is_head_flags : forall s x, is_head (iset_flags s x) = is_head s. Proof. intros [] x; reflexivity. Qed.
Lemma is_check_flags : forall s x, is_check (iset_flags s x) = is_check s. Proof. intros [] x; reflexivity. Qed.
Lemma ih_flags_c : forall s h x, iset_flags (iset_head s h) x = iset_head (iset_flags s x) h. Proof. intros [] h x; reflexivity. Qed.

(** the binary's `sll 55; srl 63` of hold: bit 8 *)
Lemma bit8 : forall h, 0 <= h -> h mod 2 ^ 9 / 2 ^ 8 = Z.land (Z.shiftr h 8) 1.
Proof.
  intros h Hh. rewrite Z.shiftr_div_pow2 by lia. change 1 with (Z.ones 1). rewrite Z.land_ones by lia.
  change (2 ^ 9) with 512. change (2 ^ 8) with 256. change (2 ^ 1) with 2. Z.div_mod_to_equations. lia.
Qed.

(** the model: FLAGS on the state with its head H <> 0 *)
Section M.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.
  Let HB : (H =? 0) = false. Proof. apply Z.eqb_neq. exact HH. Qed.

  Lemma harm_FLAGS_bad_h : forall r1 m, NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    (Z.land (swrap32 (ir_hold r1)) 255 <> Z_DEFLATED /\ m = MSG_unknown_compression_method
     \/ Z.land (swrap32 (ir_hold r1)) 255 = Z_DEFLATED /\ Z.land (swrap32 (ir_hold r1)) 57344 <> 0 /\ m = MSG_unknown_header_flags_set) ->
    harm_FLAGS (mkW (iset_head s H) c r, g) = HRun tt (whd (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c m) r1) H, g).
  Proof.
    intros r1 m HN Hb. pose proof (NEEDBITS_whd 16 s c r _ H HN) as HN'. unfold whd in HN'. cbn [w_s w_c w_r] in HN'.
    unfold harm_FLAGS, hbind, hgs, hret, head_upd, hus, hlift. hred. rewrite HN'. cbv beta iota.
    rewrite HOLD_eq. cbv beta iota. rewrite us_eq. cbv beta iota. hred. rewrite is_flags_set.
    destruct Hb as [(Hm & ->) | (Hm & Hf & ->)].
    - rewrite (proj2 (Z.eqb_neq _ _) Hm). cbn [negb]. rewrite go_bad_eq. unfold whd, fl_s1. cbn [w_s w_c w_r].
      rewrite ih_flags_c, ih_mode. reflexivity.
    - rewrite (proj2 (Z.eqb_eq _ _) Hm), (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. rewrite go_bad_eq. unfold whd, fl_s1.
      cbn [w_s w_c w_r]. rewrite ih_flags_c, ih_mode. reflexivity.
  Qed.

  Lemma harm_FLAGS_run_h : forall r1, NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    Z.land (swrap32 (ir_hold r1)) 255 = Z_DEFLATED -> Z.land (swrap32 (ir_hold r1)) 57344 = 0 ->
    harm_FLAGS (mkW (iset_head s H) c r, g)
    = harm_TIME (mkW (iset_head (iset_mode (fl_s2 s (ir_hold r1)) TIME) H) c (irset_bits (irset_hold r1 0) 0),
                 gzh_set_text g (Z.land (Z.shiftr (ir_hold r1) 8) 1)).
  Proof.
    intros r1 HN Hm Hf. pose proof (NEEDBITS_whd 16 s c r _ H HN) as HN'. unfold whd in HN'. cbn [w_s w_c w_r] in HN'.
    unfold harm_FLAGS, hbind, hgs, hret, head_upd, hus, hlift. hred. rewrite HN'. cbv beta iota.
    rewrite HOLD_eq. cbv beta iota. rewrite us_eq. cbv beta iota. hred. rewrite is_flags_set.
    rewrite (proj2 (Z.eqb_eq _ _) Hm), (proj2 (Z.eqb_eq _ _) Hf). cbn [negb]. cbv beta iota. hred.
    rewrite is_head_flags, ih_head, HB. cbv beta iota.
    rewrite ih_flags_c, hcrc_on_head. unfold fl_s2, fl_s1. destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1)))).
    - unfold CRC2. rewrite us_eq. cbv beta iota. rewrite INITBITS_eq. cbv beta iota. rewrite set_mode_eq. cbv beta iota.
      rewrite ih_check, is_check_flags, ih_check_c, ih_mode. reflexivity.
    - rewrite INITBITS_eq. cbv beta iota. rewrite set_mode_eq. cbv beta iota. rewrite ih_mode. reflexivity.
  Qed.

  Lemma harm_FLAGS_leave_h : forall w1, NEEDBITS 16 (mkW s c r) = ALeave w1 ->
    harm_FLAGS (mkW (iset_head s H) c r, g) = HLeave (whd w1 H, g).
  Proof.
    intros w1 HN. pose proof (NEEDBITS_whd_leave 16 s c r _ H HN) as HN'. cbn [whd w_s w_c w_r] in HN'.
    unfold harm_FLAGS, hbind, hgs, hret, head_upd, hlift. hred. rewrite HN'. reflexivity.
  Qed.
End M.

Lemma hctx6_set_text : forall v hb g t, hctx6 v hb g -> hctx6 v hb (gzh_set_text g t).
Proof. intros v hb g t H. apply (hctx6_same v hb g); try reflexivity; exact H. Qed.

Section FlMem.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** flags := hold (+ 0x38c), then head->text (+ 0xcd4): LMEM / RETC at fl_s1, the header at gzh_set_text, MFRAMEH *)
  Lemma flh_mem_facts : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW (fl_s1 s (ir_hold r)) c r)
      (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v)) (Z_to_le_bytes 4 (ir_hold r mod 2 ^ 9 / 2 ^ 8)))
    /\ RETC v (mkW (fl_s1 s (ir_hold r)) c r)
      (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v)) (Z_to_le_bytes 4 (ir_hold r mod 2 ^ 9 / 2 ^ 8)))
    /\ hrep6 (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v)) (Z_to_le_bytes 4 (ir_hold r mod 2 ^ 9 / 2 ^ 8)))
             (cv_hd v) hb (gzh_set_text g (Z.land (Z.shiftr (ir_hold r) 8) 1))
    /\ MFRAMEH v hb g (ir_put r) (ir_put r) M
         (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v)) (Z_to_le_bytes 4 (ir_hold r mod 2 ^ 9 / 2 ^ 8))).
  Proof.
    intros s c r M hb g HC HR HM HRC RI.
    pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof HC as HC1. destruct HC1 as (HF & _).
    destruct (fl_flags_mem v C s c r M (ir_hold r) RI HM HRC) as (HM1 & HRC1 & HF1).
    set (M1 := wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) in *.
    assert (HR1 : hrep6 M1 (cv_hd v) hb g) by exact (hrep6_mframe v hb g (ir_put r) (ir_put r) M M1 HC HR ltac:(lia) ltac:(lia) HF1).
    pose proof HR1 as HR1'. destruct HR1' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    set (t := ir_hold r mod 2 ^ 9 / 2 ^ 8).
    assert (Ht : t = Z.land (Z.shiftr (ir_hold r) 8) 1) by (subst t; apply bit8; lia).
    assert (Htr : - 2 ^ 31 <= Z.land (Z.shiftr (ir_hold r) 8) 1 < 2 ^ 31).
    { change 1 with (Z.ones 1). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 8) (2 ^ 1)). lia. }
    set (M2 := wbytes M1 (zw (cv_hd v)) (Z_to_le_bytes 4 t)).
    assert (Hag2 : agree_out [(cv_hd v, 4)] M1 M2).
    { subst M2. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg2 : forall a, M1 a <> None -> M2 a <> None) by (intros a Ha; subst M2; apply wbytes_grows, Ha).
    assert (Hfar : far6 v [(cv_hd v, 4)]).
    { apply (far6_hfp v hb g M1 _ HC HR1).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    split; [exact (LMEM_agree_far v C _ _ c r M1 M2 HM1 Hput Hfar Hag2 Hg2)|].
    split; [exact (RETC_agree_far v C _ _ M1 M2 HRC1 Hfar Hag2)|].
    split.
    { subst M2. rewrite Ht. pose proof (hrep6_st_text M1 (cv_hd v) hb g _ HR1 Htr (bufs_off_ctx v hb g HC)) as X.
      rewrite Z.add_0_r in X. exact X. }
    subst M2. apply MFRAMEH_wb; [apply (MFRAMEH_of_MFRAME v hb g _ _ M M1 HF1) | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros x Hx. right. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
  Qed.
End FlMem.

Section ArmFLAGSh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.
  (** OS with a header from + 0xdf0: InflHdTm2p's OS0h, word for word *)
  Hypothesis OS0h : forall v s c r R M hb g, ictx v ->
    is_mode s = OS -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 -> ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xde8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_OS (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.

  (** + 0xd28 .. TIME's loop, for the state s1 the field left, mode := TIME, a header g1 *)
  Lemma flh_init_core : forall v s s1 c r R M1 hb g1, ictx v ->
    is_mode s = FLAGS -> cv_hd v <> 0 -> hctx6 v hb g1 -> hrep6 M1 (cv_hd v) hb g1 -> is_head s1 = 0 ->
    0 <= is_check s1 < 2 ^ 64 -> 0 <= is_length s1 < 2 ^ 32 ->
    is_wrap s1 = is_wrap s -> is_wbits s1 = is_wbits s -> - 2 ^ 31 <= is_flags s1 < 2 ^ 31 -> is_havedict s1 = is_havedict s ->
    LMEM v (mkW s1 c r) M1 -> RETC v (mkW s1 c r) M1 -> LX v (mkW s c r) -> FLJM v r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd20))) M1 s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s1 c r) hb g1 M1
           (harm_TIME (mkW (iset_head (iset_mode s1 TIME) (cv_hd v)) c (irset_bits (irset_hold r 0) 0), g1)) R' M' pc'.
  Proof.
    intros v s s1 c r R M1 hb g1 C Hmode Hhd HC HR Hh0 Hck Hlr Ew Eb Hfl Eh HM HRC HX HJ RI CI.
    pose proof HX as HX0. open_lx HX0.
    set (r2 := irset_bits (irset_hold r 0) 0).
    assert (RI2 : RINV (cv_NI v) (cv_NO v) r2).
    { clear - RI. destruct RI as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11). subst r2. destruct r; cbn in *.
      unfold RINV; cbn; repeat split; lia. }
    set (s2 := iset_mode s1 TIME).
    assert (W8 : 8 <= is_wbits s).
    { destruct Xwbits as [[(_ & [XM | XM]) | XW] _]; [rewrite Hmode in XM; unfold FLAGS, HEAD in XM; lia | rewrite Hmode in XM; unfold FLAGS, BAD in XM; lia | lia]. }
    assert (HX2 : LX v (mkW s2 c r2)).
    { apply (LX_step8 v s c r s2 c r2 HX); subst s2; try reflexivity;
        [exact Ew | exact Eb | live_mode_tac | exact W8 | | exact Xret | exact Xmsg | exact Eh | bk_side].
      right; right; right. split; [change (is_wrap s1 = 2 \/ is_wrap s1 = 3 \/ is_wrap s1 = 6 \/ is_wrap s1 = 7); rewrite Ew; exact (Xfg Hmode) | exact Hfl]. }
    pose proof RI as RI0. open_rinv RI0.
    destruct (gz_mode_mem v C s1 c r M1 TIME RI HM HRC) as (HM2 & HRC2 & HF2).
    change (Z_to_le_bytes 4 TIME) with (Z_to_le_bytes 4 16182) in HM2, HRC2, HF2.
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16182)) in *.
    pose proof (hrep6_mframe v hb g1 (ir_put r) (ir_put r) M1 M2 HC HR ltac:(lia) ltac:(lia) HF2) as HR2.
    destruct (fl_init v C s1 c r R M1 HM RI HJ) as (R1 & Hms1 & HF1 & HV1).
    destruct (time_core0_h ROM ROMok CRC OS0h v s2 c r2 R1 M2 hb g1 C eq_refl Hhd HC HR2
                ltac:(subst s2; apply is_head_m; exact Hh0) Hck Hlr ltac:(subst r2; cbn; lia) HM2 HRC2 HX2 HF1 HV1 RI2 CI)
      as (R' & M' & pc' & Hms2 & HP).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    apply (harm_post_chain v (mkW s1 c r) (mkW s2 c r2) hb g1 g1 M1 M2);
      [subst s2; apply same_blocks_mode | exact (MFRAMEH_of_MFRAME v hb g1 _ _ M1 M2 HF2) | intros x Hx; exact Hx | exact HP | chp_t ..].
  Qed.
End ArmFLAGSh.
End FXG.
