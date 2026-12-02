(*            (P2-E13,           ): the P twin of                 (          , E13), from        's rename draft
   (                  ), by                     the TIME arm with a gz_header (cv_hd v = H <> 0) on the dsl plain
   image, + 0x29c, and its piece from + 0xd38 where FLAGS's code enters (time_core0_h). After NEEDBITS(32) (       's
   InflGzTm1p loop, no head access): head->time := hold (InflHdTm1p.tmh_head), InflGzTm2p's tail from + 0xd7c (crc on:
   hold's bytes and crc32; off: straight on), INITBITS, mode := OS, into OS's loop at + 0xdf0: that part is the
   Section hypothesis OS0h (OS with a header from + 0xdf0, the head twin of InflGzOs3p.arm_OS_core0). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExl3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHcrc3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzCrcBp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzOs1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzOs2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzTmMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzTm1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzTm2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdCom3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdTm1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma tm_s1_head : forall s h x, tm_s1 (iset_head s h) x = iset_head (tm_s1 s x) h.
Proof. intros s h x. unfold tm_s1. rewrite hcrc_on_head. destruct (hcrc_on s); [| reflexivity]. rewrite ih_check, ih_check_c. reflexivity. Qed.

(** the model: TIME on the state with its head H <> 0 *)
Section M.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.
  Let HB : (H =? 0) = false. Proof. apply Z.eqb_neq. exact HH. Qed.

  Lemma harm_TIME_run_h : forall r1, NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
    harm_TIME (mkW (iset_head s H) c r, g)
    = harm_OS (mkW (iset_head (iset_mode (tm_s1 s (ir_hold r1)) OS) H) c (irset_bits (irset_hold r1 0) 0),
               gzh_set_time g (ir_hold r1)).
  Proof.
    intros r1 HN. pose proof (NEEDBITS_whd 32 s c r _ H HN) as HN'. unfold whd in HN'. cbn [w_s w_c w_r] in HN'.
    unfold harm_TIME, hbind, hgs, hret, head_upd, hlift. hred. rewrite HN'. cbv beta iota.
    rewrite HOLD_eq. cbv beta iota. hred. rewrite HB. cbv beta iota.
    rewrite hcrc_on_head. unfold tm_s1. destruct (hcrc_on s).
    - unfold CRC4. rewrite us_eq. cbv beta iota. rewrite INITBITS_eq. cbv beta iota. rewrite set_mode_eq. cbv beta iota.
      rewrite ih_check. rewrite ih_check_c, ih_mode. reflexivity.
    - rewrite INITBITS_eq. cbv beta iota. rewrite set_mode_eq. cbv beta iota. rewrite ih_mode. reflexivity.
  Qed.

  Lemma harm_TIME_leave_h : forall w1, NEEDBITS 32 (mkW s c r) = ALeave w1 ->
    harm_TIME (mkW (iset_head s H) c r, g) = HLeave (whd w1 H, g).
  Proof.
    intros w1 HN. pose proof (NEEDBITS_whd_leave 32 s c r _ H HN) as HN'. cbn [whd w_s w_c w_r] in HN'.
    unfold harm_TIME, hbind, hgs, hret, head_upd, hlift. hred. rewrite HN'. reflexivity.
  Qed.
End M.

Section TmMem.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** the time store: LMEM / RETC kept, the header at gzh_set_time, MFRAMEH *)
  Lemma tmh_mem_facts : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> 0 <= ir_hold r < 2 ^ 64 ->
    LMEM v (mkW s c r) (wbytes M (zw (cv_hd v + 8)) (Z_to_le_bytes 8 (ir_hold r)))
    /\ RETC v (mkW s c r) (wbytes M (zw (cv_hd v + 8)) (Z_to_le_bytes 8 (ir_hold r)))
    /\ hrep6 (wbytes M (zw (cv_hd v + 8)) (Z_to_le_bytes 8 (ir_hold r))) (cv_hd v) hb (gzh_set_time g (ir_hold r))
    /\ MFRAMEH v hb g (ir_put r) (ir_put r) M (wbytes M (zw (cv_hd v + 8)) (Z_to_le_bytes 8 (ir_hold r))).
  Proof.
    intros s c r M hb g HC HR HM HRC Hput Hho.
    pose proof HR as HR'. destruct HR' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    set (M1 := wbytes M (zw (cv_hd v + 8)) (Z_to_le_bytes 8 (ir_hold r))).
    assert (Hag1 : agree_out [(cv_hd v + 8, 8)] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg1 : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
    assert (Hfar : far6 v [(cv_hd v + 8, 8)]).
    { apply (far6_hfp v hb g M _ HC HR).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    split; [exact (LMEM_agree_far v C _ s c r M M1 HM Hput Hfar Hag1 Hg1)|].
    split; [exact (RETC_agree_far v C _ _ M M1 HRC Hfar Hag1)|].
    split; [subst M1; exact (hrep6_st_time M (cv_hd v) hb g _ HR Hho (bufs_off_ctx v hb g HC))|].
    subst M1. apply MFRAMEH_wb; [apply MFRAMEH_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros x Hx. right. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
  Qed.
End TmMem.

Lemma hctx6_set_time : forall v hb g t, hctx6 v hb g -> hctx6 v hb (gzh_set_time g t).
Proof. intros v hb g t H. apply (hctx6_same v hb g); try reflexivity; exact H. Qed.

Section ArmTIMEh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** OS with a header from its loop at + 0xdf0 (TIME's fall-through): the head twin of InflGzOs3p.arm_OS_core0 *)
  Hypothesis OS0h : forall v s c r R M hb g, ictx v ->
    is_mode s = OS -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 -> ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xde8))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_OS (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.

  (** + 0xde0 .. OS's loop, for the state s1 the field left, mode := OS, a header g1 *)
  Lemma tmh_init_core : forall v s s1 c r R M1 hb g1, ictx v ->
    is_mode s = TIME -> cv_hd v <> 0 -> hctx6 v hb g1 -> hrep6 M1 (cv_hd v) hb g1 -> is_head s1 = 0 ->
    0 <= is_check s1 < 2 ^ 64 -> 0 <= is_length s1 < 2 ^ 32 ->
    is_wrap s1 = is_wrap s -> is_wbits s1 = is_wbits s -> is_flags s1 = is_flags s -> is_havedict s1 = is_havedict s ->
    LMEM v (mkW s1 c r) M1 -> RETC v (mkW s1 c r) M1 -> LX v (mkW s c r) -> TLJE v c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xdd8))) M1 s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s1 c r) hb g1 M1
           (harm_OS (mkW (iset_head (iset_mode s1 OS) (cv_hd v)) c (irset_bits (irset_hold r 0) 0), g1)) R' M' pc'.
  Proof.
    intros v s s1 c r R M1 hb g1 C Hmode Hhd HC HR Hh0 Hck Hlr Ew Eb Ef Eh HM HRC HX HJ RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof RI as RI0. open_rinv RI0.
    set (r2 := irset_bits (irset_hold r 0) 0).
    assert (RI2 : RINV (cv_NI v) (cv_NO v) r2).
    { clear - RI. destruct RI as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11). subst r2. destruct r; cbn in *.
      unfold RINV; cbn; repeat split; lia. }
    set (s2 := iset_mode s1 OS).
    assert (HX2 : LX v (mkW s2 c r2)).
    { apply (LX_step0 v s c r s2 c r2 HX NH NB); subst s2;
        first [ exact Ew | exact Eb | exact Ef | live_mode_tac | reflexivity | exact Xret | exact Xmsg | exact Eh | bk_side ]. }
    destruct (gz_mode_mem v C s1 c r M1 OS RI HM HRC) as (HM2 & HRC2 & HF2).
    change (Z_to_le_bytes 4 OS) with (Z_to_le_bytes 4 16183) in HM2, HRC2, HF2.
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16183)) in *.
    pose proof (hrep6_mframe v hb g1 (ir_put r) (ir_put r) M1 M2 HC HR ltac:(lia) ltac:(lia) HF2) as HR2.
    destruct (tm_init v C s1 c r R M1 HM RI HJ) as (R1 & Hms1 & HF1 & HV1).
    destruct (OS0h v s2 c r2 R1 M2 hb g1 C eq_refl Hhd HC HR2 ltac:(subst s2; apply is_head_m; exact Hh0) Hck Hlr
                ltac:(subst r2; cbn; lia) HM2 HRC2 HX2 HF1 HV1 RI2 CI)
      as (R' & M' & pc' & Hms2 & HP).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    apply (harm_post_chain v (mkW s1 c r) (mkW s2 c r2) hb g1 g1 M1 M2);
      [subst s2; apply same_blocks_mode | exact (MFRAMEH_of_MFRAME v hb g1 _ _ M1 M2 HF2) | intros x Hx; exact Hx | exact HP | chp_t ..].
  Qed.

  (** after NEEDBITS(32): + 0xd70 .. head->time := hold .. OS's loop *)
  Lemma tmh_tail_core : forall v s c r R M hb g, ictx v ->
    is_mode s = TIME -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> TLJE v c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd68))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M
           (harm_OS (mkW (iset_head (iset_mode (tm_s1 s (ir_hold r)) OS) (cv_hd v)) c (irset_bits (irset_hold r 0) 0),
                     gzh_set_time g (ir_hold r))) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX HJ RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    pose proof C as C0. open_ictx C0. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (tmh_head v C s c r R M hb g Hhd HC HR HM RI HJ) as (R0 & Hms0 & HJ0).
    destruct (tmh_mem_facts v C s c r M hb g HC HR HM HRC Hput Rhold64) as (HM0 & HRC0 & HR0 & HMF0).
    set (M0 := wbytes M (zw (cv_hd v + 8)) (Z_to_le_bytes 8 (ir_hold r))) in *.
    set (g1 := gzh_set_time g (ir_hold r)) in *.
    pose proof (hctx6_set_time v hb g (ir_hold r) HC) as HC1. fold g1 in HC1.
    (* the rest is a run from M0 at + 0xd7c *)
    assert (REST : exists R' M' pc',
      msteps DPImg.psegs (mkst R0 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd74))) M0 s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g1 M0
           (harm_OS (mkW (iset_head (iset_mode (tm_s1 s (ir_hold r)) OS) (cv_hd v)) c (irset_bits (irset_hold r 0) 0), g1)) R' M' pc').
    { destruct (hcrc_on s) eqn:Hon.
      - assert (E1 : tm_s1 s (ir_hold r) = iset_check s (icrc32_upd (is_check s)
                       [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8); wrap8 (Z.shiftr (ir_hold r) 16); wrap8 (Z.shiftr (ir_hold r) 24)]))
          by (unfold tm_s1; rewrite Hon; reflexivity).
        rewrite E1. clear E1.
        destruct (tmh_tc_call v C s c r R0 M0 Hon Hwr Hck HM0 RI HJ0) as (R1 & Hms1 & HCC0 & HO).
        set (Mb := wbytes (wbytes (wbytes (wbytes M0 (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r)))
                     (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)))
                     (zw (cv_sp v - 224 + 118)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 16)))
                     (zw (cv_sp v - 224 + 119)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 24))) in *.
        assert (AGb : agree_out (HOLE v) M0 Mb).
        { unfold Mb. apply (hole_wbytes v C); [| lia | cbn; lia]. apply (hole_wbytes v C); [| lia | cbn; lia].
          apply (hole_wbytes v C); [| lia | cbn; lia]. apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia]. }
        assert (Gb : forall x, M0 x <> None -> Mb x <> None)
          by (intros x Hx; unfold Mb; apply wbytes_grows; apply wbytes_grows; apply wbytes_grows; apply wbytes_grows; exact Hx).
        assert (D0 : cell DPImg.psegs Mb (cv_sp v - 224 + 116) 1 (ir_hold r))
          by (unfold Mb; repeat (apply cell_write_other; [| lia | lia | lia | cbn; lia | cbn; lia]); apply cell_write_same; lia).
        assert (D1 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 1) 1 (ir_hold r / 2 ^ 8))
          by (replace (cv_sp v - 224 + 116 + 1) with (cv_sp v - 224 + 117) by lia;
              unfold Mb; repeat (apply cell_write_other; [| lia | lia | lia | cbn; lia | cbn; lia]); apply cell_write_same; lia).
        assert (D2 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 2) 1 (ir_hold r / 2 ^ 16))
          by (replace (cv_sp v - 224 + 116 + 2) with (cv_sp v - 224 + 118) by lia;
              unfold Mb; repeat (apply cell_write_other; [| lia | lia | lia | cbn; lia | cbn; lia]); apply cell_write_same; lia).
        assert (D3 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 3) 1 (ir_hold r / 2 ^ 24))
          by (replace (cv_sp v - 224 + 116 + 3) with (cv_sp v - 224 + 119) by lia; unfold Mb; apply cell_write_same; lia).
        pose proof (rdn4_cells Mb (cv_sp v - 224 + 116) (ir_hold r) (ir_hold r / 2 ^ 8) (ir_hold r / 2 ^ 16) (ir_hold r / 2 ^ 24)
                      ltac:(lia) ltac:(lia) D0 D1 D2 D3) as Hrdn.
        remember (Z_to_le_bytes 1 (ir_hold r) ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 8) ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 16)
                  ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 24)) as d eqn:Ed in Hrdn.
        assert (Hlen : length d = 4%nat) by (rewrite Ed; reflexivity).
        assert (Emap : map bv_unsigned d = [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8); wrap8 (Z.shiftr (ir_hold r) 16); wrap8 (Z.shiftr (ir_hold r) 24)])
          by (rewrite Ed, bytes4_val, !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.wrap8_mod, !Z.shiftr_div_pow2 by lia; reflexivity).
        rewrite <- Hlen in Hrdn.
        assert (HCC : CCALL v (addr! (AddrP.f_inflate + 0xdbc)) (is_check s) (Z.of_nat (length d)) R1) by (rewrite Hlen; exact HCC0).
        assert (Hret : ret_ok (zw (addr! (AddrP.f_inflate + 0xdbc)))) by (apply ret_ok_lit; [lia | reflexivity]).
        destruct (gz_crc_call v C ROM ROMok CRC s c r R1 M0 Mb d _ (is_check s) Hck ltac:(rewrite Hlen; lia) Hret HM0 HRC0 RI AGb Gb Hrdn HCC)
          as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & HM3 & HRC3 & HF3 & HA).
        rewrite Emap in B10, HA.
        remember (icrc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8); wrap8 (Z.shiftr (ir_hold r) 16); wrap8 (Z.shiftr (ir_hold r) 24)])
          as A eqn:EA.
        assert (HO2 : OCALL v r R2).
        { unfold OCALL in HO |- *.
          repeat match goal with |- context [getr R2 ?k] => rewrite (Hfr2 k eq_refl) end.
          exact HO. }
        destruct (tm_tc_post v C s c r R2 mem3 A HM3 RI HA B10 B2 HO2) as (R3 & Hms3 & HJ3).
        destruct (gz_check_mem v C s c r mem3 A RI HM3 HRC3) as (HMc & HRCc & HFc).
        pose proof (hrep6_mframe v hb g1 (ir_put r) (ir_put r) M0 mem3 HC1 HR0 ltac:(lia) ltac:(lia) HF3) as HR3.
        pose proof (hrep6_mframe v hb g1 (ir_put r) (ir_put r) mem3 _ HC1 HR3 ltac:(lia) ltac:(lia) HFc) as HRc.
        destruct (tmh_init_core v s (iset_check s A) c r R3 _ hb g1 C Hmode Hhd HC1 HRc ltac:(cbn; exact Hh0) ltac:(cbn; lia) Hlr
                    eq_refl eq_refl eq_refl eq_refl HMc HRCc HX HJ3 RI CI)
          as (R' & M' & pc' & Hms4 & HP).
        exists R', M', pc'. split.
        { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
        apply (harm_post_chain v (mkW s c r) (mkW (iset_check s A) c r) hb g1 g1 M0 (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)));
          [split; [reflexivity | split; reflexivity] | | intros x Hx; exact Hx | exact HP | chp_t ..].
        exact (MFRAMEH_of_MFRAME v hb g1 _ _ _ _ (MFRAME_trans v _ _ _ _ _ _ HF3 HFc)).
      - assert (E1 : tm_s1 s (ir_hold r) = s) by (unfold tm_s1; rewrite Hon; reflexivity).
        rewrite E1. clear E1.
        destruct (tmh_tail_off v C s c r R0 M0 Hon Hwr HM0 RI HJ0) as (R1 & Hms1 & HJ1).
        destruct (tmh_init_core v s s c r R1 M0 hb g1 C Hmode Hhd HC1 HR0 Hh0 Hck Hlr eq_refl eq_refl eq_refl eq_refl HM0 HRC0 HX HJ1 RI CI)
          as (R' & M' & pc' & Hms2 & HP).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HP]. }
    destruct REST as (R' & M' & pc' & Hms1 & HP).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms0 | exact Hms1]|].
    apply (harm_post_chain v (mkW s c r) (mkW s c r) hb g g1 M M0); [apply same_blocks_refl | exact HMF0 | intros x Hx; exact Hx | exact HP | chp_t ..].
  Qed.

  (** the NEEDBITS result, from wherever the caller's walk reached (+ 0x29c or + 0xd38) *)
  Lemma tmh_from_need : forall v s c r R M pc0 hb g, ictx v ->
    is_mode s = TIME -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    match NEEDBITS 32 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd68))) M s6p_rom)
        /\ TLJE v c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 32 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc0) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_TIME (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M pc0 hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX RI CI HN.
    pose proof HX as HX0. open_lx HX0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof RI as RI0. open_rinv RI0.
    destruct (NEEDBITS 32 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
    - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb32).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (harm_TIME_run_h s c r g (cv_hd v) Hhd r1 EN).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
      destruct (tmh_tail_core v s c r1 R1 M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM1 HRC1 HX1 HJE RI1 CI) as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (harm_post_chain v (mkW s c r) (mkW s c r1) hb g g M M); [apply same_blocks_refl | | intros x Hx; exact Hx | exact HP | chp_t ..].
      cbn [w_r]. rewrite Q1. apply MFRAMEH_refl.
    - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (harm_TIME_leave_h s c r g (cv_hd v) _ EN).
      exists R1, M, pc6p_leave. split; [exact Hms1|].
      apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r1)) M R1 M pc6p_leave HC Hh0 ltac:(cbn; lia)
               ltac:(cbn; rewrite Q1; lia) HR).
      cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
      split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
      split; [| split; [apply same_blocks_refl | exact HL1]].
      apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.

  (** FLAGS's code enters at + 0xd38 (bits < 32 there) *)
  Lemma time_core0_h : forall v s c r R M hb g, ictx v ->
    is_mode s = TIME -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 -> ir_bits r < 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd30))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_TIME (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr Hb HM HRC HX HF HV RI CI.
    exact (tmh_from_need v s c r R M _ hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX RI CI (tm_need0 v C s c r R M Hb HM HRC HF HV RI CI)).
  Qed.

  Lemma time_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = TIME -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x29c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_TIME (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX HF HV RI CI.
    exact (tmh_from_need v s c r R M _ hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX RI CI (tm_need v C s c r R M HM HRC HF HV RI CI)).
  Qed.

  Lemma dispatch_h_TIME : forall v s c r g, is_mode s = TIME ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_TIME (mkW (iset_head s (cv_hd v)) c r, g).
  Proof.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with TIME by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_TIME_sim : harm_stmt TIME.
  Proof.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_TIME by exact Hmode.
    change (arm6p_pc TIME) with (addr! (AddrP.f_inflate + 0x29c)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (time_core_h v s c r R M hb g C Hmode Hhd HC HR (hc_sr_head s SR) (hc_sr_check s SR) (hc_sr_length_h s SR) HM HRC HX
             HF HV RI CI).
  Qed.
End ArmTIMEh.
End FXG.
