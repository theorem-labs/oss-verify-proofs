(*            (P2-E13,           ): the P twin of                 (          , E13), from        's rename draft
   (                  ), by                     the OS arm's model with a gz_header (cv_hd v = H <> 0) and its two
   header stores on the dsl plain image (InflHdOs1p.osh_head's). The model is             's: head->os =
   swrap32 (hold >> 8), C's (int) cast, which the binary's `sw` stores. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdFl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdOs1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma os_s1_head : forall s h x, os_s1 (iset_head s h) x = iset_head (os_s1 s x) h.
Proof. intros s h x. unfold os_s1. rewrite hcrc_on_head. destruct (hcrc_on s); [| reflexivity]. rewrite ih_check, ih_check_c. reflexivity. Qed.
Lemma is_head_os_s1 : forall s h, is_head s = 0 -> is_head (os_s1 s h) = 0.
Proof. intros s h E. unfold os_s1. destruct (hcrc_on s); exact E. Qed.

(** the model: OS on the state with its head H <> 0 *)
Section M.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.
  Let HB : (H =? 0) = false. Proof. apply Z.eqb_neq. exact HH. Qed.

  Lemma harm_OS_run_h : forall r1, NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    harm_OS (mkW (iset_head s H) c r, g)
    = harm_EXLEN (mkW (iset_head (iset_mode (os_s1 s (ir_hold r1)) EXLEN) H) c (irset_bits (irset_hold r1 0) 0),
                  gzh_set_os (gzh_set_xflags g (Z.land (ir_hold r1) 255)) (swrap32 (Z.shiftr (ir_hold r1) 8))).
  Proof.
    intros r1 HN. pose proof (NEEDBITS_whd 16 s c r _ H HN) as HN'. unfold whd in HN'. cbn [w_s w_c w_r] in HN'.
    unfold harm_OS, hbind, hgs, hret, head_upd, hlift. hred. rewrite HN'. cbv beta iota.
    rewrite HOLD_eq. cbv beta iota. hred. rewrite HB. cbv beta iota.
    rewrite hcrc_on_head. unfold os_s1. destruct (hcrc_on s).
    - unfold CRC2. rewrite us_eq. cbv beta iota. rewrite INITBITS_eq. cbv beta iota. rewrite set_mode_eq. cbv beta iota.
      rewrite ih_check, ih_check_c, ih_mode. reflexivity.
    - rewrite INITBITS_eq. cbv beta iota. rewrite set_mode_eq. cbv beta iota. rewrite ih_mode. reflexivity.
  Qed.

  Lemma harm_OS_leave_h : forall w1, NEEDBITS 16 (mkW s c r) = ALeave w1 ->
    harm_OS (mkW (iset_head s H) c r, g) = HLeave (whd w1 H, g).
  Proof.
    intros w1 HN. pose proof (NEEDBITS_whd_leave 16 s c r _ H HN) as HN'. cbn [whd w_s w_c w_r] in HN'.
    unfold harm_OS, hbind, hgs, hret, head_upd, hlift. hred. rewrite HN'. reflexivity.
  Qed.
End M.

(** the two OS stores: xflags := hold & 0xff, os := (int)(hold >> 8) *)
Lemma hrep6_st_xos : forall M H hb g h, 0 <= h ->
  hrep6 M H hb g -> bufs_off H hb g ->
  hrep6 (wbytes (wbytes M (zw (H + 16)) (Z_to_le_bytes 4 (h mod 256))) (zw (H + 20)) (Z_to_le_bytes 4 (h / 256))) H hb
        (gzh_set_os (gzh_set_xflags g (Z.land h 255)) (swrap32 (Z.shiftr h 8))).
Proof.
  intros M H hb g h Hh HH Hsep. pose proof HH as HH0. open_hrep6 HH.
  assert (E1 : Z.land h 255 = h mod 256) by (change 255 with (Z.ones 8); rewrite Z.land_ones by lia; reflexivity).
  assert (E2 : Z_to_le_bytes 4 (h / 256) = Z_to_le_bytes 4 (swrap32 (Z.shiftr h 8))).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    rewrite <- (SymExec.Z_to_le_bytes_mod 4 (h / 256)), <- (SymExec.Z_to_le_bytes_mod 4 (swrap32 (h / 256))).
    change (8 * Z.of_nat 4) with 32. rewrite swrap32_mod32. reflexivity. }
  set (M1 := wbytes M (zw (H + 16)) (Z_to_le_bytes 4 (h mod 256))).
  set (M2 := wbytes M1 (zw (H + 20)) (Z_to_le_bytes 4 (h / 256))).
  assert (Hag : agree_out [(H + 16, 8)] M M2).
  { subst M2 M1. apply agree_out_wbytes; [apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia
      | rewrite length_Z_to_le_bytes; cbn; lia |];
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M2 a <> None) by (intros a Ha; subst M2 M1; apply wbytes_grows, wbytes_grows, Ha).
  assert (DS1 : forall a n, H <= a -> a + n <= H + 16 -> disj_franges [(H + 16, 8)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  assert (DS2 : forall a n, H + 24 <= a -> a + n <= H + 80 -> disj_franges [(H + 16, 8)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  pose proof (swrap32_range (Z.shiftr h 8)) as Hsr.
  assert (Hxr : - 2 ^ 31 <= Z.land h 255 < 2 ^ 31) by (rewrite E1; pose proof (Z.mod_pos_bound h 256); lia).
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_os gzh_set_xflags].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ (H + 16) _ _ /\ _ =>
             split; [subst M2; apply cell_write_other; [subst M1; rewrite E1; apply cell_write_same; lia | lia | cbn; lia | lia
                                                       | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia]|]
         | |- cell _ _ (H + 20) _ _ /\ _ => split; [subst M2; rewrite E2; apply cell_write_same; lia|]
         | |- cell _ _ ?a _ _ /\ _ =>
             split; [eapply (cell_agree_out _ _ M M2);
                     [exact Hag | first [apply DS1; cbn; lia | apply DS2; cbn; lia] | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split]; (eapply obuf6_agree; [eassumption | exact Hag | exact Hg |]; intros a Hin Hb; cbn in Hin; apply (Hsep a);
    [first [left; exact Hb | right; left; exact Hb | right; right; exact Hb] | lia]).
Qed.

Lemma hctx6_set_xos : forall v hb g x o, hctx6 v hb g -> hctx6 v hb (gzh_set_os (gzh_set_xflags g x) o).
Proof. intros v hb g x o H. apply (hctx6_same v hb g); try reflexivity; exact H. Qed.

Section OsMem.
  Variable v : icv.
  Hypothesis C : ictx v.

  Lemma osh_mem_facts : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> 0 <= ir_hold r ->
    LMEM v (mkW s c r) (wbytes (wbytes M (zw (cv_hd v + 16)) (Z_to_le_bytes 4 (ir_hold r mod 256))) (zw (cv_hd v + 20)) (Z_to_le_bytes 4 (ir_hold r / 256)))
    /\ RETC v (mkW s c r) (wbytes (wbytes M (zw (cv_hd v + 16)) (Z_to_le_bytes 4 (ir_hold r mod 256))) (zw (cv_hd v + 20)) (Z_to_le_bytes 4 (ir_hold r / 256)))
    /\ hrep6 (wbytes (wbytes M (zw (cv_hd v + 16)) (Z_to_le_bytes 4 (ir_hold r mod 256))) (zw (cv_hd v + 20)) (Z_to_le_bytes 4 (ir_hold r / 256)))
             (cv_hd v) hb (gzh_set_os (gzh_set_xflags g (Z.land (ir_hold r) 255)) (swrap32 (Z.shiftr (ir_hold r) 8)))
    /\ MFRAMEH v hb g (ir_put r) (ir_put r) M
         (wbytes (wbytes M (zw (cv_hd v + 16)) (Z_to_le_bytes 4 (ir_hold r mod 256))) (zw (cv_hd v + 20)) (Z_to_le_bytes 4 (ir_hold r / 256))).
  Proof.
    intros s c r M hb g HC HR HM HRC Hput Hh.
    pose proof HR as HR'. destruct HR' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    set (M2 := wbytes (wbytes M (zw (cv_hd v + 16)) (Z_to_le_bytes 4 (ir_hold r mod 256))) (zw (cv_hd v + 20)) (Z_to_le_bytes 4 (ir_hold r / 256))).
    assert (Hag : agree_out [(cv_hd v + 16, 8)] M M2).
    { subst M2. apply agree_out_wbytes; [apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia
        | rewrite length_Z_to_le_bytes; cbn; lia |];
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg : forall a, M a <> None -> M2 a <> None) by (intros a Ha; subst M2; apply wbytes_grows, wbytes_grows, Ha).
    assert (Hfar : far6 v [(cv_hd v + 16, 8)]).
    { apply (far6_hfp v hb g M _ HC HR).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    split; [exact (LMEM_agree_far v C _ s c r M M2 HM Hput Hfar Hag Hg)|].
    split; [exact (RETC_agree_far v C _ _ M M2 HRC Hfar Hag)|].
    split; [subst M2; exact (hrep6_st_xos M (cv_hd v) hb g _ Hh HR (bufs_off_ctx v hb g HC))|].
    clear - Hh0 Hh80. subst M2.
    apply MFRAMEH_wb; [apply MFRAMEH_wb; [apply MFRAMEH_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia
                       | rewrite length_Z_to_le_bytes; cbn; lia |];
      intros x Hx; right; left; rewrite length_Z_to_le_bytes in Hx; cbn in Hx; lia.
  Qed.
End OsMem.
End FXG.
