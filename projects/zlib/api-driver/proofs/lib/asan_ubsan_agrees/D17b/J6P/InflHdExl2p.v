(*         (P2-E13,           ): the P twin of                  (                            over        's rename
   draft): hold's two bytes at sp - 224 + 116 / 117 (InflGzExl4p's frame hole), the crc32 return at + 0xf48, InflGzExl4p's
   ECALL. The U text's comment follows. *)
(* E13 remainder (          ): EXLEN with a gz_header, the stores and the crc run. hrep6 after head->extra_len := hold
   (H + 32; hrep6 r3's range 0 <= extra_len < 2^32) and after head->extra := NULL (H + 24); hctx6 / hfp6 across the
   extra buffer cleared; the crc32 call with the extra_len store between the length store and hold's two bytes
   (exlh_tc_crc: E12's exl_tc_crc on that memory), and the joined run to EXTRA's code (exlh_tail_crc). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun GzHeader InflateHead InflatePHead.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzLibp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExt1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExlMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExl3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExl4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require CkZAgree.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** head->extra_len := hold (`sw`, the low 32 bits) *)
Lemma hrep6_st_extra_len : forall M H hb g h,
  hrep6 M H hb g -> bufs_off H hb g ->
  hrep6 (wbytes M (zw (H + 32)) (Z_to_le_bytes 4 h)) H hb (gzh_set_extra_len g (wrap32 h)).
Proof.
  intros M H hb g h HH Hsep. pose proof HH as HH0. open_hrep6 HH.
  set (M1 := wbytes M (zw (H + 32)) (Z_to_le_bytes 4 h)).
  assert (Hag : agree_out [(H + 32, 4)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
  assert (DS1 : forall a n, H <= a -> a + n <= H + 32 -> disj_franges [(H + 32, 4)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  assert (DS2 : forall a n, H + 36 <= a -> a + n <= H + 80 -> disj_franges [(H + 32, 4)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  pose proof (wrap32_range h) as Hw.
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_extra_len].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ (H + 32) _ _ /\ _ => split; [subst M1; rewrite (exl_le4_wrap32 h); apply cell_write_same; lia|]
         | |- cell _ _ ?a _ _ /\ _ =>
             split; [eapply (cell_agree_out _ _ M M1);
                     [exact Hag | first [apply DS1; cbn; lia | apply DS2; cbn; lia] | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split]; (eapply obuf6_agree; [eassumption | exact Hag | exact Hg |]; intros a Hin Hb; cbn in Hin; apply (Hsep a);
    [first [left; exact Hb | right; left; exact Hb | right; right; exact Hb] | lia]).
Qed.

(** head->extra := Z_NULL (`sd zero, 24(head)`) *)
Lemma hrep6_null_extra : forall M H hb g,
  hrep6 M H hb g -> bufs_off H hb g ->
  hrep6 (wbytes M (zw (H + 24)) (Z_to_le_bytes 8 0)) H hb (gzh_set_extra g None).
Proof.
  intros M H hb g HH Hsep. pose proof HH as HH0. open_hrep6 HH.
  set (M1 := wbytes M (zw (H + 24)) (Z_to_le_bytes 8 0)).
  assert (Hag : agree_out [(H + 24, 8)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
  assert (DS1 : forall a n, H <= a -> a + n <= H + 24 -> disj_franges [(H + 24, 8)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  assert (DS2 : forall a n, H + 32 <= a -> a + n <= H + 80 -> disj_franges [(H + 24, 8)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_extra optr obuf6].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ (H + 24) _ _ /\ _ => split; [subst M1; apply cell_write_same; lia|]
         | |- cell _ _ ?a _ _ /\ _ =>
             split; [eapply (cell_agree_out _ _ M M1);
                     [exact Hag | first [apply DS1; cbn; lia | apply DS2; cbn; lia] | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [exact I|]. split.
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbn. cbn in Hin. apply (Hsep a (or_intror (or_introl Hbn))). lia.
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbc. cbn in Hin. apply (Hsep a (or_intror (or_intror Hbc))). lia.
Qed.

Lemma hfp6_extra_null : forall H hb g x, hfp6 H hb (gzh_set_extra g None) x -> hfp6 H hb g x.
Proof.
  intros H hb g x Hx. unfold hfp6 in *. cbn [gzh_extra gzh_name gzh_comment gzh_set_extra obuf_in] in Hx.
  destruct Hx as [A | [A | [A | A]]]; [left; exact A | contradiction | right; right; left; exact A | right; right; right; exact A].
Qed.

Lemma hctx6_extra_null : forall v hb g, hctx6 v hb g -> hctx6 v hb (gzh_set_extra g None).
Proof.
  intros v hb g (HF & S1 & S2 & S3 & F1 & F2 & F3 & P1 & P2 & P3).
  unfold hctx6. cbn [gzh_extra gzh_name gzh_comment gzh_set_extra gzh_extra_max gzh_name_max gzh_comm_max].
  split; [intros x Hx; exact (HF x (hfp6_extra_null _ _ _ _ Hx))|].
  split; [unfold sep; lia|]. split; [exact S2|]. split; [exact S3|]. split; [exact I|]. split; [exact F2|]. split; [exact F3|].
  split; [exact I|]. split; [exact I | exact P3].
Qed.

Lemma hctx6_set_extra_len : forall v hb g x, hctx6 v hb g -> hctx6 v hb (gzh_set_extra_len g x).
Proof. intros v hb g x H. apply (hctx6_same v hb g); try reflexivity; exact H. Qed.

(** MFRAME is an MFRAMEH for any header (InflHdCom3.MFRAMEH_of_MFRAME's text) *)
Lemma MFRAMEH_of_MFRAME_x : forall v hb g p0 p1 M M', MFRAME v p0 p1 M M' -> MFRAMEH v hb g p0 p1 M M'.
Proof. intros v hb g p0 p1 M M' (A & B & E). split; [exact A|]. split; [exact B|]. intros x N1 N2 N3 N4 _. exact (E x N1 N2 N3 N4). Qed.

Section ExlCrcH.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.

  (** the memory at the crc32 call, a header: length, extra_len, hold's two bytes *)
  Definition exlh_mb (M : word -> option byte) (h : Z) : word -> option byte :=
    wbytes (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 h)) (zw (cv_hd v + 32)) (Z_to_le_bytes 4 h))
      (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 h)) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (h / 2 ^ 8)).

  (** the crc32 call, to its return at + 0xf48 (E12's exl_tc_crc with the extra_len store inside) *)
  Lemma exlh_tc_crc : forall s c r R1 M hb g,
    0 <= is_check s < 2 ^ 64 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ECALL v r s R1 ->
    exists R2 mem3,
      msteps DPImg.psegs (mkst R1 (Z_to_bv 64 AddrP.f_crc32) (exlh_mb M (ir_hold r)) s6p_rom)
        (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf40))) mem3 s6p_rom)
      /\ getr R2 10 = zw (exl_crc2 s (ir_hold r)) /\ getr R2 2 = zw (cv_sp v - 224)
      /\ getr R2 8 = zw (cv_S v) /\ getr R2 9 = zw (ir_left r) /\ getr R2 3 = getr (cv_R0 v) 3 /\ getr R2 4 = getr (cv_R0 v) 4
      /\ getr R2 22 = zw (cv_S v + 168) /\ getr R2 25 = zw A6P_JTAB /\ getr R2 20 = zw 16209
      /\ getr R2 18 = zw (ir_have r) /\ getr R2 19 = zw (cv_P0 v + ir_put r) /\ getr R2 23 = zw (ir_hold r) /\ getr R2 24 = zw (ir_bits r)
      /\ getr R2 27 = zw (cv_I0 v + ir_next r)
      /\ LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3 /\ RETC v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3
      /\ hrep6 mem3 (cv_hd v) hb (gzh_set_extra_len g (wrap32 (ir_hold r)))
      /\ MFRAMEH v hb g (ir_put r) (ir_put r) M mem3 /\ 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32.
  Proof.
    intros s c r R1 M hb g Hck HC HR HM HRC RI HCl.
    destruct HCl as (A1 & A2 & A10 & A11 & A12 & Q25 & Q8 & Q3 & Q4 & Q21 & Q24 & Q19 & Q9 & Q18 & Q22 & Q23 & Q26).
    pose proof C as C0. open_ictx C0. pose proof HM as HM0. open_lmem HM0. pose proof RI as RI0. open_rinv RI0. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof HC as HC1. destruct HC1 as (HF & _).
    set (L := wrap32 (ir_hold r)).
    set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))).
    set (Mh := wbytes Ma (zw (cv_hd v + 32)) (Z_to_le_bytes 4 (ir_hold r))).
    set (Mb := exlh_mb M (ir_hold r)).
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
    assert (AGb : agree_out (HOLE v) Mh Mb)
      by (unfold Mb, exlh_mb; fold Ma; fold Mh; apply (hole_wbytes v C); [apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia] | lia | cbn; lia]).
    assert (Gb : forall x, Mh x <> None -> Mb x <> None) by (intros x Hx; unfold Mb, exlh_mb; fold Ma; fold Mh; apply wbytes_grows; apply wbytes_grows; exact Hx).
    pose proof (LMEM_agree_hole v C _ c r Mh Mb HMh Hput AGb Gb) as HMb.
    pose proof (RETC_agree_hole v C (mkW (iset_length s L) c r) Mh Mb HRCh AGb) as HRCb.
    pose proof (lm_rod _ _ _ HMb) as Mrodb. pose proof (lm_map_f _ _ _ HMb) as Mmapb. unfold mapped, INF_FRAME, INF_SCRATCH in Mmapb.
    assert (D0 : cell DPImg.psegs Mb (cv_sp v - 224 + 116) 1 (ir_hold r))
      by (unfold Mb, exlh_mb; apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | cbn; lia | cbn; lia]).
    assert (D1 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 1) 1 (ir_hold r / 2 ^ 8))
      by (replace (cv_sp v - 224 + 116 + 1) with (cv_sp v - 224 + 117) by lia; unfold Mb, exlh_mb; apply cell_write_same; lia).
    pose proof (rdn2_cells Mb (cv_sp v - 224 + 116) (ir_hold r) (ir_hold r / 2 ^ 8) ltac:(lia) ltac:(lia) D0 D1) as Hrdn.
    remember (Z_to_le_bytes 1 (ir_hold r) ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)) as d eqn:Ed in Hrdn.
    assert (Hlen : length d = 2%nat) by (rewrite Ed; reflexivity).
    rewrite <- Hlen in Hrdn.
    destruct (CRC Mb R1 (is_check s) (cv_sp v - 224 + 116) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0xf40))) Hrdn
                ltac:(clear - Hck; lia) ltac:(clear - Csp; lia) ltac:(rewrite Hlen; clear - Csp; cbn; lia) ltac:(rewrite Hlen; cbn; lia)
                ltac:(unfold CRC_FR6pJ; clear - Csp; lia) ltac:(clear - Csp; lia))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { intros x Hx; apply Mmapb; unfold CRC_FR6pJ in Hx; clear - Hx; lia. }
    { intros _; right; lia. }
    { apply ROMok; exact Mrodb. }
    { apply ret_ok_lit; [lia | reflexivity]. }
    { exact A1. }
    { exact A2. }
    { exact A10. }
    { change (reg_get R1 11) with (getr R1 11); rewrite A11; reflexivity. }
    { change (reg_get R1 12) with (getr R1 12); rewrite A12, Hlen; reflexivity. }
    assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d))
      by abstract (apply Forall_forall; intros b Hb; apply in_map_iff in Hb; destruct Hb as (y & <- & _);
        pose proof (bv_unsigned_in_range _ y) as Ry; unfold bv_modulus in Ry; change (2 ^ Z.of_N 8) with 256 in Ry; exact Ry).
    assert (EC0 : CkModel.crc32_z_model (cv_sp v - 224 + 116) (is_check s) (map bv_unsigned d) = icrc32_upd (is_check s) (map bv_unsigned d))
      by abstract (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
    assert (EC : CkModel.crc32_z_model (cv_sp v - 224 + 116) (is_check s) (map bv_unsigned d) = exl_crc2 s (ir_hold r))
      by abstract (rewrite EC0; unfold exl_crc2; f_equal; rewrite Ed, bytes2_val, !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.wrap8_mod, Z.shiftr_div_pow2 by lia; reflexivity).
    assert (HA32 : 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32) by abstract (rewrite <- EC, EC0; apply icrc32_upd_range32; exact Hbm).
    rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) Mb mem3)
      by (eapply agree_out_weaken; [exact AG|]; intros x Hx; unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *; cbn in Hx |- *; clear - Hx; lia).
    assert (HFb : MFRAME v (ir_put r) (ir_put r) Mh Mb) by exact (MFRAME_of_hole v C (ir_put r) Mh Mb AGb Gb).
    assert (HFc : MFRAME v (ir_put r) (ir_put r) Mb mem3)
      by (split; [lia|]; split; [exact Hgrow|];
        intros x N1 N2 N3 N4; rewrite (AG x) by (unfold in_franges, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity).
    assert (HCh : hctx6 v hb (gzh_set_extra_len g L)) by exact (hctx6_set_extra_len v hb g L HC).
    exists R2, mem3. split; [exact Hms2|]. split; [exact B10|]. split; [exact B2|].
    split; [rewrite (Hfr2 (8%bv : reg) eq_refl); exact Q25|]. split; [rewrite (Hfr2 (9%bv : reg) eq_refl); exact Q8|].
    split; [rewrite (Hfr2 (3%bv : reg) eq_refl); exact Q3|]. split; [rewrite (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
    split; [rewrite (Hfr2 (22%bv : reg) eq_refl); exact Q21|]. split; [rewrite (Hfr2 (25%bv : reg) eq_refl); exact Q24|].
    split; [rewrite (Hfr2 (20%bv : reg) eq_refl); exact Q19|]. split; [rewrite (Hfr2 (18%bv : reg) eq_refl); exact Q9|].
    split; [rewrite (Hfr2 (19%bv : reg) eq_refl); exact Q18|]. split; [rewrite (Hfr2 (23%bv : reg) eq_refl); exact Q22|].
    split; [rewrite (Hfr2 (24%bv : reg) eq_refl); exact Q23|]. split; [rewrite (Hfr2 (27%bv : reg) eq_refl); exact Q26|].
    split; [exact (LMEM_agree_scratch v C (iset_length s L) c r Mb mem3 HMb Hput AG' Hgrow)|].
    split; [exact (RETC_agree_scratch v C (mkW (iset_length s L) c r) Mb mem3 HRCb AG')|].
    split; [exact (hrep6_mframe v hb _ (ir_put r) (ir_put r) Mh mem3 HCh HRh ltac:(clear - Hput; lia) ltac:(clear - Hput; lia)
                     (MFRAME_trans v _ _ _ _ _ _ HFb HFc))|].
    split; [| exact HA32].
    (* MFRAMEH from M: the length store (state), the extra_len store (footprint), then MFRAME *)
    assert (HMFh : MFRAMEH v hb g (ir_put r) (ir_put r) M Mh).
    { clear - CS Hh0 Hh80. subst Mh Ma.
      apply MFRAMEH_wb; [apply MFRAMEH_wb; [apply MFRAMEH_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia
        | rewrite length_Z_to_le_bytes; cbn; lia |].
      - intros x Hx. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
      - intros x Hx. right. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
    exact (MFRAMEH_trans v hb g g _ _ _ M Mh mem3 HMFh (MFRAMEH_of_MFRAME_x v hb g _ _ Mh mem3 (MFRAME_trans v _ _ _ _ _ _ HFb HFc))
             (fun x Hx => Hx)).
  Qed.
End ExlCrcH.
End FXG.
