(*         (S6.4 part 2, piece (c),           ,          ): DEQ_DEFLATE with no header record (gzhead = 0, no
   mid-header state) for EVERY strategy and level, under HWI alone. ZdDeqDeflate2U's (a) / (b) with efl's HWL replaced
   by HWI, through the strategy-free chain DeflateDeqAny.deflate_m_rel_any (         's HUFFMAN_ONLY / RLE twins via
   cfunc_rel_any). HZ as there: vacuous at a level <> 0 (ZdLvKeepU), HZK through deflate_stored at level 0.
   r16 rider (          , on             's env28 text): DEQs' GZE conjunct by ZdDeqDeflate2U.deq_gze_live. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateGz DeflateInvKeep DeflateInv
  RefDeflateRel DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqApi DeflInvMain DeflateDeqHarness DeflateDeqAny.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeflGzU ZdLvKeepU ZdDeqDeflate2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdPhDeflU.
Local Open Scope Z_scope.

Theorem deq_deflate_null_any : forall gzh ds1 ds2 zc f,
  DEQs ds1 ds2 -> HWI ds1 -> 512 <= ds_lit_bufsize ds1 * 4 -> DOK ds1 zc f ->
  ds_gzhead ds1 = 0 -> ds_status ds1 <> EXTRA_STATE -> ds_status ds1 <> NAME_STATE -> ds_status ds1 <> COMMENT_STATE ->
  ds_status ds1 <> HCRC_STATE ->
  snd (deflate_gm gzh ds1 zc f) = snd (deflate_gm gzh ds2 zc f)
  /\ DEQs (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
Proof.
  intros gzh ds1 ds2 zc f DQ HW HP DK G N1 N2 N3 N4.
  pose proof DQ as (DR & HZ0 & _).
  (* zlib 1.4 (the HZ restatement): the pair of the results is ZdPhDeflU's row (every level); what is left is every
     other conjunct, proved below with the pair as a premise *)
  pose proof (ZdPhDeflU.hz14_deflate_null gzh ds1 ds2 zc f DR HZ0 HP DK G N1 N2 N3 N4) as HZR.
  enough (GOAL : snd (deflate_gm gzh ds1 zc f) = snd (deflate_gm gzh ds2 zc f)
                 /\ (HZ14 (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)) ->
                     DEQs (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f))))
    by (destruct GOAL as [GE GD]; exact (conj GE (GD HZR))).
  clear HZR.
  pose proof (proj1 DR) as CORE. unfold dcoreq in CORE. injection CORE; intros.
  pose proof DK as (DW & ZC & HF & AD & DI0). pose proof DI0 as (C0 & I0).
  rewrite (deflate_gm_m gzh ds1 zc f G N1 N2 N3 N4).
  assert (EG2 : deflate_gm gzh ds2 zc f = deflate_m ds2 zc f) by (apply deflate_gm_m; congruence).
  rewrite EG2.
  destruct (deflate_m_rel_any tfb_safe_holds tfb_room_holds smatch_mid_holds slit_mid_holds stail_mid_holds
              ds1 ds2 zc f HP DK (conj DR HW)) as (E & DR' & HW').
  split; [exact E|].
  destruct (deflate_DI ds1 zc f HP DW DI0 ZC HF AD) as (_ & (C1 & I1) & _).
  rewrite <- deflate_m_fst in C1, I1.
  set (t1 := fst (deflate_m ds1 zc f)) in *. set (t2 := fst (deflate_m ds2 zc f)) in *.
  clearbody t1 t2.
  pose proof (zin_proj t1) as (Zp & Zpo & Zbs & Zss & Zla & Zw & Zpv & Zh & Zws & Zhs).
  pose proof (di_po0 _ _ _ _ I1) as PO. pose proof (di_bs _ _ _ _ I1) as BS. pose proof (di_look _ _ _ _ I1) as LA.
  pose proof (di_cty _ _ _ _ I1) as CT.
  rewrite Zp, Zpo in PO. rewrite Zbs, Zss in BS. rewrite Zla in LA.
  destruct HW' as (HI & _).
  intros HZR. unfold DEQs. split; [exact DR'|]. split; [exact HZR|].
  split; [exact PO|]. split; [exact BS|]. split; [exact LA|]. split; [| split; [lia | exact (deq_gze_live _ _ _ t1 t2 I1)]].
  pose proof (cf_wl _ C1) as Wl. pose proof (cf_pl _ C1) as Pl'. pose proof (cf_hl _ C1) as Hl.
  destruct CT as [_ _ _ _ _ _ _ _ _ Cw Cp Ch _]. rewrite Zw in Cw. rewrite Zpv in Cp. rewrite Zh in Ch.
  unfold dcells. split; [| split].
  - intros i Hi. apply Cw. lia.
  - intros i Hi. apply Cp. lia.
  - intros i Hi. apply Ch. lia.
Qed.

(** zlib 1.4 (                 , the HZ restatement): ZdDeqDeflate2U's pieces (a) and (b), efl's HWL forms of the
    row above. They sat in ZdDeqDeflate2U; the pair of the results is ZdPhDeflU's row now, and ZdPhDeflU stands on
    ZdDeqDeflate2U, so they live here. Nothing cites them by name. *)
Theorem deq_deflate_null_hwl : forall gzh ds1 ds2 zc f,
  DEQs ds1 ds2 -> HWL ds1 -> 512 <= ds_lit_bufsize ds1 * 4 -> DOK ds1 zc f ->
  ds_gzhead ds1 = 0 -> ds_status ds1 <> EXTRA_STATE -> ds_status ds1 <> NAME_STATE -> ds_status ds1 <> COMMENT_STATE ->
  ds_status ds1 <> HCRC_STATE ->
  snd (deflate_gm gzh ds1 zc f) = snd (deflate_gm gzh ds2 zc f)
  /\ DEQs (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
Proof.
  intros gzh ds1 ds2 zc f DQ HW HP DK G N1 N2 N3 N4.
  pose proof DQ as (DR & HZ0 & _).
  pose proof (ZdPhDeflU.hz14_deflate_null gzh ds1 ds2 zc f DR HZ0 HP DK G N1 N2 N3 N4) as HZR.
  enough (GOAL : snd (deflate_gm gzh ds1 zc f) = snd (deflate_gm gzh ds2 zc f)
                 /\ (HZ14 (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)) ->
                     DEQs (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f))))
    by (destruct GOAL as [GE GD]; exact (conj GE (GD HZR))).
  clear HZR.
  pose proof (proj1 DR) as CORE. unfold dcoreq in CORE. injection CORE; intros.
  pose proof DK as (DW & ZC & HF & AD & DI0).
  rewrite (deflate_gm_m gzh ds1 zc f G N1 N2 N3 N4).
  rewrite (deflate_gm_m gzh ds2 zc f); [| congruence | congruence | congruence | congruence | congruence].
  destruct (deflate_m_rel tfb_safe_holds tfb_room_holds smatch_mid_holds slit_mid_holds stail_mid_holds
              ds1 ds2 zc f HP DK (conj DR HW)) as (E & DR' & HW').
  split; [exact E|].
  destruct (deflate_DI ds1 zc f HP DW DI0 ZC HF AD) as (_ & (C1 & I1) & _).
  rewrite <- deflate_m_fst in C1, I1.
  set (t1 := fst (deflate_m ds1 zc f)) in *. set (t2 := fst (deflate_m ds2 zc f)) in *.
  clearbody t1 t2.
  pose proof (zin_proj t1) as (Zp & Zpo & Zbs & Zss & Zla & Zw & Zpv & Zh & Zws & Zhs).
  pose proof (di_po0 _ _ _ _ I1) as PO. pose proof (di_bs _ _ _ _ I1) as BS. pose proof (di_look _ _ _ _ I1) as LA.
  pose proof (di_cty _ _ _ _ I1) as CT.
  rewrite Zp, Zpo in PO. rewrite Zbs, Zss in BS. rewrite Zla in LA.
  destruct HW' as ((HI & _) & _).
  intros HZR. unfold DEQs. split; [exact DR'|]. split; [exact HZR|].
  split; [exact PO|]. split; [exact BS|]. split; [exact LA|]. split; [| split; [lia | exact (deq_gze_live _ _ _ t1 t2 I1)]].
  pose proof (cf_wl _ C1) as Wl. pose proof (cf_pl _ C1) as Pl'. pose proof (cf_hl _ C1) as Hl.
  destruct CT as [_ _ _ _ _ _ _ _ _ Cw Cp Ch _]. rewrite Zw in Cw. rewrite Zpv in Cp. rewrite Zh in Ch.
  unfold dcells. split; [| split].
  - intros i Hi. apply Cw. lia.
  - intros i Hi. apply Cp. lia.
  - intros i Hi. apply Ch. lia.
Qed.

(** S6.4 part 2, piece (a): a level <> 0 *)
Theorem deq_deflate_null : forall gzh ds1 ds2 zc f,
  DEQs ds1 ds2 -> HWL ds1 -> 512 <= ds_lit_bufsize ds1 * 4 -> DOK ds1 zc f ->
  ds_gzhead ds1 = 0 -> ds_status ds1 <> EXTRA_STATE -> ds_status ds1 <> NAME_STATE -> ds_status ds1 <> COMMENT_STATE ->
  ds_status ds1 <> HCRC_STATE -> ds_level ds1 <> 0 ->
  snd (deflate_gm gzh ds1 zc f) = snd (deflate_gm gzh ds2 zc f)
  /\ DEQs (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
Proof.
  intros gzh ds1 ds2 zc f DQ HW HP DK G N1 N2 N3 N4 _.
  exact (deq_deflate_null_hwl gzh ds1 ds2 zc f DQ HW HP DK G N1 N2 N3 N4).
Qed.

(** S6.4 part 2, piece (b): level 0 *)
Theorem deq_deflate_null0 : forall gzh ds1 ds2 zc f,
  DEQs ds1 ds2 -> HWL ds1 -> 512 <= ds_lit_bufsize ds1 * 4 -> DOK ds1 zc f ->
  ds_gzhead ds1 = 0 -> ds_status ds1 <> EXTRA_STATE -> ds_status ds1 <> NAME_STATE -> ds_status ds1 <> COMMENT_STATE ->
  ds_status ds1 <> HCRC_STATE -> ds_level ds1 = 0 ->
  snd (deflate_gm gzh ds1 zc f) = snd (deflate_gm gzh ds2 zc f)
  /\ DEQs (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
Proof.
  intros gzh ds1 ds2 zc f DQ HW HP DK G N1 N2 N3 N4 _.
  exact (deq_deflate_null_hwl gzh ds1 ds2 zc f DQ HW HP DK G N1 N2 N3 N4).
Qed.
