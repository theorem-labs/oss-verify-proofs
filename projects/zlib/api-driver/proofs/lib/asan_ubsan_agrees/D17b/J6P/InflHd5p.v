(*         P2-E13: J6U/InflHd5.v ported to the plain image by renames (                  ), then P patches. *)
(* E13 remainder (          ): one-field header stores for TIME / FLAGS / HEAD (      's census rows): time (H + 8, 8
   bytes), text (H + 0), done (H + 72); each keeps hrep6 at the header with that field set. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).

(** the three buffers apart from the struct (hctx6_bufsep's shape) *)
Definition bufs_off (H : Z) (hb : hbufs) (g : gz_header) : Prop :=
  forall a, obuf_in (hb_x hb) (gzh_extra g) a \/ obuf_in (hb_n hb) (gzh_name g) a \/ obuf_in (hb_c hb) (gzh_comment g) a ->
    ~ (H <= a < H + 80).

Lemma hrep6_st_time : forall M H hb g t,
  hrep6 M H hb g -> 0 <= t < 2 ^ 64 -> bufs_off H hb g ->
  hrep6 (wbytes M (zw (H + 8)) (Z_to_le_bytes 8 t)) H hb (gzh_set_time g t).
Proof.
  intros M H hb g t HH Ht Hsep. pose proof HH as HH0. open_hrep6 HH.
  set (M1 := wbytes M (zw (H + 8)) (Z_to_le_bytes 8 t)).
  assert (Hag : agree_out [(H + 8, 8)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
  assert (DS1 : forall a n, H <= a -> a + n <= H + 8 -> disj_franges [(H + 8, 8)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  assert (DS2 : forall a n, H + 16 <= a -> a + n <= H + 80 -> disj_franges [(H + 8, 8)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_time].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ (H + 8) _ _ /\ _ => split; [subst M1; apply cell_write_same; lia|]
         | |- cell _ _ ?a _ _ /\ _ =>
             split; [eapply (cell_agree_out _ _ M M1);
                     [exact Hag | first [apply DS1; cbn; lia | apply DS2; cbn; lia] | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split]; (eapply obuf6_agree; [eassumption | exact Hag | exact Hg |]; intros a Hin Hb; cbn in Hin; apply (Hsep a);
    [first [left; exact Hb | right; left; exact Hb | right; right; exact Hb] | lia]).
Qed.

Lemma hrep6_st_text : forall M H hb g t,
  hrep6 M H hb g -> - 2 ^ 31 <= t < 2 ^ 31 -> bufs_off H hb g ->
  hrep6 (wbytes M (zw (H + 0)) (Z_to_le_bytes 4 t)) H hb (gzh_set_text g t).
Proof.
  intros M H hb g t HH Ht Hsep. pose proof HH as HH0. open_hrep6 HH.
  set (M1 := wbytes M (zw (H + 0)) (Z_to_le_bytes 4 t)).
  assert (Hag : agree_out [(H + 0, 4)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
  assert (DS2 : forall a n, H + 4 <= a -> a + n <= H + 80 -> disj_franges [(H + 0, 4)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_text].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ (H + 0) _ _ /\ _ => split; [subst M1; apply cell_write_same; lia|]
         | |- cell _ _ ?a _ _ /\ _ =>
             split; [eapply (cell_agree_out _ _ M M1); [exact Hag | apply DS2; cbn; lia | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split]; (eapply obuf6_agree; [eassumption | exact Hag | exact Hg |]; intros a Hin Hb; cbn in Hin; apply (Hsep a);
    [first [left; exact Hb | right; left; exact Hb | right; right; exact Hb] | lia]).
Qed.

Lemma hrep6_st_done : forall M H hb g d,
  hrep6 M H hb g -> - 2 ^ 31 <= d < 2 ^ 31 -> bufs_off H hb g ->
  hrep6 (wbytes M (zw (H + 72)) (Z_to_le_bytes 4 d)) H hb (gzh_set_done g d).
Proof.
  intros M H hb g d HH Hd Hsep. pose proof HH as HH0. open_hrep6 HH.
  set (M1 := wbytes M (zw (H + 72)) (Z_to_le_bytes 4 d)).
  assert (Hag : agree_out [(H + 72, 4)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
  assert (DS1 : forall a n, H <= a -> a + n <= H + 72 -> disj_franges [(H + 72, 4)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_done].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ (H + 72) _ _ /\ _ => split; [subst M1; apply cell_write_same; lia|]
         | |- cell _ _ ?a _ _ /\ _ =>
             split; [eapply (cell_agree_out _ _ M M1); [exact Hag | apply DS1; cbn; lia | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split]; (eapply obuf6_agree; [eassumption | exact Hag | exact Hg |]; intros a Hin Hb; cbn in Hin; apply (Hsep a);
    [first [left; exact Hb | right; left; exact Hb | right; right; exact Hb] | lia]).
Qed.

(** hctx6 gives bufs_off *)
Lemma bufs_off_ctx : forall v hb g, hctx6 v hb g -> bufs_off (cv_hd v) hb g.
Proof. intros v hb g HC a Ha. exact (hctx6_bufsep v hb g HC a Ha). Qed.
