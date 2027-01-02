(*         P2-E13: J6U/InflHd4.v ported to the plain image by renames (                  ), then P patches. *)
(* E13 remainder (          ): InflHd3's comment lemmas for the NAME buffer (head->name at H + 40, name_max at H + 48):
   a byte stored inside it, the pointer cleared, hctx6 / hfp6 across the buffer kept or cleared. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd3p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).

Lemma gzh_set_name_twice : forall g a b, gzh_set_name (gzh_set_name g a) b = gzh_set_name g b.
Proof. intros [] a b; reflexivity. Qed.
Lemma gzh_set_name_same : forall g, gzh_set_name g (gzh_name g) = g.
Proof. intros []; reflexivity. Qed.

(** the struct, the extra and comment buffers apart from a name byte *)
Lemma hrep6_st_name1 : forall M H hb g l i b,
  hrep6 M H hb g -> gzh_name g = Some l -> 0 <= i < zlength l -> 0 <= b < 256 ->
  sep H 80 (hb_n hb) (zlength l) ->
  obuf_sep (hb_x hb) (gzh_extra g) (hb_n hb) (gzh_name g) -> obuf_sep (hb_n hb) (gzh_name g) (hb_c hb) (gzh_comment g) ->
  hrep6 (wbytes M (zw (hb_n hb + i)) (Z_to_le_bytes 1 b)) H hb (gzh_set_name g (Some (buf_upd l i [b]))).
Proof.
  intros M H hb g l i b HH En Hi Hb Hs Sx Sc. pose proof HH as HH0. open_hrep6 HH.
  rewrite En in Cnm, Bn, Sx, Sc. cbn [optr] in Cnm. pose proof Bn as Bn0. cbn [obuf6] in Bn0.
  destruct Bn0 as (P0 & P1 & P2 & P3 & P4 & P5 & P6). unfold sep in Hs.
  set (M1 := wbytes M (zw (hb_n hb + i)) (Z_to_le_bytes 1 b)).
  assert (Hag : agree_out [(hb_n hb + i, 1)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
  assert (DS : forall a n, H <= a -> a + n <= H + 80 -> disj_franges [(hb_n hb + i, 1)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. unfold zlength in *. lia. }
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_name optr].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ _ _ _ /\ _ => split; [eapply (cell_agree_out _ _ M M1); [exact Hag | apply DS; cbn; lia | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split].
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbx. cbn in Hin. destruct (gzh_extra g) as [lx|]; cbn in Hbx, Sx; [| contradiction]. unfold sep, zlength in *. lia.
  - exact (obuf6_st1 M (hb_n hb) l i b Bn Hi Hb).
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbc. cbn in Hin. destruct (gzh_comment g) as [lc|]; cbn in Hbc, Sc; [| contradiction]. unfold sep, zlength in *. lia.
Qed.

(** head->name := Z_NULL (`sd zero, 40(head)`) *)
Lemma hrep6_null_name : forall M H hb g,
  hrep6 M H hb g ->
  (forall a, obuf_in (hb_x hb) (gzh_extra g) a \/ obuf_in (hb_c hb) (gzh_comment g) a -> ~ (H <= a < H + 80)) ->
  hrep6 (wbytes M (zw (H + 40)) (Z_to_le_bytes 8 0)) H hb (gzh_set_name g None).
Proof.
  intros M H hb g HH Hsep. pose proof HH as HH0. open_hrep6 HH.
  set (M1 := wbytes M (zw (H + 40)) (Z_to_le_bytes 8 0)).
  assert (Hag : agree_out [(H + 40, 8)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
  assert (DS1 : forall a n, H <= a -> a + n <= H + 40 -> disj_franges [(H + 40, 8)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  assert (DS2 : forall a n, H + 48 <= a -> a + n <= H + 80 -> disj_franges [(H + 40, 8)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_name optr obuf6].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ (H + 40) _ _ /\ _ => split; [subst M1; apply cell_write_same; lia|]
         | |- cell _ _ ?a _ _ /\ _ =>
             split; [eapply (cell_agree_out _ _ M M1);
                     [exact Hag | first [apply DS1; cbn; lia | apply DS2; cbn; lia] | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split; [exact I |]].
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbx. cbn in Hin. apply (Hsep a (or_introl Hbx)). lia.
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbc. cbn in Hin. apply (Hsep a (or_intror Hbc)). lia.
Qed.

Lemma hfp6_name_kept : forall H hb g o x, obuf_kept (gzh_name g) o ->
  hfp6 H hb (gzh_set_name g o) x -> hfp6 H hb g x.
Proof.
  intros H hb g o x K Hx. unfold hfp6 in *. cbn [gzh_extra gzh_name gzh_comment gzh_set_name] in Hx.
  destruct Hx as [A | [A | [A | A]]]; [left; exact A | right; left; exact A | | right; right; right; exact A].
  right; right; left. exact (obuf_in_kept _ _ _ _ K A).
Qed.

Lemma hctx6_name_kept : forall v hb g o, obuf_kept (gzh_name g) o -> hctx6 v hb g -> hctx6 v hb (gzh_set_name g o).
Proof.
  intros v hb g o K (HF & S1 & S2 & S3 & F1 & F2 & F3 & P1 & P2 & P3).
  unfold hctx6. cbn [gzh_extra gzh_name gzh_comment gzh_set_name gzh_extra_max gzh_name_max gzh_comm_max].
  split; [intros x Hx; exact (HF x (hfp6_name_kept _ _ _ _ _ K Hx))|].
  split; [exact S1|].
  destruct o as [l'|].
  - destruct K as (l & El & E). rewrite El in S2, F2, P1, P3. unfold obuf_sep, obuf_fit in *.
    cbv beta iota in S2, F2, P1, P3 |- *. rewrite E. split; [exact S2|]. split; [exact S3|]. split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
    split; [destruct (gzh_extra g); cbv beta iota in *; [try rewrite E|]; assumption|]. split; [exact P2|].
    destruct (gzh_comment g); cbv beta iota in *; [try rewrite E|]; assumption.
  - cbn. split; [unfold sep; lia|]. split; [exact S3|]. split; [exact F1|]. split; [exact I|]. split; [exact F3|].
    split; [destruct (gzh_extra g); exact I|]. split; [exact P2|]. destruct (gzh_comment g); exact I.
Qed.
