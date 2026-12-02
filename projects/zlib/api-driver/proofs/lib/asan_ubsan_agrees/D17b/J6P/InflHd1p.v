(*         P2-E13: J6U/InflHd1.v ported to the plain image by renames (                  ), then P patches. *)
(* E13 remainder (          ): hrep6 across memory changes. A change outside the header's footprint keeps it
   (hrep6_agree; MFRAME's regions are apart from the footprint by hctx6: hrep6_mframe); the header arms' stores
   rewrite one field each (the hrep6_st lemmas); MFRAMEH composes a footprint-only change with MFRAME. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd0p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Ltac open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).

(** a buffer across a change outside it *)
Lemma obuf6_agree : forall F M M' p o,
  obuf6 M p o -> agree_out F M M' -> (forall x, M x <> None -> M' x <> None) ->
  (forall x, in_franges F x -> ~ obuf_in p o x) -> obuf6 M' p o.
Proof.
  intros F M M' p [l|] H Hag Hg Hd; [| exact I]. cbn [obuf6 obuf_in] in *.
  destruct H as (P0 & P1 & P2 & P3 & P4 & P5 & P6).
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact P3|]. split; [exact P4|]. split.
  - eapply (cells_agree_out _ _ M M'); [exact Hag | | cbn; lia | lia | lia | exact P5].
    intros x Hx Hin. apply (Hd x Hin). lia.
  - intros x Hx. apply Hg, P6, Hx.
Qed.

(** hrep6 across a change outside the footprint *)
Lemma hrep6_agree : forall F M M' H hb g,
  hrep6 M H hb g -> agree_out F M M' -> (forall x, M x <> None -> M' x <> None) ->
  (forall x, in_franges F x -> ~ hfp6 H hb g x) -> hrep6 M' H hb g.
Proof.
  intros F M M' H hb g HH Hag Hg Hd. open_hrep6 HH.
  assert (DS : forall a n, H <= a -> a + n <= H + 80 -> disj_franges F a n).
  { intros a n A1 A2 x Hx Hin. apply (Hd x Hin). left. lia. }
  unfold hrep6.
  do 5 (split; [assumption || (intros x Hx; apply Hg, Hhmap, Hx)|]).
  repeat match goal with
         | |- cell _ _ _ _ _ /\ _ => split; [eapply (cell_agree_out _ _ M M'); [exact Hag | apply DS; cbn; lia | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split].
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros x Hin Hb. apply (Hd x Hin). unfold hfp6. right; left. exact Hb.
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros x Hin Hb. apply (Hd x Hin). unfold hfp6. right; right; left. exact Hb.
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros x Hin Hb. apply (Hd x Hin). unfold hfp6. right; right; right. exact Hb.
Qed.

Section Ctx.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** MFRAME's regions as franges *)
  Lemma MFRAME_agree : forall p0 p1 M M', MFRAME v p0 p1 M M' ->
    agree_out [(cv_sp v - INF_FRAME - INF_SCRATCH, INF_FRAME + INF_SCRATCH); (cv_S v, 7176); (cv_ZP v, 112);
               (cv_P0 v + p0, p1 - p0)] M M'.
  Proof.
    intros p0 p1 M M' (Hp & Hg & HE) x Hx. cbn [in_franges] in Hx. apply HE; lia.
  Qed.

  (** hrep6 across an arm's MFRAME run *)
  Lemma hrep6_mframe : forall hb g p0 p1 M M',
    hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> 0 <= p0 -> p1 <= cv_NO v -> MFRAME v p0 p1 M M' -> hrep6 M' (cv_hd v) hb g.
  Proof.
    intros hb g p0 p1 M M' HC HH H0 H1 HF. pose proof HF as (Hp & Hg & _).
    apply (hrep6_agree _ M M' (cv_hd v) hb g HH (MFRAME_agree p0 p1 M M' HF) Hg).
    intros x Hin Hfp. destruct HC as (HCf & _). destruct (HCf x Hfp) as (N1 & N2 & N3 & _ & N5 & _).
    cbn [in_franges] in Hin. lia.
  Qed.

  (** a change inside the footprint, then an MFRAME run *)
  Lemma MFRAMEH_comp : forall hb g p0 p1 M M1 M2,
    (forall x : word, ~ hfp6 (cv_hd v) hb g (bv_unsigned x) -> M1 x = M x) -> (forall x, M x <> None -> M1 x <> None) ->
    MFRAME v p0 p1 M1 M2 -> MFRAMEH v hb g p0 p1 M M2.
  Proof.
    intros hb g p0 p1 M M1 M2 E1 G1 (Hp & G2 & E2). split; [exact Hp|]. split; [intros x Hx; apply G2, G1, Hx|].
    intros x N1 N2 N3 N4 N5. rewrite (E2 x N1 N2 N3 N4). exact (E1 x N5).
  Qed.
End Ctx.

(** the HCRC stores: hcrc at H + 68, done at H + 72 *)
Lemma hrep6_st_hcrc_done : forall M H hb g x d,
  hrep6 M H hb g -> - 2 ^ 31 <= x < 2 ^ 31 -> - 2 ^ 31 <= d < 2 ^ 31 ->
  (forall a, obuf_in (hb_x hb) (gzh_extra g) a \/ obuf_in (hb_n hb) (gzh_name g) a \/ obuf_in (hb_c hb) (gzh_comment g) a ->
     ~ (H <= a < H + 80)) ->
  hrep6 (wbytes (wbytes M (zw (H + 68)) (Z_to_le_bytes 4 x)) (zw (H + 72)) (Z_to_le_bytes 4 d)) H hb
        (gzh_set_done (gzh_set_hcrc g x) d).
Proof.
  intros M H hb g x d HH Rx Rd Hsep. pose proof HH as HH0. open_hrep6 HH.
  set (M1 := wbytes M (zw (H + 68)) (Z_to_le_bytes 4 x)).
  set (M2 := wbytes M1 (zw (H + 72)) (Z_to_le_bytes 4 d)).
  assert (Hag : agree_out [(H + 68, 8)] M M2).
  { subst M2 M1. apply agree_out_wbytes; [apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia
      | rewrite length_Z_to_le_bytes; cbn; lia |];
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M2 a <> None) by (intros a Ha; subst M2 M1; apply wbytes_grows, wbytes_grows, Ha).
  assert (DS : forall a n, H <= a -> a + n <= H + 68 -> disj_franges [(H + 68, 8)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_done gzh_set_hcrc].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ (H + 68) _ _ /\ _ => split; [subst M2; apply cell_write_other; [subst M1; apply cell_write_same; lia | lia | cbn; lia | lia
                                                    | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia]|]
         | |- cell _ _ (H + 72) _ _ /\ _ => split; [subst M2; apply cell_write_same; lia|]
         | |- cell _ _ _ _ _ /\ _ => split; [eapply (cell_agree_out _ _ M M2); [exact Hag | apply DS; cbn; lia | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split].
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hb. cbn in Hin. apply (Hsep a (or_introl Hb)). lia.
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hb. cbn in Hin. apply (Hsep a (or_intror (or_introl Hb))). lia.
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hb. cbn in Hin. apply (Hsep a (or_intror (or_intror Hb))). lia.
Qed.
End FXG.
