(*         P2-E13: J6U/InflHd3.v ported to the plain image by renames (                  ), then P patches. *)
(* E13 remainder (          ): header-store lemmas for the COMMENT / NAME loops. A byte stored inside the comment
   buffer (obuf6_st1, hrep6_st_comment1); the comment pointer cleared (hrep6_null_comment); hctx6 / hfp6 across a
   comment buffer kept (same length) or cleared; MFRAMEH's refl / trans / store; harm_post across a prefix run
   (harm_post_chain, InflArmLib6b.arm_post_chain's shape). *)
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
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).

(** buf_upd with one byte, on lists *)
Lemma buf_upd1_eq : forall (l : list Z) i b, buf_upd l i [b] = firstn (Z.to_nat i) l ++ [b] ++ skipn (Z.to_nat i + 1) l.
Proof. reflexivity. Qed.
Lemma length_upd1 : forall (l : list Z) n b, (n < length l)%nat -> length (firstn n l ++ [b] ++ skipn (n + 1) l) = length l.
Proof.
  intros l n b Hn. rewrite !length_app, length_firstn, length_skipn. cbn [length]. lia.
Qed.
Lemma nth_upd1 : forall (l : list Z) n b j, (n < length l)%nat ->
  nth j (firstn n l ++ [b] ++ skipn (n + 1) l) 0 = if Nat.eqb j n then b else nth j l 0.
Proof.
  induction l as [|x l IH]; intros n b j Hn; [cbn in Hn; lia|].
  destruct n as [|n]; destruct j as [|j]; cbn [firstn skipn app nth Nat.eqb Nat.add] in *; try reflexivity.
  apply IH. cbn [length] in Hn. lia.
Qed.
Lemma Forall_upd1 : forall (P : Z -> Prop) (l : list Z) n b, Forall P l -> P b -> Forall P (firstn n l ++ [b] ++ skipn (n + 1) l).
Proof.
  intros P l. induction l as [|x l IH]; intros n b Hl Hb.
  - destruct n as [|n]; cbn [firstn skipn app Nat.add]; (apply Forall_cons; [exact Hb | apply Forall_nil]).
  - inversion Hl as [|? ? Hx Hl']; subst. destruct n as [|n]; cbn [firstn skipn app Nat.add].
    + constructor; [exact Hb | exact Hl'].
    + constructor; [exact Hx | apply IH; assumption].
Qed.
Lemma zlength_upd1 : forall (l : list Z) i b, 0 <= i < zlength l -> zlength (buf_upd l i [b]) = zlength l.
Proof. intros l i b Hi. unfold zlength in *. rewrite buf_upd1_eq, length_upd1 by lia. reflexivity. Qed.

(** a byte stored inside a buffer *)
Lemma obuf6_st1 : forall M p l i b, obuf6 M p (Some l) -> 0 <= i < zlength l -> 0 <= b < 256 ->
  obuf6 (wbytes M (zw (p + i)) (Z_to_le_bytes 1 b)) p (Some (buf_upd l i [b])).
Proof.
  intros M p l i b H Hi Hb. cbn [obuf6] in *. destruct H as (P0 & P1 & P2 & P3 & P4 & P5 & P6).
  rewrite (zlength_upd1 l i b Hi). unfold zlength in *.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact P3|]. split; [rewrite buf_upd1_eq; apply Forall_upd1; assumption|]. split.
  - intros j Hj. rewrite buf_upd1_eq, nth_upd1 by lia.
    destruct (Z.eq_dec j i) as [-> | Nj].
    + rewrite Nat.eqb_refl. rewrite Z.mul_1_l. apply cell_write_same; cbn; lia.
    + replace (Nat.eqb (Z.to_nat j) (Z.to_nat i)) with false by (symmetry; apply Nat.eqb_neq; lia).
      apply cell_write_other; [exact (P5 j Hj) | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; cbn; lia
                              | rewrite length_Z_to_le_bytes; cbn; lia].
  - apply mapped_wbytes. exact P6.
Qed.

(** the struct, the extra and name buffers apart from a comment byte *)
Lemma hrep6_st_comment1 : forall M H hb g l i b,
  hrep6 M H hb g -> gzh_comment g = Some l -> 0 <= i < zlength l -> 0 <= b < 256 ->
  sep H 80 (hb_c hb) (zlength l) ->
  obuf_sep (hb_x hb) (gzh_extra g) (hb_c hb) (gzh_comment g) -> obuf_sep (hb_n hb) (gzh_name g) (hb_c hb) (gzh_comment g) ->
  hrep6 (wbytes M (zw (hb_c hb + i)) (Z_to_le_bytes 1 b)) H hb (gzh_set_comment g (Some (buf_upd l i [b]))).
Proof.
  intros M H hb g l i b HH Ec Hi Hb Hs Sx Sn. pose proof HH as HH0. open_hrep6 HH.
  rewrite Ec in Ccm, Bc, Sx, Sn. cbn [optr] in Ccm. pose proof Bc as Bc0. cbn [obuf6] in Bc0.
  destruct Bc0 as (P0 & P1 & P2 & P3 & P4 & P5 & P6). unfold sep in Hs.
  set (M1 := wbytes M (zw (hb_c hb + i)) (Z_to_le_bytes 1 b)).
  assert (Hag : agree_out [(hb_c hb + i, 1)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
  assert (DS : forall a n, H <= a -> a + n <= H + 80 -> disj_franges [(hb_c hb + i, 1)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. unfold zlength in *. lia. }
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_comment optr].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ _ _ _ /\ _ => split; [eapply (cell_agree_out _ _ M M1); [exact Hag | apply DS; cbn; lia | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split].
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbx. cbn in Hin. destruct (gzh_extra g) as [lx|]; cbn in Hbx, Sx; [| contradiction]. unfold sep, zlength in *. lia.
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbn. cbn in Hin. destruct (gzh_name g) as [ln|]; cbn in Hbn, Sn; [| contradiction]. unfold sep, zlength in *. lia.
  - exact (obuf6_st1 M (hb_c hb) l i b Bc Hi Hb).
Qed.

(** head->comment := Z_NULL (`sd zero, 56(head)`) *)
Lemma hrep6_null_comment : forall M H hb g,
  hrep6 M H hb g ->
  (forall a, obuf_in (hb_x hb) (gzh_extra g) a \/ obuf_in (hb_n hb) (gzh_name g) a -> ~ (H <= a < H + 80)) ->
  hrep6 (wbytes M (zw (H + 56)) (Z_to_le_bytes 8 0)) H hb (gzh_set_comment g None).
Proof.
  intros M H hb g HH Hsep. pose proof HH as HH0. open_hrep6 HH.
  set (M1 := wbytes M (zw (H + 56)) (Z_to_le_bytes 8 0)).
  assert (Hag : agree_out [(H + 56, 8)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
  assert (DS1 : forall a n, H <= a -> a + n <= H + 56 -> disj_franges [(H + 56, 8)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  assert (DS2 : forall a n, H + 64 <= a -> a + n <= H + 80 -> disj_franges [(H + 56, 8)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_comment optr obuf6].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ (H + 56) _ _ /\ _ => split; [subst M1; apply cell_write_same; lia|]
         | |- cell _ _ ?a _ _ /\ _ =>
             split; [eapply (cell_agree_out _ _ M M1);
                     [exact Hag | first [apply DS1; cbn; lia | apply DS2; cbn; lia] | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split; [| exact I]].
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbx. cbn in Hin. apply (Hsep a (or_introl Hbx)). lia.
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbn. cbn in Hin. apply (Hsep a (or_intror Hbn)). lia.
Qed.

(** a buffer kept (the same length, new bytes) or cleared (ZtHrepU.buf_kept's shape, on zlength) *)
Definition obuf_kept (o o' : option (list Z)) : Prop :=
  match o' with None => True | Some l' => exists l, o = Some l /\ zlength l' = zlength l end.

Lemma obuf_in_kept : forall p o o' x, obuf_kept o o' -> obuf_in p o' x -> obuf_in p o x.
Proof. intros p o [l'|] x K Hx; [| contradiction]. destruct K as (l & -> & E). cbn in *. lia. Qed.

Lemma hfp6_comment_kept : forall H hb g o x, obuf_kept (gzh_comment g) o ->
  hfp6 H hb (gzh_set_comment g o) x -> hfp6 H hb g x.
Proof.
  intros H hb g o x K Hx. unfold hfp6 in *. cbn [gzh_extra gzh_name gzh_comment gzh_set_comment] in Hx.
  destruct Hx as [A | [A | [A | A]]]; [left; exact A | right; left; exact A | right; right; left; exact A |].
  right; right; right. exact (obuf_in_kept _ _ _ _ K A).
Qed.

Lemma hctx6_comment_kept : forall v hb g o, obuf_kept (gzh_comment g) o -> hctx6 v hb g -> hctx6 v hb (gzh_set_comment g o).
Proof.
  intros v hb g o K (HF & S1 & S2 & S3 & F1 & F2 & F3 & P1 & P2 & P3).
  unfold hctx6. cbn [gzh_extra gzh_name gzh_comment gzh_set_comment gzh_extra_max gzh_name_max gzh_comm_max].
  split; [intros x Hx; exact (HF x (hfp6_comment_kept _ _ _ _ _ K Hx))|].
  split; [exact S1|]. split; [exact S2|].
  destruct o as [l'|].
  - destruct K as (l & El & E). rewrite El in S3, F3, P2, P3. cbn in S3, F3, P2, P3 |- *.
    rewrite E. split; [exact S3|]. split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
    split; [exact P1|]. split; [destruct (gzh_extra g); cbn in *; [rewrite E|]; assumption|].
    destruct (gzh_name g); cbn in *; [rewrite E|]; assumption.
  - cbn. split; [unfold sep; lia|]. split; [exact F1|]. split; [exact F2|]. split; [exact I|].
    split; [exact P1|]. split; destruct (gzh_extra g), (gzh_name g); exact I.
Qed.

Lemma obuf_kept_refl : forall o, obuf_kept o o.
Proof. intros [l|]; [exists l; split; reflexivity | exact I]. Qed.
Lemma obuf_kept_upd1 : forall l i b, 0 <= i < zlength l -> obuf_kept (Some l) (Some (buf_upd l i [b])).
Proof. intros l i b Hi. exists l. split; [reflexivity | apply zlength_upd1; exact Hi]. Qed.
Lemma obuf_kept_trans : forall o1 o2 o3, obuf_kept o1 o2 -> obuf_kept o2 o3 -> obuf_kept o1 o3.
Proof.
  intros o1 o2 [l3|] K12 K23; [| exact I]. destruct K23 as (l2 & -> & E23). destruct K12 as (l1 & -> & E12).
  exists l1. split; [reflexivity | lia].
Qed.

(** F3: a buffer across a change that keeps its bytes *)
Lemma obuf6_eqon : forall M M' p o, obuf6 M p o -> (forall x : word, obuf_in p o (bv_unsigned x) -> M' x = M x) ->
  (forall x, M x <> None -> M' x <> None) -> obuf6 M' p o.
Proof.
  intros M M' p [l|] H He Hg; [| exact I]. cbn [obuf6 obuf_in] in *.
  destruct H as (P0 & P1 & P2 & P3 & P4 & P5 & P6).
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact P3|]. split; [exact P4|]. split.
  - intros i Hi. specialize (P5 i Hi). unfold cell in *. rewrite <- P5.
    apply rdn_ext; rewrite u_zw_small by lia; [lia|]. intros x Hx. apply He. lia.
  - intros x Hx. apply Hg, P6, Hx.
Qed.

Section Ctx.
  Variable v : icv.
  Hypothesis C : ictx v.

  Lemma MFRAMEH_refl : forall hb g p M, MFRAMEH v hb g p p M M.
  Proof. intros hb g p M. split; [lia|]. split; [intros x Hx; exact Hx | intros; reflexivity]. Qed.

  Lemma MFRAMEH_trans : forall hb g g1 p0 p1 p2 M0 M1 M2,
    MFRAMEH v hb g p0 p1 M0 M1 -> MFRAMEH v hb g1 p1 p2 M1 M2 -> (forall x, hfp6 (cv_hd v) hb g1 x -> hfp6 (cv_hd v) hb g x) ->
    MFRAMEH v hb g p0 p2 M0 M2.
  Proof.
    intros hb g g1 p0 p1 p2 M0 M1 M2 (A1 & A2 & A3) (B1 & B2 & B3) Hfp. split; [lia|]. split; [intros x Hx; apply B2, A2, Hx|].
    intros x N1 N2 N3 N4 N5. rewrite B3; [| assumption | assumption | assumption | lia | intro X; exact (N5 (Hfp _ X))].
    apply A3; try assumption. lia.
  Qed.

  (** a store inside the state struct or the header's footprint *)
  Lemma MFRAMEH_wb : forall hb g p0 p1 M0 M (a : Z) bs,
    MFRAMEH v hb g p0 p1 M0 M -> 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (forall x, a <= x < a + Z.of_nat (length bs) -> cv_S v <= x < cv_S v + 7176 \/ hfp6 (cv_hd v) hb g x) ->
    MFRAMEH v hb g p0 p1 M0 (wbytes M (zw a) bs).
  Proof.
    intros hb g p0 p1 M0 M a bs (A1 & A2 & A3) Ha0 Ha1 Hin. split; [exact A1|]. split; [intros x Hx; apply wbytes_grows, A2, Hx|].
    intros x N1 N2 N3 N4 N5. rewrite wbytes_inside; [exact (A3 x N1 N2 N3 N4 N5) | exact Ha0 | exact Ha1 |].
    intros Hx. destruct (Hin _ Hx) as [X | X]; [exact (N2 X) | exact (N5 X)].
  Qed.

  (** F3: a buffer of g across a chain point (prefix M -> M1, g -> g1; the rest M1 -> M', g1 -> g'): the prefix kept
      it; or cleared it, with its bytes still at M1, outside g1's footprint, and the rest writing no output; or the
      rest keeps it present *)
  Definition chp (hb : hbufs) (g1 : gz_header) (M1 : word -> option byte) (w1 : iw) (res : hres unit)
             (p : Z) (o o1 o' : option (list Z)) : Prop :=
    o1 = o
    \/ (o1 = None /\ obuf6 M1 p o /\ (forall x, obuf_in p o x -> ~ hfp6 (cv_hd v) hb g1 x)
        /\ ir_put (w_r (fst (hres_w res))) = ir_put (w_r w1))
    \/ o' <> None.

  Lemma oclr_chain : forall hb g g1 M1 M' put1 put2 p o o1 o',
    hctx6 v hb g -> (forall x, obuf_in p o x -> hfp6 (cv_hd v) hb g x) ->
    MFRAMEH v hb g1 put1 put2 M1 M' ->
    (o1 = o \/ (o1 = None /\ obuf6 M1 p o /\ (forall x, obuf_in p o x -> ~ hfp6 (cv_hd v) hb g1 x) /\ put2 = put1)
     \/ o' <> None) ->
    oclr M' p o1 o' -> oclr M' p o o'.
  Proof.
    intros hb g g1 M1 M' put1 put2 p o o1 o' HC Hin HF K Ho.
    destruct o' as [l'|]; [exact I|]. cbn [oclr] in Ho |- *.
    destruct K as [-> | [(-> & Hb & Hd & Ep) | K]]; [exact Ho | | exfalso; exact (K eq_refl)].
    destruct HF as (_ & Hg & HE). subst put2.
    apply (obuf6_eqon M1 M' p o Hb); [| exact Hg].
    intros x Hx. destruct HC as (HCf & _). destruct (HCf _ (Hin _ Hx)) as (N1 & N2 & N3 & _ & _ & _).
    apply HE; [exact N1 | exact N2 | exact N3 | lia | exact (Hd _ Hx)].
  Qed.

  Lemma CLRS_chain : forall hb g g1 g' M1 M' w1 res put2,
    hctx6 v hb g -> MFRAMEH v hb g1 (ir_put (w_r w1)) put2 M1 M' -> put2 = ir_put (w_r (fst (hres_w res))) ->
    chp hb g1 M1 w1 res (hb_x hb) (gzh_extra g) (gzh_extra g1) (gzh_extra g') ->
    chp hb g1 M1 w1 res (hb_n hb) (gzh_name g) (gzh_name g1) (gzh_name g') ->
    chp hb g1 M1 w1 res (hb_c hb) (gzh_comment g) (gzh_comment g1) (gzh_comment g') ->
    CLRS hb g1 g' M' -> CLRS hb g g' M'.
  Proof.
    intros hb g g1 g' M1 M' w1 res put2 HC HF Ep Kx Kn Kc (Gx & Gn & Gc). subst put2.
    unfold chp in Kx, Kn, Kc.
    split; [| split].
    - refine (oclr_chain hb g g1 M1 M' _ _ _ _ _ _ HC (fun x Hx => or_intror (or_introl Hx)) HF _ Gx).
      destruct Kx as [K | [(K1 & K2 & K3 & K4) | K]]; [left; exact K | right; left; exact (conj K1 (conj K2 (conj K3 K4))) | right; right; exact K].
    - refine (oclr_chain hb g g1 M1 M' _ _ _ _ _ _ HC (fun x Hx => or_intror (or_intror (or_introl Hx))) HF _ Gn).
      destruct Kn as [K | [(K1 & K2 & K3 & K4) | K]]; [left; exact K | right; left; exact (conj K1 (conj K2 (conj K3 K4))) | right; right; exact K].
    - refine (oclr_chain hb g g1 M1 M' _ _ _ _ _ _ HC (fun x Hx => or_intror (or_intror (or_intror Hx))) HF _ Gc).
      destruct Kc as [K | [(K1 & K2 & K3 & K4) | K]]; [left; exact K | right; left; exact (conj K1 (conj K2 (conj K3 K4))) | right; right; exact K].
  Qed.

  (** F3: chp of a buffer the prefix cleared with stores inside the struct and the state only *)
  Lemma chp_clear : forall hb g g1 F M M1 w1 res p o o',
    hctx6 v hb g -> obuf6 M p o -> (forall x, obuf_in p o x -> hfp6 (cv_hd v) hb g x) ->
    (forall x, obuf_in p o x -> ~ (cv_hd v <= x < cv_hd v + 80)) ->
    agree_out F M M1 -> (forall x, M x <> None -> M1 x <> None) ->
    (forall x, in_franges F x -> cv_hd v <= x < cv_hd v + 80 \/ cv_S v <= x < cv_S v + 7176) ->
    (forall x, obuf_in p o x -> ~ hfp6 (cv_hd v) hb g1 x) ->
    ir_put (w_r (fst (hres_w res))) = ir_put (w_r w1) ->
    chp hb g1 M1 w1 res p o None o'.
  Proof.
    intros hb g g1 F M M1 w1 res p o o' HC Hb Hin Hst Hag Hg HF Hn Hp.
    right; left. split; [reflexivity|]. split; [| split; [exact Hn | exact Hp]].
    apply (obuf6_agree F M M1 p o Hb Hag Hg). intros x HxF Hx.
    destruct HC as (HCf & _). destruct (HCf x (Hin x Hx)) as (_ & N2 & _).
    destruct (HF x HxF) as [A | A]; [exact (Hst x Hx A) | exact (N2 A)].
  Qed.

  Lemma hrep6_obufs : forall M hb g, hrep6 M (cv_hd v) hb g ->
    obuf6 M (hb_x hb) (gzh_extra g) /\ obuf6 M (hb_n hb) (gzh_name g) /\ obuf6 M (hb_c hb) (gzh_comment g).
  Proof. intros M hb g HH. open_hrep6 HH. split; [exact Bx | split; [exact Bn | exact Bc]]. Qed.

  (** a buffer of g is in g's footprint, apart from the struct, and apart from g with one other buffer cleared *)
  Lemma obuf_x_hfp : forall hb g x, obuf_in (hb_x hb) (gzh_extra g) x -> hfp6 (cv_hd v) hb g x.
  Proof. intros hb g x H. right; left; exact H. Qed.
  Lemma obuf_n_hfp : forall hb g x, obuf_in (hb_n hb) (gzh_name g) x -> hfp6 (cv_hd v) hb g x.
  Proof. intros hb g x H. right; right; left; exact H. Qed.
  Lemma obuf_c_hfp : forall hb g x, obuf_in (hb_c hb) (gzh_comment g) x -> hfp6 (cv_hd v) hb g x.
  Proof. intros hb g x H. right; right; right; exact H. Qed.

  Lemma hfp6_clear_x : forall hb g x, hctx6 v hb g -> obuf_in (hb_x hb) (gzh_extra g) x ->
    ~ (cv_hd v <= x < cv_hd v + 80) /\ ~ hfp6 (cv_hd v) hb (gzh_set_extra g None) x.
  Proof.
    intros hb g x (_ & S1 & _ & _ & _ & _ & _ & P1 & P2 & _) Hx.
    destruct (gzh_extra g) as [l|] eqn:E; cbn in Hx, S1; [| contradiction]. unfold sep in S1.
    split; [lia|]. intros Hf. unfold hfp6 in Hf. cbn [gzh_extra gzh_name gzh_comment gzh_set_extra obuf_in] in Hf.
    destruct Hf as [A | [A | [A | A]]]; [lia | exact A | |].
    - destruct (gzh_name g) as [ln|]; cbn in A, P1; [unfold sep in P1; lia | exact A].
    - destruct (gzh_comment g) as [lc|]; cbn in A, P2; [unfold sep in P2; lia | exact A].
  Qed.
  Lemma hfp6_clear_n : forall hb g x, hctx6 v hb g -> obuf_in (hb_n hb) (gzh_name g) x ->
    ~ (cv_hd v <= x < cv_hd v + 80) /\ ~ hfp6 (cv_hd v) hb (gzh_set_name g None) x.
  Proof.
    intros hb g x (_ & _ & S2 & _ & _ & _ & _ & P1 & _ & P3) Hx.
    destruct (gzh_name g) as [l|] eqn:E; cbn in Hx, S2; [| contradiction]. unfold sep in S2.
    split; [lia|]. intros Hf. unfold hfp6 in Hf. cbn [gzh_extra gzh_name gzh_comment gzh_set_name obuf_in] in Hf.
    destruct Hf as [A | [A | [A | A]]]; [lia | | exact A |].
    - destruct (gzh_extra g) as [lx|]; cbn in A, P1; [unfold sep in P1; lia | exact A].
    - destruct (gzh_comment g) as [lc|]; cbn in A, P3; [unfold sep in P3; lia | exact A].
  Qed.
  Lemma hfp6_clear_c : forall hb g x, hctx6 v hb g -> obuf_in (hb_c hb) (gzh_comment g) x ->
    ~ (cv_hd v <= x < cv_hd v + 80) /\ ~ hfp6 (cv_hd v) hb (gzh_set_comment g None) x.
  Proof.
    intros hb g x (_ & _ & _ & S3 & _ & _ & _ & _ & P2 & P3) Hx.
    destruct (gzh_comment g) as [l|] eqn:E; cbn in Hx, S3; [| contradiction]. unfold sep in S3.
    split; [lia|]. intros Hf. unfold hfp6 in Hf. cbn [gzh_extra gzh_name gzh_comment gzh_set_comment obuf_in] in Hf.
    destruct Hf as [A | [A | [A | A]]]; [lia | | | exact A].
    - destruct (gzh_extra g) as [lx|]; cbn in A, P2; [unfold sep in P2; lia | exact A].
    - destruct (gzh_name g) as [ln|]; cbn in A, P3; [unfold sep in P3; lia | exact A].
  Qed.

  (** harm_post from a mid-arm state w1 (a header g1 inside g's footprint) back to the arm's entry; F3: with the
      buffers' chp across the chain point *)
  Lemma harm_post_chain : forall w w1 hb g g1 M M1 res R' M' pc',
    same_blocks (w_s w) (w_s w1) -> MFRAMEH v hb g (ir_put (w_r w)) (ir_put (w_r w1)) M M1 ->
    (forall x, hfp6 (cv_hd v) hb g1 x -> hfp6 (cv_hd v) hb g x) ->
    harm_post v w1 hb g1 M1 res R' M' pc' ->
    hctx6 v hb g ->
    chp hb g1 M1 w1 res (hb_x hb) (gzh_extra g) (gzh_extra g1) (gzh_extra (snd (hres_w res))) ->
    chp hb g1 M1 w1 res (hb_n hb) (gzh_name g) (gzh_name g1) (gzh_name (snd (hres_w res))) ->
    chp hb g1 M1 w1 res (hb_c hb) (gzh_comment g) (gzh_comment g1) (gzh_comment (snd (hres_w res))) ->
    harm_post v w hb g M res R' M' pc'.
  Proof.
    intros w w1 hb g g1 M M1 res R' M' pc' HS HF Hfp HP HC Kx Kn Kc.
    destruct res as [u [w' g'] | [w' g'] | rc [w' g']]; cbn [harm_post hres_w fst snd] in *.
    - destruct HP as (A & B & C0 & D & E & F & G). split; [exact A|]. split; [exact B|].
      split; [exact (same_blocks_trans _ _ _ HS C0)|]. split; [exact (MFRAMEH_trans _ _ _ _ _ _ _ _ _ HF D Hfp)|].
      split; [exact E | split; [exact F | exact (CLRS_chain hb g g1 g' M1 M' w1 (HRun u (w', g')) _ HC D eq_refl Kx Kn Kc G)]].
    - destruct HP as (A & B & D & E & F & G). split; [exact A|]. split; [exact (loop_post_reanchor' v w w1 _ _ _ _ HS B)|].
      split; [exact (MFRAMEH_trans _ _ _ _ _ _ _ _ _ HF D Hfp)|].
      split; [exact E | split; [exact F | exact (CLRS_chain hb g g1 g' M1 M' w1 (HLeave (w', g')) _ HC D eq_refl Kx Kn Kc G)]].
    - destruct HP as (A & B & D & E & F & G). split; [exact A|]. split; [exact (loop_post_reanchor' v w w1 _ _ _ _ HS B)|].
      split; [exact (MFRAMEH_trans _ _ _ _ _ _ _ _ _ HF D Hfp)|].
      split; [exact E | split; [exact F | exact (CLRS_chain hb g g1 g' M1 M' w1 (HRet rc (w', g')) _ HC D eq_refl Kx Kn Kc G)]].
  Qed.
End Ctx.

(** F3: the usual chp goals at a chain point (the prefix kept every buffer), and HC *)
Ltac chp_t := first [ assumption | (left; reflexivity) ].
(** F3: agree_out F M (wbytes .. (wbytes M a1 bs1) .. ak bsk) for F = the stores' ranges *)
Ltac agree_wb_t :=
  first [ apply agree_out_refl
        | (apply agree_out_wbytes; [agree_wb_t | lia | rewrite length_Z_to_le_bytes; cbn; lia
                                   | intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia]) ].
