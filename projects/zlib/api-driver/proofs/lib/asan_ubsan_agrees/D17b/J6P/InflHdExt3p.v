(*         P2-E13: J6U/InflHdExt3.v ported to the plain image by renames (                  ), then P patches. *)
(*           (E13 remainder,           's piece of                  ): EXTRA's memcpy into the header's extra buffer.
   The bytes bs written at extra + len give obuf6 of buf_upd l len (bZ bs) (exh_obuf6_memcpy); the struct and the name /
   comment buffers are apart (hctx6's seps), so hrep6 holds at gzh_set_extra g (Some ..) (exh_hrep6_memcpy). The
   buffer keeps its length, so hfp6 / hctx6 carry over (exh_hfp6_ext / exh_hctx6_ext); ex_g is that header or g. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExtMp.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac exh_open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** buf_upd's list facts *)
Lemma exh_nth_nil : forall k, nth k ([] : list Z) 0 = 0.
Proof. intros [|k]; reflexivity. Qed.
Lemma exh_nth_firstn : forall (l : list Z) k j, (j < k)%nat -> nth j (firstn k l) 0 = nth j l 0.
Proof.
  induction l as [|x l IH]; intros k j Hj; destruct k as [|k]; try lia; cbn [firstn]; [rewrite !exh_nth_nil; reflexivity|].
  destruct j as [|j]; [reflexivity|]. cbn [nth]. apply IH. lia.
Qed.
Lemma exh_nth_skipn : forall (l : list Z) n m, nth m (skipn n l) 0 = nth (m + n) l 0.
Proof.
  induction l as [|x l IH]; intros n m.
  - destruct n; cbn [skipn]; rewrite !exh_nth_nil; reflexivity.
  - destruct n as [|n]; cbn [skipn]; [rewrite Nat.add_0_r; reflexivity|].
    rewrite Nat.add_succ_r. cbn [nth]. apply IH.
Qed.
Lemma exh_Forall_firstn : forall (P : Z -> Prop) (l : list Z) k, Forall P l -> Forall P (firstn k l).
Proof.
  intros P l. induction l as [|x l IH]; intros k H; destruct k as [|k]; cbn [firstn]; try apply Forall_nil.
  inversion H; subst. apply Forall_cons; [assumption | apply IH; assumption].
Qed.
Lemma exh_Forall_skipn : forall (P : Z -> Prop) (l : list Z) k, Forall P l -> Forall P (skipn k l).
Proof.
  intros P l. induction l as [|x l IH]; intros k H; destruct k as [|k]; cbn [skipn]; try assumption; try apply Forall_nil.
  inversion H; subst. apply IH. assumption.
Qed.
Lemma exh_upd_len : forall (l src : list Z) k, (k + length src <= length l)%nat ->
  length (firstn k l ++ src ++ skipn (k + length src) l) = length l.
Proof. intros l src k Hk. rewrite !length_app, length_firstn, length_skipn. lia. Qed.
Lemma exh_nth_upd : forall (l src : list Z) k j, (k + length src <= length l)%nat ->
  nth j (firstn k l ++ src ++ skipn (k + length src) l) 0
  = if Nat.ltb j k then nth j l 0 else if Nat.ltb j (k + length src) then nth (j - k) src 0 else nth j l 0.
Proof.
  intros l src k j Hk. assert (Lf : length (firstn k l) = k) by (rewrite length_firstn; lia).
  destruct (Nat.ltb_spec j k) as [J1 | J1].
  - rewrite app_nth1 by lia. apply exh_nth_firstn. exact J1.
  - rewrite app_nth2 by lia. rewrite Lf.
    destruct (Nat.ltb_spec j (k + length src)) as [J2 | J2].
    + rewrite app_nth1 by lia. reflexivity.
    + rewrite app_nth2 by lia. rewrite exh_nth_skipn. f_equal. lia.
Qed.

(** the bytes bs stored at p + k inside the buffer l *)
Lemma exh_obuf6_memcpy : forall M p l k (bs : list byte),
  obuf6 M p (Some l) -> 0 <= k -> k + Z.of_nat (length bs) <= zlength l ->
  obuf6 (wbytes M (zw (p + k)) bs) p (Some (buf_upd l k (bZ bs))).
Proof.
  intros M p l k bs H Hk Hn. cbn [obuf6] in *. destruct H as (P0 & P1 & P2 & P3 & P4 & P5 & P6).
  unfold zlength in *.
  assert (Lb : length (bZ bs) = length bs) by (unfold bZ; apply length_map).
  assert (Hk' : (Z.to_nat k + length (bZ bs) <= length l)%nat) by lia.
  assert (Hlen : length (buf_upd l k (bZ bs)) = length l) by (unfold buf_upd; apply exh_upd_len; exact Hk').
  rewrite Hlen.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact P3|].
  split.
  { unfold buf_upd. apply Forall_app. split; [apply exh_Forall_firstn; exact P4|].
    apply Forall_app. split; [| apply exh_Forall_skipn; exact P4].
    apply Forall_forall. intros b Hb. unfold bZ in Hb. apply in_map_iff in Hb. destruct Hb as (y & <- & _).
    pose proof (bv_unsigned_in_range _ y) as Ry. unfold bv_modulus in Ry. change (2 ^ Z.of_N 8) with 256 in Ry. exact Ry. }
  split; [| apply mapped_wbytes; exact P6].
  intros i Hi. unfold buf_upd. rewrite exh_nth_upd by exact Hk'. rewrite Lb.
  destruct (Nat.ltb_spec (Z.to_nat i) (Z.to_nat k)) as [I1 | I1];
    [| destruct (Nat.ltb_spec (Z.to_nat i) (Z.to_nat k + length bs)) as [I2 | I2]].
  - apply cell_write_other; [exact (P5 i Hi) | lia | cbn; lia | lia | lia | cbn; lia].
  - pose proof (memcpy_dst_cells DPImg.psegs M (p + k) bs ltac:(lia) ltac:(lia) (i - k) ltac:(lia)) as Hc.
    replace (p + k + 1 * (i - k)) with (p + 1 * i) in Hc by lia.
    replace (Z.to_nat i - Z.to_nat k)%nat with (Z.to_nat (i - k)) by lia.
    unfold bZ. rewrite (nth_indep _ 0 (bv_unsigned (Z_to_bv 8 0))) by (rewrite length_map; lia).
    rewrite map_nth. exact Hc.
  - apply cell_write_other; [exact (P5 i Hi) | lia | cbn; lia | lia | lia | cbn; lia].
Qed.

(** the struct and the name / comment buffers apart from the extra buffer's write *)
Lemma exh_hrep6_memcpy : forall M H hb g l k (bs : list byte),
  hrep6 M H hb g -> gzh_extra g = Some l -> 0 <= k -> k + Z.of_nat (length bs) <= zlength l ->
  sep H 80 (hb_x hb) (zlength l) ->
  obuf_sep (hb_x hb) (gzh_extra g) (hb_n hb) (gzh_name g) -> obuf_sep (hb_x hb) (gzh_extra g) (hb_c hb) (gzh_comment g) ->
  hrep6 (wbytes M (zw (hb_x hb + k)) bs) H hb (gzh_set_extra g (Some (buf_upd l k (bZ bs)))).
Proof.
  intros M H hb g l k bs HH Ex Hk Hn Hs Sn Sc. pose proof HH as HH0. exh_open_hrep6 HH.
  rewrite Ex in Cext, Bx, Sn, Sc. cbn [optr] in Cext. pose proof Bx as Bx0. cbn [obuf6] in Bx0.
  destruct Bx0 as (P0 & P1 & P2 & P3 & P4 & P5 & P6). unfold sep in Hs.
  set (M1 := wbytes M (zw (hb_x hb + k)) bs).
  assert (Hag : agree_out [(hb_x hb + k, Z.of_nat (length bs))] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | unfold zlength in *; lia |].
    intros a Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
  assert (DS : forall a n, H <= a -> a + n <= H + 80 -> disj_franges [(hb_x hb + k, Z.of_nat (length bs))] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. unfold zlength in *. lia. }
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_extra optr].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ _ _ _ /\ _ => split; [eapply (cell_agree_out _ _ M M1); [exact Hag | apply DS; cbn; lia | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split].
  - exact (exh_obuf6_memcpy M (hb_x hb) l k bs Bx Hk Hn).
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbn. cbn in Hin. destruct (gzh_name g) as [ln|]; cbn in Hbn, Sn; [| contradiction]. unfold sep, zlength in *. lia.
  - eapply obuf6_agree; [eassumption | exact Hag | exact Hg |].
    intros a Hin Hbc. cbn in Hin. destruct (gzh_comment g) as [lc|]; cbn in Hbc, Sc; [| contradiction]. unfold sep, zlength in *. lia.
Qed.

(** the extra buffer replaced by one of the same length: footprint and context *)
Lemma exh_hfp6_ext : forall H hb g l l' x, gzh_extra g = Some l -> zlength l' = zlength l ->
  hfp6 H hb (gzh_set_extra g (Some l')) x -> hfp6 H hb g x.
Proof.
  intros H hb g l l' x Ex El Hx. unfold hfp6 in *. cbn [gzh_extra gzh_name gzh_comment gzh_set_extra] in Hx.
  rewrite Ex. destruct Hx as [Hx | [Hx | [Hx | Hx]]].
  - left. exact Hx.
  - right. left. cbn [obuf_in] in Hx |- *. lia.
  - right. right. left. exact Hx.
  - right. right. right. exact Hx.
Qed.
Lemma exh_hctx6_ext : forall v hb g l l', gzh_extra g = Some l -> zlength l' = zlength l ->
  hctx6 v hb g -> hctx6 v hb (gzh_set_extra g (Some l')).
Proof.
  intros v hb g l l' Ex El (HF & S1 & S2 & S3 & F1 & F2 & F3 & P1 & P2 & P3).
  unfold hctx6. cbn [gzh_extra gzh_name gzh_comment gzh_set_extra gzh_extra_max gzh_name_max gzh_comm_max].
  rewrite Ex in S1, F1, P1, P2. cbn [obuf_fit obuf_sep] in F1, P1, P2 |- *. rewrite El.
  split; [| split; [exact S1 | split; [exact S2 | split; [exact S3 | split; [exact F1 | split; [exact F2 | split; [exact F3 |]]]]]]].
  - intros x Hx. apply HF. exact (exh_hfp6_ext _ hb g l l' x Ex El Hx).
  - split; [exact P1 | split; [exact P2 | exact P3]].
Qed.

(** ex_g: the header untouched (no buffer, or len >= max), or the buffer updated *)
Lemma exh_g_none : forall s c r copy g, gzh_extra g = None -> ex_g s c r copy g = g.
Proof. intros s c r copy g E. unfold ex_g. rewrite E. reflexivity. Qed.
Lemma exh_g_big : forall s c r copy g l, gzh_extra g = Some l ->
  gzh_extra_max g <= wrap32 (gzh_extra_len g - is_length s) -> ex_g s c r copy g = g.
Proof.
  intros s c r copy g l E H. unfold ex_g. rewrite E. cbv zeta.
  replace (wrap32 (gzh_extra_len g - is_length s) <? gzh_extra_max g) with false by (symmetry; apply Z.ltb_ge; exact H).
  reflexivity.
Qed.
Lemma exh_g_call : forall s c r copy g l, gzh_extra g = Some l ->
  wrap32 (gzh_extra_len g - is_length s) < gzh_extra_max g ->
  ex_g s c r copy g
  = gzh_set_extra g (Some (buf_upd l (wrap32 (gzh_extra_len g - is_length s)) (arr_slice (ic_input c) (ir_next r) (ex_n s copy g)))).
Proof.
  intros s c r copy g l E H. unfold ex_g. rewrite E. cbv zeta.
  replace (wrap32 (gzh_extra_len g - is_length s) <? gzh_extra_max g) with true by (symmetry; apply Z.ltb_lt; exact H).
  reflexivity.
Qed.
End FXG.
