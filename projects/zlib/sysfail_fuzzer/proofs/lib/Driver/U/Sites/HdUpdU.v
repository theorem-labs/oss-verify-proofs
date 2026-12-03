(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU ZtRepLawsU ZtTfpSU ZtHrepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require HdNewTU.
Import ListNotations.
Open Scope Z_scope.

Module ZR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.
Module ZRL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.
Module ZTF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtTfpSU.
Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtHrepU.
Module DZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.
Module DL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.
Module LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.
Module HN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.HdNewTU.
Module IA2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma hd_update_in : forall l id h, In (id, h) (DL.hd_update l id h).
Proof.
  induction l as [|[i x] r IH]; intros id h; cbn [DL.hd_update]; [left; reflexivity|].
  destruct (Z.eqb_spec i id) as [->|_]; [left; reflexivity| right; apply IH].
Qed.

Lemma split_nodup_key : forall (l : list (Z * gz_header)) id g, In (id, g) l -> List.NoDup (map fst l) ->
  exists l1 l2, l = l1 ++ (id, g) :: l2 /\ ~ In id (map fst l1) /\ ~ In id (map fst l2).
Proof.
  intros l id g Hin ND. apply in_split in Hin. destruct Hin as (l1 & l2 & ->).
  exists l1, l2. split; [reflexivity|].
  rewrite map_app in ND. cbn [map fst] in ND. apply NoDup_remove_2 in ND.
  split; intro H; apply ND; apply in_or_app; [left|right]; exact H.
Qed.

Lemma hd_update_split : forall l1 l2 id x h, ~ In id (map fst l1) ->
  DL.hd_update (l1 ++ (id, x) :: l2) id h = l1 ++ (id, h) :: l2.
Proof.
  induction l1 as [|[i y] r IH]; intros l2 id x h NI; cbn [app DL.hd_update].
  - rewrite Z.eqb_refl. reflexivity.
  - cbn [map fst In] in NI. destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|].
    rewrite IH; [reflexivity| intro H; apply NI; right; exact H].
Qed.

Lemma hd_lookup_split_ne : forall l1 l2 id x h k, k <> id ->
  DL.hd_lookup (l1 ++ (id, h) :: l2) k = DL.hd_lookup (l1 ++ (id, x) :: l2) k.
Proof.
  induction l1 as [|[i y] r IH]; intros l2 id x h k NE; cbn [app DL.hd_lookup].
  - destruct (Z.eqb_spec id k) as [E|_]; [subst; contradiction NE; reflexivity| reflexivity].
  - destruct (i =? k); [reflexivity| apply IH; exact NE].
Qed.

Lemma hd_lookup_split_eq : forall l1 l2 id h, ~ In id (map fst l1) -> DL.hd_lookup (l1 ++ (id, h) :: l2) id = h.
Proof.
  induction l1 as [|[i y] r IH]; intros l2 id h NI; cbn [app DL.hd_lookup].
  - rewrite Z.eqb_refl. reflexivity.
  - cbn [map fst In] in NI. destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|].
    apply IH. intro H; apply NI; right; exact H.
Qed.

Lemma ib_update_notin : forall l id b, ~ In id (map fst l) -> DL.ib_update l id b = l ++ [(id, b)].
Proof.
  induction l as [|[i y] r IH]; intros id b NI; cbn [DL.ib_update app]; [reflexivity|].
  cbn [map fst In] in NI. destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|].
  rewrite IH; [reflexivity| intro H; apply NI; right; exact H].
Qed.

Lemma ib_lookup_notin : forall l id, ~ In id (map fst l) -> DL.ib_lookup l id = DL.ib_empty.
Proof.
  induction l as [|[i y] r IH]; intros id NI; cbn [DL.ib_lookup]; [reflexivity|].
  cbn [map fst In] in NI. destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|].
  apply IH. intro H; apply NI; right; exact H.
Qed.

Lemma ib_lookup_snoc_eq : forall l id b, ~ In id (map fst l) -> DL.ib_lookup (l ++ [(id, b)]) id = b.
Proof.
  induction l as [|[i y] r IH]; intros id b NI; cbn [app DL.ib_lookup].
  - rewrite Z.eqb_refl. reflexivity.
  - cbn [map fst In] in NI. destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|].
    apply IH. intro H; apply NI; right; exact H.
Qed.

Lemma ib_lookup_snoc_ne : forall l id b k, k <> id -> DL.ib_lookup (l ++ [(id, b)]) k = DL.ib_lookup l k.
Proof.
  induction l as [|[i y] r IH]; intros id b k NE; cbn [app DL.ib_lookup].
  - destruct (Z.eqb_spec id k) as [E|_]; [subst; contradiction NE; reflexivity| reflexivity].
  - destruct (i =? k); [reflexivity| apply IH; exact NE].
Qed.

Lemma nodup_snoc : forall (l : list Z) x, List.NoDup l -> ~ In x l -> List.NoDup (l ++ [x]).
Proof.
  induction l as [|y r IH]; intros x ND NI; cbn [app].
  - constructor; [intros []| constructor].
  - inversion ND as [|? ? NIy NDr]; subst. constructor.
    + intro H. apply in_app_or in H. destruct H as [H|[H|[]]]; [exact (NIy H)| subst; apply NI; left; reflexivity].
    + apply IH; [exact NDr| intro H; apply NI; right; exact H].
Qed.

Lemma flat_map_ext_in {A B} : forall (f g : A -> list B) (l : list A), (forall x, In x l -> f x = g x) ->
  flat_map f l = flat_map g l.
Proof.
  intros f g l. induction l as [|x r IH]; intros E; cbn [flat_map]; [reflexivity|].
  rewrite (E x (or_introl eq_refl)), IH; [reflexivity| intros y Hy; apply E; right; exact Hy].
Qed.

 
Lemma ra_app_r : forall A B, ZR.ranges_apart (A ++ B) -> ZR.ranges_apart B.
Proof.
  intros A B H i j a b NE Hi Hj.
  apply (H (length A + i)%nat (length A + j)%nat); [lia| |].
  - rewrite nth_error_app2 by lia. replace (length A + i - length A)%nat with i by lia. exact Hi.
  - rewrite nth_error_app2 by lia. replace (length A + j - length A)%nat with j by lia. exact Hj.
Qed.

Lemma ra_app_l : forall A B, ZR.ranges_apart (A ++ B) -> ZR.ranges_apart A.
Proof.
  intros A B H i j a b NE Hi Hj.
  assert (Li : (i < length A)%nat) by (apply nth_error_Some; rewrite Hi; discriminate).
  assert (Lj : (j < length A)%nat) by (apply nth_error_Some; rewrite Hj; discriminate).
  apply (H i j); [exact NE| rewrite nth_error_app1 by exact Li; exact Hi| rewrite nth_error_app1 by exact Lj; exact Hj].
Qed.

Lemma ra_mid_apart : forall (X B Y : list (Z * Z)) r r' x, ZR.ranges_apart (X ++ B ++ Y) -> In r (X ++ Y) -> In r' B ->
  fst r <= x < fst r + snd r -> fst r' <= x < fst r' + snd r' -> False.
Proof.
  intros X B Y r r' x RA Hr Hr' Hx Hx'.
  apply In_nth_error in Hr'. destruct Hr' as (k' & Ek').
  assert (Lk' : (k' < length B)%nat) by (apply nth_error_Some; rewrite Ek'; discriminate).
  assert (E' : nth_error (X ++ B ++ Y) (length X + k') = Some r').
  { rewrite nth_error_app2 by lia. replace (length X + k' - length X)%nat with k' by lia.
    rewrite nth_error_app1 by exact Lk'. exact Ek'. }
  apply in_app_or in Hr. destruct Hr as [Hr|Hr].
  - apply In_nth_error in Hr. destruct Hr as (k & Ek).
    assert (Lk : (k < length X)%nat) by (apply nth_error_Some; rewrite Ek; discriminate).
    assert (E : nth_error (X ++ B ++ Y) k = Some r) by (rewrite nth_error_app1 by exact Lk; exact Ek).
    destruct (RA k (length X + k')%nat r r') as [D|D]; [lia| exact E| exact E'| lia| lia].
  - apply In_nth_error in Hr. destruct Hr as (k & Ek).
    assert (E : nth_error (X ++ B ++ Y) (length X + length B + k) = Some r).
    { rewrite nth_error_app2 by lia. replace (length X + length B + k - length X)%nat with (length B + k)%nat by lia.
      rewrite nth_error_app2 by lia. replace (length B + k - length B)%nat with k by lia. exact Ek. }
    destruct (RA (length X + length B + k)%nat (length X + k')%nat r r') as [D|D]; [lia| exact E| exact E'| lia| lia].
Qed.

Lemma trep_ranges_split : forall t LA HA l1 e l2, DZ.zt_heads t = l1 ++ e :: l2 ->
  ZR.trep_ranges t LA HA =
    ((match ZR.sc_win_blk LA with Some b => [(blk_addr b + 16, Z.of_N DslZlib.SC_WIN)] | None => [] end
      ++ flat_map (ZR.view_ranges HA t) (DZ.zt_ibufs t)) ++ flat_map (ZR.head_ranges HA) l1)
    ++ ZR.head_ranges HA e ++ flat_map (ZR.head_ranges HA) l2.
Proof.
  intros t LA HA l1 e l2 EH. unfold ZR.trep_ranges. rewrite EH, flat_map_app. cbn [flat_map].
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma cleared_self : forall o, ZR.cleared o o = None.
Proof. intros [l|]; reflexivity. Qed.

Lemma view_ranges_ext : forall HA t1 t2 k b, DL.hd_lookup (DZ.zt_heads t1) k = DL.hd_lookup (DZ.zt_heads t2) k ->
  ZR.view_ranges HA t1 (k, b) = ZR.view_ranges HA t2 (k, b).
Proof. intros HA t1 t2 k b E. unfold ZR.view_ranges. rewrite E. reflexivity. Qed.

Lemma view_rep_ext : forall m LA HA t1 t2 k b, DL.hd_lookup (DZ.zt_heads t1) k = DL.hd_lookup (DZ.zt_heads t2) k ->
  ZR.view_rep m LA HA t1 (k, b) -> ZR.view_rep m LA HA t2 (k, b).
Proof. intros m LA HA t1 t2 k b E H. unfold ZR.view_rep in *. rewrite <- E. exact H. Qed.

 
Lemma ihdr_rep_ext : forall m t1 t2 HA, DZ.zt_ihdr t2 = DZ.zt_ihdr t1 ->
  map fst (DZ.zt_heads t2) = map fst (DZ.zt_heads t1) -> (forall k, ZR.hview t2 k = ZR.hview t1 k) ->
  (forall k, gzh_extra_max (DL.hd_lookup (DZ.zt_heads t2) k) = gzh_extra_max (DL.hd_lookup (DZ.zt_heads t1) k)
          /\ gzh_name_max (DL.hd_lookup (DZ.zt_heads t2) k) = gzh_name_max (DL.hd_lookup (DZ.zt_heads t1) k)
          /\ gzh_comm_max (DL.hd_lookup (DZ.zt_heads t2) k) = gzh_comm_max (DL.hd_lookup (DZ.zt_heads t1) k)) ->
  ZR.ihdr_rep m t1 HA -> ZR.ihdr_rep m t2 HA.
Proof.
  intros m t1 t2 HA Ei MF HV HM (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
  exists h, e, n, c, emax, nmax, cmax, pad. split; [exact RW|]. split; [exact PL|].
  rewrite Ei. destruct (DZ.zt_ihdr t1 =? 0); [exact REL|]. cbv zeta in REL |- *.
  destruct (HM (DZ.zt_ihdr t1)) as (M1 & M2 & M3). rewrite MF, HV, M1, M2, M3. exact REL.
Qed.

 
Lemma hdupd_core : forall (m : mem) (t' : DZ.zt) (LA : list block) (HA : Z -> option Z) (hid : Z) (g : gz_header),
  In (hid, g) (DZ.zt_heads t') ->
  ZR.trep m t' LA HA ->
  ~ In hid (map fst (DZ.zt_ibufs t')) ->
  (forall a, ZTF.hfp t' LA HA hid a -> ~ LR.ihdr_range a) ->
  ZH.hrep m HA hid g
  /\ (forall a, ZH.hfp HA hid g a -> ZTF.hfp t' LA HA hid a)
  /\ ZR.ranges_apart (ZR.head_ranges HA (hid, g))
  /\ (forall (m' : mem) (h' : gz_header),
        gzh_extra h' = gzh_extra g -> gzh_name h' = gzh_name g -> gzh_comment h' = gzh_comment g ->
        gzh_extra_max h' = gzh_extra_max g -> gzh_name_max h' = gzh_name_max g -> gzh_comm_max h' = gzh_comm_max g ->
        (forall a, ZR.tfp t' LA HA a -> ~ ZH.hfp HA hid g a -> m' (wa a) = m (wa a)) ->
        ZH.hrep m' HA hid h' ->
        ZR.trep m'
          (DZ.zt_set_heads
             (DZ.zt_set_ibufs t' (DL.ib_update (DZ.zt_ibufs t') hid
                {| DL.ib_extra := gzh_extra g; DL.ib_name := gzh_name g; DL.ib_comm := gzh_comment g |}))
             (DL.hd_update (DZ.zt_heads (DZ.zt_set_ibufs t' (DL.ib_update (DZ.zt_ibufs t') hid
                {| DL.ib_extra := gzh_extra g; DL.ib_name := gzh_name g; DL.ib_comm := gzh_comment g |}))) hid h'))
          LA HA).
Proof.
  intros m t' LA HA hid g IN TR F1 F2.
  destruct TR as (IR & WR & HR & ND & HK & RA & VL & VR & NDV).
  assert (HRg : ZR.head_rep m LA HA (hid, g)) by exact (proj1 (Forall_forall _ _) HR _ IN).
  assert (ND' : List.NoDup (map fst (DZ.zt_heads t'))) by (first [exact ND | apply NoDup_ListNoDup; exact ND]).
  destruct (split_nodup_key _ _ _ IN ND') as (l1 & l2 & EH & N1 & N2).
  pose proof (trep_ranges_split t' LA HA l1 (hid, g) l2 EH) as SPL.
  rewrite SPL in RA.
  assert (P2 : forall a, ZH.hfp HA hid g a -> ZTF.hfp t' LA HA hid a).
  { intros a (r & Hr & Ha). exists g. split; [exact IN|]. exists r. split; [exact Hr| exact Ha]. }
  split; [exact (ZH.hrep_of_head_rep m LA HA hid g HRg)|]. split; [exact P2|].
  split; [exact (ra_app_l _ _ (ra_app_r _ _ RA))|].
  intros m' h' EX NM CM MX NX CX FR HR'.
  set (v := {| DL.ib_extra := gzh_extra g; DL.ib_name := gzh_name g; DL.ib_comm := gzh_comment g |}).
  set (T3 := DZ.zt_set_heads (DZ.zt_set_ibufs t' (DL.ib_update (DZ.zt_ibufs t') hid v))
               (DL.hd_update (DZ.zt_heads (DZ.zt_set_ibufs t' (DL.ib_update (DZ.zt_ibufs t') hid v))) hid h')).
   
  assert (FHX : forall r x, In r (((match ZR.sc_win_blk LA with Some b => [(blk_addr b + 16, Z.of_N DslZlib.SC_WIN)]
                                   | None => [] end ++ flat_map (ZR.view_ranges HA t') (DZ.zt_ibufs t'))
                                  ++ flat_map (ZR.head_ranges HA) l1) ++ flat_map (ZR.head_ranges HA) l2) ->
                 fst r <= x < fst r + snd r -> m' (wa x) = m (wa x)).
  { intros r x Hr Hx. apply FR.
    - apply (ZRL.tfp_of_range t' LA HA r x); [| exact Hx]. rewrite SPL.
      apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left; exact Hr| right; apply in_or_app; right; exact Hr].
    - intros (r' & Hr' & Hx'). exact (ra_mid_apart _ _ _ r r' x RA Hr Hr' Hx Hx'). }
  assert (FHI : forall x, LR.ihdr_range x -> m' (wa x) = m (wa x)).
  { intros x Hx. apply FR; [left; exact Hx|]. intro Hh. exact (F2 x (P2 x Hh) Hx). }
   
  assert (E_heads : DZ.zt_heads T3 = l1 ++ (hid, h') :: l2).
  { unfold T3. cbn [DZ.zt_heads DZ.zt_set_heads DZ.zt_set_ibufs]. rewrite EH. apply hd_update_split. exact N1. }
  assert (E_ibufs : DZ.zt_ibufs T3 = DZ.zt_ibufs t' ++ [(hid, v)]).
  { unfold T3. cbn [DZ.zt_ibufs DZ.zt_set_heads DZ.zt_set_ibufs]. apply ib_update_notin. exact F1. }
  assert (MF : map fst (DZ.zt_heads T3) = map fst (DZ.zt_heads t')) by (rewrite E_heads, EH, !map_app; reflexivity).
  assert (E_look : forall k, k <> hid -> DL.hd_lookup (DZ.zt_heads T3) k = DL.hd_lookup (DZ.zt_heads t') k).
  { intros k NE. rewrite E_heads, EH. apply hd_lookup_split_ne. exact NE. }
  assert (E_hid3 : DL.hd_lookup (DZ.zt_heads T3) hid = h') by (rewrite E_heads; apply hd_lookup_split_eq; exact N1).
  assert (E_hid1 : DL.hd_lookup (DZ.zt_heads t') hid = g) by (rewrite EH; apply hd_lookup_split_eq; exact N1).
  assert (HRE : ZR.head_ranges HA (hid, h') = ZR.head_ranges HA (hid, g)).
  { unfold ZR.head_ranges. rewrite EX, NM, CM. reflexivity. }
  assert (OLDK : forall k b, In (k, b) (DZ.zt_ibufs t') -> k <> hid).
  { intros k b Hk E. subst k. apply F1. exact (in_map fst _ _ Hk). }
  assert (VNEW : ZR.view_ranges HA T3 (hid, v) = []).
  { unfold ZR.view_ranges. rewrite E_hid3. cbn [DL.ib_extra DL.ib_name DL.ib_comm v]. rewrite EX, NM, CM, !cleared_self.
    reflexivity. }
  assert (TRR : ZR.trep_ranges T3 LA HA = ZR.trep_ranges t' LA HA).
  { unfold ZR.trep_ranges. rewrite E_ibufs, E_heads, EH, !flat_map_app. cbn [flat_map]. rewrite VNEW, HRE.
    rewrite (flat_map_ext_in (ZR.view_ranges HA T3) (ZR.view_ranges HA t') (DZ.zt_ibufs t')).
    - rewrite !app_nil_r. reflexivity.
    - intros [k b] Hk. apply view_ranges_ext. apply E_look. exact (OLDK k b Hk). }
  assert (HV : forall k, ZR.hview T3 k = ZR.hview t' k).
  { intros k. unfold ZR.hview. rewrite E_ibufs. destruct (Z.eq_dec k hid) as [->|NE].
    - rewrite ib_lookup_snoc_eq by exact F1. rewrite ib_lookup_notin by exact F1. rewrite E_hid3, E_hid1.
      unfold DL.ib_sync. cbn [DL.ib_extra DL.ib_name DL.ib_comm v DL.ib_empty]. rewrite EX, NM, CM.
      destruct (gzh_extra g), (gzh_name g), (gzh_comment g); reflexivity.
    - rewrite ib_lookup_snoc_ne by exact NE. rewrite E_look by exact NE. reflexivity. }
  assert (HM : forall k, gzh_extra_max (DL.hd_lookup (DZ.zt_heads T3) k) = gzh_extra_max (DL.hd_lookup (DZ.zt_heads t') k)
                 /\ gzh_name_max (DL.hd_lookup (DZ.zt_heads T3) k) = gzh_name_max (DL.hd_lookup (DZ.zt_heads t') k)
                 /\ gzh_comm_max (DL.hd_lookup (DZ.zt_heads T3) k) = gzh_comm_max (DL.hd_lookup (DZ.zt_heads t') k)).
  { intros k. destruct (Z.eq_dec k hid) as [->|NE].
    - rewrite E_hid3, E_hid1. auto.
    - rewrite E_look by exact NE. auto. }
   
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
  -  
    apply (ihdr_rep_ext m' t' T3 HA eq_refl MF HV HM).
    destruct IR as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL| exact REL]].
    eapply LR.rw_cells_agree; [exact RW|]. intros x Hx. apply FHI. unfold LR.ihdr_range.
    cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia.
  -  
    destruct WR as (L4 & b & Eb & Sz & RW). split; [exact L4|]. exists b. split; [exact Eb|]. split; [exact Sz|].
     
    assert (EW : DZ.zt_win T3 = DZ.zt_win t') by reflexivity.
    replace (ZR.win_bytes T3) with (ZR.win_bytes t') by (unfold ZR.win_bytes; rewrite EW; reflexivity).
    eapply LR.rw_cells_agree; [exact RW|]. intros x Hx. rewrite ZRL.zbytes_size, ZRL.win_bytes_length, ZRL.zof_ntonat in Hx.
    apply (FHX (blk_addr b + 16, Z.of_N DslZlib.SC_WIN) x); [| cbn [fst snd]; lia].
    apply in_or_app; left. apply in_or_app; left. apply in_or_app; left. rewrite Eb. left. reflexivity.
  -  
    rewrite E_heads. rewrite EH in HR. apply Forall_app in HR. destruct HR as (HR1 & HR2). pose proof (Forall_inv_tail HR2) as HR3.
    apply Forall_app. split; [| constructor].
    + apply Forall_forall. intros e He. apply (ZRL.head_rep_frame m m' LA HA e); [exact (proj1 (Forall_forall _ _) HR1 e He)|].
      intros r x Hr Hx. apply (FHX r x); [| exact Hx].
      apply in_or_app; left. apply in_or_app; right. apply in_flat_map. exists e. split; [exact He| exact Hr].
    + exact (ZH.head_rep_of_hrep m m' LA HA hid g h' HRg HR' (ZH.bufs_kept_refl g h' EX NM CM)).
    + apply Forall_forall. intros e He. apply (ZRL.head_rep_frame m m' LA HA e); [exact (proj1 (Forall_forall _ _) HR3 e He)|].
      intros r x Hr Hx. apply (FHX r x); [| exact Hx].
      apply in_or_app; right. apply in_flat_map. exists e. split; [exact He| exact Hr].
  -  
    rewrite MF. exact ND.
  -  
    intros k a Hk Ha. rewrite MF. exact (HK k a Hk Ha).
  -  
    rewrite TRR, SPL. exact RA.
  -  
    intros k b Hin. rewrite E_ibufs in Hin. apply in_app_or in Hin. destruct Hin as [Hin|[Hin|[]]].
    + rewrite (E_look k (OLDK k b Hin)). exact (VL k b Hin).
    + injection Hin as <- <-. rewrite E_hid3. cbn [DL.ib_extra DL.ib_name DL.ib_comm v].
      rewrite EX, NM, CM. split; [| split]; intros l E; exact E.
  -  
    rewrite E_ibufs. apply Forall_app. split; [| constructor; [| constructor]].
    + apply Forall_forall. intros [k b] Hk. apply (view_rep_ext m' LA HA t' T3 k b); [symmetry; apply E_look; exact (OLDK k b Hk)|].
      apply (ZRL.view_rep_frame m m' LA HA t' (k, b)); [exact (proj1 (Forall_forall _ _) VR (k, b) Hk)|].
      intros r x Hr Hx. apply (FHX r x); [| exact Hx].
      apply in_or_app; left. apply in_or_app; left. apply in_or_app; right. apply in_flat_map. exists (k, b).
      split; [exact Hk| exact Hr].
    + unfold ZR.view_rep. rewrite E_hid3. cbn [DL.ib_extra DL.ib_name DL.ib_comm v]. rewrite EX, NM, CM, !cleared_self.
      cbn [ZR.obuf_cells]. split; [exact I| split; exact I].
  -  
    rewrite E_ibufs, map_app. cbn [map fst].
    assert (NDV' : List.NoDup (map fst (DZ.zt_ibufs t'))) by (first [exact NDV | apply NoDup_ListNoDup; exact NDV]).
    first [exact (nodup_snoc _ _ NDV' F1) | apply NoDup_ListNoDup; exact (nodup_snoc _ _ NDV' F1)].
Qed.

 
Theorem HDUPD_T_inst : HN.HDUPD_T ZR.trep ZR.tfp ZTF.hfp ZH.hrep ZH.hfp.
Proof.
  unfold HN.HDUPD_T. intros m t LA HA g. cbv zeta.
  set (hid := fst (DZ.zt_new_head t g)). set (t' := snd (DZ.zt_new_head t g)).
  intros TR F1 F2.
  assert (IN : In (hid, g) (DZ.zt_heads t')) by exact (hd_update_in (DZ.zt_heads t) (DZ.zt_next_hid t) g).
  destruct (hdupd_core m t' LA HA hid g IN TR F1 F2) as (P1 & P2 & P3 & U).
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  intros m' ist ist' rc h' IGH FR HR'.
  assert (HH : h' = g \/ h' = gzh_set_done g 0).
  { unfold IA2.inflateGetHeader_m in IGH.
    match type of IGH with (if ?c1 then _ else if ?c2 then _ else _) = _ => destruct c1; [| destruct c2] end;
      inversion IGH; subst; [left| left| right]; reflexivity. }
  assert (FE : gzh_extra h' = gzh_extra g /\ gzh_name h' = gzh_name g /\ gzh_comment h' = gzh_comment g
               /\ gzh_extra_max h' = gzh_extra_max g /\ gzh_name_max h' = gzh_name_max g /\ gzh_comm_max h' = gzh_comm_max g)
    by (destruct HH as [->| ->]; repeat split; reflexivity).
  destruct FE as (EX & NM & CM & MX & NX & CX).
  exact (U m' h' EX NM CM MX NX CX FR HR').
Qed.

 
 
Lemma pin_C1 : forall t g b, In (DZ.zt_next_hid t, b) (DZ.zt_ibufs t) ->
  ~ ~ In (fst (DZ.zt_new_head t g)) (map fst (DZ.zt_ibufs (snd (DZ.zt_new_head t g)))).
Proof. intros t g b H F1. apply F1. exact (in_map fst _ _ H). Qed.

 
Lemma pin_C2 : forall t' LA HA hid g s a, In (hid, g) (DZ.zt_heads t') -> HA hid = Some s ->
  s <= a < s + Z.of_N SIZEOF_gz_header -> LR.ihdr_range a ->
  ~ (forall a, ZTF.hfp t' LA HA hid a -> ~ LR.ihdr_range a).
Proof.
  intros t' LA HA hid g s a IN Hs Ha Hi F2. apply (F2 a); [| exact Hi].
  exists g. split; [exact IN|]. exists (s, Z.of_N SIZEOF_gz_header). split; [| cbn [fst snd]; lia].
  unfold ZR.head_ranges. rewrite Hs. left. reflexivity.
Qed.
