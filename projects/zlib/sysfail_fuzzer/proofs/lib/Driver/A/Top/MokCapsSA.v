(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpec LibInvD RSimD CapsD OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzCloseM GzRunS GzCloseRunNoWf GzCloseRunNoWfPf.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptr := AsanCtrl.aptr.
Local Notation DS := (DState.dstate aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Local Notation HD := (handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

Section MokCapsA.
   
  Variable REQOK : list (aptr * Z) -> Z -> Prop.

   
   
  Fixpoint lok (Xo : list (aptr * Z)) (bs : list (N * (aptr * Z))) (log : list ZHooksD.zev) : Prop :=
    match log with
    | [] => True
    | ZHooksD.ZA b req :: l => (forall X, Permutation X (Xo ++ map snd bs) -> REQOK X req)
                               /\ forall p, lok Xo ((b, (p, req)) :: bs) l
    | ZHooksD.ZD _ :: l => lok Xo bs l
    | ZHooksD.ZF b :: l => lok Xo (ZHooksD.blk_remove b bs) l
    end.
  Definition LOGOK (Xdrv : list (aptr * Z)) (d : DS) (log : list ZHooksD.zev) : Prop :=
    lok (Xdrv ++ DState.d_arena d) (DState.d_blocks d) log.

  Lemma LZA_ok : forall Xdrv (d : DS) b req l X,
    LOGOK Xdrv d (ZHooksD.ZA b req :: l) -> Permutation X (MokLogicSA.dblocks Xdrv d) ->
    REQOK X req /\ forall p, LOGOK Xdrv (DState.sd_blocks d ((b, (p, req)) :: DState.d_blocks d)) l.
  Proof.
    intros Xdrv d b req l X [H1 H2] HP. split.
    - apply H1. unfold MokLogicSA.dblocks in HP. rewrite <- app_assoc. exact HP.
    - intros p. exact (H2 p).
  Qed.

  Lemma LZD_ok : forall Xdrv (d : DS) t l, LOGOK Xdrv d (ZHooksD.ZD t :: l) -> LOGOK Xdrv d l.
  Proof. intros Xdrv d t l H. exact H. Qed.

  Lemma LZF_ok : forall Xdrv (d : DS) b l, LOGOK Xdrv d (ZHooksD.ZF b :: l) ->
    LOGOK Xdrv (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d))) l
    /\ (ZHooksD.blk_lookup b (DState.d_blocks d) = None -> LOGOK Xdrv d l).
  Proof.
    intros Xdrv d b l H. split; [exact H|]. intros E. unfold LOGOK in *. cbn [lok] in H.
    rewrite (MokLogicSA.blk_remove_none _ _ E) in H. exact H.
  Qed.

   
  Definition frees_only (log : list ZHooksD.zev) : Prop :=
    Forall (fun e => match e with ZHooksD.ZA _ _ => False | _ => True end) log.

  Lemma lok_frees : forall log Xo bs, frees_only log -> lok Xo bs log.
  Proof.
    induction log as [|[b req|t|b] l IH]; intros Xo bs HF; cbn [lok]; [exact I| | |].
    - inversion HF as [|x l' Hx _]; subst. destruct Hx.
    - inversion HF; subst. apply IH; assumption.
    - inversion HF; subst. apply IH; assumption.
  Qed.

  Lemma LOGOK_frees : forall Xdrv (d : DS) log, frees_only log -> LOGOK Xdrv d log.
  Proof. intros Xdrv d log HF. apply lok_frees, HF. Qed.

   
   
  Definition okh1 (e : HD) : Prop := match h_p e with Some o => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D o | None => True end.

  Record capsp (Xdrv : list (aptr * Z)) (P : list N) (d : DS) : Prop := mkCaps {
    cp_slots : Permutation (map fst (DState.d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (DState.d_h d) ++ P);
    cp_okh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (DState.d_h d);
    cp_sizes : Forall (fun b => 1 <= snd (snd b) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX) (DState.d_blocks d);
    cp_ids : Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
             /\ List.NoDup (map fst (DState.d_blocks d)) /\ 0 <= DState.d_alloc_n d;
     
    cp_prog : Forall (fun b => 0 <= b < 256) (DState.d_prog d);
    cp_bytes : Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok (DState.d_h d);
    cp_h : length (DState.d_h d) = 16%nat /\ Forall (fun e => h_kind e = 0 -> e = h_empty) (DState.d_h d);
    cp_arena : Forall (fun bt => 16 <= snd bt <= 16 + 65536) (DState.d_arena d)
               /\ DState.d_live d = fold_right (fun bt acc => snd bt + acc) 0 (DState.d_arena d)
               /\ DState.d_live d <= 4194304;
    cp_drv : exists b j, Xdrv = [(b, 65536 * 2 ^ Z.of_nat j)] /\ (j <= 10)%nat
  }.
  Definition CAPS (Xdrv : list (aptr * Z)) (d : DS) : Prop := capsp Xdrv [] d.

   
  Definition slotA (i : N) (d : DS) : HD := nthN i (DState.d_h d) h_empty.
  Definition setA (i : N) (e : HD) (d : DS) : DS := DState.sd_h d (set_nthN i (DState.d_h d) e).

   
   

   
  Definition CAPS_VM : Prop := forall Xdrv P (d d' : DS),
    capsp Xdrv P d -> DState.d_h d' = DState.d_h d -> DState.d_blocks d' = DState.d_blocks d ->
    DState.d_arena d' = DState.d_arena d -> DState.d_live d' = DState.d_live d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_prog d' = DState.d_prog d -> capsp Xdrv P d'.

  

  Definition SET_LAW : Prop := forall Xdrv P P' (d : DS) i (e : HD),
    capsp Xdrv P d -> (N.to_nat i < 16)%nat -> (h_kind e = 0 -> e = h_empty) -> okh1 e -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok e ->
    Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e) ++ P') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p (slotA i d)) ++ P) ->
    capsp Xdrv P' (setA i e d).

   
  Definition CLR_LAW : Prop := forall Xdrv P (d : DS) i,
    capsp Xdrv P d -> capsp Xdrv (P ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p (slotA i d))) (setA i h_empty d).

   
  Fixpoint za_ids (log : list ZHooksD.zev) : list N :=
    match log with [] => [] | ZHooksD.ZA b _ :: l => b :: za_ids l | _ :: l => za_ids l end.

  

  Definition ZLIFT_LAW : Prop := forall Xdrv P P' (d : DS) log ps t,
    capsp Xdrv P d -> length ps = MokLogicSA.nZA log ->
    Forall (fun e => match e with
                     | ZHooksD.ZA b req => 1 <= req <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX /\ DState.d_alloc_n d <= Z.of_N b < t
                     | _ => True end) log ->
    List.NoDup (za_ids log) -> DState.d_alloc_n d <= t ->
    Permutation (map fst (MokLogicSA.log_apply log ps (DState.d_blocks d))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (DState.d_h d) ++ P') ->
    capsp Xdrv P' (DState.sd_alloc_n (DState.sd_blocks d (MokLogicSA.log_apply log ps (DState.d_blocks d))) t).

   
  Definition LIBROOM : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.LIBB_SA.

   
  Definition ROOM_LAW : Prop := forall Xdrv P (d : DS) log,
    capsp Xdrv P d ->
    Forall (fun e => match e with ZHooksD.ZA _ req => 1 <= req <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX | _ => True end) log ->
    Z.of_nat (length (DState.d_blocks d) + MokLogicSA.nZA log) <= LIBROOM ->
    LOGOK Xdrv d log.

   
  Definition ARENA_LAW : Prop := forall Xdrv P (d : DS) X n,
    capsp Xdrv P d -> Z.of_nat (length (DState.d_blocks d)) <= LIBROOM ->
    0 <= n <= 65536 -> DState.d_live d + 16 + n <= 4194304 ->
    Permutation X (MokLogicSA.dblocks Xdrv d) ->
    REQOK X (16 + n)
    /\ forall p, capsp Xdrv P (DState.sd_arena_calls
                                 (DState.sd_live (DState.sd_arena d ((p, 16 + n) :: DState.d_arena d))
                                                 (DState.d_live d + (16 + n)))
                                 (N.succ (DState.d_arena_calls d))).

   
  Definition REQ_ROOM : Prop := forall Xdrv P (d : DS) (Y X : list (aptr * Z)) n,
    capsp Xdrv P d -> Forall (fun b => 1 <= snd b <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX) Y ->
    Z.of_nat (length (DState.d_blocks d) + length Y) + 1 <= LIBROOM -> 1 <= n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX ->
    (exists W, Permutation (X ++ W) (MokLogicSA.dblocks Xdrv d ++ Y)) -> REQOK X n.
  Definition REQ_ARENA : Prop := forall Xdrv P (d : DS) X n,
    capsp Xdrv P d -> Z.of_nat (length (DState.d_blocks d)) <= LIBROOM ->
    0 <= n <= 65536 -> DState.d_live d + 16 + n <= 4194304 ->
    Permutation X (MokLogicSA.dblocks Xdrv d) -> REQOK X (16 + n).

   
   
  Lemma capsp_blocks_len : forall Xdrv P (d : DS), capsp Xdrv P d ->
    (length (DState.d_blocks d) <= 160 + length P)%nat.
  Proof.
    intros Xdrv P d C. pose proof (Permutation_length (cp_slots _ _ _ C)) as HL.
    rewrite length_map, length_app in HL. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks_len (DState.d_h d)) as HS.
    destruct (cp_h _ _ _ C) as [H16 _]. rewrite H16 in HS. lia.
  Qed.

  Lemma capsp_perm : forall Xdrv P P' (d : DS), capsp Xdrv P d -> Permutation P P' -> capsp Xdrv P' d.
  Proof.
    intros Xdrv P P' d C HP. destruct C as [S O Sz I Pg By H A D]. constructor; try assumption.
    etransitivity; [exact S|]. apply Permutation_app_head, HP.
  Qed.

   
   
  Lemma CAPS_VM_ok : CAPS_VM.
  Proof.
    intros Xdrv P d d' C Eh Eb Ea El En Ep. destruct C as [S O Sz [I1 [I2 I3]] Pg By H A D]. constructor.
    - rewrite Eb, Eh. exact S.
    - rewrite Eh. exact O.
    - rewrite Eb. exact Sz.
    - rewrite Eb. split; [| split; [exact I2| lia]]. eapply Forall_impl; [| exact I1]. cbn. intros x Hx. lia.
    - rewrite Ep. exact Pg.
    - rewrite Eh. exact By.
    - rewrite Eh. exact H.
    - rewrite Ea, El. exact A.
    - exact D.
  Qed.

  Lemma SET_ok : SET_LAW.
  Proof.
    intros Xdrv P P' d i e C Hi H0 Ho Hb HP. destruct C as [S O Sz I Pg By [H16 Hh0] A D]. unfold setA, slotA in *.
    assert (Hl : (N.to_nat i < length (DState.d_h d))%nat) by lia.
    destruct d. cbn [DState.d_h DState.d_blocks DState.d_arena DState.d_live DState.d_alloc_n DState.sd_h] in *.
    constructor; cbn [DState.d_h DState.d_blocks DState.d_arena DState.d_live DState.d_alloc_n DState.sd_h];
      try assumption.
    - apply Permutation_sym. apply (Permutation_app_inv_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p (nthN i d_h h_empty)))).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks_set_nthN d_h i e Hl) as HS.
      eapply Permutation_trans. { rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_comm. }
      rewrite app_assoc. eapply Permutation_trans. { apply Permutation_app_tail. exact HS. }
      rewrite <- app_assoc. eapply Permutation_trans. { apply Permutation_app_head. exact HP. }
      eapply Permutation_trans. { apply Permutation_app_head. apply Permutation_app_comm. }
      rewrite app_assoc. apply Permutation_app_tail. apply Permutation_sym. exact S.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH in *. rewrite KitFacts.set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact O| exact Ho].
    - rewrite KitFacts.set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact By| exact Hb].
    - split; [rewrite KitFacts.length_set_nthN; exact H16|].
      rewrite KitFacts.set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact Hh0| exact H0].
  Qed.

  Lemma CLR_ok : CLR_LAW.
  Proof.
    intros Xdrv P d i C. destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hi|Hi].
    - eapply SET_ok; [exact C| exact Hi| intros _; reflexivity| exact I| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok_empty|].
      cbn [h_p h_empty OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks app]. apply Permutation_app_comm.
    - destruct (cp_h _ _ _ C) as [H16 _]. unfold setA, slotA.
      rewrite KitFacts.set_nthN_set_nth, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.set_nth_oob by lia.
      rewrite KitFacts.nthN_nth, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nth_oob by lia. cbn [h_p h_empty OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks]. rewrite app_nil_r.
      replace (DState.sd_h d (DState.d_h d)) with d by (destruct d; reflexivity). exact C.
  Qed.

   
  Lemma blk_remove_incl : forall b (bs : list (N * (aptr * Z))), incl (ZHooksD.blk_remove b bs) bs.
  Proof.
    intros b bs; induction bs as [|[b' pq] bs IH]; cbn; [intros x []|].
    destruct (b' =? b)%N; [intros x Hx; right; exact Hx|].
    intros x [<-|Hx]; [left; reflexivity| right; exact (IH x Hx)].
  Qed.

  Lemma blk_remove_nodup : forall b (bs : list (N * (aptr * Z))),
    List.NoDup (map fst bs) -> List.NoDup (map fst (ZHooksD.blk_remove b bs)).
  Proof.
    intros b bs; induction bs as [|[b' pq] bs IH]; cbn; intros ND; [exact ND|].
    inversion ND as [|x l Hn ND' Ex]; subst. destruct (b' =? b)%N; [exact ND'|].
    cbn. constructor; [| exact (IH ND')]. intros Hin. apply Hn.
    apply in_map_iff in Hin as (y & Ey & Hy). apply in_map_iff. exists y. split; [exact Ey| exact (blk_remove_incl _ _ _ Hy)].
  Qed.

  Lemma log_apply_forall : forall (Q : N * (aptr * Z) -> Prop) log ps bs,
    Forall Q bs ->
    Forall (fun e => match e with ZHooksD.ZA b req => forall p, Q (b, (p, req)) | _ => True end) log ->
    Forall Q (MokLogicSA.log_apply log ps bs).
  Proof.
    intros Q log; induction log as [|[b req|t|b] l IH]; intros ps bs HB HL; cbn [MokLogicSA.log_apply]; [exact HB| | |].
    - destruct ps as [|p ps]; [exact HB|]. inversion HL; subst. apply IH; [constructor; auto| assumption].
    - inversion HL; subst. apply IH; assumption.
    - inversion HL; subst. apply IH; [| assumption]. apply incl_Forall with (l1 := bs); [apply blk_remove_incl| exact HB].
  Qed.

  Lemma log_apply_nodup : forall log ps (bs : list (N * (aptr * Z))),
    List.NoDup (map fst bs) -> List.NoDup (za_ids log) -> (forall x, In x (map fst bs) -> ~ In x (za_ids log)) ->
    List.NoDup (map fst (MokLogicSA.log_apply log ps bs)).
  Proof.
    intros log; induction log as [|[b req|t|b] l IH]; intros ps bs ND NZ DJ; cbn [MokLogicSA.log_apply]; [exact ND| | |].
    - destruct ps as [|p ps]; [exact ND|]. cbn [za_ids] in NZ, DJ. inversion NZ as [|x l' Hb NZ' Ex]; subst.
      apply IH; [| exact NZ'|].
      + cbn [map fst]. constructor; [| exact ND]. intros Hin. exact (DJ b Hin (or_introl eq_refl)).
      + intros x [Ex|Hx]; [cbn in Ex; subst x; exact Hb|]. intros Hl. exact (DJ x Hx (or_intror Hl)).
    - apply IH; assumption.
    - apply IH; [apply blk_remove_nodup; exact ND| exact NZ|]. intros x Hx. apply DJ.
      apply in_map_iff in Hx as (y & Ey & Hy). apply in_map_iff. exists y. split; [exact Ey| exact (blk_remove_incl _ _ _ Hy)].
  Qed.

  Lemma ZLIFT_ok : ZLIFT_LAW.
  Proof.
    intros Xdrv P P' d log ps t C Hps HL NZ Ht HP. destruct C as [S O Sz [I1 [I2 I3]] Pg By H A D]. constructor;
      cbn [DState.d_h DState.d_blocks DState.d_arena DState.d_live DState.d_alloc_n DState.sd_blocks DState.sd_alloc_n];
      try assumption.
    -  
      apply log_apply_forall; [exact Sz|]. eapply Forall_impl; [| exact HL]. intros [b req|tt|b]; cbn; auto.
      intros [Hr _] p. exact Hr.
    - split; [| split; [| lia]].
      + apply log_apply_forall; [eapply Forall_impl; [| exact I1]; cbn; intros x Hx; lia|].
        eapply Forall_impl; [| exact HL]. intros [b req|tt|b]; cbn; auto. intros [_ Hb] p. lia.
      + apply log_apply_nodup; [exact I2| exact NZ|]. intros x Hx Hz.
        apply in_map_iff in Hx as (y & <- & Hy). pose proof (proj1 (Forall_forall _ _) I1 y Hy) as Hlt. cbv beta in Hlt.
        assert (Hge : forall l, Forall (fun e => match e with
                                     | ZHooksD.ZA b req => 1 <= req <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX /\ DState.d_alloc_n d <= Z.of_N b < t
                                     | _ => True end) l -> In (fst y) (za_ids l) -> DState.d_alloc_n d <= Z.of_N (fst y)).
        { induction l as [|[b req|tt|b] l IHl]; intros Hf Hi; cbn [za_ids] in Hi; [destruct Hi| | |];
            inversion Hf as [|e l' He Hf' Ee]; subst.
          - destruct Hi as [Eb|Hi]; [subst b; cbn in He; lia| exact (IHl Hf' Hi)].
          - exact (IHl Hf' Hi).
          - exact (IHl Hf' Hi). }
        pose proof (Hge log HL Hz). lia.
  Qed.

   
  Section Room.
    Hypothesis HREQ : REQ_ROOM.

    Lemma lok_room : forall Xdrv P (d : DS) log bs (Y : list (aptr * Z)),
      capsp Xdrv P d ->
      Forall (fun b => 1 <= snd b <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX) Y ->
      (exists W, Permutation (map snd bs ++ W) (map snd (DState.d_blocks d) ++ Y)) ->
      Forall (fun e => match e with ZHooksD.ZA _ req => 1 <= req <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX | _ => True end) log ->
      Z.of_nat (length (DState.d_blocks d) + length Y + MokLogicSA.nZA log) <= LIBROOM ->
      lok (Xdrv ++ DState.d_arena d) bs log.
    Proof.
      intros Xdrv P d log. induction log as [|[b req|t|b] l IH]; intros bs Y C HY [W HW] HL Hn; cbn [lok];
        [exact I| | |].
      - inversion HL as [|e l' He HL' Ee]; subst. cbn [MokLogicSA.nZA] in Hn. split.
        + intros X HX. eapply (HREQ Xdrv P d Y X req C HY); [lia| exact He|].
          exists W. eapply Permutation_trans; [apply Permutation_app_tail, HX|].
          rewrite <- app_assoc. eapply Permutation_trans; [apply Permutation_app_head, HW|].
          unfold MokLogicSA.dblocks. rewrite !app_assoc. reflexivity.
        + intros p. apply (IH ((b, (p, req)) :: bs) (Y ++ [(p, req)]) C).
          * apply Forall_app; split; [exact HY| constructor; [exact He| constructor]].
          * exists W. cbn [map snd]. eapply Permutation_trans; [apply perm_skip, HW|].
            rewrite app_assoc. apply Permutation_cons_append.
          * exact HL'.
          * rewrite length_app. cbn [length]. lia.
      - inversion HL; subst. cbn [MokLogicSA.nZA] in Hn.
        apply (IH bs Y C HY (ex_intro _ W HW)); assumption.
      - inversion HL; subst. cbn [MokLogicSA.nZA] in Hn. apply (IH (ZHooksD.blk_remove b bs) Y C HY); [| assumption| exact Hn].
        destruct (ZHooksD.blk_lookup b bs) as [pq|] eqn:E.
        + exists (pq :: W). pose proof (MokLogicSA.blk_lookup_perm _ _ _ E) as Hp.
          eapply Permutation_trans; [| exact HW].
          eapply Permutation_trans; [apply Permutation_sym, Permutation_middle|].
          rewrite app_comm_cons. apply Permutation_app_tail. apply Permutation_sym. exact Hp.
        + exists W. rewrite (MokLogicSA.blk_remove_none _ _ E). exact HW.
    Qed.

    Lemma ROOM_ok : ROOM_LAW.
    Proof.
      intros Xdrv P d log C HL Hn. unfold LOGOK.
      apply (lok_room Xdrv P d log (DState.d_blocks d) [] C); [constructor| exists []; reflexivity| exact HL|].
      cbn [length]. lia.
    Qed.
  End Room.

   
  Section Arena.
    Hypothesis HREQ : REQ_ARENA.

    Lemma ARENA_ok : ARENA_LAW.
    Proof.
      intros Xdrv P d X n C Hb Hn Hl HX. split; [exact (HREQ Xdrv P d X n C Hb Hn Hl HX)|].
      intros p. destruct C as [S O Sz I Pg By H [A1 [A2 A3]] D]. destruct d.
      cbn [DState.d_h DState.d_blocks DState.d_arena DState.d_live DState.d_alloc_n DState.d_arena_calls] in *.
      constructor; cbn [DState.d_h DState.d_blocks DState.d_arena DState.d_live DState.d_alloc_n
                        DState.sd_arena DState.sd_live DState.sd_arena_calls]; try assumption.
      split; [constructor; [cbn [snd]; lia| exact A1]|].
      split; [cbn [fold_right snd]; rewrite A2; lia| lia].
    Qed.
  End Arena.

   
   

   
  Lemma kgz_za_range : forall (Q : N -> Prop) es x,
    Forall (fun e => match e with ZHooksD.ZA b _ => Q b | _ => True end) es -> In x (za_ids es) -> Q x.
  Proof.
    intros Q es; induction es as [|[b r|u|b] es IH]; intros x HF Hx; cbn [za_ids] in Hx; [destruct Hx| | |];
      inversion HF as [|e l He HF' Ee]; subst.
    - destruct Hx as [<-|Hx]; [exact He| exact (IH x HF' Hx)].
    - exact (IH x HF' Hx).
    - exact (IH x HF' Hx).
  Qed.

  Lemma kgz_m32 : forall t, 0 <= t -> t + 1 < 2 ^ 32 -> DslBytes.m32 (t + 1) = t + 1.
  Proof.
    intros t H0 H1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t H0 ltac:(lia)) as E.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E. rewrite E. lia.
  Qed.

  Lemma kgz_events : forall es t own granted,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_events_ok t own granted es ->
    0 <= t -> t + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick es) < 2 ^ 32 ->
    Forall (fun e => match e with
                     | ZHooksD.ZA b _ => t <= Z.of_N b < t + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick es)
                     | _ => True end) es
    /\ List.NoDup (za_ids es).
  Proof.
    induction es as [|[b r|u|b] es IH]; intros t own granted EV H0 H1;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_events_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick za_ids] in EV, H1 |- *.
    - split; constructor.
    - destruct EV as [Eb EV]. rewrite (kgz_m32 t H0 ltac:(lia)) in EV.
      destruct (IH (t + 1) own (b :: granted) EV ltac:(lia) ltac:(lia)) as [HF ND]. split.
      + constructor.
        * cbv beta iota. subst b. rewrite Z2N.id by exact H0. lia.
        * eapply Forall_impl; [| exact HF]. intros [b' r'|u'|b'] Hb; cbv beta iota in Hb |- *; [lia| exact I| exact I].
      + constructor; [| exact ND]. intros Hin.
        pose proof (kgz_za_range _ es b HF Hin) as Hr. cbv beta in Hr. subst b. rewrite Z2N.id in Hr by exact H0. lia.
    - destruct EV as [Eu EV]. rewrite (kgz_m32 t H0 ltac:(lia)) in EV.
      destruct (IH (t + 1) own granted EV ltac:(lia) ltac:(lia)) as [HF ND]. split; [| exact ND].
      constructor; [exact I|]. eapply Forall_impl; [| exact HF]. intros [b' r'|u'|b'] Hb; cbv beta iota in Hb |- *; [lia| exact I| exact I].
    - destruct EV as [_ EV]. destruct (IH t own granted EV H0 H1) as [HF ND]. split; [| exact ND]. constructor; [exact I| exact HF].
  Qed.

   
  Lemma kgz_rem1_fst : forall b (bs : list (N * (aptr * Z))),
    map fst (ZHooksD.blk_remove b bs) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1 b (map fst bs).
  Proof.
    intros b bs; induction bs as [|[b' pq] bs IH]; [reflexivity|].
    cbn [ZHooksD.blk_remove map fst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1].
    destruct (b' =? b)%N; [reflexivity| cbn [map fst]; rewrite IH; reflexivity].
  Qed.

  Lemma kgz_rem1_in : forall b (l : list N), In b l -> Permutation l (b :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1 b l).
  Proof.
    intros b l; induction l as [|x l IH]; intros H; [destruct H|].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1]. destruct (N.eqb x b) eqn:E.
    - apply N.eqb_eq in E. subst x. reflexivity.
    - apply N.eqb_neq in E. destruct H as [Ex|H]; [exfalso; exact (E Ex)|].
      eapply Permutation_trans; [apply perm_skip, IH, H|]. apply perm_swap.
  Qed.

  Lemma kgz_rem1_out : forall b (l : list N), ~ In b l -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1 b l = l.
  Proof.
    intros b l; induction l as [|x l IH]; intros H; [reflexivity|].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1]. destruct (N.eqb x b) eqn:E.
    - apply N.eqb_eq in E. subst x. exfalso. apply H. left. reflexivity.
    - f_equal. apply IH. intros Hb. apply H. right. exact Hb.
  Qed.

  Lemma kgz_rem1_perm : forall b (l l' : list N), Permutation l l' ->
    Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1 b l) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1 b l').
  Proof.
    intros b l l' HP. destruct (in_dec N.eq_dec b l) as [Hin|Hout].
    - pose proof (Permutation_in _ HP Hin) as Hin'. apply Permutation_cons_inv with (a := b).
      eapply Permutation_trans; [apply Permutation_sym, kgz_rem1_in, Hin|].
      eapply Permutation_trans; [exact HP|]. apply kgz_rem1_in, Hin'.
    - assert (Hout' : ~ In b l') by (intros H; apply Hout; exact (Permutation_in _ (Permutation_sym HP) H)).
      rewrite (kgz_rem1_out _ _ Hout), (kgz_rem1_out _ _ Hout'). exact HP.
  Qed.

  Lemma kgz_rem1_app : forall b (Sl L : list N), ~ In b Sl ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1 b (Sl ++ L) = Sl ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1 b L.
  Proof.
    intros b Sl L; induction Sl as [|x Sl IH]; intros H; [reflexivity|].
    cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1]. destruct (N.eqb x b) eqn:E.
    - apply N.eqb_eq in E. subst x. exfalso. apply H. left. reflexivity.
    - f_equal. apply IH. intros Hb. apply H. right. exact Hb.
  Qed.

  Lemma kgz_kept_za : forall live b r es, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_kept live (ZHooksD.ZA b r :: es)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_kept (live ++ [b]) es.
  Proof. reflexivity. Qed.
  Lemma kgz_kept_zd : forall live u es, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_kept live (ZHooksD.ZD u :: es)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_kept live es.
  Proof. reflexivity. Qed.
  Lemma kgz_kept_zf : forall live b es, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_kept live (ZHooksD.ZF b :: es)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_kept (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_rem1 b live) es.
  Proof. reflexivity. Qed.

  Lemma kgz_replay : forall es t own granted ps (bs : list (N * (aptr * Z))) (Sl live : list N),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_events_ok t own granted es ->
    0 <= t -> t + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick es) < 2 ^ 32 ->
    (MokLogicSA.nZA es <= length ps)%nat ->
    Permutation (map fst bs) (Sl ++ live) ->
    (forall x, In x Sl -> Z.of_N x < t) ->
    (forall x, In x own \/ In x granted -> ~ In x Sl) ->
    Permutation (map fst (MokLogicSA.log_apply es ps bs)) (Sl ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_kept live es).
  Proof.
    induction es as [|[b r|u|b] es IH]; intros t own granted ps bs Sl live EV H0 H1 Hps HP HS HD;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_events_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick MokLogicSA.nZA] in EV, H1, Hps.
    - exact HP.
    - destruct ps as [|p ps]; [cbn [length] in Hps; lia|]. destruct EV as [Eb EV]. rewrite (kgz_m32 t H0 ltac:(lia)) in EV.
      cbn [MokLogicSA.log_apply]. rewrite kgz_kept_za.
      apply (IH (t + 1) own (b :: granted)); [exact EV| lia| lia| cbn [length] in Hps; lia| | |].
      + cbn [map fst]. eapply Permutation_trans; [apply perm_skip, HP|]. rewrite app_assoc. apply Permutation_cons_append.
      + intros x Hx. pose proof (HS x Hx). lia.
      + intros x [Ho|[Ex|Hg]] Hx.
        * exact (HD x (or_introl Ho) Hx).
        * subst x. pose proof (HS b Hx) as Hlt. subst b. rewrite Z2N.id in Hlt by exact H0. lia.
        * exact (HD x (or_intror Hg) Hx).
    - destruct EV as [Eu EV]. rewrite (kgz_m32 t H0 ltac:(lia)) in EV.
      cbn [MokLogicSA.log_apply]. rewrite kgz_kept_zd.
      apply (IH (t + 1) own granted); [exact EV| lia| lia| exact Hps| exact HP| | exact HD].
      intros x Hx. pose proof (HS x Hx). lia.
    - destruct EV as [Hb EV]. cbn [MokLogicSA.log_apply]. rewrite kgz_kept_zf.
      apply (IH t own granted); [exact EV| exact H0| exact H1| exact Hps| | exact HS| exact HD].
      rewrite kgz_rem1_fst, <- (kgz_rem1_app b Sl live (HD b Hb)). apply kgz_rem1_perm, HP.
  Qed.

  Lemma kgz_nZA_ntick : forall es, (MokLogicSA.nZA es <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick es)%nat.
  Proof. induction es as [|[b r|u|b] es IH]; cbn [MokLogicSA.nZA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick]; lia. Qed.

  Lemma kgz_ntick_rev : forall es,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick (rev es) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick es.
  Proof.
    assert (A : forall l1 l2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick (l1 ++ l2)
                              = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick l1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick l2)%nat).
    { induction l1 as [|[b r|u|b] l1 IH]; intros l2; cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick];
        [reflexivity| rewrite IH; lia| rewrite IH; lia| apply IH]. }
    induction es as [|e es IH]; [reflexivity|]. cbn [rev]. rewrite A, IH.
    destruct e; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick]; lia.
  Qed.

  Lemma kgz_nodup_disj : forall (l1 l2 : list N) x, List.NoDup (l1 ++ l2) -> In x l2 -> ~ In x l1.
  Proof.
    induction l1 as [|y l1 IH]; intros l2 x ND H2 H1; [destruct H1|].
    inversion ND as [|z l Hn ND' Ez]; subst.
    destruct H1 as [Ey|H1]; [subst y; apply Hn; apply in_or_app; right; exact H2| exact (IH l2 x ND' H2 H1)].
  Qed.

   
  Lemma kgz_capsp_t : forall Xdrv P (d : DS) t x, capsp Xdrv P (DState.sd_alloc_n d t) ->
    capsp Xdrv P (DState.sd_alloc_n (DState.sd_t d x) t).
  Proof. intros Xdrv P d t x C. destruct d. destruct C as [S0 O Sz I Pg By H A D]. constructor; assumption. Qed.

  

  Definition KILLGZ_LAW : Prop := forall Xdrv (d : DS) i g a gh,
    CAPS Xdrv d -> 0 <= DState.d_alloc_n d -> DState.d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK < 2 ^ 31 ->
    h_p (nthN i (DState.d_h d) h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.gzclose_m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0) g
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d))
      = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh) ->
    LOGOK Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)
      (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh))
    /\ forall ps, length ps = MokLogicSA.nZA (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ->
         CAPS Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.zliftS_post
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)
                      (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ps gh).

  

  Definition KILLGZ_LAW_P : Prop := forall Xdrv (P : list N) (d : DS) i g a gh,
    capsp Xdrv P d -> (length P <= 10)%nat ->
    0 <= DState.d_alloc_n d -> DState.d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK < 2 ^ 31 ->
    h_p (nthN i (DState.d_h d) h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.gzclose_m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0) g
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d))
      = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh) ->
    LOGOK Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)
      (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh))
    /\ forall ps, length ps = MokLogicSA.nZA (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ->
         capsp Xdrv P (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.zliftS_post
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)
                         (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ps gh).

   
  Section KillGz.
    Hypothesis HREQ : REQ_ROOM.

    Lemma KILLGZ_P : KILLGZ_LAW_P.
    Proof.
      intros Xdrv P d i g a gh C HP10 H0 HNW Ep E1.
      assert (K15 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S = 15) by reflexivity.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.okh_gzclose_ok (DState.d_h d) i g (cp_okh _ _ _ C) Ep) as OK.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf g OK
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)) eq_refl)
        as (a2 & gh2 & E2 & _ & _ & EV & TK & NT & RQ & _ & KP).
      cbv beta in E2, KP. rewrite E1 in E2. injection E2 as <- <-.
      assert (Et0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_tick
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d))
                    = DState.d_alloc_n d) by reflexivity.
      rewrite Et0 in EV, TK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in NT.
      rewrite <- (kgz_ntick_rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) in NT, TK.
      apply Forall_rev in RQ.
      set (es := rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) in *.
      assert (TK' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_tick gh
                    = DState.d_alloc_n d + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick es)).
      { rewrite TK. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; lia. }
      destruct (kgz_events es (DState.d_alloc_n d) _ _ EV H0 ltac:(lia)) as [HG NZ].
       
      pose proof (CLR_ok Xdrv P d i C) as C1. unfold slotA in C1. rewrite Ep in C1.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks] in C1.
      change (setA i h_empty d) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d) in C1.
      split.
      -  
        apply (ROOM_ok HREQ Xdrv (P ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) _ es C1).
        + eapply Forall_impl; [| exact RQ]. intros [b r|u|b] Hr; [| exact I| exact I].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT in Hr. cbv beta iota in Hr |- *.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX in Hr.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX. lia.
        + pose proof (capsp_blocks_len Xdrv P d C) as HB. pose proof (kgz_nZA_ntick es) as HZ.
          change (DState.d_blocks (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)) with (DState.d_blocks d).
          unfold LIBROOM. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.LIBB_SA_val. lia.
      -  
        intros ps Hlen.
        assert (HPm : Permutation (map fst (DState.d_blocks (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)))
                        ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks
                            (DState.d_h (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)) ++ P)
                         ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g)).
        { rewrite <- app_assoc. exact (cp_slots _ _ _ C1). }
        assert (HSlt : forall x, In x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks
                                         (DState.d_h (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)) ++ P)
                                 -> Z.of_N x < DState.d_alloc_n d).
        { intros x Hx. destruct (cp_ids _ _ _ C1) as [I1 _].
          assert (Hm : In x (map fst (DState.d_blocks (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)))).
          { apply (Permutation_in _ (Permutation_sym HPm)). apply in_or_app. left. exact Hx. }
          apply in_map_iff in Hm as (y & <- & Hy). exact (proj1 (Forall_forall _ _) I1 y Hy). }
        assert (HDj : forall x, In x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) \/ In x [] ->
                        ~ In x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks
                                  (DState.d_h (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)) ++ P)).
        { intros x [Hx|[]]. destruct (cp_ids _ _ _ C1) as [_ [ND _]].
          exact (kgz_nodup_disj _ _ x (Permutation_NoDup HPm ND) Hx). }
        pose proof (kgz_replay es (DState.d_alloc_n d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) [] ps
                      (DState.d_blocks (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d))
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks
                         (DState.d_h (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)) ++ P)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g)
                      EV H0 ltac:(lia) ltac:(lia) HPm HSlt HDj) as HP.
        rewrite KP, app_nil_r in HP.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.zliftS_post. apply kgz_capsp_t.
        apply (ZLIFT_ok Xdrv (P ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) P _ es ps
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_tick gh) C1 Hlen).
        + rewrite Forall_forall in RQ, HG |- *. intros [b r|u|b] Hin; [| exact I| exact I].
          specialize (RQ _ Hin). specialize (HG _ Hin).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT in RQ. cbv beta iota in RQ, HG |- *.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX in RQ.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX.
          change (DState.d_alloc_n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)) with (DState.d_alloc_n d).
          rewrite TK'. lia.
        + exact NZ.
        + change (DState.d_alloc_n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr i d)) with (DState.d_alloc_n d).
          rewrite TK'. lia.
        + exact HP.
    Qed.

     
    Lemma KILLGZ_CAPS : KILLGZ_LAW.
    Proof.
      intros Xdrv d i g a gh C H0 HNW Ep E1.
      exact (KILLGZ_P Xdrv [] d i g a gh C ltac:(cbn [length]; lia) H0 HNW Ep E1).
    Qed.
  End KillGz.
End MokCapsA.
