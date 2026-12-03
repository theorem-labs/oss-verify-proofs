                                                                                                                     
                                                                                                                     
                                                         
                                                                                                                      
                                                                                                                 
                                                                                     
                                                                                                                      
                                                                                                                      
                                                                                                                    
                                                                                                               
                                                                                                                    
                                                                                                                  
                                                                                                               
                                                           
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState ZHooksD ArmSpec LibInvD RSimD CapsD OIdef KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptr := AsanCtrl.aptr.
Local Notation DS := (DState.dstate aptr DslZlib.zt DslZlib.zobj).
Local Notation HD := (handle DslZlib.zobj).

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
    LOGOK Xdrv d (ZHooksD.ZA b req :: l) -> Permutation X (D17b.ASU.MokA.MokLogicA.dblocks Xdrv d) ->
    REQOK X req /\ forall p, LOGOK Xdrv (DState.sd_blocks d ((b, (p, req)) :: DState.d_blocks d)) l.
  Proof.
    intros Xdrv d b req l X [H1 H2] HP. split.
    - apply H1. unfold D17b.ASU.MokA.MokLogicA.dblocks in HP. rewrite <- app_assoc. exact HP.
    - intros p. exact (H2 p).
  Qed.

  Lemma LZD_ok : forall Xdrv (d : DS) t l, LOGOK Xdrv d (ZHooksD.ZD t :: l) -> LOGOK Xdrv d l.
  Proof. intros Xdrv d t l H. exact H. Qed.

  Lemma LZF_ok : forall Xdrv (d : DS) b l, LOGOK Xdrv d (ZHooksD.ZF b :: l) ->
    LOGOK Xdrv (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d))) l
    /\ (ZHooksD.blk_lookup b (DState.d_blocks d) = None -> LOGOK Xdrv d l).
  Proof.
    intros Xdrv d b l H. split; [exact H|]. intros E. unfold LOGOK in *. cbn [lok] in H.
    rewrite (D17b.ASU.MokA.MokLogicA.blk_remove_none _ _ E) in H. exact H.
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

                                                                                                                         
                
  Definition okh1 (e : HD) : Prop := match h_p e with Some o => OIdef.OI_D o | None => True end.

  Record capsp (Xdrv : list (aptr * Z)) (P : list N) (d : DS) : Prop := mkCaps {
    cp_slots : Permutation (map fst (DState.d_blocks d)) (LibInvD.slots_blks (DState.d_h d) ++ P);
    cp_okh : RSimD.OKH (DState.d_h d);
    cp_sizes : Forall (fun b => 1 <= snd (snd b) <= ArmSpec.LIBREQ_MAX) (DState.d_blocks d);
    cp_ids : Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
             /\ List.NoDup (map fst (DState.d_blocks d)) /\ 0 <= DState.d_alloc_n d;
                                                                                                                  
    cp_prog : Forall (fun b => 0 <= b < 256) (DState.d_prog d);
    cp_bytes : Forall ArmSpec.hbytes_ok (DState.d_h d);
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
    capsp Xdrv P d -> (N.to_nat i < 16)%nat -> (h_kind e = 0 -> e = h_empty) -> okh1 e -> ArmSpec.hbytes_ok e ->
    Permutation (LibInvD.obj_blks (h_p e) ++ P') (LibInvD.obj_blks (h_p (slotA i d)) ++ P) ->
    capsp Xdrv P' (setA i e d).

                                                                                                           
  Definition CLR_LAW : Prop := forall Xdrv P (d : DS) i,
    capsp Xdrv P d -> capsp Xdrv (P ++ LibInvD.obj_blks (h_p (slotA i d))) (setA i h_empty d).

                                      
  Fixpoint za_ids (log : list ZHooksD.zev) : list N :=
    match log with [] => [] | ZHooksD.ZA b _ :: l => b :: za_ids l | _ :: l => za_ids l end.

                                                                                                                      
                                                                                                                     
                                                                                                   
  Definition ZLIFT_LAW : Prop := forall Xdrv P P' (d : DS) log ps t,
    capsp Xdrv P d -> length ps = D17b.ASU.MokA.MokLogicA.nZA log ->
    Forall (fun e => match e with
                     | ZHooksD.ZA b req => 1 <= req <= ArmSpec.LIBREQ_MAX /\ DState.d_alloc_n d <= Z.of_N b < t
                     | _ => True end) log ->
    List.NoDup (za_ids log) -> DState.d_alloc_n d <= t ->
    Permutation (map fst (D17b.ASU.MokA.MokLogicA.log_apply log ps (DState.d_blocks d))) (LibInvD.slots_blks (DState.d_h d) ++ P') ->
    capsp Xdrv P' (DState.sd_alloc_n (DState.sd_blocks d (D17b.ASU.MokA.MokLogicA.log_apply log ps (DState.d_blocks d))) t).

                                                                                                            
  Definition LIBROOM : Z := CapsD.LIB_CAP + RSimD.ARM_ROOM.

                                                                                                            
  Definition ROOM_LAW : Prop := forall Xdrv P (d : DS) log,
    capsp Xdrv P d ->
    Forall (fun e => match e with ZHooksD.ZA _ req => 1 <= req <= ArmSpec.LIBREQ_MAX | _ => True end) log ->
    Z.of_nat (length (DState.d_blocks d) + D17b.ASU.MokA.MokLogicA.nZA log) <= LIBROOM ->
    LOGOK Xdrv d log.

                                                                                                    
  Definition ARENA_LAW : Prop := forall Xdrv P (d : DS) X n,
    capsp Xdrv P d -> Z.of_nat (length (DState.d_blocks d)) <= LIBROOM ->
    0 <= n <= 65536 -> DState.d_live d + 16 + n <= 4194304 ->
    Permutation X (D17b.ASU.MokA.MokLogicA.dblocks Xdrv d) ->
    REQOK X (16 + n)
    /\ forall p, capsp Xdrv P (DState.sd_arena_calls
                                 (DState.sd_live (DState.sd_arena d ((p, 16 + n) :: DState.d_arena d))
                                                 (DState.d_live d + (16 + n)))
                                 (N.succ (DState.d_arena_calls d))).

                                                                                                       
  Definition REQ_ROOM : Prop := forall Xdrv P (d : DS) (Y X : list (aptr * Z)) n,
    capsp Xdrv P d -> Forall (fun b => 1 <= snd b <= ArmSpec.LIBREQ_MAX) Y ->
    Z.of_nat (length (DState.d_blocks d) + length Y) + 1 <= LIBROOM -> 1 <= n <= ArmSpec.LIBREQ_MAX ->
    (exists W, Permutation (X ++ W) (D17b.ASU.MokA.MokLogicA.dblocks Xdrv d ++ Y)) -> REQOK X n.
  Definition REQ_ARENA : Prop := forall Xdrv P (d : DS) X n,
    capsp Xdrv P d -> Z.of_nat (length (DState.d_blocks d)) <= LIBROOM ->
    0 <= n <= 65536 -> DState.d_live d + 16 + n <= 4194304 ->
    Permutation X (D17b.ASU.MokA.MokLogicA.dblocks Xdrv d) -> REQOK X (16 + n).

                                                                                                                         
                       
  Lemma capsp_blocks_len : forall Xdrv P (d : DS), capsp Xdrv P d ->
    (length (DState.d_blocks d) <= 80 + length P)%nat.
  Proof.
    intros Xdrv P d C. pose proof (Permutation_length (cp_slots _ _ _ C)) as HL.
    rewrite length_map, length_app in HL. pose proof (LibInvD.slots_blks_len (DState.d_h d)) as HS.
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
    - apply Permutation_sym. apply (Permutation_app_inv_r (LibInvD.obj_blks (h_p (nthN i d_h h_empty)))).
      pose proof (LibInvD.slots_blks_set_nthN d_h i e Hl) as HS.
      eapply Permutation_trans. { rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_comm. }
      rewrite app_assoc. eapply Permutation_trans. { apply Permutation_app_tail. exact HS. }
      rewrite <- app_assoc. eapply Permutation_trans. { apply Permutation_app_head. exact HP. }
      eapply Permutation_trans. { apply Permutation_app_head. apply Permutation_app_comm. }
      rewrite app_assoc. apply Permutation_app_tail. apply Permutation_sym. exact S.
    - unfold RSimD.OKH in *. rewrite KitFacts.set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact O| exact Ho].
    - rewrite KitFacts.set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact By| exact Hb].
    - split; [rewrite KitFacts.length_set_nthN; exact H16|].
      rewrite KitFacts.set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact Hh0| exact H0].
  Qed.

  Lemma CLR_ok : CLR_LAW.
  Proof.
    intros Xdrv P d i C. destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hi|Hi].
    - eapply SET_ok; [exact C| exact Hi| intros _; reflexivity| exact I| exact ArmSpec.hbytes_ok_empty|].
      cbn [h_p h_empty LibInvD.obj_blks app]. apply Permutation_app_comm.
    - destruct (cp_h _ _ _ C) as [H16 _]. unfold setA, slotA.
      rewrite KitFacts.set_nthN_set_nth, LibInvD.set_nth_oob by lia.
      rewrite KitFacts.nthN_nth, LibInvD.nth_oob by lia. cbn [h_p h_empty LibInvD.obj_blks]. rewrite app_nil_r.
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
    Forall Q (D17b.ASU.MokA.MokLogicA.log_apply log ps bs).
  Proof.
    intros Q log; induction log as [|[b req|t|b] l IH]; intros ps bs HB HL; cbn [D17b.ASU.MokA.MokLogicA.log_apply]; [exact HB| | |].
    - destruct ps as [|p ps]; [exact HB|]. inversion HL; subst. apply IH; [constructor; auto| assumption].
    - inversion HL; subst. apply IH; assumption.
    - inversion HL; subst. apply IH; [| assumption]. apply incl_Forall with (l1 := bs); [apply blk_remove_incl| exact HB].
  Qed.

  Lemma log_apply_nodup : forall log ps (bs : list (N * (aptr * Z))),
    List.NoDup (map fst bs) -> List.NoDup (za_ids log) -> (forall x, In x (map fst bs) -> ~ In x (za_ids log)) ->
    List.NoDup (map fst (D17b.ASU.MokA.MokLogicA.log_apply log ps bs)).
  Proof.
    intros log; induction log as [|[b req|t|b] l IH]; intros ps bs ND NZ DJ; cbn [D17b.ASU.MokA.MokLogicA.log_apply]; [exact ND| | |].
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
                                     | ZHooksD.ZA b req => 1 <= req <= ArmSpec.LIBREQ_MAX /\ DState.d_alloc_n d <= Z.of_N b < t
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
      Forall (fun b => 1 <= snd b <= ArmSpec.LIBREQ_MAX) Y ->
      (exists W, Permutation (map snd bs ++ W) (map snd (DState.d_blocks d) ++ Y)) ->
      Forall (fun e => match e with ZHooksD.ZA _ req => 1 <= req <= ArmSpec.LIBREQ_MAX | _ => True end) log ->
      Z.of_nat (length (DState.d_blocks d) + length Y + D17b.ASU.MokA.MokLogicA.nZA log) <= LIBROOM ->
      lok (Xdrv ++ DState.d_arena d) bs log.
    Proof.
      intros Xdrv P d log. induction log as [|[b req|t|b] l IH]; intros bs Y C HY [W HW] HL Hn; cbn [lok];
        [exact I| | |].
      - inversion HL as [|e l' He HL' Ee]; subst. cbn [D17b.ASU.MokA.MokLogicA.nZA] in Hn. split.
        + intros X HX. eapply (HREQ Xdrv P d Y X req C HY); [lia| exact He|].
          exists W. eapply Permutation_trans; [apply Permutation_app_tail, HX|].
          rewrite <- app_assoc. eapply Permutation_trans; [apply Permutation_app_head, HW|].
          unfold D17b.ASU.MokA.MokLogicA.dblocks. rewrite !app_assoc. reflexivity.
        + intros p. apply (IH ((b, (p, req)) :: bs) (Y ++ [(p, req)]) C).
          * apply Forall_app; split; [exact HY| constructor; [exact He| constructor]].
          * exists W. cbn [map snd]. eapply Permutation_trans; [apply perm_skip, HW|].
            rewrite app_assoc. apply Permutation_cons_append.
          * exact HL'.
          * rewrite length_app. cbn [length]. lia.
      - inversion HL; subst. cbn [D17b.ASU.MokA.MokLogicA.nZA] in Hn.
        apply (IH bs Y C HY (ex_intro _ W HW)); assumption.
      - inversion HL; subst. cbn [D17b.ASU.MokA.MokLogicA.nZA] in Hn. apply (IH (ZHooksD.blk_remove b bs) Y C HY); [| assumption| exact Hn].
        destruct (ZHooksD.blk_lookup b bs) as [pq|] eqn:E.
        + exists (pq :: W). pose proof (D17b.ASU.MokA.MokLogicA.blk_lookup_perm _ _ _ E) as Hp.
          eapply Permutation_trans; [| exact HW].
          eapply Permutation_trans; [apply Permutation_sym, Permutation_middle|].
          rewrite app_comm_cons. apply Permutation_app_tail. apply Permutation_sym. exact Hp.
        + exists W. rewrite (D17b.ASU.MokA.MokLogicA.blk_remove_none _ _ E). exact HW.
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
End MokCapsA.
