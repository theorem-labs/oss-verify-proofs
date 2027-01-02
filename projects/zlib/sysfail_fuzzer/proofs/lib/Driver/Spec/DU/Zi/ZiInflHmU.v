(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inflate InflateIeqApi InflateHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHmBridge HarnessFacts InflatePHead InflateIeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZInfKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateArms.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.

 
Lemma uwbody_ret : forall {St : Type} src e c s (st : St),
  exists so, UWbody src e c s st = Prog.MRet (so, st).
Proof.
  intros St src e c s st. unfold UWbody. cbv zeta.
  destruct (is_wsize s <=? c); [eexists; reflexivity|].
  destruct (negb _); eexists; reflexivity.
Qed.

 
Lemma inf_leave_p_none : forall ans a flush w, snd (HarnessFacts.inf_leave_p ans flush w) = None ->
  HarnessFacts.inf_leave_p a flush w = HarnessFacts.inf_leave_p ans flush w.
Proof.
  intros ans a flush w H. unfold HarnessFacts.inf_leave_p in *. cbv zeta in *.
  destruct (HarnessFacts.leave_need _ _ _ _); [| reflexivity].
  destruct (is_window_blk (w_s (RESTORE w))); [reflexivity| cbn in H; discriminate H].
Qed.

Lemma inflate_p_none : forall iv ans a s zc flush, snd (HarnessFacts.inflate_p iv ans s zc flush) = None ->
  HarnessFacts.inflate_p iv a s zc flush = HarnessFacts.inflate_p iv ans s zc flush.
Proof.
  intros iv ans a s zc flush H. destruct (inflateStateCheck s) eqn:Hc.
  { unfold HarnessFacts.inflate_p. rewrite Hc. reflexivity. }
  rewrite (InflateHmBridge.inflate_p_went iv ans s zc flush Hc) in H |- *.
  rewrite (InflateHmBridge.inflate_p_went iv a s zc flush Hc).
  revert H. destruct (inf_loop iv flush (InflateHmBridge.went s zc)) as [stop w].
  destruct stop as [|rc]; cbv beta iota; intros H; [exact (inf_leave_p_none ans a flush w H)| reflexivity].
Qed.



Lemma zihm_uw_noalloc : forall {St A : Type} (hooks : zhooks St) (b : bool) s src e copy
    (K : option inflate_state -> SM St A) (g : St),
  (b = false \/ is_window_blk s <> None) ->
  (forall so, exists x, K so g = Prog.MRet (x, g)) ->
  exists x, sbind (if b then updatewindow hooks s src e copy else sret (Some s)) K g = Prog.MRet (x, g).
Proof.
  intros St A hooks b s src e copy K g H HK. destruct b.
  - destruct H as [H|H]; [discriminate H|].
    rewrite updatewindow_eq. unfold UWalloc.
    destruct (is_window_blk s) as [bw|] eqn:EW; [| exfalso; apply H; first [reflexivity | exact EW]].
    unfold ZIface.sbind, ZIface.sret, UWK. cbn [Prog.mbind fst snd].
    match goal with |- context [UWbody ?a ?b ?c ?d ?st] => destruct (uwbody_ret a b c d st) as [so Eso]; rewrite Eso end.
    cbn [Prog.mbind fst snd]. exact (HK so).
  - unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind fst snd]. exact (HK (Some s)).
Qed.

 
Lemma zihm_restore_r : forall w, w_r (RESTORE w) = w_r w.
Proof. intros w. reflexivity. Qed.



Lemma zihm_leave_eq : forall {St} (hooks : zhooks St) flush w,
  inf_leave_h hooks flush w =
  sbind (if InflateHmBridge.lv_need flush w
         then updatewindow hooks (fst (InflateHmBridge.lv_pre w)) (ic_outbuf (snd (InflateHmBridge.lv_pre w)))
                (ic_next_out (snd (InflateHmBridge.lv_pre w))) (InflateHmBridge.lv_out w)
         else sret (Some (fst (InflateHmBridge.lv_pre w))))
    (fun so => match so with
               | None => sret (iset_mode (fst (InflateHmBridge.lv_pre w)) MEM,
                               zret_of_icall (snd (InflateHmBridge.lv_pre w)) Z_MEM_ERROR)
               | Some s => sret (s, zret_of_icall (snd (InflateHmBridge.lv_pre w)) (InflateHmBridge.lv_ret flush w))
               end).
Proof.
  intros St hooks flush w.
  unfold InflateHmBridge.lv_need, InflateHmBridge.lv_ret, InflateHmBridge.lv_out, InflateHmBridge.lv_in,
    InflateHmBridge.lv_pre.
  unfold inf_leave_h. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd].
  all: rewrite !zihm_restore_r; reflexivity.
Qed.

Section Run.
  Variables (req garb : Z -> Z -> Z).

   
  Lemma hm_leave_noalloc : forall flush w (g : zghost),
    (InflateHmBridge.lv_need flush w = false \/ is_window_blk (fst (InflateHmBridge.lv_pre w)) <> None) ->
    exists x, inf_leave_h (hooksD req garb) flush w g = Prog.MRet (x, g).
  Proof.
    

    intros flush w g H. rewrite zihm_leave_eq.
    eapply zihm_uw_noalloc; [exact H | intros so; destruct so; eexists; reflexivity].
  Qed.

   
  Lemma ask_none : forall ans flush w,
    snd (HarnessFacts.inf_leave_p ans flush w) = None ->
    HarnessFacts.leave_need flush (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)) = false
    \/ is_window_blk (w_s (RESTORE w)) <> None.
  Proof.
    intros ans flush w H. unfold HarnessFacts.inf_leave_p in H. cbv zeta in H.
    destruct (HarnessFacts.leave_need _ _ _ _); [right| left; reflexivity].
    destruct (is_window_blk (w_s (RESTORE w))) as [bw|]; [discriminate| cbn in H; discriminate H].
  Qed.

  

  Lemma hm_noask : forall iv s zc flush hd (g : zghost) ans,
    InflateHmBridge.RG (snd (inf_loop iv flush (InflateHmBridge.went s zc))) ->
    snd (HarnessFacts.inflate_p iv ans s zc flush) = None ->
    exists x, inflate_hm iv (hooksD req garb) s zc flush hd g = Prog.MRet (x, g).
  Proof.
    intros iv s zc flush hd g ans G Hask.
    destruct (inflateStateCheck s) eqn:Hc.
    { unfold inflate_hm. rewrite Hc. unfold ZIface.sret. eexists; reflexivity. }
    rewrite (InflateHmBridge.inflate_hm_went iv (hooksD req garb) s zc flush hd Hc).
    pose proof (InflateHmBridge.hsim_loop iv flush (InflateHmBridge.went s zc) (InflateHmBridge.went s zc) hd
                  (InflateHmBridge.srel_refl _)) as LR.
    rewrite (InflateHmBridge.inflate_p_went iv ans s zc flush Hc) in Hask.
    revert G Hask LR.
    destruct (inf_loop_h iv flush (InflateHmBridge.went s zc, hd)) as [stop1 [wh hd1]].
    destruct (inf_loop iv flush (InflateHmBridge.went s zc)) as [stop2 wp].
    intros G Hask [Est S]. cbn [fst snd] in Est, S, G. subst stop2. cbv beta iota in Hask |- *.
    destruct stop1 as [|rc]; [| unfold ZIface.sret; eexists; reflexivity].
    destruct (ask_none ans flush wp Hask) as [NN|WW].
    - destruct (hm_leave_noalloc flush wh g) as (x & Ex).
      { left. destruct S as [-> | (l & -> & _ & _)]; [| rewrite InflateHmBridge.lv_need_len];
          rewrite (InflateHmBridge.lv_need_eq flush wp G); exact NN. }
      unfold ZIface.sbind. rewrite Ex. cbn [Prog.mbind]. unfold ZIface.sret. eexists; reflexivity.
    - destruct (hm_leave_noalloc flush wh g) as (x & Ex).
      { right. destruct (InflateHmBridge.lv_pre_fields wh) as (_ & _ & Ewb & _). rewrite Ewb.
        destruct S as [-> | (l & -> & _ & _)]; [exact WW|].
        intros E. apply WW. rewrite <- E. unfold InflateHmBridge.wl, RESTORE. destruct wp; reflexivity. }
      unfold ZIface.sbind. rewrite Ex. cbn [Prog.mbind]. unfold ZIface.sret. eexists; reflexivity.
  Qed.

   
  Lemma lv_so_some : forall flush w a,
    (InflateHmBridge.lv_need flush w = false \/ is_window_blk (fst (InflateHmBridge.lv_pre w)) <> None) ->
    InflateHmBridge.lv_so flush w a <> None.
  Proof.
    intros flush w a H. unfold InflateHmBridge.lv_so.
    destruct (InflateHmBridge.lv_need flush w) eqn:EN; [| discriminate].
    destruct H as [H|H]; [discriminate H|].
    destruct (is_window_blk (fst (InflateHmBridge.lv_pre w))); [discriminate| exfalso; apply H; reflexivity].
  Qed.

  

  Lemma hm_noask_brel : forall iv s zc flush hd (g : zghost) ans,
    InflateHmBridge.RG (snd (inf_loop iv flush (InflateHmBridge.went s zc))) ->
    snd (HarnessFacts.inflate_p iv ans s zc flush) = None ->
    exists x, inflate_hm iv (hooksD req garb) s zc flush hd g = Prog.MRet (x, g)
              /\ InflateHmBridge.brel (fst x) (fst (HarnessFacts.inflate_p iv ans s zc flush))
              /\ InflateHmBridge.htie (fst x) (fst (HarnessFacts.inflate_p iv ans s zc flush)).    
  Proof.
    intros iv s zc flush hd g ans G Hask.
    destruct (hm_noask iv s zc flush hd g ans G Hask) as (x & Ex). exists x. split; [exact Ex|].
    destruct (inflateStateCheck s) eqn:Hc.
    { unfold inflate_hm in Ex. rewrite Hc in Ex. unfold ZIface.sret in Ex. injection Ex; intros; subst x. cbn [fst].
      unfold HarnessFacts.inflate_p. rewrite Hc. split; [apply InflateHmBridge.brel_refl| apply InflateHmBridge.htie_refl]. }
    destruct (InflateHmBridge.inflate_hm_bridge_rg_t iv (hooksD req garb) s zc flush hd g x g G Ex)
      as (a & [B | (wh & wp & EL & S & (SO & _ & _))]).
    { rewrite <- (inflate_p_none iv ans a s zc flush Hask). exact B. }
    exfalso. rewrite (InflateHmBridge.inflate_p_went iv ans s zc flush Hc), EL in Hask. cbv beta iota in Hask.
    rewrite EL in G. cbn [snd] in G.
    apply (lv_so_some flush wh a); [| exact SO].
    destruct (ask_none ans flush wp Hask) as [NN|WW].
    - left. destruct S as [-> | (l & -> & _ & _)]; [| rewrite InflateHmBridge.lv_need_len];
        rewrite (InflateHmBridge.lv_need_eq flush wp G); exact NN.
    - right. destruct (InflateHmBridge.lv_pre_fields wh) as (_ & _ & Ewb & _). rewrite Ewb.
      destruct S as [-> | (l & -> & _ & _)]; [exact WW|].
      intros E. apply WW. rewrite <- E. unfold InflateHmBridge.wl, RESTORE. destruct wp; reflexivity.
  Qed.
End Run.

 
Lemma iset_length_eta0 : forall s, iset_length s (is_length s) = s. Proof. intros []. reflexivity. Qed.

 
Lemma SEQ_set_length : forall s c l, InflateIeq.live_length s = false -> InflateIeq.hlen_live (is_mode s) = false ->
  InflateIeq.SEQ s c -> InflateIeq.SEQ (iset_length s l) c.
Proof.
  intros s c l HL HH H. unfold InflateIeq.SEQ, InflateIeq.SEQX in *. destruct H as (H1 & H2 & H3 & Hr).
  split; [exact H1|]. split; [exact H2|].
  split; [| exact Hr].
  intros [X|X]; [change (InflateIeq.live_length s = true) in X| change (InflateIeq.hlen_live (is_mode s) = true) in X];
    congruence.
Qed.

 
Lemma brel_SEQ : forall x p c, InflateHmBridge.brel x p ->
  (InflateIeq.hlen_live (is_mode (fst p)) = true -> is_length (fst x) = is_length (fst p)) ->
  InflateIeq.SEQ (fst p) c -> InflateIeq.SEQ (fst x) c.
Proof.
  intros [hs hz] [ps pz] c (B1 & B2 & B3 & _) HT SQ. cbn [fst] in *.
  assert (Eh : hs = iset_length ps (is_length hs)).
  { rewrite <- (iset_length_eta0 hs) at 1.
    change (iset_length hs (is_length hs)) with (iset_length (iset_length hs 0) (is_length hs)).
    rewrite B1. reflexivity. }
  destruct (InflateIeq.live_length ps) eqn:HL.
  - rewrite Eh, (B2 eq_refl), iset_length_eta0. exact SQ.
  - destruct (InflateIeq.hlen_live (is_mode ps)) eqn:HH.
    + rewrite Eh, (HT eq_refl), iset_length_eta0. exact SQ.
    + rewrite Eh. exact (SEQ_set_length ps c _ HL HH SQ).
Qed.

 
Lemma zret_eq : forall r1 r2, InflateIeqApi.zret_dteq r1 r2 -> zs_data_type (zr_strm r2) = zs_data_type (zr_strm r1) ->
  r2 = r1.
Proof.
  intros [c1 o1 [ti1 to1 ad1 dt1 ms1] rc1] [c2 o2 [ti2 to2 ad2 dt2 ms2] rc2] (E1 & E2 & E3 & E4 & E5 & E6 & E7) E8.
  cbn in *. subst. reflexivity.
Qed.

 
Definition ibw (s : inflate_state) : N * option N * Z := (is_self_blk s, is_window_blk s, arr_len (is_window s)).

Lemma iw_mode : forall s v, ibw (iset_mode s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_last : forall s v, ibw (iset_last s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_flags : forall s v, ibw (iset_flags s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_dmax : forall s v, ibw (iset_dmax s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_check : forall s v, ibw (iset_check s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_total : forall s v, ibw (iset_total s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_hold : forall s v, ibw (iset_hold s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_bits : forall s v, ibw (iset_bits s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_length : forall s v, ibw (iset_length s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_offset : forall s v, ibw (iset_offset s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_extra : forall s v, ibw (iset_extra s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_lencode : forall s v, ibw (iset_lencode s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_distcode : forall s v, ibw (iset_distcode s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_lenbits : forall s v, ibw (iset_lenbits s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_distbits : forall s v, ibw (iset_distbits s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_ncode : forall s v, ibw (iset_ncode s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_nlen : forall s v, ibw (iset_nlen s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_ndist : forall s v, ibw (iset_ndist s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_have : forall s v, ibw (iset_have s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_next : forall s v, ibw (iset_next s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_lens : forall s v, ibw (iset_lens s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_work : forall s v, ibw (iset_work s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_codes : forall s v, ibw (iset_codes s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_back : forall s v, ibw (iset_back s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_was : forall s v, ibw (iset_was s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma iw_wbits : forall s v, ibw (iset_wbits s v) = ibw s. Proof. intros s v; destruct s; reflexivity. Qed.

 
Lemma inf_loop_ibw : forall iv flush w, ibw (w_s (snd (inf_loop iv flush w))) = ibw (w_s w).
Proof.
  intros iv flush w.
  exact (proj1 (ZInfKeep.inf_loop_keepsP ibw (fun _ => True) (fun _ => True) (fun _ _ _ _ => I) (fun s v _ _ => iw_mode s v)
           (fun _ _ => I) (fun _ _ => I) iw_last iw_flags iw_dmax iw_check iw_total iw_hold iw_bits iw_length iw_offset
           iw_extra iw_lencode iw_distcode iw_lenbits iw_distbits iw_ncode iw_nlen iw_ndist iw_have iw_next iw_lens
           iw_work iw_codes iw_back iw_was (or_introl iw_wbits) iv flush w I)).
Qed.

Lemma ibw_went : forall s zc, ibw (w_s (InflateHmBridge.went s zc)) = ibw s.
Proof.
  intros s zc. unfold InflateHmBridge.went, LOAD, wset_r. cbv zeta. cbn [w_s].
  destruct (is_mode s =? TYPE); [apply iw_mode| reflexivity].
Qed.
Lemma ibw_restore : forall w, ibw (w_s (RESTORE w)) = ibw (w_s w).
Proof. intros [s c r]. unfold RESTORE. cbv zeta. cbn [w_s w_c w_r]. destruct s; reflexivity. Qed.
Lemma ibw_leave_tail : forall fl s c r, ibw (fst (HarnessFacts.leave_tail fl s c r)) = ibw s.
Proof. intros fl s c r. unfold HarnessFacts.leave_tail. destruct (_ && _); destruct s; reflexivity. Qed.
Lemma ibw_uw_core : forall s src e c, ibw (HarnessFacts.uw_core s src e c) = ibw s.
Proof.
  intros s src e c. unfold HarnessFacts.uw_core. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] =>
            lazymatch b with context [if _ then _ else _] => fail | _ => destruct b end end; cbv beta iota).
  all: unfold ibw; destruct s; cbn; rewrite ?arr_len_blit; reflexivity.
Qed.

Lemma inflate_p_ibw : forall iv ans s zc flush, snd (HarnessFacts.inflate_p iv ans s zc flush) = None ->
  ibw (fst (fst (HarnessFacts.inflate_p iv ans s zc flush))) = ibw s.
Proof.
  intros iv ans s zc flush H. destruct (inflateStateCheck s) eqn:Hc.
  { unfold HarnessFacts.inflate_p. rewrite Hc. reflexivity. }
  rewrite (InflateHmBridge.inflate_p_went iv ans s zc flush Hc) in H |- *.
  pose proof (inf_loop_ibw iv flush (InflateHmBridge.went s zc)) as K. rewrite ibw_went in K.
  revert H K. destruct (inf_loop iv flush (InflateHmBridge.went s zc)) as [stop w]. cbn [snd]. intros H K.
  destruct stop as [|rc]; cbv beta iota in H |- *; [| exact K].
  unfold HarnessFacts.inf_leave_p in H |- *. cbv zeta in H |- *.
  destruct (HarnessFacts.leave_need _ _ _ _).
  - destruct (is_window_blk (w_s (RESTORE w))) eqn:EW; cbv beta iota in H |- *; [| discriminate H].
    cbn [fst]. rewrite ibw_leave_tail, ibw_uw_core, <- K. apply ibw_restore.
  - cbv beta iota. cbn [fst]. rewrite ibw_leave_tail, <- K. apply ibw_restore.
Qed.

 
Lemma head0_p : forall iv ans s zc flush, is_head s = 0 ->
  is_head (fst (fst (HarnessFacts.inflate_p iv ans s zc flush))) = 0.
Proof.
  intros iv ans s zc flush H.
  assert (E : s = iset_head s 0) by (destruct s; cbn in H; subst; reflexivity).
  rewrite E, InflatePHead.inflate_p_head.
  destruct (HarnessFacts.inflate_p iv ans s zc flush) as [[s' z] a]. reflexivity.
Qed.
