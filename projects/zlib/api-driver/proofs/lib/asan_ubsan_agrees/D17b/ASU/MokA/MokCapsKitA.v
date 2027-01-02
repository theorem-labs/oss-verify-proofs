                                                                                                                      
                                                                                                        
                                                                                                                   
                                                                
                                                                                                    
                                                                                                                       
                                                                                                            
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD ZLogFacts LibInvD RSimD OIdef CapsD KitFacts ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokCapsA MokPrimA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptr := AsanCtrl.aptr.
Local Notation DS := (dstate aptr zt zobj).

                                                                                                                       
                    
                                                                                                                       
Lemma nthN_out : forall {A} (l : list A) n d, (length l <= N.to_nat n)%nat -> nthN n l d = d.
Proof. intros A l n d H. rewrite KitFacts.nthN_nth. apply nth_overflow. exact H. Qed.

Lemma nthN_In : forall {A} (l : list A) n d, (N.to_nat n < length l)%nat -> In (nthN n l d) l.
Proof. intros A l n d H. rewrite KitFacts.nthN_nth. apply nth_In. exact H. Qed.

Lemma set_nthN_out : forall {A} (l : list A) n v, (length l <= N.to_nat n)%nat -> set_nthN n l v = l.
Proof.
  intros A l. induction l as [|x t IH]; intros n v H; [reflexivity|]. cbn [set_nthN].
  destruct (n =? 0)%N eqn:E.
  - apply N.eqb_eq in E. subst. cbn in H. lia.
  - f_equal. apply IH. apply N.eqb_neq in E. cbn [length] in H. rewrite N2Nat.inj_pred. lia.
Qed.

Lemma sd_h_self : forall (d : DS), sd_h d (d_h d) = d.
Proof. intros d. destruct d; reflexivity. Qed.

Lemma blk_lookup_fst : forall b (bs : list (N * (aptr * Z))) pq, ZHooksD.blk_lookup b bs = Some pq ->
  Permutation (map fst bs) (b :: map fst (ZHooksD.blk_remove b bs)).
Proof.
  intros b bs; induction bs as [|[b' pq'] bs IH]; intros pq Hl; cbn in *; [discriminate|].
  destruct (b' =? b)%N eqn:E; [apply N.eqb_eq in E; subst; reflexivity|].
  cbn. eapply perm_trans; [apply perm_skip, (IH _ Hl)|]. apply perm_swap.
Qed.

Lemma blk_lookup_some : forall b (bs : list (N * (aptr * Z))), In b (map fst bs) ->
  exists pq, ZHooksD.blk_lookup b bs = Some pq.
Proof.
  intros b bs; induction bs as [|[b' pq'] bs IH]; intros Hin; cbn in *; [contradiction|].
  destruct (b' =? b)%N eqn:E; [eexists; reflexivity|].
  destruct Hin as [Hb|Hin]; [subst; rewrite N.eqb_refl in E; discriminate| exact (IH Hin)].
Qed.

                                                                                         
Lemma kill_perm : forall R (bs : list (N * (aptr * Z))) S ps, NoDup (map fst bs) ->
  Permutation (map fst bs) (S ++ R) -> Permutation (map fst (D17b.ASU.MokA.MokLogicA.log_apply (map ZHooksD.ZF R) ps bs)) S.
Proof.
  induction R as [|b R IH]; intros bs S ps Hnd HP; cbn [map D17b.ASU.MokA.MokLogicA.log_apply].
  - rewrite app_nil_r in HP. exact HP.
  - assert (Hin : In b (map fst bs)).
    { eapply Permutation_in; [apply Permutation_sym, HP|]. apply in_or_app. right. left. reflexivity. }
    destruct (blk_lookup_some _ _ Hin) as [pq Hl].
    pose proof (blk_lookup_fst _ _ _ Hl) as Hf.
    apply IH.
    + pose proof (Permutation_NoDup Hf Hnd) as H2. inversion H2 as [|x l Hx Hl2]; exact Hl2.
    + apply (Permutation_cons_inv (a:=b)). eapply perm_trans; [apply Permutation_sym, Hf|].
      eapply perm_trans; [exact HP|]. apply Permutation_sym, Permutation_middle.
Qed.

Lemma za_ids_ZF : forall R, D17b.ASU.MokA.MokCapsA.za_ids (map ZHooksD.ZF R) = [].
Proof. intros R. induction R as [|b R IH]; [reflexivity| exact IH]. Qed.

Lemma nZA_ZF : forall R, D17b.ASU.MokA.MokLogicA.nZA (map ZHooksD.ZF R) = 0%nat.
Proof. intros R. induction R as [|b R IH]; [reflexivity| exact IH]. Qed.

Lemma frees_only_ZF : forall R, D17b.ASU.MokA.MokCapsA.frees_only (map ZHooksD.ZF R).
Proof. intros R. induction R as [|b R IH]; constructor; [exact I| exact IH]. Qed.

Lemma za_conds_ZF : forall R (P : N -> Z -> Prop),
  Forall (fun e => match e with ZHooksD.ZA b req => P b req | _ => True end) (map ZHooksD.ZF R).
Proof. intros R P. induction R as [|b R IH]; constructor; [exact I| exact IH]. Qed.

Lemma dend_frees_map : forall ds, ZLogFacts.dend_frees ds = map ZHooksD.ZF (LibInvD.def_blks ds).
Proof.
  intros ds. unfold ZLogFacts.dend_frees, LibInvD.def_blks, ZLogFacts.ofree, LibInvD.oblk.
  destruct (ds_window_blk ds), (ds_prev_blk ds), (ds_head_blk ds), (ds_pending_buf_blk ds); reflexivity.
Qed.

Lemma iend_frees_map : forall st, ZLogFacts.iend_frees st = map ZHooksD.ZF (LibInvD.inf_blks st).
Proof.
  intros st. unfold ZLogFacts.iend_frees, LibInvD.inf_blks, ZLogFacts.ofree, LibInvD.oblk.
  destruct (is_window_blk st); reflexivity.
Qed.

                                                     
Lemma libp_blks : forall p, D17b.ASU.MokA.MokPrimA.libp p = false -> LibInvD.obj_blks p = [].
Proof. intros [[bs|bs|z ds|z st]|] H; try reflexivity; discriminate. Qed.

Lemma libp_okh : forall (e : handle zobj), D17b.ASU.MokA.MokPrimA.libp (h_p e) = false -> D17b.ASU.MokA.MokCapsA.okh1 e.
Proof. intros e H. unfold D17b.ASU.MokA.MokCapsA.okh1. destruct (h_p e) as [[bs|bs|z ds|z st]|]; try exact I; discriminate. Qed.

                                                                                                                       
                      
                                                                                                                       
Section CapsKit.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Local Notation LOGOK := (D17b.ASU.MokA.MokCapsA.LOGOK REQOK).
  Local Notation CAPS := D17b.ASU.MokA.MokCapsA.CAPS.
  Local Notation capsp := D17b.ASU.MokA.MokCapsA.capsp.

  Hypothesis CVM : D17b.ASU.MokA.MokCapsA.CAPS_VM.
  Hypothesis CSET : D17b.ASU.MokA.MokCapsA.SET_LAW.
  Hypothesis CCLR : D17b.ASU.MokA.MokCapsA.CLR_LAW.
  Hypothesis CZL : D17b.ASU.MokA.MokCapsA.ZLIFT_LAW.
  Hypothesis CAR : D17b.ASU.MokA.MokCapsA.ARENA_LAW REQOK.

                                                                     
  Lemma slot_in : forall Xdrv P (d : DS) i o, capsp Xdrv P d -> h_p (nthN i (d_h d) h_empty) = Some o ->
    (N.to_nat i < 16)%nat /\ OIdef.OI_D o.
  Proof.
    intros Xdrv P d i o Hc Hp. pose proof (D17b.ASU.MokA.MokCapsA.cp_h _ _ _ Hc) as [Hlen _].
    assert (Hi : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [H|H]; [exact H|].
      rewrite nthN_out in Hp by lia. discriminate. }
    split; [exact Hi|].
    pose proof (D17b.ASU.MokA.MokCapsA.cp_okh _ _ _ Hc) as Hok. unfold RSimD.OKH in Hok. rewrite Forall_forall in Hok.
    specialize (Hok _ (nthN_In (d_h d) i h_empty ltac:(lia))). rewrite Hp in Hok. exact Hok.
  Qed.

                               
  Lemma slot_free : forall Xdrv P (d : DS) i, capsp Xdrv P d -> h_kind (nthN i (d_h d) h_empty) = 0 ->
    nthN i (d_h d) h_empty = h_empty.
  Proof.
    intros Xdrv P d i Hc Hk. pose proof (D17b.ASU.MokA.MokCapsA.cp_h _ _ _ Hc) as [Hlen Hfree].
    destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [H|H]; [| apply nthN_out; exact H].
    rewrite Forall_forall in Hfree. exact (Hfree _ (nthN_In _ _ h_empty H) Hk).
  Qed.

  Lemma flaws_vm : forall Xdrv P, D17b.ASU.MokA.MokPrimA.vstable (capsp Xdrv P).
  Proof.
    intros Xdrv P d d' Hc (Ha & Hl & Hb & Hh & Hn & Hp). apply (CVM Xdrv P d d' Hc Hh Hb Ha Hl); [|exact Hp].
    rewrite Hn. apply Z.le_refl.
  Qed.

                                                              
  Lemma CAPS_BYTES_ok : D17b.ASU.MokA.MokPrimA.CAPS_BYTES CAPS.
  Proof. intros Xdrv d Hc. split; [exact (D17b.ASU.MokA.MokCapsA.cp_prog _ _ _ Hc)| exact (D17b.ASU.MokA.MokCapsA.cp_bytes _ _ _ Hc)]. Qed.

                                                                         
  Lemma live_nonneg : forall Xdrv P (d : DS), capsp Xdrv P d -> 0 <= d_live d.
  Proof.
    intros Xdrv P d Hc. destruct (D17b.ASU.MokA.MokCapsA.cp_arena _ _ _ Hc) as (Hf & -> & _). clear Hc.
    induction Hf as [|bt l Hb Hl IH]; cbn; lia.
  Qed.

                                                                                                     
  Lemma flaws_arena : forall Xdrv P n p (d : DS) X, (length P <= 10)%nat -> capsp Xdrv P d ->
    Permutation X (D17b.ASU.MokA.MokLogicA.dblocks Xdrv d) ->
    (n <= DSL_BUF_MAX Lz)%N -> (Z.to_N (d_live d) + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N ->
    REQOK X (Z.of_N (DSL_ARENA_HDR Lz + n)) /\ capsp Xdrv P (D17b.ASU.MokA.MokPrimA.zpush Lz n p d).
  Proof.
    intros Xdrv P n p d X HP Hc HX Hn Hlv. cbn [DSL_BUF_MAX DSL_LIVE_MAX DSL_ARENA_HDR Lz] in Hn, Hlv |- *.
    pose proof (live_nonneg _ _ _ Hc) as H0.
    pose proof (D17b.ASU.MokA.MokCapsA.capsp_blocks_len _ _ _ Hc) as Hbl.
    assert (Hroom : Z.of_nat (length (d_blocks d)) <= D17b.ASU.MokA.MokCapsA.LIBROOM).
    { unfold D17b.ASU.MokA.MokCapsA.LIBROOM, CapsD.LIB_CAP, RSimD.ARM_ROOM. lia. }
    assert (Hn' : 0 <= Z.of_N n <= 65536) by lia.
    assert (Hlv' : d_live d + 16 + Z.of_N n <= 4194304) by lia.
    destruct (CAR Xdrv P d X (Z.of_N n) Hc Hroom Hn' Hlv' HX) as [HR HC].
    replace (Z.of_N (16 + n)) with (16 + Z.of_N n) by lia.
    split; [exact HR|]. unfold D17b.ASU.MokA.MokPrimA.zpush. cbn [DSL_ARENA_HDR Lz].
    replace (Z.of_N (16 + n)) with (16 + Z.of_N n) by lia. exact (HC p).
  Qed.

  Lemma flaws_clr : forall Xdrv P (d : DS) i, capsp Xdrv P d ->
    D17b.ASU.MokA.MokPrimA.libp (h_p (nthN i (d_h d) h_empty)) = false -> capsp Xdrv P (D17b.ASU.MokA.MokPrimA.hclr i d).
  Proof.
    intros Xdrv P d i Hc Hl. pose proof (CCLR Xdrv P d i Hc) as H. unfold D17b.ASU.MokA.MokCapsA.slotA in H.
    rewrite (libp_blks _ Hl), app_nil_r in H. exact H.
  Qed.

  Lemma flaws_put : forall Xdrv P (d : DS) i (e : handle zobj), capsp Xdrv P d ->
    h_kind (nthN i (d_h d) h_empty) = 0 -> D17b.ASU.MokA.MokPrimA.libp (h_p e) = false -> h_kind e <> 0 -> ArmSpec.hbytes_ok e ->
    capsp Xdrv P (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros Xdrv P d i e Hc Hk0 Hl Hk Hb. pose proof (D17b.ASU.MokA.MokCapsA.cp_h _ _ _ Hc) as [Hlen _].
    destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hi|Hi].
    - apply (CSET Xdrv P P d i e Hc Hi); [intros H0; contradiction| apply libp_okh; exact Hl| exact Hb|].
      unfold D17b.ASU.MokA.MokCapsA.slotA. rewrite (slot_free _ _ _ _ Hc Hk0), (libp_blks _ Hl). reflexivity.
    - rewrite set_nthN_out by lia. rewrite sd_h_self. exact Hc.
  Qed.

                                                                                              
  Lemma kill_caps : forall Xdrv P (d : DS) i o R t ps, capsp Xdrv P d -> h_p (nthN i (d_h d) h_empty) = Some o ->
    LibInvD.obj_blks (Some o) = R -> d_alloc_n d <= t -> length ps = D17b.ASU.MokA.MokLogicA.nZA (map ZHooksD.ZF (rev R)) ->
    capsp Xdrv P (D17b.ASU.MokA.MokPrimA.rplay (D17b.ASU.MokA.MokPrimA.hclr i d) (map ZHooksD.ZF (rev R)) ps t).
  Proof.
    intros Xdrv P d i o R t ps Hc Hp HR Ht Hlen.
    pose proof (CCLR Xdrv P d i Hc) as Hc1. unfold D17b.ASU.MokA.MokCapsA.slotA in Hc1. rewrite Hp, HR in Hc1.
    apply (CZL Xdrv (P ++ R) P (D17b.ASU.MokA.MokPrimA.hclr i d) _ ps t Hc1 Hlen).
    - apply za_conds_ZF.
    - rewrite za_ids_ZF. constructor.
    - exact Ht.
    - apply kill_perm.
      + exact (proj1 (proj2 (D17b.ASU.MokA.MokCapsA.cp_ids _ _ _ Hc))).
      + eapply perm_trans; [exact (D17b.ASU.MokA.MokCapsA.cp_slots _ _ _ Hc1)|]. rewrite app_assoc.
        apply Permutation_app_head, Permutation_rev.
  Qed.

  Lemma flaws_kill_def : forall Xdrv P (d : DS) i z ds a g, capsp Xdrv P d ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    deflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) ds (mkZCall [] 0 z)
      (ZHooksD.mkG (d_alloc_n (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_sched32 (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_cfg (D17b.ASU.MokA.MokPrimA.hclr i d)) [])
      = Prog.MRet (a, g) ->
    LOGOK Xdrv (D17b.ASU.MokA.MokPrimA.hclr i d) (rev (ZHooksD.zg_log g))
    /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) ->
         capsp Xdrv P (D17b.ASU.MokA.MokPrimA.rplay (D17b.ASU.MokA.MokPrimA.hclr i d) (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)).
  Proof.
    intros Xdrv P d i z ds a g Hc Hp E.
    destruct (slot_in _ _ _ _ _ Hc Hp) as [_ Hoi]. pose proof (OIdef.OI_D_def _ _ Hoi) as Hchk.
    destruct (ZLogFacts.deflateEnd_log ZHooksD.req_fa ZHooksD.G0 ds (mkZCall [] 0 z)
                (ZHooksD.mkG (d_alloc_n (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_sched32 (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_cfg (D17b.ASU.MokA.MokPrimA.hclr i d)) []))
      as [r Hr].
    rewrite Hr, Hchk in E. injection E as Ea Eg.
    assert (Hlog : ZHooksD.zg_log g = map ZHooksD.ZF (LibInvD.def_blks ds))
      by (rewrite <- Eg; cbn [ZHooksD.zg_log]; rewrite app_nil_r; apply dend_frees_map).
    assert (Htk : ZHooksD.zg_tick g = d_alloc_n (D17b.ASU.MokA.MokPrimA.hclr i d)) by (rewrite <- Eg; reflexivity).
    rewrite Hlog, Htk, <- map_rev. split.
    - apply D17b.ASU.MokA.MokCapsA.LOGOK_frees, frees_only_ZF.
    - intros ps Hlen. apply (kill_caps Xdrv P d i (ZO_def z ds) _ _ ps Hc Hp eq_refl); [apply Z.le_refl| exact Hlen].
  Qed.

  Lemma flaws_kill_inf : forall Xdrv P (d : DS) i z st a g, capsp Xdrv P d ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    inflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st (mkZCall [] 0 z)
      (ZHooksD.mkG (d_alloc_n (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_sched32 (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_cfg (D17b.ASU.MokA.MokPrimA.hclr i d)) [])
      = Prog.MRet (a, g) ->
    LOGOK Xdrv (D17b.ASU.MokA.MokPrimA.hclr i d) (rev (ZHooksD.zg_log g))
    /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) ->
         capsp Xdrv P (D17b.ASU.MokA.MokPrimA.rplay (D17b.ASU.MokA.MokPrimA.hclr i d) (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)).
  Proof.
    intros Xdrv P d i z st a g Hc Hp E.
    destruct (slot_in _ _ _ _ _ Hc Hp) as [_ Hoi]. pose proof (OIdef.OI_D_inf _ _ Hoi) as Hchk.
    destruct (ZLogFacts.inflateEnd_log ZHooksD.req_fa ZHooksD.G0 st (mkZCall [] 0 z)
                (ZHooksD.mkG (d_alloc_n (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_sched32 (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_cfg (D17b.ASU.MokA.MokPrimA.hclr i d)) []))
      as [r Hr].
    rewrite Hr, Hchk in E. injection E as Ea Eg.
    assert (Hlog : ZHooksD.zg_log g = map ZHooksD.ZF (LibInvD.inf_blks st))
      by (rewrite <- Eg; cbn [ZHooksD.zg_log]; rewrite app_nil_r; apply iend_frees_map).
    assert (Htk : ZHooksD.zg_tick g = d_alloc_n (D17b.ASU.MokA.MokPrimA.hclr i d)) by (rewrite <- Eg; reflexivity).
    rewrite Hlog, Htk, <- map_rev. split.
    - apply D17b.ASU.MokA.MokCapsA.LOGOK_frees, frees_only_ZF.
    - intros ps Hlen. apply (kill_caps Xdrv P d i (ZO_inf z st) _ _ ps Hc Hp eq_refl); [apply Z.le_refl| exact Hlen].
  Qed.

                                                                                              
  Theorem flaws_capsp : forall Xdrv P, (length P <= 10)%nat -> D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK Xdrv (capsp Xdrv P).
  Proof.
    intros Xdrv P HP. constructor.
    - apply flaws_vm.
    - intros n p d X Hc HX Hn Hlv. exact (flaws_arena Xdrv P n p d X HP Hc HX Hn Hlv).
    - intros d i Hc Hl. exact (flaws_clr Xdrv P d i Hc Hl).
    - intros d i e Hc Hk0 Hl Hk Hb. exact (flaws_put Xdrv P d i e Hc Hk0 Hl Hk Hb).
    - intros d i z ds a g Hc Hp E. exact (flaws_kill_def Xdrv P d i z ds a g Hc Hp E).
    - intros d i z st a g Hc Hp E. exact (flaws_kill_inf Xdrv P d i z st a g Hc Hp E).
  Qed.

  Theorem flaws_CAPS : forall Xdrv, D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK Xdrv (CAPS Xdrv).
  Proof. intros Xdrv. exact (flaws_capsp Xdrv [] (Nat.le_0_l 10)). Qed.

                                                                                       
  Lemma obj_blks_len : forall o, (length (LibInvD.obj_blks o) <= 5)%nat.
  Proof.
    intros [[bs|bs|z ds|z st]|]; cbn [LibInvD.obj_blks]; try (cbn; lia).
    - unfold LibInvD.def_blks. cbn [length]. rewrite !length_app.
      pose proof (LibInvD.oblk_len (ds_window_blk ds)). pose proof (LibInvD.oblk_len (ds_prev_blk ds)).
      pose proof (LibInvD.oblk_len (ds_head_blk ds)). pose proof (LibInvD.oblk_len (ds_pending_buf_blk ds)). lia.
    - unfold LibInvD.inf_blks. cbn [length]. pose proof (LibInvD.oblk_len (is_window_blk st)). lia.
  Qed.

  Lemma flaws_lib : forall Xdrv o P, Permutation (LibInvD.obj_blks (Some o)) P ->
    D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK Xdrv (capsp Xdrv P).
  Proof.
    intros Xdrv o P Hp. apply flaws_capsp. rewrite <- (Permutation_length Hp). pose proof (obj_blks_len (Some o)). lia.
  Qed.

                                                                                                                      
                                                                                                                       
  Lemma put_lib_caps : forall Xdrv P (d : DS) i kind o n, capsp Xdrv P d -> h_kind (nthN i (d_h d) h_empty) = 0 ->
    (i < 16)%N -> kind <> 0 -> D17b.ASU.MokA.MokPrimA.libp (Some o) = true -> OIdef.OI_D o ->
    Permutation (LibInvD.obj_blks (Some o)) P ->
    CAPS Xdrv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o; h_n := n |}))
    /\ nthN i (d_h (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o; h_n := n |}))) h_empty
       = {| h_kind := kind; h_p := Some o; h_n := n |}.
  Proof.
    intros Xdrv P d i kind o n Hc Hk0 Hi Hk Hlib Hoi Hperm. pose proof (D17b.ASU.MokA.MokCapsA.cp_h _ _ _ Hc) as [Hlen _].
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    split.
    - apply (CSET Xdrv P [] d i _ Hc Hi').
      + intros E. cbn in E. contradiction.
      + exact Hoi.
      + intros bs [E|E]; cbn in E; injection E as E; subst o; discriminate Hlib.
      + unfold D17b.ASU.MokA.MokCapsA.slotA. rewrite (slot_free _ _ _ _ Hc Hk0). cbn [h_p h_empty LibInvD.obj_blks app].
        rewrite app_nil_r. exact Hperm.
    - cbn [d_h sd_h]. rewrite KitFacts.nthN_nth, KitFacts.set_nthN_set_nth. apply KitFacts.nth_set_nth_same. lia.
  Qed.
End CapsKit.
