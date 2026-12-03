                                                                                                                       
                                                                                                               
                                                                                                                     
                                                                                                                   
                                                                                                             
                                             
                                                                                                                      
                                                                                                                     
                                                                                                                      
                                                                                                                 
                                          
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require RSimProg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Keeps.
From Stdlib Require Permutation.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section MokLogicA.
  Variable NMAX : nat.
                                                                                                                      
                                                                          
  Local Notation TSQ := (tsafeQ node nstepA (D17b.ASU.MokA.MokA.PhiA NMAX) D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).

                                                                                                 
  Definition tassn := PStateA -> Model -> footprint -> alw -> Z -> Prop.

                                                                                                               
  Definition mspecT {X} (P : tassn) (m : M PStateA X) (Q : X -> tassn) : Prop :=
    forall s mo RNG A k, P s mo RNG A k ->
      TSQ RNG A (m s) mo (eQ (fun p RNG' A' mo' => exists k', k <= k' /\ Q (fst p) (snd p) mo' RNG' A' k')).

  Lemma mspecT_ret {X} (a : X) (P : tassn) (Q : X -> tassn) :
    (forall s mo RNG A k, P s mo RNG A k -> acct_ok NMAX RNG A mo /\ Q a s mo RNG A k) -> mspecT P (mret a) Q.
  Proof.
    intros H s mo RNG A k HP. destruct (H _ _ _ _ _ HP) as [Ha HQ]. unfold mret.
    apply tsafeQ_ret_ok; [exact Ha|]. exists k. split; [lia| exact HQ].
  Qed.

  Lemma mspecT_conseq {X} (m : M PStateA X) (P P' : tassn) (Q Q' : X -> tassn) :
    mspecT P m Q -> (forall s mo RNG A k, P' s mo RNG A k -> P s mo RNG A k) ->
    (forall x s mo RNG A k, Q x s mo RNG A k -> Q' x s mo RNG A k) -> mspecT P' m Q'.
  Proof.
    intros H HP HQ s mo RNG A k HP'. eapply tsafeQ_epost_mono; [exact (H _ _ _ _ _ (HP _ _ _ _ _ HP'))|].
    intros p RNG' A' mo' _ (k' & Hk & Hq). exists k'. split; [exact Hk| apply HQ; exact Hq].
  Qed.

  Lemma mspecT_bind {X Y} (m : M PStateA X) (f : X -> M PStateA Y) (P : tassn) (Q1 : X -> tassn)
      (Q : Y -> tassn) :
    mspecT P m Q1 -> (forall x, mspecT (Q1 x) (f x) Q) -> mspecT P (mbind m f) Q.
  Proof.
    intros Hm Hf s mo RNG A k HP. unfold mbind. eapply tsafeQ_ebind; [exact (Hm _ _ _ _ _ HP)|].
    intros [x s'] RNG' A' mo' _ (k' & Hk & Hq). cbn [fst snd] in *.
    eapply tsafeQ_epost_mono; [exact (Hf x _ _ _ _ _ Hq)|].
    intros p RNG'' A'' mo'' _ (k'' & Hk' & Hq'). exists k''. split; [lia| exact Hq'].
  Qed.

  Lemma mspecT_get (P : tassn) (Q : PStateA -> tassn) :
    (forall s mo RNG A k, P s mo RNG A k -> acct_ok NMAX RNG A mo /\ Q s s mo RNG A k) -> mspecT P mget Q.
  Proof.
    intros H s mo RNG A k HP. destruct (H _ _ _ _ _ HP) as [Ha HQ]. unfold mget.
    apply tsafeQ_ret_ok; [exact Ha|]. exists k. split; [lia| exact HQ].
  Qed.

  Lemma mspecT_upd (fu : PStateA -> PStateA) (P : tassn) (Q : unit -> tassn) :
    (forall s mo RNG A k, P s mo RNG A k -> acct_ok NMAX RNG A mo /\ Q tt (fu s) mo RNG A k) -> mspecT P (mupd fu) Q.
  Proof.
    intros H s mo RNG A k HP. destruct (H _ _ _ _ _ HP) as [Ha HQ]. unfold mupd.
    apply tsafeQ_ret_ok; [exact Ha|]. exists k. split; [lia| exact HQ].
  Qed.

                                                                                                        
  Lemma mspecT_munr {X} (P : tassn) (Q : X -> tassn) :
    (forall s mo RNG A k, P s mo RNG A k -> acct_ok NMAX RNG A mo) -> mspecT P munr Q.
  Proof. intros H s mo RNG A k HP. unfold munr. apply tsafeQ_ret_unr. exact (H _ _ _ _ _ HP). Qed.

  Lemma mspecT_if {X} (b : bool) (m1 m2 : M PStateA X) (P : tassn) (Q : X -> tassn) :
    (b = true -> mspecT P m1 Q) -> (b = false -> mspecT P m2 Q) -> mspecT P (if b then m1 else m2) Q.
  Proof. destruct b; auto. Qed.

                                                                      
  Lemma mspecT_loop {X R} (body : X -> M PStateA (X + R)) (I : X -> tassn) (Q : R -> tassn) :
    (forall x s mo RNG A k, I x s mo RNG A k -> acct_ok NMAX RNG A mo) ->
    (forall r s mo RNG A k, Q r s mo RNG A k -> acct_ok NMAX RNG A mo) ->
    (forall x, mspecT (I x) (body x) (fun r => match r with inl x' => I x' | inr r' => Q r' end)) ->
    forall fuel x, mspecT (I x) (mloop fuel body x) Q.
  Proof.
    intros HA HQA HB fuel. induction fuel as [|fuel IH]; intros x; cbn [mloop].
    - apply mspecT_munr. exact (HA x).
    - eapply mspecT_bind; [exact (HB x)|]. intros [x'|r].
      + exact (IH x').
      + apply mspecT_ret. intros s mo RNG A k Hq. split; [exact (HQA _ _ _ _ _ _ Hq)| exact Hq].
  Qed.

                              
  Lemma mspecT_sys {X} (n : node) (dec : resp -> option X) (P : tassn) (Q : X -> tassn) :
    (forall s mo RNG A k, P s mo RNG A k ->
       acct_ok NMAX RNG A mo /\ D17b.ASU.MokA.MokA.PhiA NMAX n mo /\
       forall rsp mo' evs, nstepA n mo rsp mo' evs ->
         exists RNG' A', D17b.ASU.MokA.MokA.fstepS2 n rsp RNG RNG' /\ D17b.ASU.MokA.MokA.alw_stepA n rsp A A' /\ acct_ok NMAX RNG' A' mo' /\
           forall a, dec rsp = Some a -> exists k', k <= k' /\ Q a s mo' RNG' A' k') ->
    mspecT P (msys n dec) Q.
  Proof.
    intros H s mo RNG A k HP. destruct (H _ _ _ _ _ HP) as (Ha & Hs & Hk). unfold msys.
    apply tsafeQ_enode; [exact Ha| exact Hs|].
    intros rsp mo' evs Hst. destruct (Hk _ _ _ Hst) as (RNG' & A' & HF & HAs & Ha' & HQ).
    exists RNG', A'. split; [exact HF|]. split; [exact HAs|]. split; [exact Ha'|].
    intros [a s'] Hd. destruct (dec rsp) as [a0|] eqn:E; [|discriminate]. injection Hd as <- <-.
    exact (HQ a0 eq_refl).
  Qed.

                                                                                                                           
                                                                                              
                                                                                                                           
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
                                                                                                                        
                                                                          
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
                                                                                                              
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
                                                                                                                 
                                                  
  Variable REQOK : list (aptr * Z) -> Z -> Prop.

  Definition INV (X : list (aptr * Z)) : tassn := fun s mo RNG A k =>
    OWNA X s mo
    /\ D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 (psa_m s) mo /\ D17b.ASU.MokA.MokInvA.mok_finvy NA0 k (psa_m s) [] mo RNG A
    /\ acct_ok NMAX RNG A mo
    /\ HighWaterA.ahw (psa_m s) /\ HighWaterA.hw_ok H (psa_m s)
    /\ 0 <= k <= K_SEC.

                                                                                                               
                                                                    
                                                      
  Definition kinc (n : Z) : Z := D17b.ASU.MokA.MokInvA.kinc n.
  Definition AMALLOC_RULE : Prop :=
    forall X n kb so, REQOK X n ->
      mspecT (fun s mo RNG A k => INV X s mo RNG A k /\ psa_so s = so /\ k + kinc n <= kb /\ kb <= K_SEC)
             (amallocD RESV n)
             (fun r s' mo' RNG' A' k' => exists p, r = Some p /\ INV ((p, n) :: X) s' mo' RNG' A' k' /\ k' <= kb
                                         /\ psa_so s' = so).

                                                                   
  Definition AFREE_RULE : Prop :=
    forall X p n so k0,
      mspecT (fun s mo RNG A k => INV ((p, n) :: X) s mo RNG A k /\ psa_so s = so /\ k = k0)
             (afreeD p)
             (fun _ s' mo' RNG' A' k' => INV X s' mo' RNG' A' k' /\ psa_so s' = so /\ k' = k0).

                                                                                                                   
  Definition IO_RULE : Prop :=
    forall X (Y : Type) (n : node) (dec : resp -> option Y) (Q : Y -> tassn),
      RSimProg.io_node n ->
      mspecT (fun s mo RNG A k => INV X s mo RNG A k /\
                                                                                                                    
                                                                                                                     
                                  
                nsafe n mo /\
                (forall rsp mo' evs a, nstepA n mo rsp mo' evs -> dec rsp = Some a ->
                   INV X s mo' RNG A k -> Q a s mo' RNG A k))
             (msys n dec) Q.

                                                                                                                           
                                                                                                      
                                                                                                                           
  Context {T Hd : Type}.
  Local Notation DS := (DState.dstate aptr T Hd).
  Local Notation MD := (DslMonad.MD PStateA aptr T Hd).

  Definition dspecT {Z0} (P : DS -> tassn) (m : MD Z0) (Q : Z0 -> DS -> tassn) : Prop :=
    forall d, mspecT (P d) (m d) (fun r => Q (fst r) (snd r)).

                                  
  Lemma dspecT_ret {Z0} (a : Z0) (P : DS -> tassn) (Q : Z0 -> DS -> tassn) :
    (forall d s mo RNG A k, P d s mo RNG A k -> acct_ok NMAX RNG A mo /\ Q a d s mo RNG A k) ->
    dspecT P (DslMonad.retD a) Q.
  Proof. intros Hx d. apply mspecT_ret. intros s mo RNG A k HP. exact (Hx d _ _ _ _ _ HP). Qed.

  Lemma dspecT_bind {Z0 Z1} (m : MD Z0) (f : Z0 -> MD Z1) (P : DS -> tassn) (Q1 : Z0 -> DS -> tassn)
      (Q : Z1 -> DS -> tassn) :
    dspecT P m Q1 -> (forall a, dspecT (Q1 a) (f a) Q) -> dspecT P (DslMonad.bindD m f) Q.
  Proof.
    intros Hm Hf d. unfold DslMonad.bindD. eapply mspecT_bind; [exact (Hm d)|].
    intros [a d']. exact (Hf a d').
  Qed.

  Lemma dspecT_conseq {Z0} (m : MD Z0) (P P' : DS -> tassn) (Q Q' : Z0 -> DS -> tassn) :
    dspecT P m Q -> (forall d s mo RNG A k, P' d s mo RNG A k -> P d s mo RNG A k) ->
    (forall a d s mo RNG A k, Q a d s mo RNG A k -> Q' a d s mo RNG A k) -> dspecT P' m Q'.
  Proof. intros Hx HP HQ d. eapply mspecT_conseq; [exact (Hx d)| exact (HP d)| intros r; exact (HQ (fst r) (snd r))]. Qed.

  Lemma dspecT_get (P : DS -> tassn) (Q : DS -> DS -> tassn) :
    (forall d s mo RNG A k, P d s mo RNG A k -> acct_ok NMAX RNG A mo /\ Q d d s mo RNG A k) ->
    dspecT P DslMonad.getD Q.
  Proof. intros Hx d. apply mspecT_ret. intros s mo RNG A k HP. exact (Hx d _ _ _ _ _ HP). Qed.

  Lemma dspecT_modify (fd : DS -> DS) (P : DS -> tassn) (Q : unit -> DS -> tassn) :
    (forall d s mo RNG A k, P d s mo RNG A k -> acct_ok NMAX RNG A mo /\ Q tt (fd d) s mo RNG A k) ->
    dspecT P (DslMonad.modifyD fd) Q.
  Proof. intros Hx d. apply mspecT_ret. intros s mo RNG A k HP. exact (Hx d _ _ _ _ _ HP). Qed.

  Lemma dspecT_unr {Z0} (P : DS -> tassn) (Q : Z0 -> DS -> tassn) :
    (forall d s mo RNG A k, P d s mo RNG A k -> acct_ok NMAX RNG A mo) -> dspecT P DslMonad.unrD Q.
  Proof. intros Hx d. apply mspecT_munr. exact (Hx d). Qed.

                                                       
  Lemma dspecT_liftP {Z0} (m : M PStateA Z0) (P : DS -> tassn) (Pm : DS -> tassn) (Qm : DS -> Z0 -> tassn)
      (Q : Z0 -> DS -> tassn) :
    (forall d, mspecT (Pm d) m (Qm d)) ->
    (forall d s mo RNG A k, P d s mo RNG A k -> Pm d s mo RNG A k) ->
    (forall d a s mo RNG A k, Qm d a s mo RNG A k -> acct_ok NMAX RNG A mo /\ Q a d s mo RNG A k) ->
    dspecT P (DslMonad.liftP m) Q.
  Proof.
    intros Hm HP HQ d. unfold DslMonad.liftP. eapply mspecT_bind.
    - eapply mspecT_conseq; [exact (Hm d)| exact (HP d)| intros a s mo RNG A k Hy; exact Hy].
    - intros a. apply mspecT_ret. intros s mo RNG A k Hq. exact (HQ d a _ _ _ _ _ Hq).
  Qed.

                                                                                                                 
                                                                                                                       
                                                       
                                                                                                                 
                                                                                                                      
                                                                                                                   
  Variable CAPS : list (aptr * Z) -> DS -> Prop.
  Definition dblocks (Xdrv : list (aptr * Z)) (d : DS) : list (aptr * Z) :=
    Xdrv ++ DState.d_arena d ++ map snd (DState.d_blocks d).
  Definition DINV (Xdrv : list (aptr * Z)) : DS -> tassn := fun d s mo RNG A k =>
    exists X, Permutation.Permutation X (dblocks Xdrv d) /\ INV X s mo RNG A k.

                                                                                                                      
                                                              
                                                                                                                   
                                                                                                 
  Definition ARM_T (KS : Z) (zstep : N -> MD Z) (k : N) : Prop :=
    forall Xdrv kb, dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS <= kb
                                                   /\ kb <= K_SEC
                                                   /\ 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + 64 < 2 ^ 31)
                           (zstep k)
                           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ CAPS Xdrv d'
                                                           /\ kk' <= kb).

                                                                             
  Lemma ARM_T_of_r4 : forall KS zstep k,
    (forall Xdrv kb, dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS <= kb
                                                    /\ kb <= K_SEC)
                            (zstep k)
                            (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ CAPS Xdrv d'
                                                            /\ kk' <= kb)) ->
    ARM_T KS zstep k.
  Proof.
    intros KS zstep k Ha Xdrv kb. eapply dspecT_conseq; [exact (Ha Xdrv kb)| |intros a d s mo RNG A kk Hq; exact Hq].
    intros d s mo RNG A kk (HD & HC & Hk & Hkb & _). auto.
  Qed.

                                                                                                                        
                                                
  Definition TICK_T (zstep : N -> MD Z) (k : N) : Prop :=
    forall d s, 0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 64 < 2 ^ 31 ->
      Keeps.tall (fun p => DState.d_alloc_n d <= DState.d_alloc_n (snd (fst p)) <= DState.d_alloc_n d + 64)
                 (zstep k d s).

                                                                                                                       
                                                                                                                     
                                                                                                            
                                                                                                         
  Fixpoint nlarge (log : list ZHooksD.zev) : Z :=
    match log with
    | [] => 0
    | ZHooksD.ZA _ req :: l => kinc req + nlarge l
    | _ :: l => nlarge l
    end.
                                                                                                                    
                                                                       
  Variable LOGOK : list (aptr * Z) -> DS -> list ZHooksD.zev -> Prop.

                                                                                                                        
                                                                                                                   
  Fixpoint log_apply (log : list ZHooksD.zev) (ps : list aptr) (bs : list (N * (aptr * Z)))
      : list (N * (aptr * Z)) :=
    match log, ps with
    | ZHooksD.ZA b req :: l, p :: ps' => log_apply l ps' ((b, (p, req)) :: bs)
    | ZHooksD.ZD _ :: l, _ => log_apply l ps bs
    | ZHooksD.ZF b :: l, _ => log_apply l ps (ZHooksD.blk_remove b bs)
    | _, _ => bs
    end.

                                                          
  Fixpoint nZA (log : list ZHooksD.zev) : nat :=
    match log with [] => O | ZHooksD.ZA _ _ :: l => S (nZA l) | _ :: l => nZA l end.

                                                                                                                       
                                                                                                                    
  Definition REPLAY_RULE : Prop :=
    forall Xdrv kb (log : list ZHooksD.zev) d0,
      dspecT (fun d s mo RNG A kk => d = d0 /\ DINV Xdrv d s mo RNG A kk /\ LOGOK Xdrv d log /\ kk + nlarge log <= kb
                                     /\ kb <= K_SEC)
             (ZHooksD.replayD (amallocD RESV) afreeD log)
             (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb
                /\ exists ps, length ps = nZA log /\ d' = DState.sd_blocks d0 (log_apply log ps (DState.d_blocks d0))).

                                                                                                                     
                                                                    
  Lemma blk_lookup_perm : forall b (bs : list (N * (aptr * Z))) pq,
    ZHooksD.blk_lookup b bs = Some pq ->
    Permutation.Permutation (map snd bs) (pq :: map snd (ZHooksD.blk_remove b bs)).
  Proof.
    intros b bs; induction bs as [|[b' pq'] bs IH]; intros pq Hl; cbn in *; [discriminate|].
    destruct (b' =? b)%N; [injection Hl as <-; reflexivity|].
    cbn. eapply Permutation.perm_trans; [apply Permutation.perm_skip, IH, Hl|]. apply Permutation.perm_swap.
  Qed.

  Lemma INV_acct : forall X s mo RNG A k, INV X s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros X s mo RNG A k (_ & _ & _ & Ha & _). exact Ha. Qed.

  Lemma INV_k : forall X s mo RNG A k, INV X s mo RNG A k -> 0 <= k <= K_SEC.
  Proof. intros X s mo RNG A k (_ & _ & _ & _ & _ & _ & Hk). exact Hk. Qed.

  Lemma INV_perm : (forall X Y s mo, Permutation.Permutation X Y -> OWNA X s mo -> OWNA Y s mo) ->
    forall X Y s mo RNG A k, Permutation.Permutation X Y -> INV X s mo RNG A k -> INV Y s mo RNG A k.
  Proof. intros HP X Y s mo RNG A k Hxy (Ho & Hr). split; [exact (HP _ _ _ _ Hxy Ho)| exact Hr]. Qed.

  Section Replay.
    Hypothesis HM : AMALLOC_RULE.
    Hypothesis HF : AFREE_RULE.
    Hypothesis OWNA_perm : forall X Y s mo, Permutation.Permutation X Y -> OWNA X s mo -> OWNA Y s mo.
                                                     
    Hypothesis LZA : forall Xdrv d b req l X,
      LOGOK Xdrv d (ZHooksD.ZA b req :: l) -> Permutation.Permutation X (dblocks Xdrv d) ->
      REQOK X req /\ forall p, LOGOK Xdrv (DState.sd_blocks d ((b, (p, req)) :: DState.d_blocks d)) l.
    Hypothesis LZD : forall Xdrv d t l, LOGOK Xdrv d (ZHooksD.ZD t :: l) -> LOGOK Xdrv d l.
                                                                               
    Hypothesis LZF : forall Xdrv d b l, LOGOK Xdrv d (ZHooksD.ZF b :: l) ->
      LOGOK Xdrv (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d))) l
      /\ (ZHooksD.blk_lookup b (DState.d_blocks d) = None -> LOGOK Xdrv d l).

    Lemma kinc_nonneg : forall n, 0 <= kinc n.
    Proof. intros n. unfold kinc, D17b.ASU.MokA.MokInvA.kinc. destruct (AsanCtrl.is_primary n); lia. Qed.

    Lemma nlarge_nonneg : forall log, 0 <= nlarge log.
    Proof.
      intros log; induction log as [|[b req|t|b] l IH]; cbn [nlarge]; [lia| pose proof (kinc_nonneg req); lia| lia| lia].
    Qed.

    Lemma dblocks_add : forall Xdrv d b p req,
      dblocks Xdrv (DState.sd_blocks d ((b, (p, req)) :: DState.d_blocks d))
      = Xdrv ++ DState.d_arena d ++ (p, req) :: map snd (DState.d_blocks d).
    Proof. reflexivity. Qed.

    Lemma dblocks_rm : forall Xdrv d bs,
      dblocks Xdrv (DState.sd_blocks d bs) = Xdrv ++ DState.d_arena d ++ map snd bs.
    Proof. reflexivity. Qed.

    Lemma perm_add : forall (X0 L1 L2 : list (aptr * Z)) pq,
      Permutation.Permutation X0 (L1 ++ L2) -> Permutation.Permutation (pq :: X0) (L1 ++ pq :: L2).
    Proof. intros X0 L1 L2 pq H0. eapply Permutation.perm_trans; [apply Permutation.perm_skip, H0|]. apply Permutation.Permutation_middle. Qed.

                                                                  
    Lemma sd_blocks_self : forall d : DS, DState.sd_blocks d (DState.d_blocks d) = d.
    Proof. intros []; reflexivity. Qed.

    Lemma sd_blocks_sd : forall (d : DS) x y, DState.sd_blocks (DState.sd_blocks d x) y = DState.sd_blocks d y.
    Proof. intros [] x y; reflexivity. Qed.

    Lemma d_blocks_sd : forall (d : DS) x, DState.d_blocks (DState.sd_blocks d x) = x.
    Proof. intros d x; reflexivity. Qed.

    Lemma blk_remove_none : forall b (bs : list (N * (aptr * Z))),
      ZHooksD.blk_lookup b bs = None -> ZHooksD.blk_remove b bs = bs.
    Proof.
      intros b bs; induction bs as [|[b' pq'] bs IH]; intros Hl; cbn in *; [reflexivity|].
      destruct (b' =? b)%N; [discriminate| rewrite (IH Hl); reflexivity].
    Qed.

    Lemma log_apply_ZA : forall b req l p ps bs,
      log_apply (ZHooksD.ZA b req :: l) (p :: ps) bs = log_apply l ps ((b, (p, req)) :: bs).
    Proof. reflexivity. Qed.

    Lemma log_apply_ZD : forall t l ps bs, log_apply (ZHooksD.ZD t :: l) ps bs = log_apply l ps bs.
    Proof. reflexivity. Qed.

    Lemma log_apply_ZF : forall b l ps bs,
      log_apply (ZHooksD.ZF b :: l) ps bs = log_apply l ps (ZHooksD.blk_remove b bs).
    Proof. reflexivity. Qed.

    Lemma replay_gen : forall Xdrv kb log k0 d0,
      dspecT (fun d s mo RNG A kk => d = d0 /\ DINV Xdrv d s mo RNG A kk /\ LOGOK Xdrv d log /\ kk = k0
                                     /\ k0 + nlarge log <= kb /\ kb <= K_SEC)
             (ZHooksD.replayD (amallocD RESV) afreeD log)
             (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb
                /\ exists ps, length ps = nZA log
                             /\ d' = DState.sd_blocks d0 (log_apply log ps (DState.d_blocks d0))).
    Proof.
      intros Xdrv kb log. induction log as [|e l IH]; intros k0 d0.
      - cbn [ZHooksD.replayD]. apply dspecT_ret.
        intros d s mo RNG A kk (Ed & (X & Hp & HI) & _ & -> & Hk & Hkb). cbn [nlarge] in Hk. subst d0.
        split; [exact (INV_acct _ _ _ _ _ _ HI)|]. split; [exists X; auto|]. split; [lia|].
        exists []. split; [reflexivity|]. cbn [log_apply]. symmetry. apply sd_blocks_self.
      - destruct e as [b req | t | b].
        +                                        
          cbn [ZHooksD.replayD].
          eapply dspecT_bind with
            (Q1 := fun r d s mo RNG A kk => match r with
                     | Some p => d = d0 /\ exists X0, Permutation.Permutation X0 (dblocks Xdrv d)
                                 /\ INV ((p, req) :: X0) s mo RNG A kk
                                 /\ LOGOK Xdrv d (ZHooksD.ZA b req :: l) /\ kk <= k0 + kinc req
                                 /\ k0 + nlarge (ZHooksD.ZA b req :: l) <= kb /\ kb <= K_SEC
                     | None => False end).
          * eapply (dspecT_liftP (amallocD RESV req) _
                     (fun d s mo RNG A kk => d = d0 /\ DINV Xdrv d s mo RNG A kk
                                             /\ LOGOK Xdrv d (ZHooksD.ZA b req :: l)
                                             /\ kk = k0 /\ k0 + nlarge (ZHooksD.ZA b req :: l) <= kb /\ kb <= K_SEC)
                     (fun d r s mo RNG A kk => match r with
                        | Some p => d = d0 /\ exists X0, Permutation.Permutation X0 (dblocks Xdrv d)
                                    /\ INV ((p, req) :: X0) s mo RNG A kk
                                    /\ LOGOK Xdrv d (ZHooksD.ZA b req :: l) /\ kk <= k0 + kinc req
                                    /\ k0 + nlarge (ZHooksD.ZA b req :: l) <= kb /\ kb <= K_SEC
                        | None => False end)).
            -- intros d s mo RNG A kk (Ed & (X & Hp & HI) & HL & -> & Hk & Hkb).
               destruct (LZA _ _ _ _ _ X HL Hp) as [Hreq _].
               cbn [nlarge] in Hk. pose proof (nlarge_nonneg l) as Hn.
               assert (Hb : k0 + kinc req <= K_SEC) by lia.
               pose proof (HM X req (k0 + kinc req) (psa_so s) Hreq s mo RNG A k0
                             (conj HI (conj eq_refl (conj (Z.le_refl _) Hb)))) as Tm.
               eapply tsafeQ_epost_mono; [exact Tm|].
               intros [r s'] RNG' A' mo' _ (k' & Hk' & (p & Er & HI' & Hk'' & _)). cbn [fst snd] in *. subst r.
               exists k'. split; [exact Hk'|]. split; [exact Ed|]. exists X.
               split; [exact Hp|]. split; [exact HI'|]. split; [exact HL|].
               split; [exact Hk''|]. split; [exact Hk| exact Hkb].
            -- intros d s mo RNG A kk HP. exact HP.
            -- intros d r s mo RNG A kk Hq. destruct r as [p|]; [|destruct Hq].
               pose proof Hq as (_ & X0 & _ & HI & _). split; [exact (INV_acct _ _ _ _ _ _ HI)| exact Hq].
          * intros [p|]; cbn beta iota.
            -- eapply dspecT_bind with
                 (Q1 := fun _ d' s mo RNG A kk => d' = DState.sd_blocks d0 ((b, (p, req)) :: DState.d_blocks d0)
                                                  /\ DINV Xdrv d' s mo RNG A kk /\ LOGOK Xdrv d' l
                                                  /\ kk + nlarge l <= kb /\ kb <= K_SEC).
               ++ apply dspecT_modify.
                  intros d s mo RNG A kk (Ed & X0 & Hp & HI & HL & Hk & Hkb & HK). subst d.
                  destruct (LZA _ _ _ _ _ X0 HL Hp) as [_ Hnext].
                  split; [exact (INV_acct _ _ _ _ _ _ HI)|].
                  cbn beta. split; [reflexivity|]. split; [| split; [exact (Hnext p)|]].
                  ** exists ((p, req) :: X0). rewrite dblocks_add. split; [| exact HI].
                     rewrite app_assoc. apply perm_add. rewrite <- app_assoc. exact Hp.
                  ** cbn [nlarge] in Hkb. split; [lia| exact HK].
               ++ intros [] d s mo RNG A kk (Ed & HD & HL & Hk & Hkb).
                  pose proof (IH kk (DState.sd_blocks d0 ((b, (p, req)) :: DState.d_blocks d0)) d s mo RNG A kk
                                (conj Ed (conj HD (conj HL (conj eq_refl (conj Hk Hkb)))))) as Tm.
                  eapply tsafeQ_epost_mono; [exact Tm|].
                  intros [[u d'] s'] RNG' A' mo' _ (k' & Hk' & HD' & Hkb' & ps & Lps & Ed'). cbn [fst snd] in *.
                  exists k'. split; [exact Hk'|]. split; [exact HD'|]. split; [exact Hkb'|].
                  exists (p :: ps). split; [cbn [length nZA]; rewrite Lps; reflexivity|]. rewrite Ed', log_apply_ZA, sd_blocks_sd, d_blocks_sd. reflexivity.
            -- intros d s mo RNG A kk [].
        +                                              
          cbn [ZHooksD.replayD]. intros d s mo RNG A kk (Ed & HD & HL & Ek & Hk & Hkb). cbn [nlarge] in Hk.
          pose proof (IH k0 d0 d s mo RNG A kk (conj Ed (conj HD (conj (LZD _ _ _ _ HL) (conj Ek (conj Hk Hkb))))))
            as Tm.
          eapply tsafeQ_epost_mono; [exact Tm|].
          intros [[u d'] s'] RNG' A' mo' _ (k' & Hk' & HD' & Hkb' & ps & Lps & Ed'). cbn [fst snd] in *.
          exists k'. split; [exact Hk'|]. split; [exact HD'|]. split; [exact Hkb'|].
          exists ps. split; [exact Lps|]. rewrite Ed', log_apply_ZD. reflexivity.
        +                                                       
          cbn [ZHooksD.replayD].
          eapply dspecT_bind with
            (Q1 := fun d1 d s mo RNG A kk => d1 = d /\ d = d0 /\ DINV Xdrv d s mo RNG A kk
                     /\ LOGOK Xdrv d (ZHooksD.ZF b :: l) /\ kk = k0 /\ k0 + nlarge l <= kb /\ kb <= K_SEC).
          * apply dspecT_get. intros d s mo RNG A kk HP.
            destruct HP as (Ed & (X & Hp & HI) & HL & Ek & Hk & Hkb).
            split; [exact (INV_acct _ _ _ _ _ _ HI)|]. cbn beta. cbn [nlarge] in Hk.
            split; [reflexivity| split; [exact Ed| split; [exists X; auto|]]]. auto.
          * intros d1. destruct (ZHooksD.blk_lookup b (DState.d_blocks d1)) as [[p n]|] eqn:E.
            -- eapply dspecT_bind with
                 (Q1 := fun _ d s mo RNG A kk => d1 = d /\ d = d0
                          /\ INV (dblocks Xdrv (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) s mo RNG A kk
                          /\ LOGOK Xdrv d (ZHooksD.ZF b :: l) /\ kk = k0 /\ k0 + nlarge l <= kb
                          /\ kb <= K_SEC).
               ++ eapply (dspecT_liftP (afreeD p) _
                           (fun d s mo RNG A kk => d1 = d /\ d = d0 /\ DINV Xdrv d s mo RNG A kk
                                    /\ LOGOK Xdrv d (ZHooksD.ZF b :: l) /\ kk = k0 /\ k0 + nlarge l <= kb /\ kb <= K_SEC)
                           (fun d _ s mo RNG A kk => d1 = d /\ d = d0
                                    /\ INV (dblocks Xdrv (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d))))
                                           s mo RNG A kk
                                    /\ LOGOK Xdrv d (ZHooksD.ZF b :: l) /\ kk = k0 /\ k0 + nlarge l <= kb
                                    /\ kb <= K_SEC)).
                  ** intros d s mo RNG A kk (Ed1 & Ed & (X & Hp & HI) & HL & -> & Hk & Hkb). subst d.
                     pose proof (blk_lookup_perm _ _ _ E) as Hbp.
                     assert (Hx : Permutation.Permutation X
                                    ((p, n) :: dblocks Xdrv (DState.sd_blocks d1 (ZHooksD.blk_remove b (DState.d_blocks d1))))).
                     { eapply Permutation.perm_trans; [exact Hp|]. rewrite dblocks_rm. unfold dblocks.
                       eapply Permutation.perm_trans.
                       - apply Permutation.Permutation_app_head, Permutation.Permutation_app_head, Hbp.
                       - apply Permutation.Permutation_sym. rewrite !app_assoc. apply Permutation.Permutation_middle. }
                     pose proof (INV_perm OWNA_perm _ _ _ _ _ _ _ Hx HI) as HI2.
                     pose proof (HF _ p n (psa_so s) k0 s mo RNG A k0 (conj HI2 (conj eq_refl eq_refl))) as Tm.
                     eapply tsafeQ_epost_mono; [exact Tm|].
                     intros [u s'] RNG' A' mo' _ (k' & Hk' & HI' & _ & ->). cbn [fst snd] in *.
                     exists k0. split; [lia|]. split; [reflexivity|]. split; [exact Ed|]. split; [exact HI'|].
                     split; [exact HL|]. split; [reflexivity|]. split; [exact Hk| exact Hkb].
                  ** intros d s mo RNG A kk HP. exact HP.
                  ** intros d u s mo RNG A kk Hq.
                     split; [exact (INV_acct _ _ _ _ _ _ (proj1 (proj2 (proj2 Hq))))| exact Hq].
               ++ intros _. eapply dspecT_bind with
                    (Q1 := fun _ d' s mo RNG A kk => d' = DState.sd_blocks d0 (ZHooksD.blk_remove b (DState.d_blocks d0))
                                                     /\ DINV Xdrv d' s mo RNG A kk /\ LOGOK Xdrv d' l
                                                     /\ kk = k0 /\ k0 + nlarge l <= kb /\ kb <= K_SEC).
                  ** apply dspecT_modify.
                     intros d s mo RNG A kk (Ed1 & Ed & HI & HL & -> & Hk & Hkb). subst d. subst d0.
                     destruct (LZF _ _ _ _ HL) as (HL' & _).
                     split; [exact (INV_acct _ _ _ _ _ _ HI)|].
                     cbn beta. split; [reflexivity|].
                     split; [exists (dblocks Xdrv (DState.sd_blocks d1 (ZHooksD.blk_remove b (DState.d_blocks d1))));
                             split; [reflexivity| exact HI]|].
                     auto.
                  ** intros [] d s mo RNG A kk (Ed' & HD & HL & Ek & Hk & Hkb).
                     pose proof (IH k0 (DState.sd_blocks d0 (ZHooksD.blk_remove b (DState.d_blocks d0))) d s mo RNG A kk
                                   (conj Ed' (conj HD (conj HL (conj Ek (conj Hk Hkb)))))) as Tm.
                     eapply tsafeQ_epost_mono; [exact Tm|].
                     intros [[u d'] s'] RNG' A' mo' _ (k' & Hk' & HD' & Hkb' & ps & Lps & Ed''). cbn [fst snd] in *.
                     exists k'. split; [exact Hk'|]. split; [exact HD'|]. split; [exact Hkb'|].
                     exists ps. split; [exact Lps|]. rewrite Ed'', log_apply_ZF, sd_blocks_sd, d_blocks_sd. reflexivity.
            -- intros d s mo RNG A kk (Ed1 & Ed & HD & HL & Ek & Hk & Hkb). subst d. subst d0.
               destruct (LZF _ _ _ _ HL) as (_ & HL').
               pose proof (IH k0 d1 d1 s mo RNG A kk (conj eq_refl (conj HD (conj (HL' E) (conj Ek (conj Hk Hkb))))))
                 as Tm.
               eapply tsafeQ_epost_mono; [exact Tm|].
               intros [[u d'] s'] RNG' A' mo' _ (k' & Hk' & HD' & Hkb' & ps & Lps & Ed''). cbn [fst snd] in *.
               exists k'. split; [exact Hk'|]. split; [exact HD'|]. split; [exact Hkb'|].
               exists ps. split; [exact Lps|]. rewrite Ed'', log_apply_ZF, (blk_remove_none _ _ E). reflexivity.
    Qed.

    Lemma replay_rule : REPLAY_RULE.
    Proof.
      intros Xdrv kb log d0 d s mo RNG A kk (Ed & HD & HL & Hk & Hkb).
      exact (replay_gen Xdrv kb log kk d0 d s mo RNG A kk (conj Ed (conj HD (conj HL (conj eq_refl (conj Hk Hkb)))))).
    Qed.
  End Replay.
End MokLogicA.
