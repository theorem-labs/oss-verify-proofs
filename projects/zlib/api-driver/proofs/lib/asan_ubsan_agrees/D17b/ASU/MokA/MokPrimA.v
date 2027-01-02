                                                                                                                     
                                                                                                       
                                                                                                                        
                                                                                                                      
                                                                                                                    
                                                                                                                      
                                                              
                                                                                                                        
                                                                                                              
                                                                                                                       
                                                                                                                
                       
                                                                                                            
                                                                                                 
                                                                  
                                                                                                                   
                                                                                                                   
                                                                                                              
                                                                                                                   
                                                                                                                     
                                 
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateHead.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require RSimProg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsFactsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogUncompress.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Prim.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
                                                                                    
  Variable LOGOK : list (aptr * Z) -> dstate aptr zt zobj -> list ZHooksD.zev -> Prop.

  Local Notation DS := (dstate aptr zt zobj).
  Local Notation MD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptr zt zobj).
  Local Notation tassn := D17b.ASU.MokA.MokLogicA.tassn.
  Local Notation mspecT := (D17b.ASU.MokA.MokLogicA.mspecT NMAX).
  Local Notation dspecT := (D17b.ASU.MokA.MokLogicA.dspecT NMAX).
  Local Notation INV := (D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  Local Notation DINV := (D17b.ASU.MokA.MokLogicA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=zt) (Hd:=zobj)).

  Hypothesis IOR : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : D17b.ASU.MokA.MokLogicA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.

                                                                                                                   
                                                                
  Definition vmeq (d d' : DS) : Prop :=
    d_arena d' = d_arena d /\ d_live d' = d_live d /\ d_blocks d' = d_blocks d /\ d_h d' = d_h d
    /\ d_alloc_n d' = d_alloc_n d /\ d_prog d' = d_prog d.
                                             
  Definition vstable (F : DS -> Prop) : Prop := forall d d', F d -> vmeq d d' -> F d'.

  Lemma INV_acct : forall X s mo RNG A k, INV X s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros X s mo RNG A k (_ & _ & _ & Ha & _). exact Ha. Qed.

  Lemma DINV_acct : forall Xdrv d s mo RNG A k, DINV Xdrv d s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros Xdrv d s mo RNG A k (X & _ & HI). exact (INV_acct _ _ _ _ _ _ HI). Qed.

                                                         
  Lemma DINV_blocks : forall Xdrv d d' s mo RNG A k, DINV Xdrv d s mo RNG A k ->
    d_arena d' = d_arena d -> d_blocks d' = d_blocks d -> DINV Xdrv d' s mo RNG A k.
  Proof.
    intros Xdrv d d' s mo RNG A k (X & HX & HI) Ha Hb. exists X. unfold D17b.ASU.MokA.MokLogicA.dblocks in *. rewrite Ha, Hb.
    split; [exact HX| exact HI].
  Qed.

  Lemma DINV_vm : forall Xdrv d d' s mo RNG A k, DINV Xdrv d s mo RNG A k -> vmeq d d' -> DINV Xdrv d' s mo RNG A k.
  Proof. intros Xdrv d d' s mo RNG A k HD (Ha & _ & Hb & _). exact (DINV_blocks _ _ _ _ _ _ _ _ HD Ha Hb). Qed.

                                                                                                                         
                                                                                                                            
                                                                                                                         
  Lemma dspecT_pure {X} (f : DS -> X * DS) (P : DS -> tassn) (Q : X -> DS -> tassn) :
    (forall d s mo RNG A k, P d s mo RNG A k -> acct_ok NMAX RNG A mo /\ Q (fst (f d)) (snd (f d)) s mo RNG A k) ->
    dspecT P (pureD f) Q.
  Proof. intros HQ d. unfold pureD. apply D17b.ASU.MokA.MokLogicA.mspecT_ret. intros s mo RNG A k HP. exact (HQ _ _ _ _ _ _ HP). Qed.

  Lemma dspecT_false {X} (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokPrimA.Prim.MD X) (P : DS -> tassn) (Q : X -> DS -> tassn) :
    (forall d s mo RNG A k, P d s mo RNG A k -> False) -> dspecT P m Q.
  Proof. intros HF d s mo RNG A k HP. destruct (HF _ _ _ _ _ _ HP). Qed.

                                                                       
  Lemma dspecT_pt {X} (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokPrimA.Prim.MD X) (P : DS -> tassn) (Q : X -> DS -> tassn) :
    (forall d0, dspecT (fun d s mo RNG A k => d = d0 /\ P d s mo RNG A k) m Q) -> dspecT P m Q.
  Proof. intros Hm d s mo RNG A k HP. exact (Hm d d s mo RNG A k (conj eq_refl HP)). Qed.

  Lemma dspecT_pure_pre {X} (Pp : Prop) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokPrimA.Prim.MD X) (P : DS -> tassn) (Q : X -> DS -> tassn) :
    (Pp -> dspecT P m Q) -> dspecT (fun d s mo RNG A k => Pp /\ P d s mo RNG A k) m Q.
  Proof. intros Hm d s mo RNG A k [Hp HP]. exact (Hm Hp d s mo RNG A k HP). Qed.

                                                                                                                         
                                             
                                                                                                                         
                                                                       
  Definition IK (X : list (aptr * Z)) (G : Z -> Prop) : tassn := fun s mo RNG A k => INV X s mo RNG A k /\ G k.
  Definition IKP {Y} (m : Monad.M PStateA Y) : Prop := forall X G, mspecT (IK X G) m (fun _ => IK X G).

  Lemma INV_so : forall X s v mo RNG A k, INV X s mo RNG A k -> INV X (set_so_psa v s) mo RNG A k.
  Proof. intros X s v mo RNG A k (Ho & Hr). split; [apply OWNA_so; exact Ho| exact Hr]. Qed.

  Lemma IKP_ret {Y} (y : Y) : IKP (mret y).
  Proof.
    intros X G. apply D17b.ASU.MokA.MokLogicA.mspecT_ret. intros s mo RNG A k [HI HG].
    split; [exact (INV_acct _ _ _ _ _ _ HI)| split; assumption].
  Qed.

  Lemma IKP_bind {Y W} (m : Monad.M PStateA Y) (f : Y -> Monad.M PStateA W) :
    IKP m -> (forall y, IKP (f y)) -> IKP (mbind m f).
  Proof. intros Hm Hf X G. eapply D17b.ASU.MokA.MokLogicA.mspecT_bind; [apply Hm|]. intros y. apply Hf. Qed.

  Lemma IKP_get : IKP mget.
  Proof.
    intros X G. apply D17b.ASU.MokA.MokLogicA.mspecT_get. intros s mo RNG A k [HI HG].
    split; [exact (INV_acct _ _ _ _ _ _ HI)| split; assumption].
  Qed.

  Lemma IKP_unr {Y} : IKP (munr (A:=Y)).
  Proof. intros X G. apply D17b.ASU.MokA.MokLogicA.mspecT_munr. intros s mo RNG A k [HI _]. exact (INV_acct _ _ _ _ _ _ HI). Qed.

  Lemma IKP_upd_so (f : stdout_st -> stdout_st) : IKP (upd_so psa_so set_so_psa f).
  Proof.
    intros X G. unfold upd_so. apply D17b.ASU.MokA.MokLogicA.mspecT_upd. intros s mo RNG A k [HI HG].
    split; [exact (INV_acct _ _ _ _ _ _ HI)|]. split; [apply INV_so; exact HI| exact HG].
  Qed.

  Lemma IKP_sys {Y} (n : node) (dec : resp -> option Y) : RSimProg.io_node n ->
    (forall mo, nsafe n mo) ->                                                                                      
    IKP (msys n dec).
  Proof.
    intros Hn HS X G. eapply D17b.ASU.MokA.MokLogicA.mspecT_conseq; [apply (IOR X Y n dec (fun _ => IK X G) Hn)| |].
    - intros s mo RNG A k [HI HG]. split; [exact HI|]. split; [exact (HS mo)|].
      intros rsp mo' evs a _ _ HI'. split; [exact HI'| exact HG].
    - intros y s mo RNG A k Hq. exact Hq.
  Qed.

  Lemma IKP_rd_so : IKP (rd_so psa_so).
  Proof. unfold rd_so. apply IKP_bind; [apply IKP_get| intros s; apply IKP_ret]. Qed.

                                                  
  Ltac ikp_if := match goal with |- IKP (if ?b then _ else _) => destruct b end.

  Lemma IKP_write_loop : forall fuel fd iov, IKP (stdio_write_loop (St:=PStateA) fuel fd iov).
  Proof.
    intros fuel. induction fuel as [|fuel IH]; intros fd iov; cbn [stdio_write_loop]; [apply IKP_unr|].
    apply IKP_bind; [apply IKP_sys; [exact I| intros ?; exact I]|]. intros cnt. ikp_if; [apply IKP_ret| apply IH].
  Qed.

  Lemma IKP_stdio_write : forall fd buf s, IKP (stdio_write (St:=PStateA) fd buf s).
  Proof. intros fd buf s. unfold stdio_write. ikp_if; [apply IKP_unr| apply IKP_write_loop]. Qed.

  Lemma IKP_stdout_stdio_write : forall l, IKP (stdout_stdio_write psa_so set_so_psa l).
  Proof.
    intros l. unfold stdout_stdio_write. apply IKP_bind; [apply IKP_rd_so|]. intros so.
    apply IKP_bind; [apply IKP_stdio_write| intros _; apply IKP_upd_so].
  Qed.

  Lemma IKP_writefn : forall l, IKP (stdout_writefn psa_so set_so_psa l).
  Proof.
    intros l. unfold stdout_writefn. apply IKP_bind; [apply IKP_rd_so|]. intros so.
    apply IKP_bind; [|intros _; apply IKP_stdout_stdio_write].
    ikp_if; [|apply IKP_ret].
    apply IKP_bind; [apply IKP_upd_so|]. intros _. apply IKP_bind; [apply IKP_sys; [exact I| intros ?; exact I]|].
    intros [e|v]; [apply IKP_upd_so| apply IKP_unr].
  Qed.

  Lemma IKP_fwritex : forall bs, IKP (stdout_fwritex psa_so set_so_psa bs).
  Proof.
    intros bs. unfold stdout_fwritex, stdout_towrite.
    apply IKP_bind; [apply IKP_upd_so|]. intros _. apply IKP_bind; [apply IKP_rd_so|]. intros so.
    ikp_if; [apply IKP_writefn|]. ikp_if; [|apply IKP_upd_so].
    cbv zeta. apply IKP_bind; [|intros _; apply IKP_upd_so].
    ikp_if; [apply IKP_writefn| apply IKP_ret].
  Qed.

                                                                                                                         
                                                                                       
                                                                                                                         
  Definition DB (Xdrv : list (aptr * Z)) (kb c : Z) (F : DS -> Prop) : DS -> tassn :=
    fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ F d /\ kk + c <= kb /\ kb <= K_SEC.

  Lemma DB_acct : forall Xdrv kb c F d s mo RNG A k, DB Xdrv kb c F d s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros Xdrv kb c F d s mo RNG A k [HD _]. exact (DINV_acct _ _ _ _ _ _ _ HD). Qed.

  Lemma DB_weak : forall Xdrv kb c c' F d s mo RNG A k, c' <= c ->
    DB Xdrv kb c F d s mo RNG A k -> DB Xdrv kb c' F d s mo RNG A k.
  Proof. intros Xdrv kb c c' F d s mo RNG A k Hc (HD & HF & H1 & H2). split; [exact HD|]. split; [exact HF| lia]. Qed.

                                                                         
  Definition VMP {X} (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokPrimA.Prim.MD X) : Prop :=
    forall Xdrv kb c F, vstable F -> dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb c F).

  Lemma VMP_ret {X} (a : X) : VMP (retD a).
  Proof.
    intros Xdrv kb c F HF. apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
  Qed.

  Lemma VMP_ret' {X} (a : X) : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a).
  Proof. apply VMP_ret. Qed.

  Lemma VMP_bind {X Y} (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokPrimA.Prim.MD X) (f : X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokPrimA.Prim.MD Y) : VMP m -> (forall x, VMP (f x)) -> VMP (bindD m f).
  Proof.
    intros Hm Hf Xdrv kb c F HF. eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (Hm _ _ _ _ HF)|].
    intros x. apply (Hf x _ _ _ _ HF).
  Qed.

  Lemma VMP_get : VMP getD.
  Proof.
    intros Xdrv kb c F HF. apply D17b.ASU.MokA.MokLogicA.dspecT_get. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
  Qed.

  Lemma DB_vm : forall Xdrv kb c F d d' s mo RNG A k, vstable F -> DB Xdrv kb c F d s mo RNG A k -> vmeq d d' ->
    DB Xdrv kb c F d' s mo RNG A k.
  Proof.
    intros Xdrv kb c F d d' s mo RNG A k HF (HD & Hf & H1 & H2) Hv.
    split; [exact (DINV_vm _ _ _ _ _ _ _ _ HD Hv)|]. split; [exact (HF _ _ Hf Hv)| split; assumption].
  Qed.

  Lemma VMP_modify (f : DS -> DS) : (forall d, vmeq d (f d)) -> VMP (modifyD f).
  Proof.
    intros Hv Xdrv kb c F HF. apply D17b.ASU.MokA.MokLogicA.dspecT_modify. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact (DB_vm _ _ _ _ _ _ _ _ _ _ _ HF HB (Hv d))].
  Qed.

  Lemma VMP_modify' (f : DS -> DS) : (forall d, vmeq d (f d)) -> VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f).
  Proof. apply VMP_modify. Qed.

  Lemma VMP_pure {X} (f : DS -> X * DS) : (forall d, vmeq d (snd (f d))) -> VMP (pureD f).
  Proof.
    intros Hv Xdrv kb c F HF. apply dspecT_pure. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact (DB_vm _ _ _ _ _ _ _ _ _ _ _ HF HB (Hv d))].
  Qed.

                                                         
  Lemma VMP_liftP {Y} (m : Monad.M PStateA Y) : IKP m -> VMP (liftP m).
  Proof.
    intros Hm Xdrv kb c F HF d. unfold liftP.
    apply D17b.ASU.MokA.MokLogicA.mspecT_bind with (Q1 := fun _ => DB Xdrv kb c F d).
    - intros s mo RNG A k ((X & HX & HI) & Hf & Hk1 & Hk2).
      specialize (Hm X (fun k => Permutation X (D17b.ASU.MokA.MokLogicA.dblocks Xdrv d) /\ F d /\ k + c <= kb /\ kb <= K_SEC)
                     s mo RNG A k (conj HI (conj HX (conj Hf (conj Hk1 Hk2))))).
      eapply tsafeQ_epost_mono; [exact Hm|].
      intros p RNG' A' mo' _ (k' & Hk & HI' & HX' & Hf' & Hk1' & Hk2'). exists k'. split; [exact Hk|].
      split; [exists X; split; assumption| split; [exact Hf'| split; assumption]].
    - intros y. apply D17b.ASU.MokA.MokLogicA.mspecT_ret. intros s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
  Qed.

  Lemma VMP_weak {X} (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokPrimA.Prim.MD X) Xdrv kb c c' F : VMP m -> vstable F -> c' <= c ->
    dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb c' F).
  Proof.
    intros Hm HF Hc. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (Hm Xdrv kb c F HF)| intros d s mo RNG A k HB; exact HB|].
    intros x d s mo RNG A k HB. exact (DB_weak _ _ _ _ _ _ _ _ _ _ _ Hc HB).
  Qed.

                                                                                       
  Ltac vmeq_tac := unfold vmeq; repeat split; reflexivity.
  Ltac vmp_if := match goal with |- VMP (if ?b then _ else _) => destruct b end.

                                                                                                                         
                                                                           
  Lemma VMP_u8 : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof. apply VMP_pure. intros d. cbv beta. destruct (d_fe d <=? d_pc d); cbn [snd]; vmeq_tac. Qed.

  Lemma VMP_u16 : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16. apply VMP_bind; [apply VMP_u8| intros a; apply VMP_bind; [apply VMP_u8| intros b; apply VMP_ret']]. Qed.

  Lemma VMP_u32 : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32. apply VMP_bind; [apply VMP_u16| intros a; apply VMP_bind; [apply VMP_u16| intros b; apply VMP_ret']]. Qed.

  Lemma VMP_flag : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag. apply VMP_bind; [apply VMP_get|]. intros d0. apply VMP_bind.
    - vmp_if; [|apply VMP_ret'].
      apply VMP_bind; [apply VMP_u8| intros b; apply VMP_modify'; intros d; vmeq_tac].
    - intros _. apply VMP_pure. intros d. cbn [snd]. vmeq_tac.
  Qed.

  Lemma VMP_choice : forall n, VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) n).
  Proof. intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice. apply VMP_bind; [apply VMP_u8| intros b; apply VMP_ret']. Qed.

  Lemma VMP_bounded : forall L cap, VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) L cap).
  Proof. intros L cap. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded. apply VMP_bind; [apply VMP_u16| intros x; apply VMP_ret']. Qed.

  Lemma VMP_take : forall L cap, VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) L cap).
  Proof. intros L cap. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take. apply VMP_bind; [apply VMP_bounded| intros w; apply VMP_pure; intros d; cbn [snd]; vmeq_tac]. Qed.

  Lemma VMP_fill : forall n, VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) n).
  Proof.
    intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill. apply VMP_pure. intros d. cbv beta.
    destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x]. cbn [snd]. vmeq_tac.
  Qed.

  Lemma VMP_hget : forall L kind, VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) L kind).
  Proof.
    intros L kind. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget. apply VMP_bind; [apply VMP_choice|]. intros start. apply VMP_pure. intros d.
    cbv beta. destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d)); cbn [snd]; vmeq_tac.
  Qed.

  Lemma VMP_tget : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. apply VMP_pure. intros d. cbn [snd]. vmeq_tac. Qed.

  Lemma VMP_tput : forall t, VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) t).
  Proof. intros t. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. apply VMP_modify'. intros d. vmeq_tac. Qed.

                                                                                                                         
                              
  Lemma VMP_emit : forall bs, VMP (emitD (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) psa_so set_so_psa bs).
  Proof. intros bs. unfold emitD. apply VMP_liftP. apply IKP_fwritex. Qed.

  Lemma VMP_vnote : forall L fold line,
    VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote_v (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) psa_so set_so_psa L fold line).
  Proof.
    intros L fold line. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote_v. cbv zeta. apply VMP_bind; [apply VMP_get|]. intros d0.
    apply VMP_bind; [apply VMP_modify'; intros d; vmeq_tac|]. intros _.
    cbv zeta. vmp_if; [apply VMP_ret'|]. vmp_if; [apply VMP_ret'|].
    apply VMP_bind; [apply VMP_modify'; intros d; vmeq_tac| intros _; apply VMP_emit].
  Qed.

  Lemma VMP_note : forall L line, VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) psa_so set_so_psa L line).
  Proof. intros L line. apply VMP_vnote. Qed.

  Lemma VMP_report : forall L what rc0 p,
    VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_report (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) psa_so set_so_psa L what rc0 p).
  Proof. intros L what rc0 p. apply VMP_vnote. Qed.

  Lemma VMP_stage : forall cap kind, VMP (stageD (St:=PStateA) (ptr:=aptr) cap kind).
  Proof.
    intros cap kind. unfold stageD. cbv zeta. apply VMP_bind; [apply VMP_choice|]. intros pick.
    apply VMP_bind.
    - vmp_if; [|apply VMP_ret'].
      apply VMP_bind; [apply VMP_hget|]. intros g.
      destruct g as [[slot e]|]; [destruct (h_p e)|]; apply VMP_ret'.
    - intros r. destruct r as [bs|]; [apply VMP_ret'|].
      vmp_if; [apply VMP_take|].
      apply VMP_bind; [apply VMP_bounded|]. intros n. vmp_if; [apply VMP_ret'| apply VMP_fill].
  Qed.

                                                                                                                         
                                                                                                         
  Local Notation bytes := KitFacts.bytes_ok.

  Lemma choice_res : forall n Xdrv kb c F, vstable F ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) n)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ (n <> 0%N -> (r < n)%N)).
  Proof.
    intros n Xdrv kb c F HF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice. eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_u8 _ _ _ _ HF)|]. intros b.
    apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB. split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|].
    split; [exact HB|]. intros Hn. destruct (n =? 0)%N eqn:E; [apply N.eqb_eq in E; contradiction|].
    apply N.mod_lt. exact Hn.
  Qed.

  Lemma fill_res : forall n Xdrv kb c F, vstable F ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) n)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ bytes r).
  Proof.
    intros n Xdrv kb c F HF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill. apply dspecT_pure. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. cbv beta.
    destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x] eqn:E. cbn [fst snd].
                                                                                                 
    assert (Hb : bytes bs).
    { pose proof (ByteFacts.fill_bytes_ok (N.to_nat n) (d_rng d) [] KitFacts.bytes_ok_nil) as Hb0.
      replace bs with (fst (fill_bytes (N.to_nat n) (d_rng d) [])) by (rewrite E; reflexivity). exact Hb0. }
    split; [apply (DB_vm _ _ _ _ _ _ _ _ _ _ _ HF HB); vmeq_tac| exact Hb].
  Qed.

  Lemma take_res : forall L cap Xdrv kb c F, vstable F -> (forall d, F d -> bytes (d_prog d)) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) L cap)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ bytes r).
  Proof.
    intros L cap Xdrv kb c F HF HP. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_bounded _ _ _ _ _ _ HF)|]. intros want.
    apply dspecT_pure. intros d s mo RNG A k HB. split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. cbv beta zeta.
    cbn [fst snd]. split; [apply (DB_vm _ _ _ _ _ _ _ _ _ _ _ HF HB); vmeq_tac|].
    destruct HB as (_ & Hf & _). unfold zslice. apply KitFacts.bytes_ok_firstn. apply ByteFacts.bytes_ok_skipn.
    exact (HP _ Hf).
  Qed.

  Lemma hget_res : forall L kind Xdrv kb c F, vstable F -> (forall d, F d -> Forall ArmSpec.hbytes_ok (d_h d)) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) L kind)
           (fun g d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k
                                    /\ forall slot e, g = Some (slot, e) -> ArmSpec.hbytes_ok e).
  Proof.
    intros L kind Xdrv kb c F HF HH. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_choice _ _ _ _ _ HF)|]. intros start.
    apply dspecT_pure. intros d s mo RNG A k HB. split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. cbv beta.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d)) as [slot|]; cbn [fst snd].
    - split; [exact HB|]. intros slot' e E. injection E as E1 E2. subst slot' e.
      destruct HB as (_ & Hf & _). pose proof (HH d Hf) as Hb. rewrite Forall_forall in Hb.
      destruct (Nat.lt_ge_cases (N.to_nat slot) (length (d_h d))) as [Hi|Hi].
      + apply Hb. rewrite KitFacts.nthN_nth. apply nth_In. exact Hi.
      + rewrite KitFacts.nthN_nth, nth_overflow by exact Hi. apply ArmSpec.hbytes_ok_empty.
    - split; [exact HB|]. intros slot' e E. discriminate.
  Qed.

  Lemma stage_res : forall cap kind Xdrv kb c F, vstable F ->
    (forall d, F d -> bytes (d_prog d) /\ Forall ArmSpec.hbytes_ok (d_h d)) ->
    dspecT (DB Xdrv kb c F) (stageD (St:=PStateA) (ptr:=aptr) cap kind)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ bytes r).
  Proof.
    intros cap kind Xdrv kb c F HF HB0. unfold stageD. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_choice _ _ _ _ _ HF)|]. intros pick. cbv beta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun r d s mo RNG A k =>
      DB Xdrv kb c F d s mo RNG A k /\ forall bs, r = Some bs -> bytes bs).
    - destruct ((pick =? 0)%N && negb (kind =? 0))%bool.
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (hget_res _ _ _ _ _ _ HF (fun d Hf => proj2 (HB0 d Hf)))|].
        intros g. cbv beta. destruct g as [[slot e]|].
        * destruct (h_p e) as [o|] eqn:Ep.
          -- apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [HB He].
             split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. split; [exact HB|].
             intros bs Ebs. injection Ebs as Ebs. subst bs. specialize (He slot e eq_refl).
             unfold zfirstn. apply KitFacts.bytes_ok_firstn.
             destruct o as [bs0|bs0|z ds|z st]; cbn [zobj_bytes];
               [exact (He bs0 (or_introl Ep))| exact (He bs0 (or_intror Ep))
               | apply KitFacts.bytes_ok_nil| apply KitFacts.bytes_ok_nil].
          -- apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [HB _].
             split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| intros bs E; discriminate]].
        * apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [HB _].
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| intros bs E; discriminate]].
      + apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| intros bs E; discriminate]].
    - intros r. cbv beta. destruct r as [bs|].
      + apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [HB Hbs].
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| apply Hbs; reflexivity]].
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := DB Xdrv kb c F)
          (Q := fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ bytes r);
          [| intros d s mo RNG A k [HB _]; exact HB| intros x d s mo RNG A k H0; exact H0].
        destruct (pick =? 1)%N.
        * apply take_res; [exact HF| intros d Hf; exact (proj1 (HB0 d Hf))].
        * eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_bounded _ _ _ _ _ _ HF)|].
          intros n. cbv beta. destruct (n =? 0)%N.
          -- apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
             split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| apply KitFacts.bytes_ok_nil]].
          -- apply fill_res. exact HF.
  Qed.

                                                                                                                         
                                                                                                                     
                                                      
                                                                                                                         
  Local Notation ZSTEP := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).

                                     
  Definition HR (d : DS) : Prop := 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31.

  Lemma HR_vm : vstable HR.
  Proof. intros d d' Hr (_ & _ & _ & _ & Ha & _). unfold HR in *. rewrite Ha. exact Hr. Qed.

  Lemma vstable_and : forall F G, vstable F -> vstable G -> vstable (fun d => F d /\ G d).
  Proof. intros F G HF HG d d' [Hf Hg] Hv. split; [exact (HF _ _ Hf Hv)| exact (HG _ _ Hg Hv)]. Qed.

                                            
  Lemma DB_frame : forall Xdrv kb c c' (F F' : DS -> Prop) d s mo RNG A k, c' <= c -> (F d -> F' d) ->
    DB Xdrv kb c F d s mo RNG A k -> DB Xdrv kb c' F' d s mo RNG A k.
  Proof.
    intros Xdrv kb c c' F F' d s mo RNG A k Hc HF' (HD & Hf & H1 & H2).
    split; [exact HD| split; [exact (HF' Hf)| lia]].
  Qed.

  Lemma ret_frame {X} (a : X) Xdrv kb c c' (F F' : DS -> Prop) : c' <= c -> (forall d, F d -> F' d) ->
    dspecT (DB Xdrv kb c F) (retD a) (fun _ => DB Xdrv kb c' F').
  Proof.
    intros Hc HF'. apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact (DB_frame _ _ _ _ _ _ _ _ _ _ _ _ Hc (HF' d) HB)].
  Qed.

  Lemma ARM_T_of_DB : forall (CAPS : list (aptr * Z) -> DS -> Prop) KS c k, 0 <= c -> c <= KS ->
    (forall Xdrv kb, dspecT (DB Xdrv kb KS (fun d => CAPS Xdrv d /\ HR d)) (ZSTEP k) (fun _ => DB Xdrv kb c (CAPS Xdrv))) ->
    D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS KS ZSTEP k.
  Proof.
    intros CAPS KS c k Hc HcK Hm Xdrv kb. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (Hm Xdrv kb)| |].
    - intros d s mo RNG A kk (HD & HC & H1 & H2 & H3 & H4).
      split; [exact HD| split; [split; [exact HC| split; assumption]| split; assumption]].
    - intros x d s mo RNG A kk (HD & HC & H1 & H2). split; [exact HD| split; [exact HC| lia]].
  Qed.

                                               
  Lemma ARM_T_of_DB0 : forall (CAPS : list (aptr * Z) -> DS -> Prop) KS c k, 0 <= c -> c <= KS ->
    (forall Xdrv kb, dspecT (DB Xdrv kb KS (CAPS Xdrv)) (ZSTEP k) (fun _ => DB Xdrv kb c (CAPS Xdrv))) ->
    D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS KS ZSTEP k.
  Proof.
    intros CAPS KS c k Hc HcK Hm. apply (ARM_T_of_DB CAPS KS c k Hc HcK). intros Xdrv kb.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (Hm Xdrv kb)| |intros x d s mo RNG A kk H0; exact H0].
    intros d s mo RNG A kk (HD & (HC & _) & H1 & H2). split; [exact HD| split; [exact HC| split; assumption]].
  Qed.

  Lemma ARM_T_of_VMP : forall (CAPS : list (aptr * Z) -> DS -> Prop) KS k, 0 <= KS ->
    (forall Xdrv, vstable (CAPS Xdrv)) -> VMP (ZSTEP k) ->
    D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS KS ZSTEP k.
  Proof.
    intros CAPS KS k HKS HC Hv. apply (ARM_T_of_DB0 CAPS KS KS k HKS (Z.le_refl _)).
    intros Xdrv kb. exact (Hv _ _ _ _ (HC Xdrv)).
  Qed.

  Lemma VMP_arm0 : VMP (ZSTEP 0%N).
  Proof.
    cbn [z_stepD_all]. unfold op_info_r2. try unfold znote. try unfold zreport. cbv zeta.
    apply VMP_bind; [apply VMP_u32|]. intros sl.
    apply VMP_bind; [apply VMP_note|]. intros _.
    apply VMP_bind; [apply VMP_report|]. intros _.
    apply VMP_ret'.
  Qed.

  Lemma VMP_arm26 : VMP (ZSTEP 26%N).
  Proof.
    cbn [z_stepD_all]. unfold op_checksum, znote. cbv zeta.
    apply VMP_bind; [apply VMP_tget|]. intros t. cbv beta.
    vmp_if; [apply VMP_ret'|]. cbv zeta.
    apply VMP_bind; [apply VMP_stage|]. intros inb.
    apply VMP_bind; [apply VMP_bounded|]. intros ct.
    apply VMP_bind; [apply VMP_note|]. intros _.
    apply VMP_bind; [apply VMP_note|]. intros _.
    apply VMP_bind; [apply VMP_note|]. intros _.
    apply VMP_ret'.
  Qed.

  Theorem ARM_T_0 : forall CAPS, (forall Xdrv, vstable (CAPS Xdrv)) ->
    D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 0%N.
  Proof. intros CAPS HC. apply ARM_T_of_VMP; [lia| exact HC| exact VMP_arm0]. Qed.

  Theorem ARM_T_26 : forall CAPS, (forall Xdrv, vstable (CAPS Xdrv)) ->
    D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 26%N.
  Proof. intros CAPS HC. apply ARM_T_of_VMP; [lia| exact HC| exact VMP_arm26]. Qed.

                                                                                                                         
                                
                                                                                                                         
  Lemma kinc_range : forall n, 0 <= D17b.ASU.MokA.MokLogicA.kinc n <= 1.
  Proof. intros n. unfold D17b.ASU.MokA.MokLogicA.kinc, D17b.ASU.MokA.MokInvA.kinc. destruct (AsanCtrl.is_primary n); lia. Qed.

  Lemma nlarge_app : forall l1 l2, D17b.ASU.MokA.MokLogicA.nlarge (l1 ++ l2) = D17b.ASU.MokA.MokLogicA.nlarge l1 + D17b.ASU.MokA.MokLogicA.nlarge l2.
  Proof. intros l1 l2. induction l1 as [|[b req|t|b] l1 IH]; cbn [app D17b.ASU.MokA.MokLogicA.nlarge]; lia. Qed.

  Lemma nlarge_rev : forall l, D17b.ASU.MokA.MokLogicA.nlarge (rev l) = D17b.ASU.MokA.MokLogicA.nlarge l.
  Proof.
    intros l. induction l as [|e l IH]; [reflexivity|]. cbn [rev]. rewrite nlarge_app, IH.
    destruct e as [b req|t|b]; cbn [D17b.ASU.MokA.MokLogicA.nlarge]; lia.
  Qed.

  Lemma nlarge_nonneg : forall l, 0 <= D17b.ASU.MokA.MokLogicA.nlarge l.
  Proof.
    intros l. induction l as [|[b req|t|b] l IH]; cbn [D17b.ASU.MokA.MokLogicA.nlarge]; [lia| |lia|lia].
    pose proof (kinc_range req). lia.
  Qed.

  Lemma nlarge_le_nZA : forall l, D17b.ASU.MokA.MokLogicA.nlarge l <= Z.of_nat (ZLiftFacts.nZA l).
  Proof.
    intros l. induction l as [|[b req|t|b] l IH]; cbn [D17b.ASU.MokA.MokLogicA.nlarge ZLiftFacts.nZA]; [lia| |lia|lia].
    pose proof (kinc_range req). lia.
  Qed.

  Lemma nlarge_frees : forall l, ZLogFacts.frees_only l -> D17b.ASU.MokA.MokLogicA.nlarge l = 0.
  Proof.
    intros l Hl. induction Hl as [|e l He Hl IH]; [reflexivity|].
    destruct e as [b req|t|b]; cbn in He; [contradiction| contradiction|]. cbn [D17b.ASU.MokA.MokLogicA.nlarge]. exact IH.
  Qed.

  Lemma kill_nlarge_def : forall ds zc t sc cf a g,
    deflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) ds zc (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
    D17b.ASU.MokA.MokLogicA.nlarge (rev (ZHooksD.zg_log g)) = 0.
  Proof.
    intros ds zc t sc cf a g E.
    destruct (ZLogFacts.deflateEnd_log ZHooksD.req_fa ZHooksD.G0 ds zc (ZHooksD.mkG t sc cf [])) as [r Hr].
    rewrite Hr in E. injection E as Ea Eg. subst g.
    destruct (deflateStateCheck ds); cbn [ZHooksD.zg_log]; [reflexivity|].
    rewrite app_nil_r. apply nlarge_frees. apply Forall_rev. apply ZLogFacts.dend_frees_only.
  Qed.

  Lemma kill_nlarge_inf : forall st zc t sc cf a g,
    inflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st zc (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
    D17b.ASU.MokA.MokLogicA.nlarge (rev (ZHooksD.zg_log g)) = 0.
  Proof.
    intros st zc t sc cf a g E.
    destruct (ZLogFacts.inflateEnd_log ZHooksD.req_fa ZHooksD.G0 st zc (ZHooksD.mkG t sc cf [])) as [r Hr].
    rewrite Hr in E. injection E as Ea Eg. subst g.
    destruct (inflateStateCheck st); cbn [ZHooksD.zg_log]; [reflexivity|].
    rewrite app_nil_r. apply nlarge_frees. apply Forall_rev. apply ZLogFacts.iend_frees_only.
  Qed.

                                                                                       
  Definition rplay (d : DS) (log : list ZHooksD.zev) (ps : list aptr) (t : Z) : DS :=
    sd_alloc_n (sd_blocks d (D17b.ASU.MokA.MokLogicA.log_apply log ps (d_blocks d))) t.

                                                                                                                         
                                                                                                                        
                                                                                                                 
                                                                                                                      
                                                                                                                  
                                    
  Lemma zlift_DBa : forall A0 req garb m Xdrv kb c n d0 (Pd : Prop) (N : A0 -> Z) (F' : A0 -> DS -> Prop),
    0 <= c ->
    (Pd -> forall a g, m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])
                         = Prog.MRet (a, g) ->
       LOGOK Xdrv d0 (rev (ZHooksD.zg_log g)) /\ 0 <= N a /\ D17b.ASU.MokA.MokLogicA.nlarge (rev (ZHooksD.zg_log g)) + N a <= n
       /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) -> F' a (rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun a => DB Xdrv kb (c + N a) (F' a)).
  Proof.
    intros A0 req garb m Xdrv kb c n d0 Pd N F' Hc HL.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb];
      [| apply dspecT_false; intros d s mo RNG A k (_ & _ & _ & _ & H2); lia].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => Pd /\ (d = d0 /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb));
      [| intros d s mo RNG A k (Hd & HP & HD & H1 & H2); split; [exact HP| split; [exact Hd| split; assumption]]
       | intros x d s mo RNG A k H0; exact H0].
    apply dspecT_pure_pre. intros HP.
    unfold ZHooksD.zliftD.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun d1 d s mo RNG A k =>
      d1 = d0 /\ (d = d0 /\ DINV Xdrv d0 s mo RNG A k /\ k + (c + n) <= kb)).
    { apply D17b.ASU.MokA.MokLogicA.dspecT_get. intros d s mo RNG A k (-> & HD & H1).
      split; [exact (DINV_acct _ _ _ _ _ _ _ HD)| split; [reflexivity| split; [reflexivity| split; assumption]]]. }
    intros d1. apply dspecT_pure_pre. intros ->. cbv beta.
    destruct (m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []))
      as [[a g]|bs k0|code|k0] eqn:E;
      [| apply D17b.ASU.MokA.MokLogicA.dspecT_unr; intros d s mo RNG A k (_ & HD & _); exact (DINV_acct _ _ _ _ _ _ _ HD) ..].
    destruct (HL HP a g eq_refl) as (HLo & HN0 & HLn & HLF).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ d s mo RNG A k =>
      DINV Xdrv d s mo RNG A k /\ k + (c + N a) <= kb
      /\ exists ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) /\ d = sd_blocks d0 (D17b.ASU.MokA.MokLogicA.log_apply (rev (ZHooksD.zg_log g)) ps (d_blocks d0))).
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (RPR Xdrv (kb - (c + N a)) (rev (ZHooksD.zg_log g)) d0)| |].
      + intros d s mo RNG A k (-> & HD & Hk). split; [reflexivity|].
        pose proof (nlarge_nonneg (rev (ZHooksD.zg_log g))).
        split; [exact HD|]. split; [exact HLo|]. split; lia.
      + intros x d s mo RNG A k (HD & Hk & ps & Hlen & Hd). split; [exact HD|]. split; [lia| exists ps; split; [exact Hlen| exact Hd]].
    - intros ?. eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb (c + N a) (F' a)).
      + apply D17b.ASU.MokA.MokLogicA.dspecT_modify. intros d s mo RNG A k (HD & Hk & ps & Hlen & ->).
        split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
        split; [apply (DINV_blocks _ _ _ _ _ _ _ _ HD); reflexivity|].
        split; [exact (HLF ps Hlen)| split; assumption].
      + intros a'. apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
  Qed.

  Lemma zlift_DBR : forall A0 req garb m Xdrv kb c n d0 (Pd : Prop) (F' : A0 -> DS -> Prop),
    0 <= c ->
    (Pd -> forall a g, m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])
                         = Prog.MRet (a, g) ->
       LOGOK Xdrv d0 (rev (ZHooksD.zg_log g)) /\ D17b.ASU.MokA.MokLogicA.nlarge (rev (ZHooksD.zg_log g)) <= n
       /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) -> F' a (rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun a => DB Xdrv kb c (F' a)).
  Proof.
    intros A0 req garb m Xdrv kb c n d0 Pd F' Hc HL.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
      [apply (zlift_DBa A0 req garb m Xdrv kb c n d0 Pd (fun _ => 0) F' Hc)| intros d s mo RNG A k H0; exact H0|].
    - intros HP a g E. destruct (HL HP a g E) as (HLo & HLn & HLF). cbv beta.
      split; [exact HLo| split; [lia| split; [lia| exact HLF]]].
    - intros x d s mo RNG A k HB. cbv beta in HB. eapply DB_weak; [|exact HB]. lia.
  Qed.

  Lemma zlift_DB : forall A0 req garb m Xdrv kb c n d0 (Pd : Prop) (F' : DS -> Prop),
    0 <= c ->
    (Pd -> forall a g, m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])
                         = Prog.MRet (a, g) ->
       LOGOK Xdrv d0 (rev (ZHooksD.zg_log g)) /\ D17b.ASU.MokA.MokLogicA.nlarge (rev (ZHooksD.zg_log g)) <= n
       /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) -> F' (rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun _ => DB Xdrv kb c F').
  Proof.
    intros A0 req garb m Xdrv kb c n d0 Pd F' Hc HL. exact (zlift_DBR A0 req garb m Xdrv kb c n d0 Pd (fun _ => F') Hc HL).
  Qed.

                                                   
  Lemma zlift_DB' : forall A0 req garb m Xdrv kb c n (F : DS -> Prop),
    0 <= c ->
    (forall d0, F d0 -> forall a g,
       m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
       LOGOK Xdrv d0 (rev (ZHooksD.zg_log g)) /\ D17b.ASU.MokA.MokLogicA.nlarge (rev (ZHooksD.zg_log g)) <= n
       /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) -> F (rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    dspecT (DB Xdrv kb (c + n) F) (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun _ => DB Xdrv kb c F).
  Proof.
    intros A0 req garb m Xdrv kb c n F Hc HL. apply dspecT_pt. intros d0.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (zlift_DB A0 req garb m Xdrv kb c n d0 (F d0) F Hc (HL d0))| |].
    - intros d s mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
      split; [exact HD| split; assumption].
    - intros x d s mo RNG A k HB. exact HB.
  Qed.

                                                                                                                         
                                                       
  Definition zpush (L : dsl_limits) (n : N) (p : aptr) (d : DS) : DS :=
    sd_arena_calls (sd_live (sd_arena d ((p, Z.of_N (DSL_ARENA_HDR L + n)) :: d_arena d))
                            (d_live d + Z.of_N (DSL_ARENA_HDR L + n))) (N.succ (d_arena_calls d)).
                                                                 
  Definition libp (p : option zobj) : bool :=
    match p with Some (ZO_def _ _) | Some (ZO_inf _ _) => true | _ => false end.
  Definition hclr (i : N) (d : DS) : DS := sd_h d (set_nthN i (d_h d) h_empty).

  Record flaws (Xdrv : list (aptr * Z)) (F : DS -> Prop) : Prop := mkFlaws {
                                  
    fl_vm : vstable F;
                                                                                                
    fl_arena : forall n p d X, F d -> Permutation X (D17b.ASU.MokA.MokLogicA.dblocks Xdrv d) -> (n <= DSL_BUF_MAX Lz)%N ->
      (Z.to_N (d_live d) + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N ->
      REQOK X (Z.of_N (DSL_ARENA_HDR Lz + n)) /\ F (zpush Lz n p d);
                                                                                                                    
    fl_clr : forall d i, F d -> libp (h_p (nthN i (d_h d) h_empty)) = false -> F (hclr i d);
    fl_put : forall d i (e : handle zobj), F d -> h_kind (nthN i (d_h d) h_empty) = 0 -> libp (h_p e) = false ->
      h_kind e <> 0 -> ArmSpec.hbytes_ok e -> F (sd_h d (set_nthN i (d_h d) e));
                                                                                                 
    fl_kill_def : forall d i z ds a g, F d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      deflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) ds (mkZCall [] 0 z)
        (ZHooksD.mkG (d_alloc_n (hclr i d)) (d_sched32 (hclr i d)) (d_cfg (hclr i d)) []) = Prog.MRet (a, g) ->
      LOGOK Xdrv (hclr i d) (rev (ZHooksD.zg_log g))
      /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) -> F (rplay (hclr i d) (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g));
    fl_kill_inf : forall d i z st a g, F d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      inflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st (mkZCall [] 0 z)
        (ZHooksD.mkG (d_alloc_n (hclr i d)) (d_sched32 (hclr i d)) (d_cfg (hclr i d)) []) = Prog.MRet (a, g) ->
      LOGOK Xdrv (hclr i d) (rev (ZHooksD.zg_log g))
      /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) -> F (rplay (hclr i d) (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
  }.

                                                                                                                 
                                                              
  Record alaws (Xdrv : list (aptr * Z)) (F : DS -> Prop) : Prop := mkALaws {
    al_vm : vstable F;
    al_arena : forall n p d X, F d -> Permutation X (D17b.ASU.MokA.MokLogicA.dblocks Xdrv d) -> (n <= DSL_BUF_MAX Lz)%N ->
      (Z.to_N (d_live d) + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N ->
      REQOK X (Z.of_N (DSL_ARENA_HDR Lz + n)) /\ F (zpush Lz n p d)
  }.

  Lemma flaws_alaws : forall Xdrv F, flaws Xdrv F -> alaws Xdrv F.
  Proof. intros Xdrv F HF. constructor; [exact (fl_vm _ _ HF)| exact (fl_arena _ _ HF)]. Qed.

                                                                                                                         
                                                                                                                
  Lemma zalloc_DBa : forall n Xdrv kb c F, 0 <= c -> alaws Xdrv F ->
    dspecT (DB Xdrv kb (c + D17b.ASU.MokA.MokLogicA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) (amallocD RESV) Lz n) (fun _ => DB Xdrv kb c F).
  Proof.
    intros n Xdrv kb c F Hc HF. pose proof (kinc_range (Z.of_N (DSL_ARENA_HDR Lz + n))) as Hki.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb];
      [| apply dspecT_false; intros d s mo RNG A k (_ & _ & _ & H2); lia].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun d0 d s mo RNG A k =>
      d = d0 /\ DB Xdrv kb (c + D17b.ASU.MokA.MokLogicA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F d0 s mo RNG A k).
    { apply D17b.ASU.MokA.MokLogicA.dspecT_get. intros d s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [reflexivity| exact HB]]. }
    intros d0. cbv beta.
    destruct (DSL_BUF_MAX Lz <? n)%N eqn:E1.
    { apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [-> HB].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. eapply DB_weak; [|exact HB]. lia. }
    cbv zeta.
    destruct (DSL_LIVE_MAX Lz <? Z.to_N (d_live d0) + (DSL_ARENA_HDR Lz + n))%N eqn:E2.
    { apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [-> HB].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. eapply DB_weak; [|exact HB]. lia. }
    apply N.ltb_ge in E1. apply N.ltb_ge in E2.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun r d s mo RNG A k =>
      d = d0 /\ exists p, r = Some p /\ DB Xdrv kb c F (zpush Lz n p d0) s mo RNG A k).
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_liftP with
        (Pm := fun d s mo RNG A k =>
                 d = d0 /\ DB Xdrv kb (c + D17b.ASU.MokA.MokLogicA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F d0 s mo RNG A k)
        (Qm := fun d r s mo RNG A k => d = d0 /\ exists p, r = Some p /\ DB Xdrv kb c F (zpush Lz n p d0) s mo RNG A k).
      + intros d s mo RNG A k [-> ((X & HX & HI) & Hf & Hk1 & Hk2)].
        destruct (al_arena _ _ HF n 0%N d0 X Hf HX E1 E2) as [HR _].
        pose proof (AMR X (Z.of_N (DSL_ARENA_HDR Lz + n)) (kb - c) (psa_so s) HR s mo RNG A k) as HA.
        eapply tsafeQ_epost_mono; [apply HA; split; [exact HI| split; [reflexivity| split; lia]]|].
        intros p RNG' A' mo' _ (k' & Hk & p0 & Hp & HI' & Hk' & Hso). exists k'. split; [exact Hk|].
        split; [reflexivity|]. exists p0. split; [exact Hp|].
        destruct (al_arena _ _ HF n p0 d0 X Hf HX E1 E2) as [_ Hf'].
        split; [| split; [exact Hf'| split; lia]].
        exists ((p0, Z.of_N (DSL_ARENA_HDR Lz + n)) :: X). split; [| exact HI'].
        unfold D17b.ASU.MokA.MokLogicA.dblocks in HX |- *. unfold zpush. cbn [d_arena d_blocks sd_arena_calls sd_live sd_arena].
        apply Permutation_cons_app. exact HX.
      + intros d s mo RNG A k H0. exact H0.
      + intros d r s mo RNG A k [Hd Hq]. split; [|split; [exact Hd| exact Hq]].
        destruct Hq as (p & _ & HB). exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB).
    - intros r. destruct r as [p|].
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c F).
        * apply D17b.ASU.MokA.MokLogicA.dspecT_modify. intros d s mo RNG A k [-> (p1 & Hp & HB)]. injection Hp as <-.
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
        * intros ?. apply (VMP_ret' _ _ _ _ _ (al_vm _ _ HF)).
      + apply D17b.ASU.MokA.MokLogicA.dspecT_unr. intros d s mo RNG A k [_ (p1 & Hp & _)]. discriminate.
  Qed.

  Lemma zalloc_DB : forall n Xdrv kb c F, 0 <= c -> flaws Xdrv F ->
    dspecT (DB Xdrv kb (c + D17b.ASU.MokA.MokLogicA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) (amallocD RESV) Lz n) (fun _ => DB Xdrv kb c F).
  Proof. intros n Xdrv kb c F Hc HF. exact (zalloc_DBa n Xdrv kb c F Hc (flaws_alaws _ _ HF)). Qed.

  Lemma dup_DBa : forall p extra Xdrv kb c F, 0 <= c -> alaws Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup (T:=zt) (H:=zobj) (amallocD RESV) Lz p extra) (fun _ => DB Xdrv kb c F).
  Proof.
    intros p extra Xdrv kb c F Hc HF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup. cbv zeta.
    match goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply VMP_weak; [apply VMP_ret'| exact (al_vm _ _ HF)| lia]|].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (zalloc_DBa (lengthN p + extra) Xdrv kb c F Hc HF)| |].
      + intros d s mo RNG A k HB. eapply DB_weak; [|exact HB].
        pose proof (kinc_range (Z.of_N (DSL_ARENA_HDR Lz + (lengthN p + extra)))). lia.
      + intros x d s mo RNG A k HB. exact HB.
    - intros ok. apply (VMP_ret' _ _ _ _ _ (al_vm _ _ HF)).
  Qed.

  Lemma dup_DB : forall p extra Xdrv kb c F, 0 <= c -> flaws Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup (T:=zt) (H:=zobj) (amallocD RESV) Lz p extra) (fun _ => DB Xdrv kb c F).
  Proof. intros p extra Xdrv kb c F Hc HF. exact (dup_DBa p extra Xdrv kb c F Hc (flaws_alaws _ _ HF)). Qed.

                                                                             
  Lemma dup_resa : forall p extra Xdrv kb c F, 0 <= c -> alaws Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup (T:=zt) (H:=zobj) (amallocD RESV) Lz p extra)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ forall bs, r = Some bs -> bytes bs).
  Proof.
    intros p extra Xdrv kb c F Hc HF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup. cbv zeta.
    match goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
    { apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB. split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|].
      split; [eapply DB_weak; [|exact HB]; lia| intros bs E; discriminate]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c F).
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (zalloc_DBa (lengthN p + extra) Xdrv kb c F Hc HF)| |].
      + intros d s mo RNG A k HB. eapply DB_weak; [|exact HB].
        pose proof (kinc_range (Z.of_N (DSL_ARENA_HDR Lz + (lengthN p + extra)))). lia.
      + intros x d s mo RNG A k HB. exact HB.
    - intros ok. apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB|]].
      intros bs E. destruct ok; [|discriminate]. injection E as E. subst bs.
      apply KitFacts.bytes_ok_app; [exact (map_byte_of_bytes p)|].
      rewrite KitFacts.repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
  Qed.

  Lemma dup_res : forall p extra Xdrv kb c F, 0 <= c -> flaws Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup (T:=zt) (H:=zobj) (amallocD RESV) Lz p extra)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ forall bs, r = Some bs -> bytes bs).
  Proof. intros p extra Xdrv kb c F Hc HF. exact (dup_resa p extra Xdrv kb c F Hc (flaws_alaws _ _ HF)). Qed.

                                                        
  Lemma dspecT_pure_r {X} (Pp : Prop) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokPrimA.Prim.MD X) (P : DS -> tassn) (Q : X -> DS -> tassn) :
    (Pp -> dspecT P m Q) -> dspecT (fun d s mo RNG A k => P d s mo RNG A k /\ Pp) m Q.
  Proof. intros Hm d s mo RNG A k [HP Hp]. exact (Hm Hp d s mo RNG A k HP). Qed.

                                            
  Lemma hbytes_obj_of_kind : forall kind bs n, bytes bs ->
    ArmSpec.hbytes_ok {| h_kind := kind; h_p := Some (obj_of_kind kind bs); h_n := n |}.
  Proof.
    intros kind bs n Hb bs1 [E|E]; cbn [h_p] in E; unfold obj_of_kind in E;
      destruct (kind =? K_ZBUF); inversion E; subst; exact Hb.
  Qed.

                                                                                                                         
                                                                                                       
  Local Notation KILLD := (z_killD (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)).

  Lemma nthN_set_same : forall {A} n (l : list A) (v : A), nthN n (set_nthN n l v) v = v.
  Proof.
    intros A n l. revert n. induction l as [|x t IH]; intros n v; [reflexivity|]. cbn [set_nthN].
    destruct (n =? 0)%N eqn:E; cbn [nthN]; rewrite E; [reflexivity| apply IH].
  Qed.

                                                                          
  Lemma hclr_kind : forall i d, h_kind (nthN i (d_h (hclr i d)) h_empty) = 0.
  Proof. intros i d. unfold hclr. cbn [d_h sd_h]. rewrite nthN_set_same. reflexivity. Qed.

  Lemma hclear_DB : forall slot Xdrv kb c F d0, 0 <= c -> flaws Xdrv F ->
    dspecT (fun d s mo RNG A k => d = d0 /\ DB Xdrv kb c F d s mo RNG A k)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear KILLD slot)
           (fun _ => DB Xdrv kb c (fun d' => F d' /\ h_kind (nthN slot (d_h d') h_empty) = 0)).
  Proof.
    intros slot Xdrv kb c F d0 Hc HF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun e d s mo RNG A k =>
      e = nthN slot (d_h d0) h_empty /\ (d = d0 /\ DB Xdrv kb c F d0 s mo RNG A k)).
    { apply dspecT_pure. intros d s mo RNG A k [-> HB].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| cbn [fst snd]; split; [reflexivity| split; [reflexivity| exact HB]]]. }
    intros e. apply dspecT_pure_pre. intros ->. cbv beta.
    destruct (h_kind (nthN slot (d_h d0) h_empty) =? 0) eqn:Ek.
    { apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [-> (HD & Hf & H1 & H2)].
      split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
      split; [exact HD| split; [split; [exact Hf| apply Z.eqb_eq; exact Ek]| split; assumption]]. }
    destruct (h_p (nthN slot (d_h d0) h_empty)) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st]|].
    3: {                                                                    
      eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ d s mo RNG A k =>
        d = hclr slot d0 /\ F d0 /\ DINV Xdrv d s mo RNG A k /\ k + (c + 0) <= kb /\ kb <= K_SEC).
      - apply D17b.ASU.MokA.MokLogicA.dspecT_modify. intros d s mo RNG A k [-> (HD & Hf & H1 & H2)].
        split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|]. split; [reflexivity|]. split; [exact Hf|].
        split; [apply (DINV_blocks _ d0); [exact HD| reflexivity| reflexivity]| split; lia].
      - intros ?. cbn [z_killD]. unfold zkillD_def.
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
        + apply (zlift_DB _ ZHooksD.req_fa ZHooksD.G0 (fun hk => deflateEnd_m hk ds (mkZCall [] 0 z)) Xdrv kb c 0
                          (hclr slot d0) (F d0) (fun d' => F d' /\ h_kind (nthN slot (d_h d') h_empty) = 0) Hc).
          intros Hf a1 g1 E1. destruct (fl_kill_def _ _ HF d0 slot z ds a1 g1 Hf Ep E1) as [HLo HLF].
          split; [exact HLo|]. split; [rewrite (kill_nlarge_def _ _ _ _ _ _ _ E1); lia|].
          intros ps Hlen. split; [exact (HLF ps Hlen)| exact (hclr_kind slot d0)].
        + intros ?. apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB]. }
    3: {                        
      eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ d s mo RNG A k =>
        d = hclr slot d0 /\ F d0 /\ DINV Xdrv d s mo RNG A k /\ k + (c + 0) <= kb /\ kb <= K_SEC).
      - apply D17b.ASU.MokA.MokLogicA.dspecT_modify. intros d s mo RNG A k [-> (HD & Hf & H1 & H2)].
        split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|]. split; [reflexivity|]. split; [exact Hf|].
        split; [apply (DINV_blocks _ d0); [exact HD| reflexivity| reflexivity]| split; lia].
      - intros ?. cbn [z_killD]. unfold zkillD_inf.
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
        + apply (zlift_DB _ ZHooksD.req_fa ZHooksD.G0 (fun hk => inflateEnd_m hk st (mkZCall [] 0 z)) Xdrv kb c 0
                          (hclr slot d0) (F d0) (fun d' => F d' /\ h_kind (nthN slot (d_h d') h_empty) = 0) Hc).
          intros Hf a1 g1 E1. destruct (fl_kill_inf _ _ HF d0 slot z st a1 g1 Hf Ep E1) as [HLo HLF].
          split; [exact HLo|]. split; [rewrite (kill_nlarge_inf _ _ _ _ _ _ _ E1); lia|].
          intros ps Hlen. split; [exact (HLF ps Hlen)| exact (hclr_kind slot d0)].
        + intros ?. apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB]. }
    all:                                                                                    
      eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with
        (Q1 := fun _ => DB Xdrv kb c (fun d' => F d' /\ h_kind (nthN slot (d_h d') h_empty) = 0));
      [ apply D17b.ASU.MokA.MokLogicA.dspecT_modify; intros d s mo RNG A k [-> (HD & Hf & H1 & H2)];
        split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|];
        split; [apply (DINV_blocks _ d0); [exact HD| reflexivity| reflexivity]|];
        split; [split; [apply (fl_clr _ _ HF); [exact Hf| rewrite Ep; reflexivity]| exact (hclr_kind slot d0)]
               | split; assumption]
      | intros ?; cbn [z_killD]; apply D17b.ASU.MokA.MokLogicA.dspecT_ret; intros d s mo RNG A k HB;
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB] ].
  Qed.

  Lemma hclear_DB' : forall slot Xdrv kb c F, 0 <= c -> flaws Xdrv F ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear KILLD slot) (fun _ => DB Xdrv kb c F).
  Proof.
    intros slot Xdrv kb c F Hc HF. apply dspecT_pt. intros d0.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (hclear_DB slot Xdrv kb c F d0 Hc HF)| intros d s mo RNG A k H0; exact H0|].
    intros x d s mo RNG A k (HD & (Hf & _) & H1 & H2). split; [exact HD| split; [exact Hf| split; assumption]].
  Qed.

                                                               
  Lemma hput_DB : forall L kind p n Xdrv kb c F, 0 <= c -> flaws Xdrv F -> libp p = false -> kind <> 0 ->
    ArmSpec.hbytes_ok {| h_kind := kind; h_p := p; h_n := n |} ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput L KILLD kind p n) (fun _ => DB Xdrv kb c F).
  Proof.
    intros L kind p n Xdrv kb c F Hc HF Hl Hk Hb. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_choice _ _ _ _ _ (fl_vm _ _ HF))|]. intros slot.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply dspecT_pt. intros d0. apply (hclear_DB slot Xdrv kb c F d0 Hc HF). }
    intros ?. eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c F).
    - apply D17b.ASU.MokA.MokLogicA.dspecT_modify. intros d s mo RNG A k (HD & (Hf & Hk0) & H1 & H2).
      split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
      split; [apply (DINV_blocks _ d); [exact HD| reflexivity| reflexivity]|].
      split; [apply (fl_put _ _ HF); [exact Hf| exact Hk0| exact Hl| cbn; exact Hk| exact Hb]| split; assumption].
    - intros ?. apply (VMP_ret' _ _ _ _ _ (fl_vm _ _ HF)).
  Qed.

                                                                                                                      
                                                                                                           
                                                                                                                  
  Lemma hput_lib_DB : forall kind p n Xdrv kb c (F : DS -> Prop) (G : N -> DS -> Prop), 0 <= c -> flaws Xdrv F ->
    (forall d i, F d -> h_kind (nthN i (d_h d) h_empty) = 0 -> (i < 16)%N ->
       G i (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := p; h_n := n |}))) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput Lz KILLD kind p n) (fun slot => DB Xdrv kb c (G slot)).
  Proof.
    intros kind p n Xdrv kb c F G Hc HF HG. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (choice_res _ _ _ _ _ (fl_vm _ _ HF))|]. intros slot. cbv beta.
    apply dspecT_pure_r. intros Hs.
    assert (H16 : DSL_HANDLES Lz = 16%N) by reflexivity. rewrite H16 in Hs. specialize (Hs ltac:(discriminate)).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply dspecT_pt. intros d0. apply (hclear_DB slot Xdrv kb c F d0 Hc HF). }
    intros ?. eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c (G slot)).
    - apply D17b.ASU.MokA.MokLogicA.dspecT_modify. intros d s mo RNG A k (HD & (Hf & Hk0) & H1 & H2).
      split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
      split; [apply (DINV_blocks _ d); [exact HD| reflexivity| reflexivity]|].
      split; [exact (HG d slot Hf Hk0 Hs)| split; assumption].
    - intros ?. apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
  Qed.

  Lemma hdrop_DB : forall L kind Xdrv kb c F, 0 <= c -> flaws Xdrv F ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop L KILLD kind) (fun _ => DB Xdrv kb c F).
  Proof.
    intros L kind Xdrv kb c F Hc HF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_choice _ _ _ _ _ (fl_vm _ _ HF))|]. intros start.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_get _ _ _ _ (fl_vm _ _ HF))|]. intros d0. cbv beta.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d0)) as [slot|];
      [|apply (VMP_ret' _ _ _ _ _ (fl_vm _ _ HF))].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (hclear_DB' slot Xdrv kb c F Hc HF)|].
    intros ?. apply (VMP_ret' _ _ _ _ _ (fl_vm _ _ HF)).
  Qed.

                                                                                                 
  Lemma hstore_DB : forall slot kind o n Xdrv kb c F,
    (forall d, F d -> F (sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some o; h_n := n |}))) ->
    dspecT (DB Xdrv kb c F) (hstore (St:=PStateA) (ptr:=aptr) slot kind o n) (fun _ => DB Xdrv kb c F).
  Proof.
    intros slot kind o n Xdrv kb c F HS. unfold hstore. apply D17b.ASU.MokA.MokLogicA.dspecT_modify.
    intros d s mo RNG A k (HD & Hf & H1 & H2). split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
    split; [apply (DINV_blocks _ d); [exact HD| reflexivity| reflexivity]|].
    split; [exact (HS d Hf)| split; assumption].
  Qed.

                                                                          
  Lemma keep_DB : forall kind p Xdrv kb c F, 0 <= c -> flaws Xdrv F -> kind <> 0 ->
    dspecT (DB Xdrv kb (c + 1) F) (keepD (amallocD RESV) afreeD kind p) (fun _ => DB Xdrv kb c F).
  Proof.
    intros kind p Xdrv kb c F Hc HF Hk. unfold keepD.
    destruct p as [|b0 p0]; [apply VMP_weak; [apply VMP_ret'| exact (fl_vm _ _ HF)| lia]|]. cbv beta iota zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (dup_res _ 0 Xdrv kb c F Hc HF)|]. intros q. cbv beta.
    destruct q as [bs|].
    2: { apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [HB _].
         split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB]. }
    apply dspecT_pure_r. intros Hbs. specialize (Hbs bs eq_refl).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (hput_DB Lz kind _ _ Xdrv kb c F Hc HF);
         [unfold libp, obj_of_kind; destruct (kind =? K_ZBUF); reflexivity| exact Hk| exact (hbytes_obj_of_kind _ _ _ Hbs)]|].
    intros ?. apply (VMP_ret' _ _ _ _ _ (fl_vm _ _ HF)).
  Qed.

                                                                                                                         
                                                                            
                                                                                                                         
  Theorem ARM_T_25 : forall CAPS, (forall Xdrv, flaws Xdrv (CAPS Xdrv)) ->
    D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 25%N.
  Proof.
    intros CAPS HF. apply (ARM_T_of_DB0 CAPS 8 8); [lia| lia|]. intros Xdrv kb.
    pose proof (fl_vm _ _ (HF Xdrv)) as Hv.
    cbn [z_stepD_all]. unfold op_end, znote.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_flag _ _ _ _ Hv)|]. intros which.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (hdrop_DB Lz _ Xdrv kb 8 _ ltac:(lia) (HF Xdrv))|]. intros dropped.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_note _ _ _ _ _ _ Hv)|]. intros ?. apply (VMP_ret' _ _ _ _ _ Hv).
  Qed.

  Theorem ARM_T_27 : forall CAPS, (forall Xdrv, flaws Xdrv (CAPS Xdrv)) ->
    D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 27%N.
  Proof.
    intros CAPS HF. apply (ARM_T_of_DB0 CAPS 8 7); [lia| lia|]. intros Xdrv kb.
    pose proof (fl_vm _ _ (HF Xdrv)) as Hv.
    cbn [z_stepD_all]. unfold op_mutate, znote, zreport. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_flag _ _ _ _ Hv)|]. intros kf.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_choice _ _ _ _ _ Hv)|]. intros mode.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_hget _ _ _ _ _ _ Hv)|]. intros g. cbv beta.
    destruct g as [[slot e]|]; [destruct (h_p e) as [o|]|]; cbv beta iota;
      [| apply VMP_weak; [apply VMP_ret'| exact Hv| lia] ..].
    match goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply VMP_weak; [apply VMP_ret'| exact Hv| lia]|].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_u16 _ _ _ _ Hv)|]. intros o16.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_u16 _ _ _ _ Hv)|]. intros l16.
                                           
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (choice_res _ _ _ _ _ Hv)|]. intros mk. cbv beta.
    apply dspecT_pure_r. intros Hmk. specialize (Hmk ltac:(discriminate)).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (dup_res _ 0 Xdrv kb 7 _ ltac:(lia) (HF Xdrv))|]. intros cpy. cbv beta.
    destruct cpy as [copy|].
    2: { apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [HB _].
         split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB]. }
    apply dspecT_pure_r. intros Hcp. specialize (Hcp copy eq_refl).
                                          
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun r d s mo RNG A k =>
      DB Xdrv kb 7 (CAPS Xdrv) d s mo RNG A k /\ bytes (fst r)).
    { match goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      { apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB|]]. cbn [fst].
        apply ByteFacts.bytes_ok_set_nthN; [exact Hcp|].
        apply ByteFacts.lxor_byte; [apply ByteFacts.bytes_ok_nthN; [exact Hcp| lia]| lia]. }
      match goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      { eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (fill_res _ _ _ _ _ Hv)|]. intros fb.
        apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [HB Hfb].
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB|]]. cbn [fst].
        apply KitFacts.bytes_ok_app; [apply KitFacts.bytes_ok_firstn; exact Hcp|].
        apply KitFacts.bytes_ok_app; [exact Hfb| apply ByteFacts.bytes_ok_skipn; exact Hcp]. }
      apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| exact Hcp]]. }
    intros [copy' lenr]. cbv beta iota. cbn [fst]. apply dspecT_pure_r. intros Hb'.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_note _ _ _ _ _ _ Hv)|]. intros ?.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_report _ _ _ _ _ _ _ _ Hv)|]. intros ?.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (hput_DB Lz _ _ _ Xdrv kb 7 _ ltac:(lia) (HF Xdrv));
         [destruct kf; reflexivity| destruct kf; cbv [K_ZBUF K_RAW]; lia| exact (hbytes_obj_of_kind _ _ _ Hb')]|].
    intros ?. apply (VMP_ret' _ _ _ _ _ Hv).
  Qed.

                                                                                                                        
                                                                                                                
                                                                                                                     
                                  
  Definition LIBF2 (CAPS : list (aptr * Z) -> DS -> Prop) : Prop :=
    forall Xdrv (d : DS) es (g : ZHooksD.zghost) k, CAPS Xdrv d ->
      0 <= d_alloc_n d -> d_alloc_n d + 5 < 2 ^ 32 ->
      ZLogCompress.allocs_only es -> Forall ZLiftFacts.req_okT es -> (ZLiftFacts.nZA es <= 5)%nat ->
      rev (ZHooksD.zg_log g) = es ++ ZLogCompress.frees_of es ->
      ZHooksD.zg_tick g = ZLiftFacts.ticks k (d_alloc_n d) -> (k <= 5)%nat ->
      LOGOK Xdrv d (rev (ZHooksD.zg_log g))
      /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) ->
           CAPS Xdrv (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)).

                                                             
  Lemma nlarge_lifo : forall es, D17b.ASU.MokA.MokLogicA.nlarge (es ++ ZLogCompress.frees_of es) <= Z.of_nat (ZLiftFacts.nZA es).
  Proof.
    intros es. pose proof (nlarge_le_nZA (es ++ ZLogCompress.frees_of es)) as Hle.
    rewrite ZLiftFacts.nZA_app, ZLogCompress.nZA_frees_of, Nat.add_0_r in Hle. exact Hle.
  Qed.

                                                                                                        
  Definition CAPS_BYTES (CAPS : list (aptr * Z) -> DS -> Prop) : Prop :=
    forall Xdrv d, CAPS Xdrv d -> bytes (d_prog d) /\ Forall ArmSpec.hbytes_ok (d_h d).

  Theorem ARM_T_1 : forall CAPS, (forall Xdrv, flaws Xdrv (CAPS Xdrv)) -> LIBF2 CAPS -> CAPS_BYTES CAPS ->
    D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 1%N.
  Proof.
    intros CAPS HF HL HCB. apply (ARM_T_of_DB CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    pose proof (fl_vm _ _ (HF Xdrv)) as Hv.
    pose proof (vstable_and _ _ Hv HR_vm) as HvR.
    cbn [z_stepD_all]. unfold op_compress, znote, zreport. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_tget _ _ _ _ HvR)|]. intros t. cbv beta.
    match goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply ret_frame; [lia| intros d [Hc _]; exact Hc]|].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (stage_res _ _ _ _ _ _ HvR (fun d Hf => HCB Xdrv d (proj1 Hf)))|].
    intros inb. cbv beta. apply dspecT_pure_r. intros Hinb.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_flag _ _ _ _ HvR)|]. intros f1.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun dl d s mo RNG A k =>
      DB Xdrv kb 8 (fun d => CAPS Xdrv d /\ HR d) d s mo RNG A k /\ 0 <= dl).
    { destruct f1.
      - apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB|]].
        match goal with |- 0 <= (if ?b then _ else _) => destruct b end;
          [lia| apply ZArmsFacts12.compressBound_nonneg].
      - eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_bounded _ _ _ _ _ _ HvR)|]. intros b.
        apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| lia]]. }
    intros dlen. cbv beta. apply dspecT_pure_r. intros Hdl.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_choice _ _ _ _ _ HvR)|]. intros lv.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_flag _ _ _ _ HvR)|]. intros f2.
                                                                                                                
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 1 (CAPS Xdrv)).
    { apply dspecT_pt. intros d0. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq.
      { apply (zlift_DB _ ZHooksD.req_zc ZHooksD.G0 _ Xdrv kb 1 5 d0 (CAPS Xdrv d0 /\ HR d0) (CAPS Xdrv)); [lia|].
        intros [HC [Ht0 Ht1]] a g E.
        assert (E2 : exists lvl, compress2_m (ZHooksD.hooksD ZHooksD.req_zc ZHooksD.G0) dlen inb lvl
                                   (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g))
          by (destruct f2; eexists; exact E).
        clear E. destruct E2 as [lvl E2].
        destruct (ZLogCompress.compress2_run (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) dlen inb lvl)
          as (a0 & g0 & E0 & _ & _ & (k & Htk & Hk) & es & fr & HA & HRq & Hn & _ & HLg & HB).
        pose proof (eq_trans (eq_sym E0) E2) as Eq. injection Eq as Ea Eg. subst a g.
        destruct (HB Hdl Hinb) as (Hfr & _). subst fr.
        assert (Ht5 : d_alloc_n d0 + 5 < 2 ^ 32) by (assert (2 ^ 31 < 2 ^ 32) by (vm_compute; reflexivity); lia).
        destruct (HL Xdrv d0 es g0 k HC Ht0 Ht5 HA HRq Hn HLg Htk Hk) as [HLo HLF].
        split; [exact HLo|]. split; [|exact HLF].
        rewrite HLg. pose proof (nlarge_lifo es). lia. }
      { intros d s mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
        split; [exact HD| split; lia]. }
      { intros x d s mo RNG A k HB. exact HB. } }
    intros [[rc0 out] dlen']. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_note _ _ _ _ _ _ Hv)|]. intros ?.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 0 (CAPS Xdrv)).
    { match goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      - eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_report _ _ _ _ _ _ _ _ Hv)|]. intros ?.
        apply (keep_DB K_ZBUF out Xdrv kb 0 _ ltac:(lia) (HF Xdrv)). cbv [K_ZBUF]. lia.
      - apply VMP_weak; [apply VMP_note| exact Hv| lia]. }
    intros ?. apply (VMP_ret' _ _ _ _ _ Hv).
  Qed.

  Theorem ARM_T_2 : forall CAPS, (forall Xdrv, flaws Xdrv (CAPS Xdrv)) -> LIBF2 CAPS ->
    D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 2%N.
  Proof.
    intros CAPS HF HL. apply (ARM_T_of_DB CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    pose proof (fl_vm _ _ (HF Xdrv)) as Hv.
    pose proof (vstable_and _ _ Hv HR_vm) as HvR.
    cbn [z_stepD_all]. unfold op_uncompress, znote, zreport. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_tget _ _ _ _ HvR)|]. intros t. cbv beta.
    match goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply ret_frame; [lia| intros d [Hc _]; exact Hc]|].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_stage _ _ _ _ _ _ HvR)|]. intros inb.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_bounded _ _ _ _ _ _ HvR)|]. intros dl.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_flag _ _ _ _ HvR)|]. intros two.
                                                                                    
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 1 (CAPS Xdrv)).
    { apply dspecT_pt. intros d0. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq.
      { apply (zlift_DB _ ZHooksD.req_zc ZHooksD.G0 _ Xdrv kb 1 2 d0 (CAPS Xdrv d0 /\ HR d0) (CAPS Xdrv)); [lia|].
        intros [HC [Ht0 Ht1]] a g E.
        destruct (ZLogUncompress.uncompress2_run (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) (Z.of_N dl) inb (zlength inb))
          as (a0 & g0 & E0 & _ & _ & (k & Htk & Hk) & es & HA & HRq & Hn & HLg).
        pose proof (eq_trans (eq_sym E0) E) as Eq. injection Eq as Ea Eg. subst a g.
        assert (Ht5 : d_alloc_n d0 + 5 < 2 ^ 32) by (assert (2 ^ 31 < 2 ^ 32) by (vm_compute; reflexivity); lia).
        destruct (HL Xdrv d0 es g0 k HC Ht0 Ht5 HA HRq ltac:(lia) HLg Htk ltac:(lia)) as [HLo HLF].
        split; [exact HLo|]. split; [|exact HLF].
        rewrite HLg. pose proof (nlarge_lifo es). lia. }
      { intros d s mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
        split; [exact HD| split; lia]. }
      { intros x d s mo RNG A k HB. exact HB. } }
    intros [[[rc0 out] dlen'] slen']. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_note _ _ _ _ _ _ Hv)|]. intros ?.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 0 (CAPS Xdrv)).
    { match goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      - eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (VMP_report _ _ _ _ _ _ _ _ Hv)|]. intros ?.
        apply (keep_DB K_RAW out Xdrv kb 0 _ ltac:(lia) (HF Xdrv)). cbv [K_RAW]. lia.
      - apply VMP_weak; [apply VMP_ret'| exact Hv| lia]. }
    intros ?. apply (VMP_ret' _ _ _ _ _ Hv).
  Qed.
End Prim.
