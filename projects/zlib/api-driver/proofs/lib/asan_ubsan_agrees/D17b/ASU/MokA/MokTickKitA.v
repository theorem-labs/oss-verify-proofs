                                                                                                                     
                                                                                
                                                                                                               
                                                 
                                                                             
                                                                                                                   
                                                                                            
                                                                                  
                                                                                                                      
                     
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateHead.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogUncompress.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Tick.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

  Local Notation DS := (dstate aptr zt zobj).
  Local Notation MD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptr zt zobj).
  Local Notation ZSTEP := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  Local Notation KILLD := (z_killD (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)).

                                                                               
  Definition TK {X} (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD X) (n : Z) : Prop :=
    forall (d : DS) s, 0 <= d_alloc_n d -> d_alloc_n d + n < 2 ^ 32 ->
      Keeps.tall (fun p => d_alloc_n d <= d_alloc_n (snd (fst p)) <= d_alloc_n d + n) (m d s).

                                                                                                                         
                             
                                                                                                                         
  Lemma tall_true : forall {R} (t : itree node (exc R)), Keeps.tall (fun _ => True) t.
  Proof. intros R t. induction t as [[|r]|n k IH]; cbn; [exact I| exact I| exact IH]. Qed.

  Lemma TK_mono {X} (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD X) n n' : TK m n -> n <= n' -> TK m n'.
  Proof.
    intros Hm Hn d s H0 H1. eapply Keeps.tall_mono; [exact (Hm d s H0 ltac:(lia))|].
    intros p Hp. cbv beta in Hp |- *. lia.
  Qed.

  Lemma TK_ret {X} (a : X) : TK (retD a) 0.
  Proof. intros d s H0 H1. unfold retD, mret. cbn. lia. Qed.

  Lemma TK_ret' {X} (a : X) : TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) 0.
  Proof. apply TK_ret. Qed.

  Lemma TK_bind {X Y} (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD X) (f : X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD Y) n1 n2 n :
    TK m n1 -> (forall x, TK (f x) n2) -> 0 <= n2 -> n1 + n2 <= n -> TK (bindD m f) n.
  Proof.
    intros Hm Hf Hn2 Hn d s H0 H1. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (Hm d s H0 ltac:(lia))|]. intros p Hp. cbv beta in Hp.
    eapply Keeps.tall_mono; [exact (Hf (fst (fst p)) (snd (fst p)) (snd p) ltac:(lia) ltac:(lia))|].
    intros q Hq. cbv beta in Hq |- *. lia.
  Qed.

  Lemma TK_bind0 {X Y} (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD X) (f : X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD Y) : TK m 0 -> (forall x, TK (f x) 0) -> TK (bindD m f) 0.
  Proof. intros Hm Hf. exact (TK_bind m f 0 0 0 Hm Hf ltac:(lia) ltac:(lia)). Qed.

                                            
  Lemma TK_bind_l {X Y} (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD X) (f : X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD Y) n : TK m 0 -> (forall x, TK (f x) n) -> 0 <= n -> TK (bindD m f) n.
  Proof. intros Hm Hf Hn. exact (TK_bind m f 0 n n Hm Hf Hn ltac:(lia)). Qed.

  Lemma TK_bind_r {X Y} (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD X) (f : X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD Y) n : TK m n -> (forall x, TK (f x) 0) -> TK (bindD m f) n.
  Proof. intros Hm Hf. exact (TK_bind m f n 0 n Hm Hf ltac:(lia) ltac:(lia)). Qed.

  Lemma TK_get : TK getD 0.
  Proof. intros d s H0 H1. unfold getD, mret. cbn. lia. Qed.

                                                       
  Lemma TK_getk {X} (f : DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD X) n :
    (forall d s, 0 <= d_alloc_n d -> d_alloc_n d + n < 2 ^ 32 ->
       Keeps.tall (fun p => d_alloc_n d <= d_alloc_n (snd (fst p)) <= d_alloc_n d + n) (f d d s)) ->
    TK (bindD getD f) n.
  Proof. intros Hf d s H0 H1. unfold bindD, getD, mbind, mret. cbn. exact (Hf d s H0 H1). Qed.

  Lemma TK_modify (f : DS -> DS) : (forall d, d_alloc_n (f d) = d_alloc_n d) -> TK (modifyD f) 0.
  Proof. intros Hf d s H0 H1. unfold modifyD, mret. cbn. rewrite Hf. lia. Qed.

  Lemma TK_modify' (f : DS -> DS) : (forall d, d_alloc_n (f d) = d_alloc_n d) -> TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) 0.
  Proof. apply TK_modify. Qed.

  Lemma TK_pure {X} (f : DS -> X * DS) : (forall d, d_alloc_n (snd (f d)) = d_alloc_n d) -> TK (pureD f) 0.
  Proof. intros Hf d s H0 H1. unfold pureD, mret. cbn. rewrite Hf. lia. Qed.

  Lemma TK_liftP {X} (m : Monad.M PStateA X) : TK (liftP m) 0.
  Proof.
    intros d s H0 H1. unfold liftP, mbind, mret. cbv beta.
    eapply Keeps.tall_ebind; [apply tall_true|]. intros p _. cbn. lia.
  Qed.

  Lemma TK_unr {X} : TK (unrD (A:=X)) 0.
  Proof. intros d s H0 H1. exact I. Qed.

  Ltac tk_if := cbv beta zeta; match goal with |- TK (if ?b then _ else _) _ => destruct b end.

                                                                                                                         
                                           
                                                                                                                         
  Lemma TK_u8 : TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)) 0.
  Proof. apply TK_pure. intros d. cbv beta. destruct (d_fe d <=? d_pc d); reflexivity. Qed.

  Lemma TK_u16 : TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)) 0.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16. apply TK_bind0; [apply TK_u8| intros a; apply TK_bind0; [apply TK_u8| intros b; apply TK_ret']]. Qed.

  Lemma TK_u32 : TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)) 0.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32. apply TK_bind0; [apply TK_u16| intros a; apply TK_bind0; [apply TK_u16| intros b; apply TK_ret']]. Qed.

  Lemma TK_flag : TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)) 0.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag. apply TK_bind0; [apply TK_get|]. intros d0. apply TK_bind0.
    - tk_if; [|apply TK_ret'].
      apply TK_bind0; [apply TK_u8| intros b; apply TK_modify'; intros d; reflexivity].
    - intros _. apply TK_pure. intros d. reflexivity.
  Qed.

  Lemma TK_choice : forall n, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) n) 0.
  Proof. intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice. apply TK_bind0; [apply TK_u8| intros b; apply TK_ret']. Qed.

  Lemma TK_bounded : forall L cap, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) L cap) 0.
  Proof. intros L cap. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded. apply TK_bind0; [apply TK_u16| intros x; apply TK_ret']. Qed.

  Lemma TK_take : forall L cap, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) L cap) 0.
  Proof.
    intros L cap. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take.
    apply TK_bind0; [apply TK_bounded| intros w; apply TK_pure; intros d; reflexivity].
  Qed.

  Lemma TK_fill : forall n, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) n) 0.
  Proof.
    intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill. apply TK_pure. intros d. cbv beta.
    destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x]. reflexivity.
  Qed.

  Lemma TK_hget : forall L kind, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) L kind) 0.
  Proof.
    intros L kind. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget. apply TK_bind0; [apply TK_choice|]. intros start. apply TK_pure. intros d.
    cbv beta. destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d)); reflexivity.
  Qed.

  Lemma TK_tget : TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)) 0.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. apply TK_pure. intros d. reflexivity. Qed.

  Lemma TK_tput : forall t, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) t) 0.
  Proof. intros t. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. apply TK_modify'. intros d. reflexivity. Qed.

  Lemma TK_emit : forall bs, TK (emitD (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) psa_so set_so_psa bs) 0.
  Proof. intros bs. unfold emitD. apply TK_liftP. Qed.

  Lemma TK_vnote : forall L fold line,
    TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote_v (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) psa_so set_so_psa L fold line) 0.
  Proof.
    intros L fold line. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote_v. cbv zeta. apply TK_bind0; [apply TK_get|]. intros d0.
    apply TK_bind0; [apply TK_modify'; intros d; reflexivity|]. intros _.
    tk_if; [apply TK_ret'|]. tk_if; [apply TK_ret'|].
    apply TK_bind0; [apply TK_modify'; intros d; reflexivity| intros _; apply TK_emit].
  Qed.

  Lemma TK_note : forall L line, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) psa_so set_so_psa L line) 0.
  Proof. intros L line. apply TK_vnote. Qed.

  Lemma TK_report : forall L what rc0 p,
    TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_report (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) psa_so set_so_psa L what rc0 p) 0.
  Proof. intros L what rc0 p. apply TK_vnote. Qed.

  Lemma TK_stage : forall cap kind, TK (stageD (St:=PStateA) (ptr:=aptr) cap kind) 0.
  Proof.
    intros cap kind. unfold stageD. cbv zeta. apply TK_bind0; [apply TK_choice|]. intros pick.
    apply TK_bind0.
    - tk_if; [|apply TK_ret'].
      apply TK_bind0; [apply TK_hget|]. intros g.
      destruct g as [[slot e]|]; [destruct (h_p e)|]; apply TK_ret'.
    - intros r. destruct r as [bs|]; [apply TK_ret'|].
      tk_if; [apply TK_take|].
      apply TK_bind0; [apply TK_bounded|]. intros n. tk_if; [apply TK_ret'| apply TK_fill].
  Qed.

                                                                                                                         
                                                                       
                                                                                                                         
  Lemma TK_zalloc : forall n, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) (amallocD RESV) Lz n) 0.
  Proof.
    intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc. apply TK_bind0; [apply TK_get|]. intros d0.
    tk_if; [apply TK_ret'|]. tk_if; [apply TK_ret'|].
    apply TK_bind0; [apply TK_liftP|]. intros r. destruct r as [p|]; [|apply TK_unr].
    apply TK_bind0; [apply TK_modify'; intros d; reflexivity| intros _; apply TK_ret'].
  Qed.

  Lemma TK_dup : forall p extra, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup (T:=zt) (H:=zobj) (amallocD RESV) Lz p extra) 0.
  Proof.
    intros p extra. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup. tk_if; [apply TK_ret'|].
    apply TK_bind0; [apply TK_zalloc| intros ok; apply TK_ret'].
  Qed.

                                                                         
  Lemma tall_set {X Y} (R : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokTickKitA.Tick.MD X) (t : Z) (y : Y) (d : DS) s (P : Z -> Prop) : P t ->
    Keeps.tall (fun p => P (d_alloc_n (snd (fst p))))
      (bindD R (fun _ => bindD (modifyD (fun d => sd_alloc_n d t)) (fun _ => retD y)) d s).
  Proof.
    intros HP. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [apply tall_true|]. intros p _. unfold modifyD, retD, mret. cbn. exact HP.
  Qed.

                                                                     
  Lemma TK_zlift : forall A0 req garb m n, 0 <= n ->
    (forall t sc cf a g, m (ZHooksD.hooksD req garb) (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
       exists k, ZHooksD.zg_tick g = ZLiftFacts.ticks k t /\ Z.of_nat k <= n) ->
    TK (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD (A:=A0) req garb m) n.
  Proof.
    intros A0 req garb m n Hn Hrun. unfold ZHooksD.zliftD. apply TK_getk. intros d s H0 H1. cbv beta.
    destruct (m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
      as [[a g]|bs k0|code|k0] eqn:E; [|exact I ..].
    destruct (Hrun _ _ _ a g E) as (k & Htk & Hk).
    assert (Et : ZHooksD.zg_tick g = d_alloc_n d + Z.of_nat k) by (rewrite Htk; apply ZLiftFacts.ticks_eq; lia).
    cbv beta iota.
    apply (tall_set _ (ZHooksD.zg_tick g) a d s (fun v => d_alloc_n d <= v <= d_alloc_n d + n)).
    cbv beta. rewrite Et. lia.
  Qed.

                                                                                          
  Lemma TK_kill_def : forall z ds, TK (zkillD_def (amallocD RESV) afreeD z ds) 0.
  Proof.
    intros z ds. unfold zkillD_def. apply TK_bind0; [|intros _; apply TK_ret'].
    apply TK_zlift; [lia|]. intros t sc cf a g E. cbv beta in E.
    destruct (ZLogFacts.deflateEnd_log ZHooksD.req_fa ZHooksD.G0 ds (mkZCall [] 0 z) (ZHooksD.mkG t sc cf []))
      as [r Hr].
    rewrite Hr in E. injection E as Ea Eg. subst g. exists 0%nat. split; [| lia].
    destruct (deflateStateCheck ds); reflexivity.
  Qed.

  Lemma TK_kill_inf : forall z st, TK (zkillD_inf (amallocD RESV) afreeD z st) 0.
  Proof.
    intros z st. unfold zkillD_inf. apply TK_bind0; [|intros _; apply TK_ret'].
    apply TK_zlift; [lia|]. intros t sc cf a g E. cbv beta in E.
    destruct (ZLogFacts.inflateEnd_log ZHooksD.req_fa ZHooksD.G0 st (mkZCall [] 0 z) (ZHooksD.mkG t sc cf []))
      as [r Hr].
    rewrite Hr in E. injection E as Ea Eg. subst g. exists 0%nat. split; [| lia].
    destruct (inflateStateCheck st); reflexivity.
  Qed.

  Lemma TK_killD : forall kind p n0, TK (KILLD kind p n0) 0.
  Proof.
    intros kind p n0. destruct p as [[bs|bs|z ds|z st]|]; cbn [z_killD];
      [apply TK_ret'| apply TK_ret'| apply TK_kill_def| apply TK_kill_inf| apply TK_ret'].
  Qed.

  Lemma TK_hclear : forall slot, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear KILLD slot) 0.
  Proof.
    intros slot. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at. apply TK_bind0; [apply TK_pure; intros d; reflexivity|].
    intros e. tk_if; [apply TK_ret'|].
    apply TK_bind0; [apply TK_modify'; intros d; reflexivity| intros _; apply TK_killD].
  Qed.

  Lemma TK_hput : forall L kind p n, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput L KILLD kind p n) 0.
  Proof.
    intros L kind p n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput. apply TK_bind0; [apply TK_choice|]. intros slot.
    apply TK_bind0; [apply TK_hclear|]. intros _.
    apply TK_bind0; [apply TK_modify'; intros d; reflexivity| intros _; apply TK_ret'].
  Qed.

  Lemma TK_hdrop : forall L kind, TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop L KILLD kind) 0.
  Proof.
    intros L kind. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop. apply TK_bind0; [apply TK_choice|]. intros start.
    apply TK_bind0; [apply TK_get|]. intros d0. cbv beta.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d0)) as [slot|]; [|apply TK_ret'].
    apply TK_bind0; [apply TK_hclear| intros _; apply TK_ret'].
  Qed.

  Lemma TK_hstore : forall slot kind o n, TK (hstore (St:=PStateA) (ptr:=aptr) slot kind o n) 0.
  Proof. intros slot kind o n. unfold hstore. apply TK_modify'. intros d. reflexivity. Qed.

  Lemma TK_keep : forall kind p, TK (keepD (amallocD RESV) afreeD kind p) 0.
  Proof.
    intros kind p. unfold keepD. destruct p as [|b0 p0]; [apply TK_ret'|]. cbv beta iota zeta.
    apply TK_bind0; [apply TK_dup|]. intros q. cbv beta. destruct q as [bs|]; [|apply TK_ret'].
    apply TK_bind0; [apply TK_hput| intros _; apply TK_ret'].
  Qed.

                                                                                                                         
                                        
                                                                                                                         
  Lemma TICK_T_of_TK : forall k n, TK (ZSTEP k) n -> 0 <= n <= 64 -> D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP k.
  Proof.
    intros k n Hk Hn d s H0 H1.
                                                                                                                     
    assert (Hr : d_alloc_n d + n < 2 ^ 32).
    { eapply Z.le_lt_trans; [apply Z.add_le_mono_l; exact (proj2 Hn)|].
      eapply Z.lt_trans; [exact H1| vm_compute; reflexivity]. }
    eapply Keeps.tall_mono; [exact (Hk d s H0 Hr)|]. intros p [Hp1 Hp2]. split; [exact Hp1|].
    eapply Z.le_trans; [exact Hp2| apply Z.add_le_mono_l; exact (proj2 Hn)].
  Qed.

  Lemma TK_arm0 : TK (ZSTEP 0%N) 0.
  Proof.
    cbn [z_stepD_all]. unfold op_info_r2. try unfold znote. try unfold zreport. cbv zeta.
    apply TK_bind0; [apply TK_u32|]. intros sl.
    apply TK_bind0; [apply TK_note|]. intros _.
    apply TK_bind0; [apply TK_report|]. intros _.
    apply TK_ret'.
  Qed.

  Lemma TK_arm26 : TK (ZSTEP 26%N) 0.
  Proof.
    cbn [z_stepD_all]. unfold op_checksum, znote. cbv zeta.
    apply TK_bind0; [apply TK_tget|]. intros t.
    tk_if; [apply TK_ret'|].
    apply TK_bind0; [apply TK_stage|]. intros inb.
    apply TK_bind0; [apply TK_bounded|]. intros ct.
    apply TK_bind0; [apply TK_note|]. intros _.
    apply TK_bind0; [apply TK_note|]. intros _.
    apply TK_bind0; [apply TK_note|]. intros _.
    apply TK_ret'.
  Qed.

  Lemma TK_arm25 : TK (ZSTEP 25%N) 0.
  Proof.
    cbn [z_stepD_all]. unfold op_end, znote.
    apply TK_bind0; [apply TK_flag|]. intros which.
    apply TK_bind0; [apply TK_hdrop|]. intros dropped.
    apply TK_bind0; [apply TK_note| intros _; apply TK_ret'].
  Qed.

  Lemma TK_arm27 : TK (ZSTEP 27%N) 0.
  Proof.
    cbn [z_stepD_all]. unfold op_mutate, znote, zreport. cbv zeta.
    apply TK_bind0; [apply TK_flag|]. intros kf.
    apply TK_bind0; [apply TK_choice|]. intros mode.
    apply TK_bind0; [apply TK_hget|]. intros g. cbv beta.
    destruct g as [[slot e]|]; [destruct (h_p e) as [o|]|]; cbv beta iota; [|apply TK_ret' ..].
    tk_if; [apply TK_ret'|].
    apply TK_bind0; [apply TK_u16|]. intros o16.
    apply TK_bind0; [apply TK_u16|]. intros l16.
    apply TK_bind0; [apply TK_choice|]. intros mk.
    apply TK_bind0; [apply TK_dup|]. intros cpy. cbv beta.
    destruct cpy as [copy|]; [|apply TK_ret'].
    apply TK_bind0.
    { tk_if; [apply TK_ret'|]. tk_if; [|apply TK_ret'].
      apply TK_bind0; [apply TK_fill| intros fb; apply TK_ret']. }
    intros [copy' lenr]. cbv beta iota.
    apply TK_bind0; [apply TK_note|]. intros _.
    apply TK_bind0; [apply TK_report|]. intros _.
    apply TK_bind0; [apply TK_hput| intros _; apply TK_ret'].
  Qed.

  Lemma TK_arm1 : TK (ZSTEP 1%N) 5.
  Proof.
    cbn [z_stepD_all]. unfold op_compress, znote, zreport. cbv zeta.
    apply TK_bind_l; [apply TK_tget| |lia]. intros t.
    tk_if; [apply (TK_mono _ 0); [apply TK_ret'| lia]|].
    apply TK_bind_l; [apply TK_stage| |lia]. intros inb.
    apply TK_bind_l; [apply TK_flag| |lia]. intros f1.
    apply TK_bind_l; [destruct f1; [apply TK_ret'| apply TK_bind0; [apply TK_bounded| intros b; apply TK_ret']]| |lia].
    intros dlen.
    apply TK_bind_l; [apply TK_choice| |lia]. intros lv.
    apply TK_bind_l; [apply TK_flag| |lia]. intros f2.
    apply TK_bind_r.
    -                                                                         
      apply TK_zlift; [lia|]. intros t0 sc cf a g E.
      assert (E2 : exists lvl, compress2_m (ZHooksD.hooksD ZHooksD.req_zc ZHooksD.G0) dlen inb lvl
                                 (ZHooksD.mkG t0 sc cf []) = Prog.MRet (a, g))
        by (destruct f2; eexists; exact E).
      destruct E2 as [lvl E2].
      destruct (ZLogCompress.compress2_run t0 sc cf dlen inb lvl) as (a0 & g0 & E0 & _ & _ & (k & Htk & Hk) & _).
      pose proof (eq_trans (eq_sym E0) E2) as Eq. injection Eq as Ea Eg. subst a g.
      exists k. split; [exact Htk| lia].
    - intros [[rc0 out] dlen']. cbv beta iota.
      apply TK_bind0; [apply TK_note|]. intros _.
      apply TK_bind0; [tk_if; [apply TK_bind0; [apply TK_report| intros _; apply TK_keep]| apply TK_note]|].
      intros _. apply TK_ret'.
  Qed.

  Lemma TK_arm2 : TK (ZSTEP 2%N) 2.
  Proof.
    cbn [z_stepD_all]. unfold op_uncompress, znote, zreport. cbv zeta.
    apply TK_bind_l; [apply TK_tget| |lia]. intros t.
    tk_if; [apply (TK_mono _ 0); [apply TK_ret'| lia]|].
    apply TK_bind_l; [apply TK_stage| |lia]. intros inb.
    apply TK_bind_l; [apply TK_bounded| |lia]. intros dl.
    apply TK_bind_l; [apply TK_flag| |lia]. intros two.
    apply TK_bind_r.
    -                                                                    
      apply TK_zlift; [lia|]. intros t0 sc cf a g E.
      destruct (ZLogUncompress.uncompress2_run t0 sc cf (Z.of_N dl) inb (zlength inb))
        as (a0 & g0 & E0 & _ & _ & (k & Htk & Hk) & _).
      pose proof (eq_trans (eq_sym E0) E) as Eq. injection Eq as Ea Eg. subst a g.
      exists k. split; [exact Htk| lia].
    - intros [[[rc0 out] dlen'] slen']. cbv beta iota.
      apply TK_bind0; [apply TK_note|]. intros _.
      apply TK_bind0; [tk_if; [apply TK_bind0; [apply TK_report| intros _; apply TK_keep]| apply TK_ret']|].
      intros _. apply TK_ret'.
  Qed.

  Theorem TICK_T_0 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 0%N.
  Proof. apply (TICK_T_of_TK 0%N 0); [exact TK_arm0| lia]. Qed.
  Theorem TICK_T_1 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 1%N.
  Proof. apply (TICK_T_of_TK 1%N 5); [exact TK_arm1| lia]. Qed.
  Theorem TICK_T_2 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 2%N.
  Proof. apply (TICK_T_of_TK 2%N 2); [exact TK_arm2| lia]. Qed.
  Theorem TICK_T_25 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 25%N.
  Proof. apply (TICK_T_of_TK 25%N 0); [exact TK_arm25| lia]. Qed.
  Theorem TICK_T_26 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 26%N.
  Proof. apply (TICK_T_of_TK 26%N 0); [exact TK_arm26| lia]. Qed.
  Theorem TICK_T_27 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 27%N.
  Proof. apply (TICK_T_of_TK 27%N 0); [exact TK_arm27| lia]. Qed.
End Tick.
