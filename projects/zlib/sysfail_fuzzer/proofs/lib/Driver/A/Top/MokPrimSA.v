(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateHead.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require RSimProg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokInvSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFactsR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogUncompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseM GzCloseRunS GzRunS GzCloseRunNoWfPf GzCloseOI ZHooksS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef RSimD ArmSpecSA CapsD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
 
 
 
Definition K_SEC_SA : Z := 16777216.
 
Definition NMAX_SA : nat := Z.to_nat 67108864.
Lemma NMAX_SA_Z : Z.of_nat NMAX_SA = 67108864.
Proof. unfold NMAX_SA. rewrite Z2Nat.id; [reflexivity| lia]. Qed.
#[global] Opaque NMAX_SA.
 
Notation KGZ_TK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S.
 
Notation KGZ_KS := KGZ_TK.
Lemma KGZ_KS_TK : KGZ_KS = KGZ_TK.
Proof. reflexivity. Qed.
 
Definition LIBB_SA : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.CapsD.LIB_CAP
                          + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM + KGZ_TK.
Lemma LIBB_SA_val : LIBB_SA = 185.
Proof. reflexivity. Qed.
 
Definition KS_OWN_SA : list Z := [8; 6; 3; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 0; 0;
                                  0; 0; 0; 0; 0; 2; 3; 0; 9; 12; 9; 9; 12; 8; 8; 16; 16; 16; 16; 16; 16; 16; 0; 0; 0; 0; 0; 0; 0].
Definition KS_EV_SA : list Z := [0; 1; 1; 1; 1; 1; 1; 2; 1; 1; 2; 1; 2; 1; 1; 1; 1; 2; 1; 1; 2; 1; 1; 2; 0; 1; 0; 1; 0; 0;
                                 1; 0; 0; 1; 0; 1; 1; 0; 0; 1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 1].
Definition KS_SA (k : N) : Z := nth (N.to_nat k) KS_OWN_SA 0 + KGZ_KS * nth (N.to_nat k) KS_EV_SA 0.
 
Definition KSMAX_SA : Z := 38.
Lemma KSMAX_SA_val : KSMAX_SA = 8 + 2 * KGZ_KS.
Proof. reflexivity. Qed.
Lemma KS_SA_le : forall k, 0 <= KS_SA k <= KSMAX_SA.
Proof.
  intros k. unfold KS_SA. generalize (N.to_nat k) as j. intros j.
  do 59 (destruct j as [|j]; [vm_compute; split; intros E; discriminate E|]).
  destruct j; vm_compute; split; intros E; discriminate E.
Qed.
 
Definition TEAR_KS : Z := 16 * KGZ_KS.
 
Definition READ_KS_SA : Z := 11.
 
Definition COSTM_SA : Z := READ_KS_SA + 4 * (KSMAX_SA * 65536 + TEAR_KS).
Lemma COSTM_SA_le : COSTM_SA <= K_SEC_SA.
Proof. cbv. intros E; discriminate E. Qed.

 
 
 
Lemma okh_slot_OI : forall (hs : list (handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) i o,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH hs -> h_p (nthN i hs h_empty) = Some o ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D o.
Proof.
  intros hs i o H E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH in H.
  rewrite Forall_forall in H. rewrite KitFacts.nthN_nth in E.
  destruct (Nat.lt_ge_cases (N.to_nat i) (length hs)) as [L|L].
  - specialize (H _ (nth_In hs h_empty L)). cbv beta in H. rewrite E in H. exact H.
  - rewrite nth_overflow in E by exact L. discriminate E.
Qed.

Lemma okh_gzclose_ok : forall (hs : list (handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) i g,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH hs ->
  h_p (nthN i hs h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g.
Proof.
  intros hs i g H E.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseOI.gzclose_ok_of_OI_D g (okh_slot_OI hs i _ H E)).
Qed.

Lemma okh_rd_entry : forall (hs : list (handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) i g,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH hs ->
  h_p (nthN i hs h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.rd_entry g.
Proof.
  intros hs i g H E. pose proof (okh_slot_OI hs i _ H E) as O.
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseOI.gzclose_ok_of_OI_D g O)|].
  intros HR. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz in O.
  destruct O as (_ & [(_ & _ & W & U & B) | (HW & _)] & _).
  - split; [exact W|]. split; [exact U|]. first [exact B | exact (proj1 B)].
  - rewrite HR in HW. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_WRITE in HW. discriminate HW.
Qed.

 
Lemma okh_start : forall n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH
  (repeat (@h_empty OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n).
Proof.
  intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH.
  apply Forall_forall. intros e He. apply repeat_spec in He. subst e. exact I.
Qed.

 
Lemma nZA_le_gz_ntick : forall l, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA l
                                   <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick l)%nat.
Proof.
  induction l as [|e l IH]; [reflexivity|].
  destruct e; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick]; lia.
Qed.

Section Prim.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
   
  Variable LOGOK : list (aptr * Z) -> dstate aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> list ZHooksD.zev -> Prop.

  Local Notation DS := (dstate aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
  Local Notation MD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
  Local Notation tassn := MokLogicSA.tassn.
  Local Notation mspecT := (MokLogicSA.mspecT NMAX).
  Local Notation dspecT := (MokLogicSA.dspecT NMAX).
  Local Notation INV := (MokLogicSA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  Local Notation DINV := (MokLogicSA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (Hd:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).

  Hypothesis IOR : MokLogicSA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : MokLogicSA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : MokLogicSA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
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
    intros Xdrv d d' s mo RNG A k (X & HX & HI) Ha Hb. exists X. unfold MokLogicSA.dblocks in *. rewrite Ha, Hb.
    split; [exact HX| exact HI].
  Qed.

  Lemma DINV_vm : forall Xdrv d d' s mo RNG A k, DINV Xdrv d s mo RNG A k -> vmeq d d' -> DINV Xdrv d' s mo RNG A k.
  Proof. intros Xdrv d d' s mo RNG A k HD (Ha & _ & Hb & _). exact (DINV_blocks _ _ _ _ _ _ _ _ HD Ha Hb). Qed.

   
   
   
  Lemma dspecT_pure {X} (f : DS -> X * DS) (P : DS -> tassn) (Q : X -> DS -> tassn) :
    (forall d s mo RNG A k, P d s mo RNG A k -> acct_ok NMAX RNG A mo /\ Q (fst (f d)) (snd (f d)) s mo RNG A k) ->
    dspecT P (pureD f) Q.
  Proof. intros HQ d. unfold pureD. apply MokLogicSA.mspecT_ret. intros s mo RNG A k HP. exact (HQ _ _ _ _ _ _ HP). Qed.

  Lemma dspecT_false {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.Prim.MD X) (P : DS -> tassn) (Q : X -> DS -> tassn) :
    (forall d s mo RNG A k, P d s mo RNG A k -> False) -> dspecT P m Q.
  Proof. intros HF d s mo RNG A k HP. destruct (HF _ _ _ _ _ _ HP). Qed.

   
  Lemma dspecT_pt {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.Prim.MD X) (P : DS -> tassn) (Q : X -> DS -> tassn) :
    (forall d0, dspecT (fun d s mo RNG A k => d = d0 /\ P d s mo RNG A k) m Q) -> dspecT P m Q.
  Proof. intros Hm d s mo RNG A k HP. exact (Hm d d s mo RNG A k (conj eq_refl HP)). Qed.

  Lemma dspecT_pure_pre {X} (Pp : Prop) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.Prim.MD X) (P : DS -> tassn) (Q : X -> DS -> tassn) :
    (Pp -> dspecT P m Q) -> dspecT (fun d s mo RNG A k => Pp /\ P d s mo RNG A k) m Q.
  Proof. intros Hm d s mo RNG A k [Hp HP]. exact (Hm Hp d s mo RNG A k HP). Qed.

   
   
   
   
  Definition IK (X : list (aptr * Z)) (G : Z -> Prop) : tassn := fun s mo RNG A k => INV X s mo RNG A k /\ G k.
  Definition IKP {Y} (m : Monad.M PStateA Y) : Prop := forall X G, mspecT (IK X G) m (fun _ => IK X G).

  Lemma INV_so : forall X s v mo RNG A k, INV X s mo RNG A k -> INV X (set_so_psa v s) mo RNG A k.
  Proof. intros X s v mo RNG A k (Ho & Hr). split; [apply OWNA_so; exact Ho| exact Hr]. Qed.

  Lemma IKP_ret {Y} (y : Y) : IKP (mret y).
  Proof.
    intros X G. apply MokLogicSA.mspecT_ret. intros s mo RNG A k [HI HG].
    split; [exact (INV_acct _ _ _ _ _ _ HI)| split; assumption].
  Qed.

  Lemma IKP_bind {Y W} (m : Monad.M PStateA Y) (f : Y -> Monad.M PStateA W) :
    IKP m -> (forall y, IKP (f y)) -> IKP (mbind m f).
  Proof. intros Hm Hf X G. eapply MokLogicSA.mspecT_bind; [apply Hm|]. intros y. apply Hf. Qed.

  Lemma IKP_get : IKP mget.
  Proof.
    intros X G. apply MokLogicSA.mspecT_get. intros s mo RNG A k [HI HG].
    split; [exact (INV_acct _ _ _ _ _ _ HI)| split; assumption].
  Qed.

  Lemma IKP_unr {Y} : IKP (munr (A:=Y)).
  Proof. intros X G. apply MokLogicSA.mspecT_munr. intros s mo RNG A k [HI _]. exact (INV_acct _ _ _ _ _ _ HI). Qed.

  Lemma IKP_upd_so (f : stdout_st -> stdout_st) : IKP (upd_so psa_so set_so_psa f).
  Proof.
    intros X G. unfold upd_so. apply MokLogicSA.mspecT_upd. intros s mo RNG A k [HI HG].
    split; [exact (INV_acct _ _ _ _ _ _ HI)|]. split; [apply INV_so; exact HI| exact HG].
  Qed.

  Lemma IKP_sys {Y} (n : node) (dec : resp -> option Y) : RSimProg.io_node n ->
    (forall mo, nsafe n mo) ->    
    IKP (msys n dec).
  Proof.
    intros Hn HS X G. eapply MokLogicSA.mspecT_conseq; [apply (IOR X Y n dec (fun _ => IK X G) Hn)| |].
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

   
  Definition VMP {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.Prim.MD X) : Prop :=
    forall Xdrv kb c F, vstable F -> dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb c F).

  Lemma VMP_ret {X} (a : X) : VMP (retD a).
  Proof.
    intros Xdrv kb c F HF. apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
  Qed.

  Lemma VMP_ret' {X} (a : X) : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a).
  Proof. apply VMP_ret. Qed.

  Lemma VMP_bind {X Y} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.Prim.MD X) (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.Prim.MD Y) : VMP m -> (forall x, VMP (f x)) -> VMP (bindD m f).
  Proof.
    intros Hm Hf Xdrv kb c F HF. eapply MokLogicSA.dspecT_bind; [apply (Hm _ _ _ _ HF)|].
    intros x. apply (Hf x _ _ _ _ HF).
  Qed.

  Lemma VMP_get : VMP getD.
  Proof.
    intros Xdrv kb c F HF. apply MokLogicSA.dspecT_get. intros d s mo RNG A k HB.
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
    intros Hv Xdrv kb c F HF. apply MokLogicSA.dspecT_modify. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact (DB_vm _ _ _ _ _ _ _ _ _ _ _ HF HB (Hv d))].
  Qed.

  Lemma VMP_modify' (f : DS -> DS) : (forall d, vmeq d (f d)) -> VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f).
  Proof. apply VMP_modify. Qed.

  Lemma VMP_pure {X} (f : DS -> X * DS) : (forall d, vmeq d (snd (f d))) -> VMP (pureD f).
  Proof.
    intros Hv Xdrv kb c F HF. apply dspecT_pure. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact (DB_vm _ _ _ _ _ _ _ _ _ _ _ HF HB (Hv d))].
  Qed.

   
  Lemma VMP_liftP {Y} (m : Monad.M PStateA Y) : IKP m -> VMP (liftP m).
  Proof.
    intros Hm Xdrv kb c F HF d. unfold liftP.
    apply MokLogicSA.mspecT_bind with (Q1 := fun _ => DB Xdrv kb c F d).
    - intros s mo RNG A k ((X & HX & HI) & Hf & Hk1 & Hk2).
      specialize (Hm X (fun k => Permutation X (MokLogicSA.dblocks Xdrv d) /\ F d /\ k + c <= kb /\ kb <= K_SEC)
                     s mo RNG A k (conj HI (conj HX (conj Hf (conj Hk1 Hk2))))).
      eapply tsafeQ_epost_mono; [exact Hm|].
      intros p RNG' A' mo' _ (k' & Hk & HI' & HX' & Hf' & Hk1' & Hk2'). exists k'. split; [exact Hk|].
      split; [exists X; split; assumption| split; [exact Hf'| split; assumption]].
    - intros y. apply MokLogicSA.mspecT_ret. intros s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
  Qed.

  Lemma VMP_weak {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.Prim.MD X) Xdrv kb c c' F : VMP m -> vstable F -> c' <= c ->
    dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb c' F).
  Proof.
    intros Hm HF Hc. eapply MokLogicSA.dspecT_conseq; [apply (Hm Xdrv kb c F HF)| intros d s mo RNG A k HB; exact HB|].
    intros x d s mo RNG A k HB. exact (DB_weak _ _ _ _ _ _ _ _ _ _ _ Hc HB).
  Qed.

   
  Ltac vmeq_tac := unfold vmeq; repeat split; reflexivity.
  Ltac vmp_if := match goal with |- VMP (if ?b then _ else _) => destruct b end.

   
   
  Lemma VMP_u8 : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Proof. apply VMP_pure. intros d. cbv beta. destruct (d_fe d <=? d_pc d); cbn [snd]; vmeq_tac. Qed.

  Lemma VMP_u16 : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16. apply VMP_bind; [apply VMP_u8| intros a; apply VMP_bind; [apply VMP_u8| intros b; apply VMP_ret']]. Qed.

  Lemma VMP_u32 : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32. apply VMP_bind; [apply VMP_u16| intros a; apply VMP_bind; [apply VMP_u16| intros b; apply VMP_ret']]. Qed.

  Lemma VMP_flag : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag. apply VMP_bind; [apply VMP_get|]. intros d0. apply VMP_bind.
    - vmp_if; [|apply VMP_ret'].
      apply VMP_bind; [apply VMP_u8| intros b; apply VMP_modify'; intros d; vmeq_tac].
    - intros _. apply VMP_pure. intros d. cbn [snd]. vmeq_tac.
  Qed.

  Lemma VMP_choice : forall n, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n).
  Proof. intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice. apply VMP_bind; [apply VMP_u8| intros b; apply VMP_ret']. Qed.

  Lemma VMP_bounded : forall L cap, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L cap).
  Proof. intros L cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded. apply VMP_bind; [apply VMP_u16| intros x; apply VMP_ret']. Qed.

  Lemma VMP_take : forall L cap, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L cap).
  Proof. intros L cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take. apply VMP_bind; [apply VMP_bounded| intros w; apply VMP_pure; intros d; cbn [snd]; vmeq_tac]. Qed.

  Lemma VMP_fill : forall n, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n).
  Proof.
    intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill. apply VMP_pure. intros d. cbv beta.
    destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x]. cbn [snd]. vmeq_tac.
  Qed.

  Lemma VMP_hget : forall L kind, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L kind).
  Proof.
    intros L kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget. apply VMP_bind; [apply VMP_choice|]. intros start. apply VMP_pure. intros d.
    cbv beta. destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d)); cbn [snd]; vmeq_tac.
  Qed.

  Lemma VMP_tget : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. apply VMP_pure. intros d. cbn [snd]. vmeq_tac. Qed.

  Lemma VMP_tput : forall t, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) t).
  Proof. intros t. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput. apply VMP_modify'. intros d. vmeq_tac. Qed.

   
   
  Lemma VMP_emit : forall bs, VMP (emitD (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa bs).
  Proof. intros bs. unfold emitD. apply VMP_liftP. apply IKP_fwritex. Qed.

  Lemma VMP_vnote : forall L fold line,
    VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote_v (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa L fold line).
  Proof.
    intros L fold line. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote_v. cbv zeta. apply VMP_bind; [apply VMP_get|]. intros d0.
    apply VMP_bind; [apply VMP_modify'; intros d; vmeq_tac|]. intros _.
    cbv zeta. vmp_if; [apply VMP_ret'|]. vmp_if; [apply VMP_ret'|].
    apply VMP_bind; [apply VMP_modify'; intros d; vmeq_tac| intros _; apply VMP_emit].
  Qed.

  Lemma VMP_note : forall L line, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa L line).
  Proof. intros L line. apply VMP_vnote. Qed.

  Lemma VMP_report : forall L what rc0 p,
    VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_report (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa L what rc0 p).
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
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ (n <> 0%N -> (r < n)%N)).
  Proof.
    intros n Xdrv kb c F HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice. eapply MokLogicSA.dspecT_bind; [apply (VMP_u8 _ _ _ _ HF)|]. intros b.
    apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB. split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|].
    split; [exact HB|]. intros Hn. destruct (n =? 0)%N eqn:E; [apply N.eqb_eq in E; contradiction|].
    apply N.mod_lt. exact Hn.
  Qed.

  Lemma fill_res : forall n Xdrv kb c F, vstable F ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ bytes r).
  Proof.
    intros n Xdrv kb c F HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill. apply dspecT_pure. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. cbv beta.
    destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x] eqn:E. cbn [fst snd].
     
    assert (Hb : bytes bs).
    { pose proof (ByteFacts.fill_bytes_ok (N.to_nat n) (d_rng d) [] KitFacts.bytes_ok_nil) as Hb0.
      replace bs with (fst (fill_bytes (N.to_nat n) (d_rng d) [])) by (rewrite E; reflexivity). exact Hb0. }
    split; [apply (DB_vm _ _ _ _ _ _ _ _ _ _ _ HF HB); vmeq_tac| exact Hb].
  Qed.

  Lemma take_res : forall L cap Xdrv kb c F, vstable F -> (forall d, F d -> bytes (d_prog d)) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L cap)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ bytes r).
  Proof.
    intros L cap Xdrv kb c F HF HP. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take.
    eapply MokLogicSA.dspecT_bind; [apply (VMP_bounded _ _ _ _ _ _ HF)|]. intros want.
    apply dspecT_pure. intros d s mo RNG A k HB. split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. cbv beta zeta.
    cbn [fst snd]. split; [apply (DB_vm _ _ _ _ _ _ _ _ _ _ _ HF HB); vmeq_tac|].
    destruct HB as (_ & Hf & _). unfold zslice. apply KitFacts.bytes_ok_firstn. apply ByteFacts.bytes_ok_skipn.
    exact (HP _ Hf).
  Qed.

  Lemma hget_res : forall L kind Xdrv kb c F, vstable F -> (forall d, F d -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok (d_h d)) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L kind)
           (fun g d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k
                                    /\ forall slot e, g = Some (slot, e) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok e).
  Proof.
    intros L kind Xdrv kb c F HF HH. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget.
    eapply MokLogicSA.dspecT_bind; [apply (VMP_choice _ _ _ _ _ HF)|]. intros start.
    apply dspecT_pure. intros d s mo RNG A k HB. split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. cbv beta.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d)) as [slot|]; cbn [fst snd].
    - split; [exact HB|]. intros slot' e E. injection E as E1 E2. subst slot' e.
      destruct HB as (_ & Hf & _). pose proof (HH d Hf) as Hb. rewrite Forall_forall in Hb.
      destruct (Nat.lt_ge_cases (N.to_nat slot) (length (d_h d))) as [Hi|Hi].
      + apply Hb. rewrite KitFacts.nthN_nth. apply nth_In. exact Hi.
      + rewrite KitFacts.nthN_nth, nth_overflow by exact Hi. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok_empty.
    - split; [exact HB|]. intros slot' e E. discriminate.
  Qed.

  Lemma stage_res : forall cap kind Xdrv kb c F, vstable F ->
    (forall d, F d -> bytes (d_prog d) /\ Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok (d_h d)) ->
    dspecT (DB Xdrv kb c F) (stageD (St:=PStateA) (ptr:=aptr) cap kind)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ bytes r).
  Proof.
    intros cap kind Xdrv kb c F HF HB0. unfold stageD. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply (VMP_choice _ _ _ _ _ HF)|]. intros pick. cbv beta.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun r d s mo RNG A k =>
      DB Xdrv kb c F d s mo RNG A k /\ forall bs, r = Some bs -> bytes bs).
    - destruct ((pick =? 0)%N && negb (kind =? 0))%bool.
      + eapply MokLogicSA.dspecT_bind; [apply (hget_res _ _ _ _ _ _ HF (fun d Hf => proj2 (HB0 d Hf)))|].
        intros g. cbv beta. destruct g as [[slot e]|].
        * destruct (h_p e) as [o|] eqn:Ep.
          -- apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB He].
             split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. split; [exact HB|].
             intros bs Ebs. injection Ebs as Ebs. subst bs. specialize (He slot e eq_refl).
             unfold zfirstn. apply KitFacts.bytes_ok_firstn.
             destruct o as [bs0|bs0|z ds|z st|g|fd]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj_bytes];
               [exact (He bs0 (or_introl Ep))| exact (He bs0 (or_intror Ep))
               | apply KitFacts.bytes_ok_nil| apply KitFacts.bytes_ok_nil| apply KitFacts.bytes_ok_nil| apply KitFacts.bytes_ok_nil].
          -- apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB _].
             split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| intros bs E; discriminate]].
        * apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB _].
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| intros bs E; discriminate]].
      + apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| intros bs E; discriminate]].
    - intros r. cbv beta. destruct r as [bs|].
      + apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB Hbs].
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| apply Hbs; reflexivity]].
      + eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb c F)
          (Q := fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ bytes r);
          [| intros d s mo RNG A k [HB _]; exact HB| intros x d s mo RNG A k H0; exact H0].
        destruct (pick =? 1)%N.
        * apply take_res; [exact HF| intros d Hf; exact (proj1 (HB0 d Hf))].
        * eapply MokLogicSA.dspecT_bind; [apply (VMP_bounded _ _ _ _ _ _ HF)|].
          intros n. cbv beta. destruct (n =? 0)%N.
          -- apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
             split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| apply KitFacts.bytes_ok_nil]].
          -- apply fill_res. exact HF.
  Qed.

   
  

   
  Local Notation ZSTEP := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).

   
  Definition HR (d : DS) : Prop := 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31.

  Lemma HR_vm : vstable HR.
  Proof. intros d d' Hr (_ & _ & _ & _ & Ha & _). unfold HR in *. rewrite Ha. exact Hr. Qed.

  Lemma vstable_and : forall F G, vstable F -> vstable G -> vstable (fun d => F d /\ G d).
  Proof. intros F G HF HG d d' [Hf Hg] Hv. split; [exact (HF _ _ Hf Hv)| exact (HG _ _ Hg Hv)]. Qed.

  

  Definition WTA (k : Z) (d0 d : DS) : Prop := (d_alloc_n d0 <= d_alloc_n d <= d_alloc_n d0 + k) /\ HR d0 /\ 0 <= k.

  Lemma WTA_vm : forall k d0, vstable (WTA k d0).
  Proof. intros k d0 d d' Hw (_ & _ & _ & _ & Ha & _). unfold WTA in *. rewrite Ha. exact Hw. Qed.

  Lemma WTA_start : forall d0, HR d0 -> WTA 0 d0 d0.
  Proof. intros d0 Hr. unfold WTA. split; [lia| split; [exact Hr| lia]]. Qed.

  Lemma WTA_mono : forall k k' d0 d, WTA k d0 d -> k <= k' -> WTA k' d0 d.
  Proof. intros k k' d0 d (Ha & Hr & Hk) Hle. unfold WTA. split; [lia| split; [exact Hr| lia]]. Qed.

  Lemma WTA_room : forall k d0 d, WTA k d0 d -> k + KGZ_TK <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
    0 <= d_alloc_n d /\ d_alloc_n d + KGZ_TK < 2 ^ 31.
  Proof.
    intros k d0 d (Ha & (Hr0 & Hr1) & Hk) Hb.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S in *.
    lia.
  Qed.

   
  Lemma WTA_room_n : forall k n d0 d, WTA k d0 d -> k + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
    0 <= n -> 0 <= d_alloc_n d /\ d_alloc_n d + n < 2 ^ 31.
  Proof.
    intros k n d0 d (Ha & (Hr0 & Hr1) & Hk) Hb Hn.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *. lia.
  Qed.

  Lemma KGZ_TK_run : KGZ_TK = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
  Proof. reflexivity. Qed.

   
  Lemma WTA_step : forall k j d0 d d', WTA k d0 d -> d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + j -> 0 <= j ->
    WTA (k + j) d0 d'.
  Proof. intros k j d0 d d' (Ha & Hr & Hk) Hd Hj. unfold WTA. split; [lia| split; [exact Hr| lia]]. Qed.

  Lemma WTA_same : forall k d0 d d', WTA k d0 d -> d_alloc_n d' = d_alloc_n d -> WTA (k + KGZ_TK) d0 d'.
  Proof.
    intros k d0 d d' Hw E. apply (WTA_step k KGZ_TK d0 d d' Hw);
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia.
  Qed.

   
  Lemma DB_frame : forall Xdrv kb c c' (F F' : DS -> Prop) d s mo RNG A k, c' <= c -> (F d -> F' d) ->
    DB Xdrv kb c F d s mo RNG A k -> DB Xdrv kb c' F' d s mo RNG A k.
  Proof.
    intros Xdrv kb c c' F F' d s mo RNG A k Hc HF' (HD & Hf & H1 & H2).
    split; [exact HD| split; [exact (HF' Hf)| lia]].
  Qed.

  Lemma ret_frame {X} (a : X) Xdrv kb c c' (F F' : DS -> Prop) : c' <= c -> (forall d, F d -> F' d) ->
    dspecT (DB Xdrv kb c F) (retD a) (fun _ => DB Xdrv kb c' F').
  Proof.
    intros Hc HF'. apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact (DB_frame _ _ _ _ _ _ _ _ _ _ _ _ Hc (HF' d) HB)].
  Qed.

  Lemma ARM_T_of_DB : forall (CAPS : list (aptr * Z) -> DS -> Prop) KS c k, 0 <= c -> c <= KS ->
    (forall Xdrv kb, dspecT (DB Xdrv kb KS (fun d => CAPS Xdrv d /\ HR d)) (ZSTEP k) (fun _ => DB Xdrv kb c (CAPS Xdrv))) ->
    MokLogicSA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS KS ZSTEP k.
  Proof.
    intros CAPS KS c k Hc HcK Hm Xdrv kb. eapply MokLogicSA.dspecT_conseq; [apply (Hm Xdrv kb)| |].
    - intros d s mo RNG A kk (HD & HC & H1 & H2 & H3 & H4).
      split; [exact HD| split; [split; [exact HC| split; assumption]| split; assumption]].
    - intros x d s mo RNG A kk (HD & HC & H1 & H2). split; [exact HD| split; [exact HC| lia]].
  Qed.

   
  Lemma ARM_T_of_DB0 : forall (CAPS : list (aptr * Z) -> DS -> Prop) KS c k, 0 <= c -> c <= KS ->
    (forall Xdrv kb, dspecT (DB Xdrv kb KS (CAPS Xdrv)) (ZSTEP k) (fun _ => DB Xdrv kb c (CAPS Xdrv))) ->
    MokLogicSA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS KS ZSTEP k.
  Proof.
    intros CAPS KS c k Hc HcK Hm. apply (ARM_T_of_DB CAPS KS c k Hc HcK). intros Xdrv kb.
    eapply MokLogicSA.dspecT_conseq; [apply (Hm Xdrv kb)| |intros x d s mo RNG A kk H0; exact H0].
    intros d s mo RNG A kk (HD & (HC & _) & H1 & H2). split; [exact HD| split; [exact HC| split; assumption]].
  Qed.

  Lemma ARM_T_of_VMP : forall (CAPS : list (aptr * Z) -> DS -> Prop) KS k, 0 <= KS ->
    (forall Xdrv, vstable (CAPS Xdrv)) -> VMP (ZSTEP k) ->
    MokLogicSA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS KS ZSTEP k.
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

   
   
   
  Lemma kinc_range : forall n, 0 <= MokLogicSA.kinc n <= 1.
  Proof. intros n. unfold MokLogicSA.kinc, MokInvSA.kinc. destruct (AsanCtrl.is_primary n); lia. Qed.

  Lemma nlarge_app : forall l1 l2, MokLogicSA.nlarge (l1 ++ l2) = MokLogicSA.nlarge l1 + MokLogicSA.nlarge l2.
  Proof. intros l1 l2. induction l1 as [|[b req|t|b] l1 IH]; cbn [app MokLogicSA.nlarge]; lia. Qed.

  Lemma nlarge_rev : forall l, MokLogicSA.nlarge (rev l) = MokLogicSA.nlarge l.
  Proof.
    intros l. induction l as [|e l IH]; [reflexivity|]. cbn [rev]. rewrite nlarge_app, IH.
    destruct e as [b req|t|b]; cbn [MokLogicSA.nlarge]; lia.
  Qed.

  Lemma nlarge_nonneg : forall l, 0 <= MokLogicSA.nlarge l.
  Proof.
    intros l. induction l as [|[b req|t|b] l IH]; cbn [MokLogicSA.nlarge]; [lia| |lia|lia].
    pose proof (kinc_range req). lia.
  Qed.

  Lemma nlarge_le_nZA : forall l, MokLogicSA.nlarge l <= Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA l).
  Proof.
    intros l. induction l as [|[b req|t|b] l IH]; cbn [MokLogicSA.nlarge OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA]; [lia| |lia|lia].
    pose proof (kinc_range req). lia.
  Qed.

  Lemma nlarge_frees : forall l, ZLogFacts.frees_only l -> MokLogicSA.nlarge l = 0.
  Proof.
    intros l Hl. induction Hl as [|e l He Hl IH]; [reflexivity|].
    destruct e as [b req|t|b]; cbn in He; [contradiction| contradiction|]. cbn [MokLogicSA.nlarge]. exact IH.
  Qed.

  Lemma kill_nlarge_def : forall ds zc t sc cf a g,
    deflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) ds zc (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
    MokLogicSA.nlarge (rev (ZHooksD.zg_log g)) = 0.
  Proof.
    intros ds zc t sc cf a g E.
    destruct (ZLogFacts.deflateEnd_log ZHooksD.req_fa ZHooksD.G0 ds zc (ZHooksD.mkG t sc cf [])) as [r Hr].
    rewrite Hr in E. injection E as Ea Eg. subst g.
    destruct (deflateStateCheck ds); cbn [ZHooksD.zg_log]; [reflexivity|].
    rewrite app_nil_r. apply nlarge_frees. apply Forall_rev. apply ZLogFacts.dend_frees_only.
  Qed.

  Lemma kill_nlarge_inf : forall st zc t sc cf a g,
    inflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st zc (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
    MokLogicSA.nlarge (rev (ZHooksD.zg_log g)) = 0.
  Proof.
    intros st zc t sc cf a g E.
    destruct (ZLogFacts.inflateEnd_log ZHooksD.req_fa ZHooksD.G0 st zc (ZHooksD.mkG t sc cf [])) as [r Hr].
    rewrite Hr in E. injection E as Ea Eg. subst g.
    destruct (inflateStateCheck st); cbn [ZHooksD.zg_log]; [reflexivity|].
    rewrite app_nil_r. apply nlarge_frees. apply Forall_rev. apply ZLogFacts.iend_frees_only.
  Qed.

   
  Lemma kill_tick_def : forall ds zc t sc cf a g,
    deflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) ds zc (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
    ZHooksD.zg_tick g = t.
  Proof.
    intros ds zc t sc cf a g E.
    destruct (ZLogFacts.deflateEnd_log ZHooksD.req_fa ZHooksD.G0 ds zc (ZHooksD.mkG t sc cf [])) as [r Hr].
    rewrite Hr in E. injection E as Ea Eg. subst g.
    destruct (deflateStateCheck ds); cbn; reflexivity.
  Qed.

  Lemma kill_tick_inf : forall st zc t sc cf a g,
    inflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st zc (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
    ZHooksD.zg_tick g = t.
  Proof.
    intros st zc t sc cf a g E.
    destruct (ZLogFacts.inflateEnd_log ZHooksD.req_fa ZHooksD.G0 st zc (ZHooksD.mkG t sc cf [])) as [r Hr].
    rewrite Hr in E. injection E as Ea Eg. subst g.
    destruct (inflateStateCheck st); cbn; reflexivity.
  Qed.

   
  Definition rplay (d : DS) (log : list ZHooksD.zev) (ps : list aptr) (t : Z) : DS :=
    sd_alloc_n (sd_blocks d (MokLogicSA.log_apply log ps (d_blocks d))) t.

   
  

  Lemma zlift_DBa : forall A0 req garb m Xdrv kb c n d0 (Pd : Prop) (N : A0 -> Z) (F' : A0 -> DS -> Prop),
    0 <= c ->
    (Pd -> forall a g, m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])
                         = Prog.MRet (a, g) ->
       LOGOK Xdrv d0 (rev (ZHooksD.zg_log g)) /\ 0 <= N a /\ MokLogicSA.nlarge (rev (ZHooksD.zg_log g)) + N a <= n
       /\ forall ps, length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) -> F' a (rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (ZHooksD.zliftD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun a => DB Xdrv kb (c + N a) (F' a)).
  Proof.
    intros A0 req garb m Xdrv kb c n d0 Pd N F' Hc HL.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb];
      [| apply dspecT_false; intros d s mo RNG A k (_ & _ & _ & _ & H2); lia].
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => Pd /\ (d = d0 /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb));
      [| intros d s mo RNG A k (Hd & HP & HD & H1 & H2); split; [exact HP| split; [exact Hd| split; assumption]]
       | intros x d s mo RNG A k H0; exact H0].
    apply dspecT_pure_pre. intros HP.
    unfold ZHooksD.zliftD.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun d1 d s mo RNG A k =>
      d1 = d0 /\ (d = d0 /\ DINV Xdrv d0 s mo RNG A k /\ k + (c + n) <= kb)).
    { apply MokLogicSA.dspecT_get. intros d s mo RNG A k (-> & HD & H1).
      split; [exact (DINV_acct _ _ _ _ _ _ _ HD)| split; [reflexivity| split; [reflexivity| split; assumption]]]. }
    intros d1. apply dspecT_pure_pre. intros ->. cbv beta.
    destruct (m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []))
      as [[a g]|bs k0|code|k0] eqn:E;
      [| apply MokLogicSA.dspecT_unr; intros d s mo RNG A k (_ & HD & _); exact (DINV_acct _ _ _ _ _ _ _ HD) ..].
    destruct (HL HP a g eq_refl) as (HLo & HN0 & HLn & HLF).
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ d s mo RNG A k =>
      DINV Xdrv d s mo RNG A k /\ k + (c + N a) <= kb
      /\ exists ps, length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) /\ d = sd_blocks d0 (MokLogicSA.log_apply (rev (ZHooksD.zg_log g)) ps (d_blocks d0))).
    - eapply MokLogicSA.dspecT_conseq; [apply (RPR Xdrv (kb - (c + N a)) (rev (ZHooksD.zg_log g)) d0)| |].
      + intros d s mo RNG A k (-> & HD & Hk). split; [reflexivity|].
        pose proof (nlarge_nonneg (rev (ZHooksD.zg_log g))).
        split; [exact HD|]. split; [exact HLo|]. split; lia.
      + intros x d s mo RNG A k (HD & Hk & ps & Hlen & Hd). split; [exact HD|]. split; [lia| exists ps; split; [exact Hlen| exact Hd]].
    - intros ?. eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb (c + N a) (F' a)).
      + apply MokLogicSA.dspecT_modify. intros d s mo RNG A k (HD & Hk & ps & Hlen & ->).
        split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
        split; [apply (DINV_blocks _ _ _ _ _ _ _ _ HD); reflexivity|].
        split; [exact (HLF ps Hlen)| split; assumption].
      + intros a'. apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
  Qed.

  Lemma zlift_DBR : forall A0 req garb m Xdrv kb c n d0 (Pd : Prop) (F' : A0 -> DS -> Prop),
    0 <= c ->
    (Pd -> forall a g, m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])
                         = Prog.MRet (a, g) ->
       LOGOK Xdrv d0 (rev (ZHooksD.zg_log g)) /\ MokLogicSA.nlarge (rev (ZHooksD.zg_log g)) <= n
       /\ forall ps, length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) -> F' a (rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (ZHooksD.zliftD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun a => DB Xdrv kb c (F' a)).
  Proof.
    intros A0 req garb m Xdrv kb c n d0 Pd F' Hc HL.
    eapply MokLogicSA.dspecT_conseq;
      [apply (zlift_DBa A0 req garb m Xdrv kb c n d0 Pd (fun _ => 0) F' Hc)| intros d s mo RNG A k H0; exact H0|].
    - intros HP a g E. destruct (HL HP a g E) as (HLo & HLn & HLF). cbv beta.
      split; [exact HLo| split; [lia| split; [lia| exact HLF]]].
    - intros x d s mo RNG A k HB. cbv beta in HB. eapply DB_weak; [|exact HB]. lia.
  Qed.

  Lemma zlift_DB : forall A0 req garb m Xdrv kb c n d0 (Pd : Prop) (F' : DS -> Prop),
    0 <= c ->
    (Pd -> forall a g, m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])
                         = Prog.MRet (a, g) ->
       LOGOK Xdrv d0 (rev (ZHooksD.zg_log g)) /\ MokLogicSA.nlarge (rev (ZHooksD.zg_log g)) <= n
       /\ forall ps, length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) -> F' (rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (ZHooksD.zliftD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun _ => DB Xdrv kb c F').
  Proof.
    intros A0 req garb m Xdrv kb c n d0 Pd F' Hc HL. exact (zlift_DBR A0 req garb m Xdrv kb c n d0 Pd (fun _ => F') Hc HL).
  Qed.

   
  Lemma zlift_DB' : forall A0 req garb m Xdrv kb c n (F : DS -> Prop),
    0 <= c ->
    (forall d0, F d0 -> forall a g,
       m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
       LOGOK Xdrv d0 (rev (ZHooksD.zg_log g)) /\ MokLogicSA.nlarge (rev (ZHooksD.zg_log g)) <= n
       /\ forall ps, length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) -> F (rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    dspecT (DB Xdrv kb (c + n) F) (ZHooksD.zliftD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun _ => DB Xdrv kb c F).
  Proof.
    intros A0 req garb m Xdrv kb c n F Hc HL. apply dspecT_pt. intros d0.
    eapply MokLogicSA.dspecT_conseq; [apply (zlift_DB A0 req garb m Xdrv kb c n d0 (F d0) F Hc (HL d0))| |].
    - intros d s mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
      split; [exact HD| split; assumption].
    - intros x d s mo RNG A k HB. exact HB.
  Qed.

   
   
  Definition zpush (L : dsl_limits) (n : N) (p : aptr) (d : DS) : DS :=
    sd_arena_calls (sd_live (sd_arena d ((p, Z.of_N (DSL_ARENA_HDR L + n)) :: d_arena d))
                            (d_live d + Z.of_N (DSL_ARENA_HDR L + n))) (N.succ (d_arena_calls d)).
   
  Definition libp (p : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) : bool :=
    match p with Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def _ _) | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf _ _)
               | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz _) => true | _ => false end.
  Definition hclr (i : N) (d : DS) : DS := sd_h d (set_nthN i (d_h d) h_empty).
  

  Definition zliftS_post (d : DS) (log : list ZHooksD.zev) (ps : list aptr) (gh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zgS) : DS :=
    sd_alloc_n (sd_t (sd_blocks d (MokLogicSA.log_apply log ps (d_blocks d)))
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_errno
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_sys (d_t d)
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_sys gh))
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_errno gh)))
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_tick gh).

  Record flaws (Xdrv : list (aptr * Z)) (F : DS -> Prop) : Prop := mkFlaws {
     
    fl_vm : vstable F;
     
    fl_arena : forall n p d X, F d -> Permutation X (MokLogicSA.dblocks Xdrv d) -> (n <= DSL_BUF_MAX Lz)%N ->
      (Z.to_N (d_live d) + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N ->
      REQOK X (Z.of_N (DSL_ARENA_HDR Lz + n)) /\ F (zpush Lz n p d);
     
    fl_clr : forall d i, F d -> libp (h_p (nthN i (d_h d) h_empty)) = false -> F (hclr i d);
    fl_put : forall d i (e : handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj), F d -> h_kind (nthN i (d_h d) h_empty) = 0 -> libp (h_p e) = false ->
      h_kind e <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok e -> F (sd_h d (set_nthN i (d_h d) e));
     
    fl_kill_def : forall d i z ds a g, F d -> h_p (nthN i (d_h d) h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds) ->
      deflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) ds (mkZCall [] 0 z)
        (ZHooksD.mkG (d_alloc_n (hclr i d)) (d_sched32 (hclr i d)) (d_cfg (hclr i d)) []) = Prog.MRet (a, g) ->
      LOGOK Xdrv (hclr i d) (rev (ZHooksD.zg_log g))
      /\ forall ps, length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) -> F (rplay (hclr i d) (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g));
    fl_kill_inf : forall d i z st a g, F d -> h_p (nthN i (d_h d) h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st) ->
      inflateEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st (mkZCall [] 0 z)
        (ZHooksD.mkG (d_alloc_n (hclr i d)) (d_sched32 (hclr i d)) (d_cfg (hclr i d)) []) = Prog.MRet (a, g) ->
      LOGOK Xdrv (hclr i d) (rev (ZHooksD.zg_log g))
      /\ forall ps, length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) -> F (rplay (hclr i d) (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g));
     
    fl_gzok : forall d i g, F d -> h_p (nthN i (d_h d) h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g;
     
    fl_kill_gz : forall d i g a gh, F d -> 0 <= d_alloc_n d -> d_alloc_n d + KGZ_TK < 2 ^ 31 ->
      h_p (nthN i (d_h d) h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.gzclose_m
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0) g
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 (hclr i d)) = Prog.MRet (a, gh) ->
      LOGOK Xdrv (hclr i d) (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh))
      /\ forall ps, length ps = MokLogicSA.nZA (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ->
           F (zliftS_post (hclr i d) (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ps gh)
  }.

  

  Record alaws (Xdrv : list (aptr * Z)) (F : DS -> Prop) : Prop := mkALaws {
    al_vm : vstable F;
    al_arena : forall n p d X, F d -> Permutation X (MokLogicSA.dblocks Xdrv d) -> (n <= DSL_BUF_MAX Lz)%N ->
      (Z.to_N (d_live d) + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N ->
      REQOK X (Z.of_N (DSL_ARENA_HDR Lz + n)) /\ F (zpush Lz n p d)
  }.

  Lemma flaws_alaws : forall Xdrv F, flaws Xdrv F -> alaws Xdrv F.
  Proof. intros Xdrv F HF. constructor; [exact (fl_vm _ _ HF)| exact (fl_arena _ _ HF)]. Qed.

   
  Lemma alaws_WTA : forall Xdrv F k d0, alaws Xdrv F -> alaws Xdrv (fun d => F d /\ WTA k d0 d).
  Proof.
    intros Xdrv F k d0 HA. constructor.
    - exact (vstable_and _ _ (al_vm _ _ HA) (WTA_vm k d0)).
    - intros n p d X [Hf Hw] HX Hn Hl. destruct (al_arena _ _ HA n p d X Hf HX Hn Hl) as [Hr Hf'].
      split; [exact Hr| split; [exact Hf'| exact Hw]].
  Qed.

   
   
  Lemma zalloc_DBa : forall n Xdrv kb c F, 0 <= c -> alaws Xdrv F ->
    dspecT (DB Xdrv kb (c + MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz n) (fun _ => DB Xdrv kb c F).
  Proof.
    intros n Xdrv kb c F Hc HF. pose proof (kinc_range (Z.of_N (DSL_ARENA_HDR Lz + n))) as Hki.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb];
      [| apply dspecT_false; intros d s mo RNG A k (_ & _ & _ & H2); lia].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun d0 d s mo RNG A k =>
      d = d0 /\ DB Xdrv kb (c + MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F d0 s mo RNG A k).
    { apply MokLogicSA.dspecT_get. intros d s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [reflexivity| exact HB]]. }
    intros d0. cbv beta.
    destruct (DSL_BUF_MAX Lz <? n)%N eqn:E1.
    { apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [-> HB].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. eapply DB_weak; [|exact HB]. lia. }
    cbv zeta.
    destruct (DSL_LIVE_MAX Lz <? Z.to_N (d_live d0) + (DSL_ARENA_HDR Lz + n))%N eqn:E2.
    { apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [-> HB].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. eapply DB_weak; [|exact HB]. lia. }
    apply N.ltb_ge in E1. apply N.ltb_ge in E2.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun r d s mo RNG A k =>
      d = d0 /\ exists p, r = Some p /\ DB Xdrv kb c F (zpush Lz n p d0) s mo RNG A k).
    - eapply MokLogicSA.dspecT_liftP with
        (Pm := fun d s mo RNG A k =>
                 d = d0 /\ DB Xdrv kb (c + MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F d0 s mo RNG A k)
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
        unfold MokLogicSA.dblocks in HX |- *. unfold zpush. cbn [d_arena d_blocks sd_arena_calls sd_live sd_arena].
        apply Permutation_cons_app. exact HX.
      + intros d s mo RNG A k H0. exact H0.
      + intros d r s mo RNG A k [Hd Hq]. split; [|split; [exact Hd| exact Hq]].
        destruct Hq as (p & _ & HB). exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB).
    - intros r. destruct r as [p|].
      + eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c F).
        * apply MokLogicSA.dspecT_modify. intros d s mo RNG A k [-> (p1 & Hp & HB)]. injection Hp as <-.
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
        * intros ?. apply (VMP_ret' _ _ _ _ _ (al_vm _ _ HF)).
      + apply MokLogicSA.dspecT_unr. intros d s mo RNG A k [_ (p1 & Hp & _)]. discriminate.
  Qed.

  Lemma zalloc_DB : forall n Xdrv kb c F, 0 <= c -> flaws Xdrv F ->
    dspecT (DB Xdrv kb (c + MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz n) (fun _ => DB Xdrv kb c F).
  Proof. intros n Xdrv kb c F Hc HF. exact (zalloc_DBa n Xdrv kb c F Hc (flaws_alaws _ _ HF)). Qed.

  Lemma dup_DBa : forall p extra Xdrv kb c F, 0 <= c -> alaws Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz p extra) (fun _ => DB Xdrv kb c F).
  Proof.
    intros p extra Xdrv kb c F Hc HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup. cbv zeta.
    match goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply VMP_weak; [apply VMP_ret'| exact (al_vm _ _ HF)| lia]|].
    eapply MokLogicSA.dspecT_bind.
    - eapply MokLogicSA.dspecT_conseq; [apply (zalloc_DBa (lengthN p + extra) Xdrv kb c F Hc HF)| |].
      + intros d s mo RNG A k HB. eapply DB_weak; [|exact HB].
        pose proof (kinc_range (Z.of_N (DSL_ARENA_HDR Lz + (lengthN p + extra)))). lia.
      + intros x d s mo RNG A k HB. exact HB.
    - intros ok. apply (VMP_ret' _ _ _ _ _ (al_vm _ _ HF)).
  Qed.

  Lemma dup_DB : forall p extra Xdrv kb c F, 0 <= c -> flaws Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz p extra) (fun _ => DB Xdrv kb c F).
  Proof. intros p extra Xdrv kb c F Hc HF. exact (dup_DBa p extra Xdrv kb c F Hc (flaws_alaws _ _ HF)). Qed.

   
  Lemma dup_resa : forall p extra Xdrv kb c F, 0 <= c -> alaws Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz p extra)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ forall bs, r = Some bs -> bytes bs).
  Proof.
    intros p extra Xdrv kb c F Hc HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup. cbv zeta.
    match goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
    { apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB. split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|].
      split; [eapply DB_weak; [|exact HB]; lia| intros bs E; discriminate]. }
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c F).
    - eapply MokLogicSA.dspecT_conseq; [apply (zalloc_DBa (lengthN p + extra) Xdrv kb c F Hc HF)| |].
      + intros d s mo RNG A k HB. eapply DB_weak; [|exact HB].
        pose proof (kinc_range (Z.of_N (DSL_ARENA_HDR Lz + (lengthN p + extra)))). lia.
      + intros x d s mo RNG A k HB. exact HB.
    - intros ok. apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB|]].
      intros bs E. destruct ok; [|discriminate]. injection E as E. subst bs.
      apply KitFacts.bytes_ok_app; [exact (map_byte_of_bytes p)|].
      rewrite KitFacts.repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
  Qed.

  Lemma dup_res : forall p extra Xdrv kb c F, 0 <= c -> flaws Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz p extra)
           (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ forall bs, r = Some bs -> bytes bs).
  Proof. intros p extra Xdrv kb c F Hc HF. exact (dup_resa p extra Xdrv kb c F Hc (flaws_alaws _ _ HF)). Qed.

   
  Lemma dspecT_pure_r {X} (Pp : Prop) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.Prim.MD X) (P : DS -> tassn) (Q : X -> DS -> tassn) :
    (Pp -> dspecT P m Q) -> dspecT (fun d s mo RNG A k => P d s mo RNG A k /\ Pp) m Q.
  Proof. intros Hm d s mo RNG A k [HP Hp]. exact (Hm Hp d s mo RNG A k HP). Qed.

   
  Lemma hbytes_obj_of_kind : forall kind bs n, bytes bs ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok {| h_kind := kind; h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.obj_of_kind kind bs); h_n := n |}.
  Proof.
    intros kind bs n Hb bs1 [E|E]; cbn [h_p] in E; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.obj_of_kind in E;
      destruct (kind =? K_ZBUF); inversion E; subst; exact Hb.
  Qed.

   
   
   
  Definition KILLD_SA : Z -> option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> MD unit :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def (amallocD RESV) afreeD)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf (amallocD RESV) afreeD)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz (amallocD RESV) afreeD).
  Local Notation KILLD := KILLD_SA.

  

  Lemma zliftS_DB : forall A0 m Xdrv kb c n d0 (Pd : Prop) (F' : DS -> Prop),
    0 <= c ->
    (Pd -> forall a gh, m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0)
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d0) = Prog.MRet (a, gh) ->
       LOGOK Xdrv d0 (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh))
       /\ MokLogicSA.nlarge (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) <= n
       /\ forall ps, length ps = MokLogicSA.nZA (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ->
            F' (zliftS_post d0 (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ps gh)) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS (amallocD RESV) afreeD (A:=A0) ZHooksD.G0 m)
           (fun _ => DB Xdrv kb c F').
  Proof.
    intros A0 m Xdrv kb c n d0 Pd F' Hc HL.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb];
      [| apply dspecT_false; intros d s mo RNG A k (_ & _ & _ & _ & H2); lia].
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => Pd /\ (d = d0 /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb));
      [| intros d s mo RNG A k (Hd & HP & HD & H1 & H2); split; [exact HP| split; [exact Hd| split; assumption]]
       | intros x d s mo RNG A k H0; exact H0].
    apply dspecT_pure_pre. intros HP.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun d1 d s mo RNG A k =>
      d1 = d0 /\ (d = d0 /\ DINV Xdrv d0 s mo RNG A k /\ k + (c + n) <= kb)).
    { apply MokLogicSA.dspecT_get. intros d s mo RNG A k (-> & HD & H1).
      split; [exact (DINV_acct _ _ _ _ _ _ _ HD)| split; [reflexivity| split; [reflexivity| split; assumption]]]. }
    intros d1. apply dspecT_pure_pre. intros ->. cbv beta.
    destruct (m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d0)) as [[a gh]|bs k0|code|k0] eqn:E;
      [| apply MokLogicSA.dspecT_unr; intros d s mo RNG A k (_ & HD & _); exact (DINV_acct _ _ _ _ _ _ _ HD) ..].
    destruct (HL HP a gh eq_refl) as (HLo & HLn & HLF).
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ d s mo RNG A k =>
      DINV Xdrv d s mo RNG A k /\ k + c <= kb
      /\ exists ps, length ps = MokLogicSA.nZA (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh))
                    /\ d = sd_blocks d0 (MokLogicSA.log_apply (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ps (d_blocks d0))).
    - eapply MokLogicSA.dspecT_conseq;
        [apply (RPR Xdrv (kb - c) (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) d0)| |].
      + intros d s mo RNG A k (-> & HD & Hk). split; [reflexivity|].
        pose proof (nlarge_nonneg (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh))).
        split; [exact HD|]. split; [exact HLo|]. split; lia.
      + intros x d s mo RNG A k (HD & Hk & ps & Hlen & Hd). split; [exact HD|].
        split; [lia| exists ps; split; [exact Hlen| exact Hd]].
    - intros ?. eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c F').
      + apply MokLogicSA.dspecT_modify. intros d s mo RNG A k (HD & Hk & ps & Hlen & ->).
        split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
        split; [apply (DINV_blocks _ _ _ _ _ _ _ _ HD); reflexivity|].
        split; [exact (HLF ps Hlen)| split; assumption].
      + intros a'. apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
  Qed.

  

  Lemma zliftS_DBR : forall A0 m Xdrv kb c n d0 (Pd : Prop) (F' : A0 -> DS -> Prop),
    0 <= c ->
    (Pd -> forall a gh, m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0)
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d0) = Prog.MRet (a, gh) ->
       LOGOK Xdrv d0 (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh))
       /\ MokLogicSA.nlarge (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) <= n
       /\ forall ps, length ps = MokLogicSA.nZA (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ->
            F' a (zliftS_post d0 (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ps gh)) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS (amallocD RESV) afreeD (A:=A0) ZHooksD.G0 m)
           (fun a => DB Xdrv kb c (F' a)).
  Proof.
    intros A0 m Xdrv kb c n d0 Pd F' Hc HL.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb];
      [| apply dspecT_false; intros d s mo RNG A k (_ & _ & _ & _ & H2); lia].
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => Pd /\ (d = d0 /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb));
      [| intros d s mo RNG A k (Hd & HP & HD & H1 & H2); split; [exact HP| split; [exact Hd| split; assumption]]
       | intros x d s mo RNG A k H0; exact H0].
    apply dspecT_pure_pre. intros HP.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun d1 d s mo RNG A k =>
      d1 = d0 /\ (d = d0 /\ DINV Xdrv d0 s mo RNG A k /\ k + (c + n) <= kb)).
    { apply MokLogicSA.dspecT_get. intros d s mo RNG A k (-> & HD & H1).
      split; [exact (DINV_acct _ _ _ _ _ _ _ HD)| split; [reflexivity| split; [reflexivity| split; assumption]]]. }
    intros d1. apply dspecT_pure_pre. intros ->. cbv beta.
    destruct (m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d0)) as [[a gh]|bs k0|code|k0] eqn:E;
      [| apply MokLogicSA.dspecT_unr; intros d s mo RNG A k (_ & HD & _); exact (DINV_acct _ _ _ _ _ _ _ HD) ..].
    destruct (HL HP a gh eq_refl) as (HLo & HLn & HLF).
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ d s mo RNG A k =>
      DINV Xdrv d s mo RNG A k /\ k + c <= kb
      /\ exists ps, length ps = MokLogicSA.nZA (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh))
                    /\ d = sd_blocks d0 (MokLogicSA.log_apply (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ps (d_blocks d0))).
    - eapply MokLogicSA.dspecT_conseq;
        [apply (RPR Xdrv (kb - c) (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) d0)| |].
      + intros d s mo RNG A k (-> & HD & Hk). split; [reflexivity|].
        pose proof (nlarge_nonneg (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh))).
        split; [exact HD|]. split; [exact HLo|]. split; lia.
      + intros x d s mo RNG A k (HD & Hk & ps & Hlen & Hd). split; [exact HD|].
        split; [lia| exists ps; split; [exact Hlen| exact Hd]].
    - intros ?. eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c (F' a)).
      + apply MokLogicSA.dspecT_modify. intros d s mo RNG A k (HD & Hk & ps & Hlen & ->).
        split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
        split; [apply (DINV_blocks _ _ _ _ _ _ _ _ HD); reflexivity|].
        split; [exact (HLF ps Hlen)| split; assumption].
      + intros a'. apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
  Qed.

   
  Lemma kill_nlarge_gz : forall g (d : DS) a gh,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.gzclose_m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0) g
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d) = Prog.MRet (a, gh) ->
    MokLogicSA.nlarge (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) <= KGZ_KS.
  Proof.
    intros g d a gh OK E1.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf g OK
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d) eq_refl)
      as (a2 & gh2 & E2 & _ & _ & _ & _ & N2 & _).
    rewrite E1 in E2. injection E2 as <- <-.
    pose proof (nlarge_le_nZA (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh))) as L1.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA_rev in L1.
    pose proof (nZA_le_gz_ntick (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) as L2.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in N2. lia.
  Qed.

   
  Lemma kill_tick_gz : forall g (d : DS) a gh, 0 <= d_alloc_n d -> d_alloc_n d + KGZ_TK < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.gzclose_m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0) g
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d) = Prog.MRet (a, gh) ->
    d_alloc_n d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_tick gh <= d_alloc_n d + KGZ_TK.
  Proof.
    intros g d a gh H0 H1 OK E1.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf g OK
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d) eq_refl)
      as (a2 & gh2 & E2 & _ & _ & _ & T2 & N2 & _).
    rewrite E1 in E2. injection E2 as <- <-.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_tick] in T2.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in N2.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S in *.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in T2 by lia.
    lia.
  Qed.

  

  Lemma zliftS_tick : forall {A0} n j garb
      (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gzhooks OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zgS ->
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.SM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zgS A0)
      own R (d : DS) a gh,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_runS_nowf n j garb m own R ->
    0 <= d_alloc_n d -> d_alloc_n d + n < 2 ^ 31 ->
    m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS garb) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d)
      = Prog.MRet (a, gh) ->
    d_alloc_n d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_tick gh <= d_alloc_n d + n.
  Proof.
    intros A0 n j garb m own R d a gh HRun H0 H1 E1.
    destruct (HRun (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d) eq_refl)
      as (a2 & gh2 & E2 & _ & _ & _ & T2 & N2 & _).
    rewrite E1 in E2. injection E2 as <- <-.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_tick] in T2.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in T2 by lia.
    lia.
  Qed.

  Lemma nthN_set_same : forall {A} n (l : list A) (v : A), nthN n (set_nthN n l v) v = v.
  Proof.
    intros A n l. revert n. induction l as [|x t IH]; intros n v; [reflexivity|]. cbn [set_nthN].
    destruct (n =? 0)%N eqn:E; cbn [nthN]; rewrite E; [reflexivity| apply IH].
  Qed.

   
  Lemma hclr_kind : forall i d, h_kind (nthN i (d_h (hclr i d)) h_empty) = 0.
  Proof. intros i d. unfold hclr. cbn [d_h sd_h]. rewrite nthN_set_same. reflexivity. Qed.

   
  Lemma DB_up : forall Xdrv kb c c' F k d00 d s mo RNG A kk, c' <= c ->
    DB Xdrv kb c (fun d => F d /\ WTA k d00 d) d s mo RNG A kk ->
    DB Xdrv kb c' (fun d => F d /\ WTA (k + KGZ_TK) d00 d) d s mo RNG A kk.
  Proof.
    intros Xdrv kb c c' F k d00 d s mo RNG A kk Hc HB. eapply DB_frame; [exact Hc| |exact HB].
    intros [Hf Hw]. split; [exact Hf|].
    eapply WTA_mono; [exact Hw| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia].
  Qed.

  

  Lemma hclear_DB : forall slot Xdrv kb c F d0 k d00, 0 <= c -> flaws Xdrv F -> k + KGZ_TK <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
    dspecT (fun d s mo RNG A kk => d = d0 /\ DB Xdrv kb (c + (if h_kind (nthN slot (d_h d0) h_empty) =? 0 then 0 else KGZ_KS))
                                                (fun d' => F d' /\ WTA k d00 d') d s mo RNG A kk)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear KILLD slot)
           (fun _ => DB Xdrv kb c (fun d' => (F d' /\ WTA (k + KGZ_TK) d00 d') /\ h_kind (nthN slot (d_h d') h_empty) = 0)).
  Proof.
    intros slot Xdrv kb c F d0 k d00 Hc HF Hbd. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun e d s mo RNG A kk =>
      e = nthN slot (d_h d0) h_empty /\ (d = d0 /\
        DB Xdrv kb (c + (if h_kind (nthN slot (d_h d0) h_empty) =? 0 then 0 else KGZ_KS)) (fun d' => F d' /\ WTA k d00 d') d0 s mo RNG A kk)).
    { apply dspecT_pure. intros d s mo RNG A kk [-> HB].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| cbn [fst snd]; split; [reflexivity| split; [reflexivity| exact HB]]]. }
    intros e. apply dspecT_pure_pre. intros ->. cbv beta.
    destruct (h_kind (nthN slot (d_h d0) h_empty) =? 0) eqn:Ek.
    { apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk [-> (HD & [Hf Hw] & H1 & H2)].
      split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
      split; [exact HD|]. split; [| split; lia].
      split; [split; [exact Hf|]| apply Z.eqb_eq; exact Ek].
      eapply WTA_mono; [exact Hw| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]. }
    destruct (h_p (nthN slot (d_h d0) h_empty)) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|g|fd]|].
    3: {  
      eapply MokLogicSA.dspecT_bind with (Q1 := fun _ d s mo RNG A kk =>
        d = hclr slot d0 /\ (F d0 /\ WTA k d00 d0) /\ DINV Xdrv d s mo RNG A kk /\ kk + (c + 0) <= kb /\ kb <= K_SEC).
      - apply MokLogicSA.dspecT_modify. intros d s mo RNG A kk [-> (HD & Hf & H1 & H2)].
        split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|]. split; [reflexivity|]. split; [exact Hf|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S in H1.
        split; [apply (DINV_blocks _ d0); [exact HD| reflexivity| reflexivity]| split; lia].
      - intros ?. unfold KILLD_SA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def.
        eapply MokLogicSA.dspecT_bind.
        + apply (zlift_DB _ ZHooksD.req_fa ZHooksD.G0 (fun hk => deflateEnd_m hk ds (mkZCall [] 0 z)) Xdrv kb c 0
                          (hclr slot d0) (F d0 /\ WTA k d00 d0)
                          (fun d' => (F d' /\ WTA (k + KGZ_TK) d00 d') /\ h_kind (nthN slot (d_h d') h_empty) = 0) Hc).
          intros [Hf Hw] a1 g1 E1. destruct (fl_kill_def _ _ HF d0 slot z ds a1 g1 Hf Ep E1) as [HLo HLF].
          split; [exact HLo|]. split; [rewrite (kill_nlarge_def _ _ _ _ _ _ _ E1); lia|].
          intros ps Hlen. split; [split; [exact (HLF ps Hlen)|]| exact (hclr_kind slot d0)].
          apply (WTA_same k d00 d0); [exact Hw| exact (kill_tick_def _ _ _ _ _ _ _ E1)].
        + intros ?. apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk HB.
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB]. }
    3: {  
      eapply MokLogicSA.dspecT_bind with (Q1 := fun _ d s mo RNG A kk =>
        d = hclr slot d0 /\ (F d0 /\ WTA k d00 d0) /\ DINV Xdrv d s mo RNG A kk /\ kk + (c + 0) <= kb /\ kb <= K_SEC).
      - apply MokLogicSA.dspecT_modify. intros d s mo RNG A kk [-> (HD & Hf & H1 & H2)].
        split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|]. split; [reflexivity|]. split; [exact Hf|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S in H1.
        split; [apply (DINV_blocks _ d0); [exact HD| reflexivity| reflexivity]| split; lia].
      - intros ?. unfold KILLD_SA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf.
        eapply MokLogicSA.dspecT_bind.
        + apply (zlift_DB _ ZHooksD.req_fa ZHooksD.G0 (fun hk => inflateEnd_m hk st (mkZCall [] 0 z)) Xdrv kb c 0
                          (hclr slot d0) (F d0 /\ WTA k d00 d0)
                          (fun d' => (F d' /\ WTA (k + KGZ_TK) d00 d') /\ h_kind (nthN slot (d_h d') h_empty) = 0) Hc).
          intros [Hf Hw] a1 g1 E1. destruct (fl_kill_inf _ _ HF d0 slot z st a1 g1 Hf Ep E1) as [HLo HLF].
          split; [exact HLo|]. split; [rewrite (kill_nlarge_inf _ _ _ _ _ _ _ E1); lia|].
          intros ps Hlen. split; [split; [exact (HLF ps Hlen)|]| exact (hclr_kind slot d0)].
          apply (WTA_same k d00 d0); [exact Hw| exact (kill_tick_inf _ _ _ _ _ _ _ E1)].
        + intros ?. apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk HB.
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB]. }
    3: { 

      eapply MokLogicSA.dspecT_bind with (Q1 := fun _ d s mo RNG A kk =>
        d = hclr slot d0 /\ (F d0 /\ WTA k d00 d0) /\ DINV Xdrv d s mo RNG A kk /\ kk + (c + KGZ_KS) <= kb /\ kb <= K_SEC).
      - apply MokLogicSA.dspecT_modify. intros d s mo RNG A kk [-> (HD & Hf & H1 & H2)].
        split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|]. split; [reflexivity|]. split; [exact Hf|].
        split; [apply (DINV_blocks _ d0); [exact HD| reflexivity| reflexivity]| split; assumption].
      - intros ?. unfold KILLD_SA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz.
        eapply MokLogicSA.dspecT_bind.
        + apply (zliftS_DB _ (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.gzclose_m hk g) Xdrv kb c KGZ_KS
                           (hclr slot d0) (F d0 /\ WTA k d00 d0)
                           (fun d' => (F d' /\ WTA (k + KGZ_TK) d00 d') /\ h_kind (nthN slot (d_h d') h_empty) = 0) Hc).
          intros [Hf Hw] a1 gh E1. destruct (WTA_room k d00 d0 Hw Hbd) as [R0 R1].
          pose proof (fl_gzok _ _ HF d0 slot g Hf Ep) as Hok.
          destruct (fl_kill_gz _ _ HF d0 slot g a1 gh Hf R0 R1 Ep E1) as [HLo HLF].
          split; [exact HLo|]. split; [exact (kill_nlarge_gz g (hclr slot d0) a1 gh Hok E1)|].
          intros ps Hlen. split; [split; [exact (HLF ps Hlen)|]| exact (hclr_kind slot d0)].
          apply (WTA_step k KGZ_TK d00 d0); [exact Hw| exact (kill_tick_gz g (hclr slot d0) a1 gh R0 R1 Hok E1)|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia.
        + intros ?. apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk HB.
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB]. }
    all:  
      eapply MokLogicSA.dspecT_bind with
        (Q1 := fun _ => DB Xdrv kb c (fun d' => (F d' /\ WTA (k + KGZ_TK) d00 d') /\ h_kind (nthN slot (d_h d') h_empty) = 0));
      [ apply MokLogicSA.dspecT_modify; intros d s mo RNG A kk [-> (HD & [Hf Hw] & H1 & H2)];
        split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|];
        split; [apply (DINV_blocks _ d0); [exact HD| reflexivity| reflexivity]|];
        split; [split; [split; [apply (fl_clr _ _ HF); [exact Hf| rewrite Ep; reflexivity]
                               | exact (WTA_same k d00 d0 (hclr slot d0) Hw eq_refl)]
                       | exact (hclr_kind slot d0)]
               | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S in H1; split; lia]
      | intros ?; unfold KILLD_SA; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS];
        apply MokLogicSA.dspecT_ret; intros d s mo RNG A kk HB;
        split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB] ].
  Qed.

  Lemma hclear_DB' : forall slot Xdrv kb c F k d00, 0 <= c -> flaws Xdrv F -> k + KGZ_TK <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
    dspecT (DB Xdrv kb (c + KGZ_KS) (fun d => F d /\ WTA k d00 d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear KILLD slot)
           (fun _ => DB Xdrv kb c (fun d => F d /\ WTA (k + KGZ_TK) d00 d)).
  Proof.
    intros slot Xdrv kb c F k d00 Hc HF Hbd. apply dspecT_pt. intros d0.
    eapply MokLogicSA.dspecT_conseq; [apply (hclear_DB slot Xdrv kb c F d0 k d00 Hc HF Hbd)| |].
    - intros d s mo RNG A kk [Hd HB]. split; [exact Hd|]. eapply DB_weak; [|exact HB].
      match goal with |- context [if ?b then _ else _] => destruct b end; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia.
    - intros x d s mo RNG A kk (HD & (Hf & _) & H1 & H2). split; [exact HD| split; [exact Hf| split; assumption]].
  Qed.

   
  Lemma hput_DB : forall L kind p n Xdrv kb c F k d00, 0 <= c -> flaws Xdrv F -> libp p = false -> kind <> 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok {| h_kind := kind; h_p := p; h_n := n |} ->
    k + KGZ_TK <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
    dspecT (DB Xdrv kb (c + KGZ_KS) (fun d => F d /\ WTA k d00 d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput L KILLD kind p n)
           (fun _ => DB Xdrv kb c (fun d => F d /\ WTA (k + KGZ_TK) d00 d)).
  Proof.
    intros L kind p n Xdrv kb c F k d00 Hc HF Hl Hk Hb Hbd. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput.
    eapply MokLogicSA.dspecT_bind; [apply (VMP_choice _ _ _ _ _ (vstable_and _ _ (fl_vm _ _ HF) (WTA_vm k d00)))|]. intros slot.
    eapply MokLogicSA.dspecT_bind.
    { apply dspecT_pt. intros d0.
      eapply MokLogicSA.dspecT_conseq; [apply (hclear_DB slot Xdrv kb c F d0 k d00 Hc HF Hbd)| |intros x d s mo RNG A kk H0; exact H0].
      intros d s mo RNG A kk [Hd HB]. split; [exact Hd|]. eapply DB_weak; [|exact HB].
      match goal with |- context [if ?b then _ else _] => destruct b end; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia. }
    intros ?. eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c (fun d => F d /\ WTA (k + KGZ_TK) d00 d)).
    - apply MokLogicSA.dspecT_modify. intros d s mo RNG A kk (HD & ((Hf & Hw) & Hk0) & H1 & H2).
      split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
      split; [apply (DINV_blocks _ d); [exact HD| reflexivity| reflexivity]|].
      split; [split; [apply (fl_put _ _ HF); [exact Hf| exact Hk0| exact Hl| cbn; exact Hk| exact Hb]| exact Hw]| split; assumption].
    - intros ?. apply (VMP_ret' _ _ _ _ _ (vstable_and _ _ (fl_vm _ _ HF) (WTA_vm (k + KGZ_TK) d00))).
  Qed.

  

  Lemma hput_lib_DB : forall kind p n Xdrv kb c (F : DS -> Prop) (G : N -> DS -> Prop) k d00, 0 <= c -> flaws Xdrv F ->
    (forall d i, F d -> h_kind (nthN i (d_h d) h_empty) = 0 -> (i < 16)%N ->
       G i (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := p; h_n := n |}))) ->
    k + KGZ_TK <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
    dspecT (DB Xdrv kb (c + KGZ_KS) (fun d => F d /\ WTA k d00 d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput Lz KILLD kind p n)
           (fun slot => DB Xdrv kb c (fun d => G slot d /\ WTA (k + KGZ_TK) d00 d)).
  Proof.
    intros kind p n Xdrv kb c F G k d00 Hc HF HG Hbd. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput.
    eapply MokLogicSA.dspecT_bind; [apply (choice_res _ _ _ _ _ (vstable_and _ _ (fl_vm _ _ HF) (WTA_vm k d00)))|]. intros slot. cbv beta.
    apply dspecT_pure_r. intros Hs.
    assert (H16 : DSL_HANDLES Lz = 16%N) by reflexivity. rewrite H16 in Hs. specialize (Hs ltac:(discriminate)).
    eapply MokLogicSA.dspecT_bind.
    { apply dspecT_pt. intros d0.
      eapply MokLogicSA.dspecT_conseq; [apply (hclear_DB slot Xdrv kb c F d0 k d00 Hc HF Hbd)| |intros x d s mo RNG A kk H0; exact H0].
      intros d s mo RNG A kk [Hd HB]. split; [exact Hd|]. eapply DB_weak; [|exact HB].
      match goal with |- context [if ?b then _ else _] => destruct b end; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia. }
    intros ?. eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c (fun d => G slot d /\ WTA (k + KGZ_TK) d00 d)).
    - apply MokLogicSA.dspecT_modify. intros d s mo RNG A kk (HD & ((Hf & Hw) & Hk0) & H1 & H2).
      split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
      split; [apply (DINV_blocks _ d); [exact HD| reflexivity| reflexivity]|].
      split; [split; [exact (HG d slot Hf Hk0 Hs)| exact Hw]| split; assumption].
    - intros ?. apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact HB].
  Qed.

  Lemma hdrop_DB : forall L kind Xdrv kb c F k d00, 0 <= c -> flaws Xdrv F -> k + KGZ_TK <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
    dspecT (DB Xdrv kb (c + KGZ_KS) (fun d => F d /\ WTA k d00 d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hdrop L KILLD kind)
           (fun _ => DB Xdrv kb c (fun d => F d /\ WTA (k + KGZ_TK) d00 d)).
  Proof.
    intros L kind Xdrv kb c F k d00 Hc HF Hbd. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hdrop.
    pose proof (vstable_and _ _ (fl_vm _ _ HF) (WTA_vm k d00)) as HV.
    eapply MokLogicSA.dspecT_bind; [apply (VMP_choice _ _ _ _ _ HV)|]. intros start.
    eapply MokLogicSA.dspecT_bind; [apply (VMP_get _ _ _ _ HV)|]. intros d0. cbv beta.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d0)) as [slot|].
    2: { eapply MokLogicSA.dspecT_conseq; [apply (VMP_ret' _ Xdrv kb (c + KGZ_KS) _ HV)| intros d s mo RNG A kk HB; exact HB|].
         intros x d s mo RNG A kk HB. eapply DB_up; [|exact HB].
         unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia. }
    eapply MokLogicSA.dspecT_bind; [apply (hclear_DB' slot Xdrv kb c F k d00 Hc HF Hbd)|].
    intros ?. apply (VMP_ret' _ _ _ _ _ (vstable_and _ _ (fl_vm _ _ HF) (WTA_vm (k + KGZ_TK) d00))).
  Qed.

   
  Lemma hstore_DB : forall slot kind o n Xdrv kb c F,
    (forall d, F d -> F (sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some o; h_n := n |}))) ->
    dspecT (DB Xdrv kb c F) (hstore (St:=PStateA) (ptr:=aptr) slot kind o n) (fun _ => DB Xdrv kb c F).
  Proof.
    intros slot kind o n Xdrv kb c F HS. unfold hstore. apply MokLogicSA.dspecT_modify.
    intros d s mo RNG A k (HD & Hf & H1 & H2). split; [exact (DINV_acct _ _ _ _ _ _ _ HD)|].
    split; [apply (DINV_blocks _ d); [exact HD| reflexivity| reflexivity]|].
    split; [exact (HS d Hf)| split; assumption].
  Qed.

   
  Lemma keep_DB : forall kind p Xdrv kb c F k d00, 0 <= c -> flaws Xdrv F -> kind <> 0 ->
    k + KGZ_TK <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
    dspecT (DB Xdrv kb (c + KGZ_KS + 1) (fun d => F d /\ WTA k d00 d)) (keepD (amallocD RESV) afreeD kind p)
           (fun _ => DB Xdrv kb c (fun d => F d /\ WTA (k + KGZ_TK) d00 d)).
  Proof.
    intros kind p Xdrv kb c F k d00 Hc HF Hk Hbd. unfold keepD.
    pose proof (vstable_and _ _ (fl_vm _ _ HF) (WTA_vm k d00)) as HV.
    destruct p as [|b0 p0].
    { cbv beta iota zeta.
      eapply MokLogicSA.dspecT_conseq; [apply (VMP_ret' _ Xdrv kb (c + KGZ_KS + 1) _ HV)| intros d s mo RNG A kk HB; exact HB|].
      intros x d s mo RNG A kk HB. eapply DB_up; [|exact HB].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia. }
    cbv beta iota zeta.
    eapply MokLogicSA.dspecT_bind;
      [apply (dup_resa _ 0 Xdrv kb (c + KGZ_KS) (fun d => F d /\ WTA k d00 d)
                       ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia)
                       (alaws_WTA _ _ k d00 (flaws_alaws _ _ HF)))|]. intros q. cbv beta.
    destruct q as [bs|].
    2: { apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk [HB _].
         split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|].
         eapply DB_up; [|exact HB]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia. }
    apply dspecT_pure_r. intros Hbs. specialize (Hbs bs eq_refl).
    eapply MokLogicSA.dspecT_bind;
      [apply (hput_DB Lz kind _ _ Xdrv kb c F k d00 Hc HF);
         [unfold libp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.obj_of_kind; destruct (kind =? K_ZBUF); reflexivity
         | exact Hk| exact (hbytes_obj_of_kind _ _ _ Hbs)| exact Hbd]|].
    intros ?. apply (VMP_ret' _ _ _ _ _ (vstable_and _ _ (fl_vm _ _ HF) (WTA_vm (k + KGZ_TK) d00))).
  Qed.

   
   
   
  

  Definition LIBF2 (CAPS : list (aptr * Z) -> DS -> Prop) : Prop :=
    forall Xdrv (d : DS) es (g : ZHooksD.zghost) k, CAPS Xdrv d ->
      0 <= d_alloc_n d -> d_alloc_n d + 5 < 2 ^ 32 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.allocs_only es -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.req_okT es -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA es <= 5)%nat ->
      rev (ZHooksD.zg_log g) = es ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.frees_of es ->
      ZHooksD.zg_tick g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks k (d_alloc_n d) -> (k <= 5)%nat ->
      LOGOK Xdrv d (rev (ZHooksD.zg_log g))
      /\ forall ps, length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) ->
           CAPS Xdrv (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)).

   
  Lemma nlarge_lifo : forall es, MokLogicSA.nlarge (es ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.frees_of es) <= Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA es).
  Proof.
    intros es. pose proof (nlarge_le_nZA (es ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.frees_of es)) as Hle.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA_app, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.nZA_frees_of, Nat.add_0_r in Hle. exact Hle.
  Qed.

   
  Definition CAPS_BYTES (CAPS : list (aptr * Z) -> DS -> Prop) : Prop :=
    forall Xdrv d, CAPS Xdrv d -> bytes (d_prog d) /\ Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok (d_h d).

End Prim.
