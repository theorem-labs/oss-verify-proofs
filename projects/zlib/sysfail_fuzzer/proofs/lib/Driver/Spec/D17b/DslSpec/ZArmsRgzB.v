(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFactsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzOpenM GzDopenM GzSetparamsM GzErrorS StrError GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzArmReqsB GzOIPre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLiftSRT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Lemma gzopen_m_reqs0S : forall garb path mode, ZLiftSRT.gz_reqs0S garb (fun hk => GzOpenM.gzopen_m hk path mode).
Proof. intros garb path mode. exact (GzArmReqsB.reqs0_of_totQ _ _ _ (GzArmReqsB.gzopen_m_totQ0 garb path mode)). Qed.
Lemma gzdopen_m_reqs0S : forall garb fd mode, ZLiftSRT.gz_reqs0S garb (fun hk => GzDopenM.gzdopen_m hk fd mode).
Proof. intros garb fd mode. exact (GzArmReqsB.reqs0_of_totQ _ _ _ (GzArmReqsB.gzdopen_m_totQ0 garb fd mode)). Qed.
Lemma gzsetparams_m_reqs0S : forall g level strategy,
  (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
  ZLiftSRT.gz_reqs0S ZHooksD.G0
    (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g level strategy).
Proof.
  intros g level strategy HW. exact (GzArmReqsB.reqs0_of_totQ _ _ _ (GzArmReqsB.gzsetparams_m_totQ0 g level strategy HW)).
Qed.



Section L2.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
Lemma gz_extrasD_R : forall k, RSD (gz_extrasD (St:=S1) (ptr:=P1) k) (gz_extrasD (St:=S2) (ptr:=P2) k).
Proof.
  induction k as [|k IH]; cbn [gz_extrasD].
  - grsolve_with gratom_prim.
  - grsolve_with ltac:(idtac; lazymatch goal with
                       | |- RSDat _ _ _ _ _ _ _ (gz_extrasD _) (gz_extrasD _) _ => apply IH
                       | |- _ => gratom_prim end).
Qed.
Lemma gz_modeD_R : RSD (gz_modeD (St:=S1) (ptr:=P1)) (gz_modeD (St:=S2) (ptr:=P2)).
Proof.
  unfold gz_modeD.
  grsolve_with ltac:(idtac; lazymatch goal with
                     | |- RSDat _ _ _ _ _ _ _ (gz_extrasD _) (gz_extrasD _) _ => apply gz_extrasD_R
                     | |- _ => gratom_prim end).
Qed.
End L2.

Section RZ.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
Hypothesis HKgzR : forall k, 0 <= k -> forall g, RSDr k (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2)).


Hypothesis CAP_T : forall live A B E, CAP live A B E.
Hypothesis LROOM_T : forall (n : nat) (k : Z), LROOM n k.
Hypothesis HM0 : forall X n, 0 <= n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (ZLiftSRT.QM0 RX X n).
#[local] Abbreviation ZATOM := (ZLiftSRT.zliftS_RbT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm CAP_T LROOM_T HM0 HF).

 
#[local] Abbreviation ARMt m1 m2 K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  RSDatZ E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).
#[local] Abbreviation ARMtO m1 m2 K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  OKH (d_h w) -> RSDatZ E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).

Lemma killZ_RrB k : 0 <= k -> forall kind p n, RSDr k (KILL1 kind p n) (KILL2 kind p n).
Proof. intros Hk. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm (CL_r CL k Hk) HF (HKgzR k Hk)). Qed.

 
Ltac atomZB :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) _ => eapply dsl_hput_R; hyps
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (gz_modeD) (gz_modeD) _ => apply gz_modeD_R
  | |- _ => gratom_prim
  end.
Ltac fsetupZB k := pose proof (CL_r CL k ltac:(lia)) as CLr; pose proof (killZ_RrB k ltac:(lia)) as HK; pose proof (HKgzR k ltac:(lia)) as HKGr.
 
Local Ltac leafOIB :=
  idtac; cbv beta iota zeta in *;
  first
    [ exact I
    | assumption
    | match goal with Heq : h_p ?e = Some _, H : match h_p ?e with _ => _ end |- _ => rewrite Heq in H; exact H end ].
 
Ltac atomZpB :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzOpenM.gzopen_m hk ?path ?mode)) _ _ =>
      let k := gproom_k in
      eapply (ZATOM _ _ (gzopen_m_reqs0S _ path mode) _ _ k); [lia| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzDopenM.gzdopen_m hk ?fd ?mode)) _ _ =>
      let k := gproom_k in
      eapply (ZATOM _ _ (gzdopen_m_reqs0S _ fd mode) _ _ k); [lia| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzSetparamsM.gzsetparams_m hk _ _ ?g ?lv ?st)) _ _ =>
      let k := gproom_k in
      let HW := fresh "HW" in
      assert (HW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) by (apply GzOIPre.gz_wokw_of_OI_D; leafOIB);
      eapply (ZATOM _ _ (gzsetparams_m_reqs0S g lv st HW) _ _ k); [lia| eassumption]
  end.

 
Local Ltac gpchainRf n atompR leafR atomp fsetup fatom :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta; autorewrite with rdmap;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainRf m atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainRf m atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ _ _ _ =>
      tryif (eapply RSDat_post_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpleafRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_post_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpleafRf m atompR leafR atomp fsetup fatom])
  end
  end
with gpleafRf n atompR leafR atomp fsetup fatom :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ _) =>
      split; [reflexivity| split; [first [gproom | apply LROOM_T]| leafR]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| first [gproom | apply LROOM_T]]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainRf m atompR leafR atomp fsetup fatom]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => first [gproom | apply LROOM_T]
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainRf m atompR leafR atomp fsetup fatom
  end
  end.

 
Theorem arm35_Rk : ARMt (@GzOpenArmS.op_gz_open S1 P1 malloc1 free1 get1 set1)
                        (@GzOpenArmS.op_gz_open S2 P2 malloc2 free2 get2 set2) 0.
Proof.
  intros E0 w0 kk Hkk HR0. pose proof RSimD.Lz_req as HLz. unfold GzOpenArmS.op_gz_open.
  gpchainRf constr:(40%nat) gpnoR gpnoR atomZpB fsetupZB atomZB.
Qed.

 
Theorem arm36_Rk : ARMt (@GzCfgArmsS.op_gz_dopen S1 P1 malloc1 free1 get1 set1)
                        (@GzCfgArmsS.op_gz_dopen S2 P2 malloc2 free2 get2 set2) 0.
Proof.
  intros E0 w0 kk Hkk HR0. pose proof RSimD.Lz_req as HLz. unfold GzCfgArmsS.op_gz_dopen.
   
  gpchainRf constr:(5%nat) gpnoR gpnoR atomZpB fsetupZB atomZB.
  all: gpleafRf constr:(5%nat) gpnoR gpnoR atomZpB fsetupZB atomZB.
  all: gpleafRf constr:(40%nat) gpnoR gpnoR atomZpB fsetupZB atomZB.
Qed.

 
Ltac atompRB :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget _ _) _ =>
      let k := gproom_k in
      lazymatch goal with HO : OKH (d_h w) |- _ =>
        eapply (dsl_hget_Rk _ _ _ _ _ _ _ k _ _ (fun e => match h_p e with Some o => OIdef.OI_D o | None => True end));
          [exact HO| exact I| eassumption] end
  end.

 
Theorem arm38_RkO : ARMtO (@GzCfgArmsS.op_gz_setparams S1 P1 malloc1 free1 get1 set1 StrError.strerror_m (@GzErrorS.gz_error_h))
                          (@GzCfgArmsS.op_gz_setparams S2 P2 malloc2 free2 get2 set2 StrError.strerror_m (@GzErrorS.gz_error_h)) 0.
Proof.
  intros E0 w0 kk Hkk HR0 HO0. pose proof RSimD.Lz_req as HLz. unfold GzCfgArmsS.op_gz_setparams.
  gpchainRf constr:(40%nat) atompRB leafOIB atomZpB fsetupZB atomZB.
Qed.
End RZ.



Section ArmsP.


Hypothesis HKgzPr : forall k, 0 <= k -> forall g,
  RSimD.RSD (CAP:=CAPr (CAP:=CAPP) (LROOM:=LROOMP) k) (T:=zt) (H:=zobj) nstep nstep PhiP PhiP RXP (zkillD_gzP g) (zkillD_gzP g).

Theorem arm35_RP : RSDPo (@GzOpenArmS.op_gz_open PState bptr raw_malloc raw_free ps_so set_so_ps)
                         (@GzOpenArmS.op_gz_open PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof using HKgzPr.
  intros E0 w0 _. eapply RSDat_room_eqA.
  exact (@arm35_Rk _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps
           raw_malloc raw_malloc raw_free raw_free RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair HKgzPr
           (fun _ _ _ _ => I) (fun _ _ => I) ZLiftSRT.malloc_pair0P E0 w0 0 ltac:(lia) I).
Qed.

Theorem arm36_RP : RSDPo (@GzCfgArmsS.op_gz_dopen PState bptr raw_malloc raw_free ps_so set_so_ps)
                         (@GzCfgArmsS.op_gz_dopen PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof using HKgzPr.
  intros E0 w0 _. eapply RSDat_room_eqA.
  exact (@arm36_Rk _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps
           raw_malloc raw_malloc raw_free raw_free RXP RXP_get RXP_set RXP_perm _ _ _ CL_P free_pair HKgzPr
           (fun _ _ _ _ => I) (fun _ _ => I) ZLiftSRT.malloc_pair0P E0 w0 0 ltac:(lia) I).
Qed.

Theorem arm38_RPO : RSDPo
  (@GzCfgArmsS.op_gz_setparams PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h))
  (@GzCfgArmsS.op_gz_setparams PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)).
Proof using HKgzPr.
  intros E0 w0 HO0. eapply RSDat_room_eqA.
  exact (@arm38_RkO _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps
           raw_malloc raw_malloc raw_free raw_free RXP RXP_get RXP_set RXP_perm _ _ _ CL_P free_pair HKgzPr
           (fun _ _ _ _ => I) (fun _ _ => I) ZLiftSRT.malloc_pair0P E0 w0 0 ltac:(lia) I HO0).
Qed.
End ArmsP.
