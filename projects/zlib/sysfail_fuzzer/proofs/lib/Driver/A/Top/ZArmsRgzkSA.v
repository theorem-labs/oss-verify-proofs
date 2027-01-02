(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFactsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzOpenM GzDopenM GzPathS GzRunS GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzOpenRunNoWf GzDopenRun GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillGzFactsQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsRgzB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import KillTblSA ZArmsKitkSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Section KeepGz.
Context {S1 P1 : Type}.
Variables (step1 : node -> Model -> resp -> Model -> list event -> Prop) (Phi1 : node -> Model -> Prop).
Lemma HKEEP1_gz_extrasD : forall k, HKEEP1 step1 Phi1 (gz_extrasD (St:=S1) (ptr:=P1) k).
Proof.
  induction k as [|k IH]; cbn [gz_extrasD]; unfold DslPrimD.bind, DslPrimD.ret.
  - apply HKEEP1_ret.
  - apply HKEEP1_bind; [apply HKEEP1_choice| intros c; cbv beta].
    apply HKEEP1_bind; [exact IH| intros t; cbv beta zeta; apply HKEEP1_ret].
Qed.
Lemma HKEEP1_gz_modeD : HKEEP1 step1 Phi1 (gz_modeD (St:=S1) (ptr:=P1)).
Proof.
  unfold gz_modeD, DslPrimD.bind, DslPrimD.ret.
  apply HKEEP1_bind; [apply HKEEP1_choice| intros b; cbv beta].
  apply HKEEP1_bind; [apply HKEEP1_choice| intros nx; cbv beta].
  apply HKEEP1_bind; [apply HKEEP1_gz_extrasD| intros xs; cbv beta zeta; apply HKEEP1_ret].
Qed.
End KeepGz.



Section KillN.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
#[local] Abbreviation RSDatK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
Variables (kill1 : Z -> option zobj -> Z -> MD S1 P1 zt zobj unit) (kill2 : Z -> option zobj -> Z -> MD S2 P2 zt zobj unit).
Hypothesis HK : forall kind p n, Pk p ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX (kill1 kind p n) (kill2 kind p n).
Hypothesis HKK : forall kind p n, HKEEP1 step1 Phi1 (kill1 kind p n).

Lemma dsl_hput_RkN L kind p n : forall E w, TBLk (d_h w) ->
  RSDatK E w (DslPrimD.dsl_hput L kill1 kind p n) (DslPrimD.dsl_hput L kill2 kind p n)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.eqA).
Proof.
  intros E w HT. unfold DslPrimD.dsl_hput, DslPrimD.bind, DslPrimD.ret, DslPrimD.modify.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind;
    [apply (RSDat_hkeep step1 step2 Phi1 Phi2 RX); [apply HKEEP1_choice| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dsl_choice_R]|].
  intros w1 s1 s2 [Ha Hh1]. destruct Ha. cbv beta.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind;
    [eapply dsl_hclear_Rk with (HK := HK) (HKK := HKK); rewrite Hh1; exact HT|].
  intros w2 u1 u2 [_ _]. cbv beta.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind with (QA := fun w' (u1 u2 : unit) =>
    w' = sd_h w2 (set_nthN s1 (d_h w2) {| h_kind := kind; h_p := p; h_n := n |})).
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat, modifyD. apply rsim_ret. intros r1 mo1 r2 mo2 HR.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.QW.
    exists (sd_h w2 (set_nthN s1 (d_h w2) {| h_kind := kind; h_p := p; h_n := n |})). cbn [fst snd].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RW_fields RX E w2 _ _ _ _ _ eq_refl HR).
  - intros w3 v1 v2 ->. cbv beta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. reflexivity.
Qed.
End KillN.

 
Definition cstr_pathOK (o : option (list Z)) : Prop :=
  forall l, o = Some l -> Z.of_nat (length (firstn (DeflateApi2.zstrlen l) l)) <= GzPathS.GZ_PATH_MAX.



Section CstrV.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
#[local] Abbreviation RSDatV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).

Lemma dsl_bounded_RV L cap : forall E (w : dstate (P1 * P2) zt zobj),
  RSDatV E w (DslPrimD.dsl_bounded (St:=S1) (ptr:=P1) L cap) (DslPrimD.dsl_bounded (St:=S2) (ptr:=P2) L cap)
    (fun w' a1 a2 => a1 = a2 /\ (a1 <= cap)%N).
Proof.
  intros E w. unfold DslPrimD.dsl_bounded.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind_eq;
    [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dsl_u16_R|].
  intros w1 x. cbv beta zeta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. cbv beta.
  split; [reflexivity|].
  destruct (DSL_BUF_MAX L <? cap)%N eqn:Ec; cbv iota.
  - apply N.ltb_lt in Ec. pose proof (N.mod_lt (Z.to_N x) (DSL_BUF_MAX L + 1) ltac:(lia)) as Hm.
    revert Hm. generalize (Z.to_N x mod (DSL_BUF_MAX L + 1))%N. intros t Hm. lia.
  - pose proof (N.mod_lt (Z.to_N x) (cap + 1) ltac:(lia)) as Hm.
    revert Hm. generalize (Z.to_N x mod (cap + 1))%N. intros t Hm. lia.
Qed.

Lemma dsl_take_RV L cap : forall E (w : dstate (P1 * P2) zt zobj),
  RSDatV E w (DslPrimD.dsl_take (St:=S1) (ptr:=P1) L cap) (DslPrimD.dsl_take (St:=S2) (ptr:=P2) L cap)
    (fun w' a1 a2 => a1 = a2 /\ (length a1 <= N.to_nat cap)%nat).
Proof.
  intros E w. unfold DslPrimD.dsl_take.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind; [apply dsl_bounded_RV|].
  intros w1 x x' [<- Hx]. cbv beta.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat, pureD. cbv beta zeta. autorewrite with rdmap.
  repeat (match goal with |- context [if ?b then _ else _] =>
            lazymatch b with
            | true => fail
            | false => fail
            | context [if _ then _ else _] => fail
            | _ => destruct b eqn:?; cbv iota
            end end);
  apply rsim_ret; intros s1 mo1 s2 mo2 HRW; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.QW;
  lazymatch goal with |- context [sd_pc _ (d_pc w1 + ?v)] => exists (sd_pc w1 (d_pc w1 + v)) end;
  cbn [Datatypes.fst Datatypes.snd];
  (split; [split; [reflexivity| ]
          | split; [reflexivity| split; [reflexivity|
              exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RW_fields RX E w1 _ _ _ _ _ eq_refl HRW)]]]).
  all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.zslice; rewrite length_firstn;
       repeat (lazymatch goal with
               | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
               | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
               end); lia.
Qed.
End CstrV.



Section FrameR.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
#[local] Abbreviation RSDatK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDatKr k := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat
                                     (CAP:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.CAPr (CAP:=CAP) (LROOM:=LROOM) k)
                                     (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).

Lemma RSDat_frame_tkR {A} k (R : A -> Prop) E (w : dstate (P1 * P2) zt zobj) (m1 : MD S1 P1 zt zobj A) (m2 : MD S2 P2 zt zobj A) :
  RSDatKr k E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ R a1) -> HKEEP1 step1 Phi1 m1 -> LROOM (length (d_blocks w)) k ->
  TBLk (d_h w) ->
  RSDatK E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ R a1 /\ TBLk (d_h w')).
Proof.
  intros Hm HK HR HT.
  pose proof (RSDat_hkeep step1 step2 Phi1 Phi2 RX E w m1 m2 _ HK Hm) as Hm2.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat in *. eapply rsim_pre.
  - eapply rsim_post; [exact Hm2|].
    intros [a1 d1] [a2 d2] s1 mo1 s2 mo2 (w' & [[HQa HQr] Hh] & H1 & H2 & HX & HC & HR'). exists w'. cbn [fst snd] in *.
    split; [split; [exact HQa| split; [exact HR'| split; [exact HQr| rewrite Hh; exact HT]]]|].
    split; [exact H1|]. split; [exact H2|]. split; [exact HX| exact HC].
  - intros s1 mo1 s2 mo2 [HX HC]. split; [exact HX| split; [exact HC| exact HR]].
Qed.
End FrameR.

 
Lemma log_reqsNS_of_runL_nowf {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R :
  GzRunNoWf.gz_runL_nowf n j garb m own R -> ZArmsFactsR.log_reqsNS n garb m.
Proof.
  intros H t sc cf sy er a g' E.
  destruct (GzRunNoWf.gz_runS_of_runL_nowf n j garb m own R H (ZHooksS.mkGS t sc cf sy er []) eq_refl)
    as (a0 & gh0 & E0 & _ & _ & _ & _ & HN & HQ & _ & _).
  rewrite E in E0. injection E0 as Ha Hg. subst a0 gh0.
  split; [exact HQ|].
  pose proof (ZKillGzFactsQ.nZA_le_ntick (ZHooksS.gs_log g')) as Hle.
   
  exact (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) Hle) HN).
Qed.

 
Lemma gzopen_m_reqsNS : forall path mode, Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
  ZArmsFactsR.log_reqsNS GzOpenRunNoWf.GZOPEN_TICKS ZHooksD.G0 (fun hk => GzOpenM.gzopen_m hk path mode).
Proof.
  intros path mode HP. exact (log_reqsNS_of_runL_nowf _ _ _ _ _ _ (GzOpenRunNoWf.gzopen_runL ZHooksD.G0 path mode HP)).
Qed.
Lemma gzdopen_m_reqsNS : forall fd mode,
  ZArmsFactsR.log_reqsNS GzDopenRun.GZDOPEN_TICKS ZHooksD.G0 (fun hk => GzDopenM.gzdopen_m hk fd mode).
Proof.
  intros fd mode. exact (log_reqsNS_of_runL_nowf _ _ _ _ _ _ (GzDopenRun.gzdopen_run ZHooksD.G0 fd mode)).
Qed.

Section RZgk.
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
Hypothesis HKgzRk : forall k, 0 <= k -> forall g, GzCloseRunS.gzclose_ok g -> RSDr k (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2)).

 
#[local] Abbreviation ARMtT m1 m2 K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  TBLk (d_h w) -> RSDatZ E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).

Lemma killZ_RrkG k : 0 <= k -> forall kind p n, Pk p -> RSDr k (KILL1 kind p n) (KILL2 kind p n).
Proof.
  intros Hk. exact (killD_RGk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm (CL_r CL k Hk) HF (HKgzRk k Hk)).
Qed.



Lemma zliftS_RbkT {A} K (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) :
  ZArmsFactsR.log_reqsNS K garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k ->
  LROOM (length (d_blocks w)) k -> TBLk (d_h w) ->
  RSDatZ E w (@ZHooksS.zliftS S1 P1 malloc1 free1 A garb m) (@ZHooksS.zliftS S2 P2 malloc2 free2 A garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K) /\ TBLk (d_h w')).
Proof.
  intros Hq E w k Hk HR HT. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_post.
  - apply (RSDat_hkeep step1 step2 Phi1 Phi2 RX); [apply HKEEP1_zliftS|].
    apply (ZArmsFactsR.zliftS_Rb step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K garb m Hq E w (k - K));
      [lia|].
    eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
  - intros w' a1 a2 [[Ha HR'] Hh]. split; [exact Ha|]. split; [exact HR'|]. rewrite Hh. exact HT.
Qed.

 
Lemma dsl_cstr_RkRT k : 0 <= k -> forall E (w : dstate (P1 * P2) zt zobj), LROOM (length (d_blocks w)) k -> TBLk (d_h w) ->
  RSDatZ E w (DslPrimD.dsl_cstr malloc1 Lz 255) (DslPrimD.dsl_cstr malloc2 Lz 255)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ cstr_pathOK a1 /\ TBLk (d_h w')).
Proof.
  intros Hk E w HR HT. pose proof (CL_r CL k Hk) as CLr. pose proof RSimD.Lz_req as HLz.
  eapply (RSDat_frame_tkR step1 step2 Phi1 Phi2 RX k cstr_pathOK); [| hk_gen| exact HR| exact HT].
  unfold DslPrimD.dsl_cstr.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind; [apply dsl_take_RV|].
  intros w1 p p' [<- Hp]. cbv beta. unfold DslPrimD.dsl_dup. cbv beta zeta.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_if; intros Hb.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. cbv beta. split; [reflexivity|].
    intros l E1. discriminate E1.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind_eq;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dsl_zalloc_R; hyps|].
    intros w2 ok. cbv beta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. cbv beta.
    split; [reflexivity|].
    intros l E1. destruct ok; cbv iota in E1; [| discriminate E1]. injection E1 as <-.
    rewrite length_firstn, length_app, length_map.
    assert (E2 : length (repeatN 1%N (0 : Z)) = 1%nat) by reflexivity. rewrite E2.
    change (N.to_nat 255) with 255%nat in Hp. unfold GzPathS.GZ_PATH_MAX. lia.
Qed.



Local Ltac fsetupZgk kf :=
  let H0 := fresh "Hk0" in assert (H0 : 0 <= kf) by lia;
  pose proof (CL_r CL kf H0) as CLr; pose proof (killZ_RrkG kf H0) as HKk; clear H0.
Local Ltac atomZpgkT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzOpenM.gzopen_m hk ?path ?mode)) _ _ =>
      let kr := gproom_k in
      let HP := fresh "HP" in
      assert (HP : Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX)
        by (match goal with HV : _ |- _ => exact (HV _ eq_refl) end);
      eapply (zliftS_RbkT _ _ _ (gzopen_m_reqsNS path mode HP) _ _ kr); [lia| eassumption| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzDopenM.gzdopen_m hk ?fd ?mode)) _ _ =>
      let kr := gproom_k in
      eapply (zliftS_RbkT _ _ _ (gzdopen_m_reqsNS fd mode) _ _ kr); [lia| eassumption| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (gz_modeD) (gz_modeD) _ =>
      let kr := gproom_k in
      eapply RSDat_frame_tk with (k := kr); [apply ZArmsRgzB.gz_modeD_R| apply HKEEP1_gz_modeD| eassumption| eassumption]
  end.
Local Ltac atompRgk :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr _ _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr _ _ _) _ =>
      let kr := gproom_k in
      eapply (dsl_cstr_RkRT kr); [lia| eassumption| eassumption]
  end.


Local Ltac gzhput_tailK :=
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w _ _ _ =>
      lazymatch goal with
      | HR : L (length (d_blocks w)) ?kr |- _ =>
          eapply RSDat_bind_room with (k := kr);
          [ eapply (RSDat_frame_eq _ _ _ _ _ kr);
            [ fsetupZgk kr;
              lazymatch goal with
              | HK0 : forall kind p n, Pk p -> _, HKK0 : forall kind p n, HKEEP1 _ _ _ |- _ =>
                  eapply dsl_hput_RkN with (HK := HK0) (HKK := HKK0); assumption
              end
            | exact HR ]
          | intros ?w ?a ?HR; cbv beta; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg; cbv beta;
            split; [reflexivity| gproom] ]
      end
  end.


Local Ltac gpchainRZkG atompR atomp :=
  cbv beta; rdmap_ifK;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput _ _ _ (Some (ZO_gz _)) _) _) _ _ => gzhput_tailK
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput _ _ _ (Some (ZO_gz _)) _) _) _ _ => gzhput_tailK
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      tryif (eapply RSDat_bind_roomRT; [atompR|])
      then (intros ?w ?a ?HR ?HRa ?HT; gpchainRZkG atompR atomp)
      else (eapply RSDat_bind_roomT; [gpatomNZk atomp fsetupZgk| intros ?w ?a ?HR ?HT; gpchainRZkG atompR atomp])
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      tryif (eapply RSDat_bind_roomRT; [atompR|])
      then (intros ?w ?a ?HR ?HRa ?HT; gpchainRZkG atompR atomp)
      else (eapply RSDat_bind_roomT; [gpatomNZk atomp fsetupZgk| intros ?w ?a ?HR ?HT; gpchainRZkG atompR atomp])
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafRZkG atompR atomp
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ _ _ _ =>
      tryif (eapply RSDat_post_roomRT; [atompR|])
      then (intros ?w ?a ?HR ?HRa ?HT; gpleafRZkG atompR atomp)
      else (eapply RSDat_post_roomT; [gpatomNZk atomp fsetupZgk| intros ?w ?a ?HR ?HT; gpleafRZkG atompR atomp])
  end
with gpleafRZkG atompR atomp :=
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ TBLk _) => split; [reflexivity| split; [gproom| assumption]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainRZkG atompR atomp]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ /\ TBLk _ => split; [gproom| assumption]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- TBLk _ => assumption
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.eqA _ _ _ => reflexivity
  | |- _ => gpchainRZkG atompR atomp
  end.

 
Theorem arm35_RkT : ARMtT (@GzOpenArmS.op_gz_open S1 P1 malloc1 free1 get1 set1)
                          (@GzOpenArmS.op_gz_open S2 P2 malloc2 free2 get2 set2) GzOpenRunNoWf.GZOPEN_TICKS.
Proof.
  intros E0 w0 kk Hkk HR0 HT0. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  assert (HK2 : GzOpenRunNoWf.GZOPEN_TICKS = 2) by reflexivity.
  unfold GzOpenArmS.op_gz_open.
  gpchainRZkG atompRgk atomZpgkT.
Qed.

 
Theorem arm36_RkT : ARMtT (@GzCfgArmsS.op_gz_dopen S1 P1 malloc1 free1 get1 set1)
                          (@GzCfgArmsS.op_gz_dopen S2 P2 malloc2 free2 get2 set2) GzDopenRun.GZDOPEN_TICKS.
Proof.
  intros E0 w0 kk Hkk HR0 HT0. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  assert (HK3 : GzDopenRun.GZDOPEN_TICKS = 3) by reflexivity.
  unfold GzCfgArmsS.op_gz_dopen.
  gpchainRZkG gpnoR atomZpgkT.
Qed.
End RZgk.
