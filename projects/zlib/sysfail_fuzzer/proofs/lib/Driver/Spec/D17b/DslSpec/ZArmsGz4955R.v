(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzRunFacts GzFlushM GzSeekM GzqS GzqM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzOpTot4955 GzOIPre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLiftSRT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Lemma reqs_seek : forall g off wh,
  ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzSeekM.gzseek_m hk g off wh).
Proof.
  intros g off wh. exact (ZLiftSRT.gz_reqs0S_of_totalS _ _
    (GzRunFacts.gz_totalS_of_totL _ _ _ (GzOpTot4955.gzseek_totL ZHooksD.G0 g off wh))).
Qed.
Lemma reqs_rewind : forall g, ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g).
Proof.
  intros g. exact (ZLiftSRT.gz_reqs0S_of_totalS _ _
    (GzRunFacts.gz_totalS_of_totL _ _ _ (GzOpTot4955.gzrewind_totL ZHooksD.G0 g))).
Qed.
Lemma reqs_flush : forall g fl, OIdef.OI_D (ZO_gz g) ->
  ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzFlushM.gzflush_m hk g fl).
Proof.
  intros g fl HO. exact (ZLiftSRT.gz_reqs0S_of_totalS _ _ (GzRunFacts.gz_totalS_of_totL _ _ _
    (GzOpTot4955.gzflush_totL g fl (GzOIPre.gz_wokw_of_OI_D g HO)))).
Qed.
Lemma reqs_direct : forall g, OIdef.OI_D (ZO_gz g) ->
  ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzqM.gzdirect_hm hk g).
Proof.
  intros g HO. exact (ZLiftSRT.gz_reqs0S_of_totalS _ _ (GzRunFacts.gz_totalS_of_totL _ _ _
    (GzOpTot4955.gzdirect_totL ZHooksD.G0 g (GzOIPre.gzdirect_pre_of_OI_D g HO)))).
Qed.

 
Local Ltac oi_of :=
  first [ eassumption
        | (eapply GzOIPre.OI_D_of_oiE; eassumption)
        | (cbv beta iota in *; first [eassumption| (eapply GzOIPre.OI_D_of_oiE; eassumption)]) ].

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
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).
 
Hypothesis CAP_T : forall live A B E, CAP live A B E.
Hypothesis LROOM_T : forall (n : nat) (k : Z), LROOM n k.
Hypothesis HM0 : forall X n, 0 <= n -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (ZLiftSRT.QM0 RX X n).

#[local] Abbreviation RSDatZ := (RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation WZ := (dstate (P1 * P2) zt zobj).

 
Lemma zliftS_RkG {A} (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) :
  ZLiftSRT.gz_reqs0S ZHooksD.G0 m ->
  forall E (w : WZ) c, 0 <= c -> LROOM (length (d_blocks w)) c ->
  RSDatZ E w (@ZHooksS.zliftS S1 P1 malloc1 free1 A ZHooksD.G0 m) (@ZHooksS.zliftS S2 P2 malloc2 free2 A ZHooksD.G0 m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) c).
Proof.
  exact (ZLiftSRT.zliftS_RbT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm CAP_T LROOM_T HM0 HF ZHooksD.G0 m).
Qed.

 
Local Ltac atomG :=
  idtac;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (ZArmsGen.hstore _ _ _ _) (ZArmsGen.hstore _ _ _ _) _ => unfold ZArmsGen.hstore; gropen
  | |- _ => gratom_prim
  end.
Local Ltac fsetupG k := pose proof (CL_r CL k ltac:(lia)) as CLr.
 
Local Ltac atompG :=
  idtac;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzSeekM.gzseek_m hk ?g ?off ?wh)) _ _ =>
      let k := gproom_k in eapply (zliftS_RkG _ (reqs_seek g off wh) _ _ k); [lia| eassumption]
  | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzSeekM.gzrewind_m hk ?g)) _ _ =>
      let k := gproom_k in eapply (zliftS_RkG _ (reqs_rewind g) _ _ k); [lia| eassumption]
  | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzFlushM.gzflush_m hk ?g ?fl)) _ _ =>
      let k := gproom_k in
      let HO := fresh "HOI" in
      assert (HO : OIdef.OI_D (ZO_gz g)) by oi_of;
      eapply (zliftS_RkG _ (reqs_flush g fl HO) _ _ k); [lia| eassumption]
  | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzqM.gzdirect_hm hk ?g)) _ _ =>
      let k := gproom_k in
      let HO := fresh "HOI" in
      assert (HO : OIdef.OI_D (ZO_gz g)) by oi_of;
      eapply (zliftS_RkG _ (reqs_direct g HO) _ _ k); [lia| eassumption]
  end.

 
Lemma hget_RkO : forall L kind E (w : WZ) k, LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RSDatZ E w (dsl_hget (St:=S1) (ptr:=P1) L kind) (dsl_hget (St:=S2) (ptr:=P2) L kind)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\
       match a1 with Some (_, e) => GzOIPre.oiE e | None => True end).
Proof.
  intros L kind E0 w0 kk HR0 HO0.
  eapply dsl_hget_Rk; [exact (GzOIPre.oiE_OKH _ HO0)| exact GzOIPre.oiE_empty| exact HR0].
Qed.

 
Lemma gzq_handle_RkO : forall E (w : WZ) k, LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RSDatZ E w (@ArmsGzqS.gzq_handle S1 P1) (@ArmsGzqS.gzq_handle S2 P2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\
       match a1 with Some (_, _, g) => OIdef.OI_D (ZO_gz g) | None => True end).
Proof.
  intros E0 w0 kk HR0 HO0. unfold ArmsGzqS.gzq_handle.
  eapply RSDat_bind_roomR.
  - exact (hget_RkO _ _ _ _ _ HR0 HO0).
  - intros w1 a HR1 HRa. destruct a as [[slot e]|]; cbv beta iota.
    + destruct (h_p e) as [o|] eqn:Heq; [destruct o|]; cbv beta iota; apply RSDat_retg; cbv beta iota;
        (split; [reflexivity| split; [exact HR1| ]]);
        first [exact I| exact (GzOIPre.OI_D_of_oiE e _ Heq HRa)].
    + apply RSDat_retg. cbv beta iota. split; [reflexivity| split; [exact HR1| exact I]].
Qed.

 
Local Ltac atompRG :=
  idtac;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ ?w (dsl_hget _ _) (dsl_hget _ _) _ =>
      let k := gproom_k in
      lazymatch goal with HO : OKH (d_h w) |- _ => eapply (hget_RkO _ _ _ w k); [eassumption| exact HO] end
  | |- RSDat _ _ _ _ _ _ ?w (ArmsGzqS.gzq_handle) (ArmsGzqS.gzq_handle) _ =>
      let k := gproom_k in
      lazymatch goal with HO : OKH (d_h w) |- _ => eapply (gzq_handle_RkO _ w k); [eassumption| exact HO] end
  end.
 
Local Ltac leafG := idtac; fail.

 
Theorem arm50_Rk : forall E (w : WZ) kk, 0 <= kk -> LROOM (length (d_blocks w)) kk ->
  RSDatZ E w (@ArmsGz4951S.op_gz_seek S1 P1 malloc1 free1 get1 set1) (@ArmsGz4951S.op_gz_seek S2 P2 malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - 0)).
Proof.
  intros E0 w0 kk Hkk HR0. unfold ArmsGz4951S.op_gz_seek. cbv zeta.
  gpchain atompG fsetupG atomG.
Qed.

 
Theorem arm51_Rk : forall E (w : WZ) kk, 0 <= kk -> LROOM (length (d_blocks w)) kk ->
  RSDatZ E w (@ArmsGz4951S.op_gz_rewind S1 P1 malloc1 free1 get1 set1) (@ArmsGz4951S.op_gz_rewind S2 P2 malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - 0)).
Proof.
  intros E0 w0 kk Hkk HR0. unfold ArmsGz4951S.op_gz_rewind. cbv zeta.
  gpchain atompG fsetupG atomG.
Qed.

 
Theorem arm49_RkO : forall E (w : WZ) kk, 0 <= kk -> LROOM (length (d_blocks w)) kk -> OKH (d_h w) ->
  RSDatZ E w (@ArmsGz4951S.op_gz_flush S1 P1 malloc1 free1 get1 set1) (@ArmsGz4951S.op_gz_flush S2 P2 malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - 0)).
Proof.
  intros E0 w0 kk Hkk HR0 HO0. unfold ArmsGz4951S.op_gz_flush. cbv zeta.
  gpchainR atompRG leafG atompG fsetupG atomG.
Qed.

 
Theorem arm55_RkO : forall E (w : WZ) kk, 0 <= kk -> LROOM (length (d_blocks w)) kk -> OKH (d_h w) ->
  RSDatZ E w (@ArmsGzqS.op_gz_direct S1 P1 malloc1 free1 get1 set1) (@ArmsGzqS.op_gz_direct S2 P2 malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - 0)).
Proof.
  intros E0 w0 kk Hkk HR0 HO0. unfold ArmsGzqS.op_gz_direct. cbv zeta.
  gpchainR atompRG leafG atompG fsetupG atomG.
Qed.
End RZ.



Local Ltac gzP_inst :=
  first [ exact sub1| exact same1| exact io1| exact RXP_get| exact RXP_set| exact RXP_perm| exact CL_P| exact free_pair
        | exact ZLiftSRT.malloc_pair0P| exact (fun _ _ _ _ => I)| exact (fun _ _ => I)| exact I| assumption| lia ].

Theorem arm49_RP : RSDPo (@ArmsGz4951S.op_gz_flush PState bptr raw_malloc raw_free ps_so set_so_ps)
                         (@ArmsGz4951S.op_gz_flush PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros E w HO. eapply RSimD.RSDat_post.
  - eapply (arm49_RkO) with (kk := 0); gzP_inst.
  - intros w' a1 a2 [Ha _]. exact Ha.
Qed.
Theorem arm50_RP : RSDPo (@ArmsGz4951S.op_gz_seek PState bptr raw_malloc raw_free ps_so set_so_ps)
                         (@ArmsGz4951S.op_gz_seek PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros E w _. eapply RSimD.RSDat_post.
  - eapply (arm50_Rk) with (kk := 0); gzP_inst.
  - intros w' a1 a2 [Ha _]. exact Ha.
Qed.
Theorem arm51_RP : RSDPo (@ArmsGz4951S.op_gz_rewind PState bptr raw_malloc raw_free ps_so set_so_ps)
                         (@ArmsGz4951S.op_gz_rewind PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros E w _. eapply RSimD.RSDat_post.
  - eapply (arm51_Rk) with (kk := 0); gzP_inst.
  - intros w' a1 a2 [Ha _]. exact Ha.
Qed.
Theorem arm55_RP : RSDPo (@ArmsGzqS.op_gz_direct PState bptr raw_malloc raw_free ps_so set_so_ps)
                         (@ArmsGzqS.op_gz_direct PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros E w HO. eapply RSimD.RSDat_post.
  - eapply (arm55_RkO) with (kk := 0); gzP_inst.
  - intros w' a1 a2 [Ha _]. exact Ha.
Qed.
