(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DState DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzRunS GzRunFacts ZHooksS SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD OIdef ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokCapsSA MokRoomSA MokReqSA MokRulesSA MokGzLiftSA MokInvSA MokTickKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require SlotBudget WalkRules.
Local Open Scope Z_scope.
#[local] Abbreviation ds := (dstate aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation gz := GzStateS.gzst.
#[local] Abbreviation sok d := (SysOkD.sys_ok (DslZlibS.zt_sys (d_t d))).
#[local] Abbreviation oi g := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz g)).
#[local] Abbreviation ghost A := (ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A).
Definition account X ceiling j (d : ds) := MokCapsSA.CAPS X d /\ SlotBudget.remaining ceiling j d /\ sok d.
Definition filed i g (d : ds) := h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g).
Definition pending X ceiling j i g (d : ds) := (N.to_nat i < 16)%nat /\ oi g /\
  (exists kept, Permutation (GzStateS.gz_blks g) kept /\ MokCapsSA.capsp X kept (MokPrimSA.hclr i d)) /\
  SlotBudget.remaining ceiling j d /\ sok d.
Definition returns {A} ticks g (m : ghost A) (out : A -> gz) := forall (d : ds) a gh,
  oi g -> sok d -> m (ZHooksS.hooksS G0) (ZHooksS.gs0 d) = Prog.MRet (a, gh) ->
  MokGzLiftSA.gz_runat ticks m (GzStateS.gz_blks g)
    (fun x kept => NoDup kept -> Permutation (GzStateS.gz_blks (out x)) kept /\ oi (out x)) (ZHooksS.gs0 d) a gh /\
  SysOkD.sys_ok (ZHooksS.gs_sys gh).
Lemma from_run {A} ticks g (m : ghost A) (out : A -> gz) (P : A -> list N -> Prop) :
  (oi g -> exists peak, GzRunS.gz_runS ticks peak G0 m (GzStateS.gz_blks g) P) ->
  (forall a kept, oi g -> P a kept -> NoDup kept -> Permutation (GzStateS.gz_blks (out a)) kept /\ oi (out a)) ->
  (forall (d : ds) a gh, oi g -> SysAbsentOk.sys_absent_ok (ZHooksS.gs_sys (ZHooksS.gs0 d)) ->
     m (ZHooksS.hooksS G0) (ZHooksS.gs0 d) = Prog.MRet (a,gh) -> SysAbsentOk.sys_absent_ok (ZHooksS.gs_sys gh)) ->
  returns ticks g m out.
Proof.
  intros Run Post Abs d a gh O [W S] E. destruct (Run O) as [peak B].
  destruct (MokGzLiftSA.runat_of_runS _ _ _ _ _ (ZHooksS.gs0 d) _ _ B eq_refl W E)
    as (EE & EV & T & NT & RQ & P0).
  split; [exact (conj EE (conj EV (conj T (conj NT (conj RQ (Post _ _ O P0))))))|].
  destruct (B (ZHooksS.gs0 d) eq_refl W) as (r & g' & ER & _ & _ & _ & _ & _ & _ & _ & WG & _).
  rewrite E in ER. injection ER as <- <-. exact (conj WG (Abs _ _ _ O S E)).
Qed.
Section Grant.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation ks := MokPrimSA.K_SEC_SA.
  #[local] Abbreviation h := MokRoomSA.H_A.
  #[local] Abbreviation own := (MokRulesSA.OWNA_A MokRoomSA.LIM_A).
  #[local] Abbreviation db := (MokPrimSA.DB nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own).
  Hypothesis room : MokInvSA.ROOM_MAX nm NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A
      ks MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  Local Opaque MokRoomSA.NMAX_A.
  Lemma acquire {A} (m : ghost A) out i g n X kb c ceiling j :
    0 <= c -> 0 <= n <= 25 -> n <= j -> ceiling < 2^31 -> returns n g m out ->
    MokLogicSA.dspecT nm (db X kb (c+n) (fun d => account X ceiling j d /\ filed i g d))
      (ZHooksS.zliftS (amallocD resv) afreeD G0 m)
      (fun a => db X kb c (pending X ceiling (j-n) i (out a))).
  Proof.
    intros C N J L Run. apply MokPrimSA.dspecT_pt. intros d0.
    eapply MokLogicSA.dspecT_conseq.
    - eapply MokPrimSA.zliftS_DBR with (d0:=d0) (Pd:=account X ceiling j d0 /\ filed i g d0)
        (Xdrv:=X) (kb:=kb) (c:=c) (n:=n) (F':=fun a => pending X ceiling (j-n) i (out a)) (LOGOK:=MokCapsSA.LOGOK MokReqSA.REQOK_A).
      + exact (WalkRules.replay B6 L6 B8 NL0 NA0 N0 Y0 resv room).
      + exact C.
      + intros [[Cap [[NN TK] Sys]] Sl] a gh E.
        pose proof (MokPrimSA.okh_slot_OI _ _ _ (MokCapsSA.cp_okh _ _ _ Cap) Sl) as O.
        destruct (Run d0 a gh O Sys E) as [R S].
        destruct (MokGzLiftSA.GZRUN_SLOT25 MokReqSA.REQOK_A MokReqSA.req_room_A X d0 i g m n _ a gh
          Cap Sl N NN ltac:(lia) R) as (Log & Cost & T & K).
        split; [exact Log|]. split; [exact Cost|]. intros ps Len. destruct (K ps Len) as [P C0].
        destruct (P (MokGzLiftSA.capsp_nodup _ _ _ C0)) as [Perm Og]. split.
        * destruct (MokCapsSA.cp_h _ _ _ Cap) as [H _].
          destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d0))) as [B|B]; [lia|].
          unfold filed in Sl. rewrite nthN_nth, nth_overflow in Sl by exact B. discriminate.
        * split; [exact Og|]. split; [eexists; exact (conj Perm C0)|].
          split; [change (0<=ZHooksS.gs_tick gh /\ ZHooksS.gs_tick gh + (j-n)<=ceiling); lia|exact S].
    - intros d s mo R ar z [-> (D & F & B)]. exact (conj eq_refl (conj F (conj D B))).
    - intros; assumption.
  Qed.
  Lemma store X kb c ceiling j i g hn :
    MokLogicSA.dspecT nm (db X kb c (pending X ceiling j i g))
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PStateA aptr i DslZlibS.K_GZ (DslZlibS.ZO_gz g) hn)
      (fun _ => db X kb c (account X ceiling j)).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply MokLogicSA.dspecT_modify. intros d s mo R ar n B.
    split; [eapply MokPrimSA.DB_acct; exact B|]. destruct B as (D & (I & O & (kept & P & Cap) & TK & S) & Bound).
    split; [eapply MokPrimSA.DINV_blocks; [exact D|reflexivity|reflexivity]|].
    split; [split; [exact (MokGzLiftSA.gz_store_caps X kept d i g hn Cap I P O)|exact (conj TK S)]|exact Bound].
  Qed.
End Grant.
