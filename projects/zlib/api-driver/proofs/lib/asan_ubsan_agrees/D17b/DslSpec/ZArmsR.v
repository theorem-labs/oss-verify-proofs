(* [comment removed for export]


 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead InflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** THE per-arm R statement at the instance (= ZArmsModel's [armR k] with ZSTEP unfolded); J3 (e) (d): the arm interface
    field at the instance (EquivD.RSDPo: from the streams' value facts) *)
Definition armRZ (k : N) : Prop := RSDPo (z_stepD_allP k) (z_stepD_allP k).

(* ===================================================================== *)
(** ** Generic in the two instances *)
(* ===================================================================== *)
(** J3 (e) (c), the value-fact route (                       ): what want_def / want_inf's answer carries (OIdef.OI_D) *)
Definition WOK_def (a : option defh) : Prop := match a with Some (_, _, z, ds) => OIdef.OI_D (ZO_def z ds) | None => True end.
Definition WOK_inf (a : option infh) : Prop := match a with Some (_, _, z, st) => OIdef.OI_D (ZO_inf z st) | None => True end.
(** a run lemma's two outcomes, as a fact of the result *)
Lemma runN_R {A} n (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) Rf Rs :
  ArmPendP.run_lemmaN n req garb m Rf Rs ->
  forall t sc cf a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') -> Rf a \/ exists t' es, Rs t' a es.
Proof.
  intros RUN t sc cf a g' E. destruct (RUN t sc cf) as (a2 & g2 & E2 & _ & _ & [[_ HF]|(_ & _ & _ & HS)]);
    rewrite E2 in E; injection E as <- <-; [left; exact HF| right; eexists _, _; exact HS].
Qed.
(** ... and its requests with the per-call count *)
Lemma runN_reqsN {A} n (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) Rf Rs :
  ArmPendP.run_lemmaN n req garb m Rf Rs -> log_reqsN n req garb m.
Proof.
  intros RUN t sc cf a g' E. destruct (RUN t sc cf) as (a2 & g2 & E2 & _ & _ & CASES).
  rewrite E2 in E. injection E as <- <-.
  destruct CASES as [[LT _]|(CH & LEN & _)]; [exact (conj (lt_req _ _ _ LT) (lt_nza _ _ _ LT))|].
  split; [rewrite <- (rev_involutive (zg_log g2)); apply Forall_rev; exact (ArmPendP.chrono_req _ _ _ CH)|].
  rewrite <- nZA_rev, (ArmPendP.chrono_nZA _ _ _ CH), length_rev. exact LEN.
Qed.
(** a leaf's value fact: from the scan's fact and the slot's payload equation (a found stream), or from the Init's
    success fact (a fresh one) *)
Ltac leafOI :=
  idtac; unfold WOK_def, WOK_inf in *; cbv beta iota zeta in *;
  first
    [ exact I
    | assumption
    | match goal with Heq : h_p ?e = Some _, H : match h_p ?e with _ => _ end |- _ => rewrite Heq in H; exact H end
    | match goal with H : RIf _ \/ _ |- _ =>
        let F := fresh "F" in let S := fresh "S" in
        destruct H as [F | (?t' & ?es' & S)]; [unfold RIf in F; cbn in F; discriminate F|];
        unfold RIs in S; destruct S as (?st' & ?E1 & _ & _ & ?E4); cbn [Datatypes.fst Datatypes.snd] in *;
        injection E1 as <-; assumption end
    | match goal with H : RDf _ \/ _ |- _ =>
        let F := fresh "F" in let S := fresh "S" in
        destruct H as [F | (?t' & ?es' & S)]; [unfold RDf in F; cbn in F; discriminate F|];
        unfold RDs in S; destruct S as (_ & ?E2 & _ & _ & ?D1 & ?D2); cbn [Datatypes.fst Datatypes.snd] in *;
        injection E2 as ->; split; assumption end ].

(*                        (               , P2 base speed;          's lead; proof-only): RSimD's room chain
   (grchain_with, gpframe, gpchainR / gpleafR / gpatom, gpchain; RSimD l.1199-1211, 1348-1404, verbatim but for the
   names) with the rdmap rewrite of each chain step only when the goal holds a dmap. Every rdmap lemma's left side is
   a projection or a setter OF a dmap (RSimD l.112-120, 736), so on a goal without one the rewrite did nothing but
   walk the whole goal (arm8_Rk: 392 calls, 78.6% of 19.8 s). Local: importers keep RSimD's tactics *)
Local Ltac rdmap_ifZ := lazymatch goal with |- context [dmap _ _] => autorewrite with rdmap | |- _ => idtac end.
Local Ltac grchain_withZ atom :=
  cbv beta; rdmap_ifZ;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; grchain_withZ atom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; grchain_withZ atom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ => eapply RSDat_bind_eq; [grchain_withZ atom| intros ? ?; grchain_withZ atom]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ => eapply RSDat_bind_eq; [grchain_withZ atom| intros ? ?; grchain_withZ atom]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => destruct b; grchain_withZ atom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => destruct x; grchain_withZ atom
  | |- _ => atom
  end.
Local Ltac grsolve_withZ atom := intros ?E0 ?w0; grchain_withZ atom.
Local Ltac gpframeZ fsetup fatom :=
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w _ _ _ =>
      lazymatch goal with
      | HR : L (length (d_blocks w)) ?k |- _ =>
          eapply (RSDat_frame_eq _ _ _ _ _ k); [fsetup k; grchain_withZ fatom| exact HR]
      end
  end.
Local Ltac gpchainRZ atompR leafR atomp fsetup fatom :=
  cbv beta; rdmap_ifZ;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainRZ atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatomZ atomp fsetup fatom| intros ?w ?a ?HR; gpchainRZ atompR leafR atomp fsetup fatom])
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainRZ atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatomZ atomp fsetup fatom| intros ?w ?a ?HR; gpchainRZ atompR leafR atomp fsetup fatom])
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafRZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ _ _ _ =>
      tryif (eapply RSDat_post_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpleafRZ atompR leafR atomp fsetup fatom)
      else (eapply RSDat_post_room; [gpatomZ atomp fsetup fatom| intros ?w ?a ?HR; gpleafRZ atompR leafR atomp fsetup fatom])
  end
with gpleafRZ atompR leafR atomp fsetup fatom :=
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ _) => split; [reflexivity| split; [gproom| leafR]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainRZ atompR leafR atomp fsetup fatom]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainRZ atompR leafR atomp fsetup fatom
  end
with gpatomZ atomp fsetup fatom := first [atomp | gpframeZ fsetup fatom].
(*              the plain room chain (no value-fact atom) without the value-fact attempt, which always failed there *)
Local Ltac gpchainNZ atompR leafR atomp fsetup fatom :=
  cbv beta; rdmap_ifZ;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      (eapply RSDat_bind_room; [gpatomNZ atomp fsetup fatom| intros ?w ?a ?HR; gpchainNZ atompR leafR atomp fsetup fatom])
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      (eapply RSDat_bind_room; [gpatomNZ atomp fsetup fatom| intros ?w ?a ?HR; gpchainNZ atompR leafR atomp fsetup fatom])
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafNZ atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ _ _ _ =>
      (eapply RSDat_post_room; [gpatomNZ atomp fsetup fatom| intros ?w ?a ?HR; gpleafNZ atompR leafR atomp fsetup fatom])
  end
with gpleafNZ atompR leafR atomp fsetup fatom :=
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ _) => split; [reflexivity| split; [gproom| leafR]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainNZ atompR leafR atomp fsetup fatom]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainNZ atompR leafR atomp fsetup fatom
  end
with gpatomNZ atomp fsetup fatom := first [atomp | gpframeZ fsetup fatom].
Local Ltac gpchainZ atomp fsetup fatom := gpchainNZ gpnoR gpnoR atomp fsetup fatom.
(*              gpchainNZ / gpleafNZ with a depth budget n (a nat literal), word for word otherwise (         's
   gpchain-depth split): one long walk over several sentences; a stopped goal is an RSDat or leaf goal, which the
   next gpleafNf / gpleafNZ continues exactly where the unbounded walk would *)
Local Ltac gpchainNf n atompR leafR atomp fsetup fatom :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta; rdmap_ifZ;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      (eapply RSDat_bind_room; [gpatomNZ atomp fsetup fatom| intros ?w ?a ?HR; gpchainNf m atompR leafR atomp fsetup fatom])
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      (eapply RSDat_bind_room; [gpatomNZ atomp fsetup fatom| intros ?w ?a ?HR; gpchainNf m atompR leafR atomp fsetup fatom])
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafNf m atompR leafR atomp fsetup fatom
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ _ _ _ =>
      (eapply RSDat_post_room; [gpatomNZ atomp fsetup fatom| intros ?w ?a ?HR; gpleafNf m atompR leafR atomp fsetup fatom])
  end
  end
with gpleafNf n atompR leafR atomp fsetup fatom :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ _) => split; [reflexivity| split; [gproom| leafR]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainNf m atompR leafR atomp fsetup fatom]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainNf m atompR leafR atomp fsetup fatom
  end
  end.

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
(**            (set-15): the refusals of arms 4 / 7 / 10 / 13 exit (RSimD.refuseD_R) *)
Hypothesis HXmodels : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 ->
  m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2.
(** J3 (e): RSimD's capacity laws, one record (RSimD.CapLaws; True at U / P) *)
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killD (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killD (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2)).
#[local] Abbreviation ARM k := (RSD (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)).
(** J3 (e) (c): an arm with library grants, from room for its [K] grants *)
#[local] Abbreviation ARMk k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).

Lemma killZ_R kind p n : RSD (KILL1 kind p n) (KILL2 kind p n).
Proof. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm CL HF kind p n). Qed.
Lemma killZ_Rr k : 0 <= k -> forall kind p n, RSDr k (KILL1 kind p n) (KILL2 kind p n).
Proof. intros Hk. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm (CL_r CL k Hk) HF). Qed.
(** a library entry point with at most [K] grants per call: room [k] to room [k - K] *)
Lemma zliftZ_Rk {A} K (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  RSDatZ E w (ZHooksD.zliftD malloc1 free1 req garb m) (ZHooksD.zliftD malloc2 free2 req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K)).
Proof. exact (zliftD_Rk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K req garb m). Qed.

(** the atom table: RSimD's primitives + the arena helpers + the handle helpers over the concrete kills + stage/keep *)
Ltac atomZ :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) _ => eapply dsl_hput_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) _ => eapply dsl_hdrop_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) _ => eapply dsl_hclear_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (stageD _ _) (stageD _ _) _ => eapply stageD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (keepD _ _ _ _) (keepD _ _ _ _) _ => eapply keepD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hd_get _) (hd_get _) _ => unfold hd_get; grchain_with atomZ
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hstore _ _ _ _) (hstore _ _ _ _) _ => unfold hstore; gropen
  | |- _ => gratom_prim
  end.
(** the room chain's frame set-up: the laws and the kills at RSimD.CAPr k *)
Ltac fsetupZ k := pose proof (CL_r CL k ltac:(lia)) as CLr; pose proof (killZ_Rr k ltac:(lia)) as HK.
(*                        (P2 base speed; proof-only): fsetupZ with one 0 <= k fact for both laws, by lia over one
   bound hypothesis (a cleared context), else lia as before (two lia over the whole context per framed atom were a
   third of arm8_Rk); the fact is cleared again, so the frame sees the context fsetupZ gave *)
Ltac rlia0Z := first [ match goal with H : (_ <= _)%Z |- _ => clear - H; lia end | lia ].
Ltac fsetupZ1 k := let H0 := fresh "Hk0" in assert (H0 : 0 <= k) by rlia0Z;
  pose proof (CL_r CL k H0) as CLr; pose proof (killZ_Rr k H0) as HK; clear H0.
(** the room chain's budgeted atoms: the Inits (5 / 1 grants), inflateReset2 (frees only) *)
Ltac atomZp0 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; atomZp0
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => deflateInit2_m hk _ _ _ _ _ _)) _ _ =>
      let k := gproom_k in eapply (zliftZ_Rk 5 _ _ _ (deflateInit2_reqs _ _ _ _ _ _) _ _ k); [lia| eassumption]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk _ _)) _ _ =>
      let k := gproom_k in eapply (zliftZ_Rk 1 _ _ _ (inflateInit2_reqs _ _) _ _ k); [lia| eassumption]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateReset2_m hk _ _ _)) _ _ =>
      let k := gproom_k in eapply (zliftZ_Rk 0 _ _ _ (inflateReset2_reqs _ _ _) _ _ k); [lia| eassumption]
  (* zlib 1.4 (      ): the hooked inflateReset of arm 15 (frees only) *)
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => InflateSync.inflateResetH_m hk _ _)) _ _ =>
      let k := gproom_k in eapply (zliftZ_Rk 0 _ _ _ (inflateResetH_reqs _ _) _ _ k); [lia| eassumption]
  (* zlib 1.4 (      ): the hooked inflateSync of arm 22 (frees only) *)
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => InflateSync.V14.inflateSync_m _ hk _ _)) _ _ =>
      let k := gproom_k in eapply (zliftZ_Rk 0 _ _ _ (inflateSync14_reqs _ _) _ _ k); [lia| eassumption]
  (* the value-fact route: the stream's OI_D (want_inf's answer) bounds the window request *)
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateSetDictionary_m hk ?st ?zc ?d)) _ _ =>
      let k := gproom_k in
      lazymatch goal with HOI : WOK_inf (Some (_, _, _, st)) |- _ =>
        eapply (zliftZ_Rk 1 _ _ _ (inflateSetDictionary_reqs st zc d HOI) _ _ k); [lia| eassumption] end
  end.

(** want_def / want_inf: a found stream costs nothing, a new one its Init's grants *)
Lemma want_def_Rk : forall E (w : dstate (P1 * P2) zt zobj) k, 5 <= k -> LROOM (length (d_blocks w)) k ->
  RSDatZ E w (want_def malloc1 free1 get1 set1) (want_def malloc2 free2 get2 set2) (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 5)).
Proof. intros E w k Hk HR. pose proof RSimD.Lz_req as HLz. unfold want_def. gpchainZ atomZp0 fsetupZ1 atomZ. Qed.
Lemma want_inf_Rk : forall E (w : dstate (P1 * P2) zt zobj) k, 1 <= k -> LROOM (length (d_blocks w)) k ->
  RSDatZ E w (want_inf malloc1 free1 get1 set1) (want_inf malloc2 free2 get2 set2) (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 1)).
Proof. intros E w k Hk HR. pose proof RSimD.Lz_req as HLz. unfold want_inf. gpchainZ atomZp0 fsetupZ1 atomZ. Qed.
Ltac atomZp :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (want_def _ _ _ _) (want_def _ _ _ _) _ => let k := gproom_k in eapply (want_def_Rk _ _ k); [lia| eassumption]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (want_inf _ _ _ _) (want_inf _ _ _ _) _ => let k := gproom_k in eapply (want_inf_Rk _ _ k); [lia| eassumption]
  | |- _ => atomZp0
  end.

(** THE VALUE-FACT ROUTE (                       ): the handles' objects satisfy OI_D at arm start (RSimD.OKH); want_def /
    want_inf return a stream that satisfies it (a found one by OKH, a fresh one by its Init's run lemma) *)
#[local] Abbreviation ARMkO k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  OKH (d_h w) -> RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).
Lemma zliftZ_RkR {A} K (R : A -> Prop) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> (forall t sc cf a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') -> R a) ->
  forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  RSDatZ E w (ZHooksD.zliftD malloc1 free1 req garb m) (ZHooksD.zliftD malloc2 free2 req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K) /\ R a1).
Proof. exact (zliftD_RkR step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K R req garb m). Qed.
(** the value-fact atoms: the handle scan (OKH), the Inits (their run lemmas' success facts) *)
Ltac atompRZ :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget _ _) _ =>
      let k := gproom_k in
      lazymatch goal with HO : OKH (d_h w) |- _ =>
        eapply (dsl_hget_Rk _ _ _ _ _ _ _ k _ _ (fun e => match h_p e with Some o => OIdef.OI_D o | None => True end));
          [exact HO| exact I| eassumption] end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => deflateInit2_m hk ?zc ?l ?me ?wb ?ml ?st)) _ _ =>
      let k := gproom_k in
      eapply (zliftZ_RkR 5 _ _ _ _ (deflateInit2_reqs zc l me wb ml st) (runN_R _ _ _ _ _ _ (deflateInit2_runN zc l me wb ml st)) _ _ k);
        [lia| eassumption]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk ?zc ?wb)) _ _ =>
      let k := gproom_k in
      eapply (zliftZ_RkR 1 _ _ _ _ (inflateInit2_reqs zc wb) (runN_R _ _ _ _ _ _ (inflateInit2_runN zc wb)) _ _ k); [lia| eassumption]
  end.
Lemma want_def_RkO : forall E (w : dstate (P1 * P2) zt zobj) k, 5 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RSDatZ E w (want_def malloc1 free1 get1 set1) (want_def malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 5) /\ WOK_def a1).
Proof. intros E w k Hk HR HO. pose proof RSimD.Lz_req as HLz. unfold want_def. gpchainRZ atompRZ leafOI atomZp0 fsetupZ1 atomZ. Qed.
Lemma want_inf_RkO : forall E (w : dstate (P1 * P2) zt zobj) k, 1 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RSDatZ E w (want_inf malloc1 free1 get1 set1) (want_inf malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 1) /\ WOK_inf a1).
Proof. intros E w k Hk HR HO. pose proof RSimD.Lz_req as HLz. unfold want_inf. gpchainRZ atompRZ leafOI atomZp0 fsetupZ1 atomZ. Qed.
(** an arm's want_* with its value fact *)
Ltac atompRW :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_def _ _ _ _) (want_def _ _ _ _) _ =>
      let k := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ => eapply (want_def_RkO _ _ k); [lia| eassumption| exact HO] end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_inf _ _ _ _) (want_inf _ _ _ _) _ =>
      let k := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ => eapply (want_inf_RkO _ _ k); [lia| eassumption| exact HO] end
  end.
Ltac armZk := intros ?E0 ?w0 ?kk ?Hkk ?HR0; pose proof RSimD.Lz_req as HLz; cbn [z_stepD_all].

Theorem arm0_Rg : ARM 0%N.
Proof. pose proof RSimD.Lz_req as HLz. pose proof killZ_R as HK. cbn [z_stepD_all]. unfold op_info_r2. grsolve_withZ atomZ. Qed.
Theorem arm25_Rg : ARM 25%N.
Proof. pose proof RSimD.Lz_req as HLz. pose proof killZ_R as HK. cbn [z_stepD_all]. unfold op_end. grsolve_withZ atomZ. Qed.
Theorem arm7_Rk : ARMk 7%N 5.
Proof. armZk. unfold op_def_getdict_r2. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm11_Rk : ARMk 11%N 5.
Proof. armZk. unfold op_def_query. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm5_Rk : ARMk 5%N 5.
Proof. armZk. unfold op_def_tune. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm13_Rk : ARMk 13%N 5.
Proof. armZk. unfold op_def_reset_r2. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm4_Rk : ARMk 4%N 5.
Proof. armZk. unfold op_def_params_r2, note_msg. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm6_Rk : ARMk 6%N 5.
Proof. armZk. unfold op_def_setdict. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm10_Rk : ARMk 10%N 5.
Proof. armZk. unfold op_def_push_r2, note_msg, note_counters. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm8_Rk : ARMk 8%N 5.
Proof.
  armZk. unfold op_def_header, hd_new.
  (*              the walk in depth slices of 5 (gpchainNf / gpleafNf), then the unbounded rest *)
  gpchainNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNZ gpnoR gpnoR atomZp fsetupZ1 atomZ.
Qed.
Theorem arm3_Rk : ARMk 3%N 5.
Proof. armZk. unfold op_def_new, note_msg. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm14_Rk : ARMk 14%N 1.
Proof. armZk. unfold op_inf_new, note_msg. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm15_Rk : ARMk 15%N 1.
Proof. armZk. unfold op_inf_reset_r2. gpchainZ atomZp fsetupZ1 atomZ. Qed.
(** arm 16 (inf_setdict): the window request is small by the stream's OI_D, which want_inf returns (the value-fact route);
    its P-instance field waits for (d), whose arm interface carries the OKH premise *)
Theorem arm16_RkO : ARMkO 16%N 2.
Proof.
  intros E0 w0 kk Hkk HR0 HO0. pose proof RSimD.Lz_req as HLz. cbn [z_stepD_all]. unfold op_inf_setdict, note_msg.
  gpchainRZ atompRW leafOI atomZp fsetupZ1 atomZ.
Qed.
Theorem arm17_Rk : ARMk 17%N 1.
Proof. armZk. unfold op_inf_getdict. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm19_Rk : ARMk 19%N 1.
Proof. armZk. unfold op_inf_prime. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm21_Rk : ARMk 21%N 1.
Proof. armZk. unfold op_inf_query_r2. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm9_Rk : ARMk 9%N 5.
Proof. armZk. unfold op_def_prime. gpchainZ atomZp fsetupZ1 atomZ. Qed.
Theorem arm18_Rk : ARMk 18%N 1.
Proof.
  armZk. unfold op_inf_header, hd_new, ib_put, hd_put.
  (*              the walk in depth slices of 5 (gpchainNf / gpleafNf), then the unbounded rest *)
  gpchainNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNf constr:(5%nat) gpnoR gpnoR atomZp fsetupZ1 atomZ.
  all: gpleafNZ gpnoR gpnoR atomZp fsetupZ1 atomZ.
Qed.
Theorem arm22_Rk : ARMk 22%N 1.
Proof. armZk. unfold op_inf_sync_r2, note_msg. gpchainZ atomZp fsetupZ1 atomZ. Qed.
End RZ.

(* ===================================================================== *)
(** ** THE instance (room is free there: EquivD.CL_P) *)
(* ===================================================================== *)
Ltac instZ L := apply RSDPo_of;
  first [ exact (L _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free
                   RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair)
        | exact (L _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free
                   RXP RXP_get RXP_set RXP_perm _ _ _ CL_P free_pair) ].
(** an arm with library grants: its room proof at k = K, then eqA *)
Ltac instZk L K := intros E0 w0 _; eapply RSDat_room_eqA;
  first [ exact (L _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free
                   RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair E0 w0 K ltac:(lia) I)
        | exact (L _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free
                   RXP RXP_get RXP_set RXP_perm (fun X s1 mo1 s2 mo2 HR => proj2 (proj2 (RXP_models X s1 mo1 s2 mo2 HR)))
                   _ _ _ malloc_pairC CL_P free_pair E0 w0 K ltac:(lia) I) ].
(** J3 (e) (d): a value-fact arm (ARMkO): its room proof at k = K from the field's OKH, then eqA *)
Ltac instZkO L K := intros E0 w0 HO0; eapply RSDat_room_eqA;
  first [ exact (L _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free
                   RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair E0 w0 K ltac:(lia) I HO0)
        | exact (L _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free
                   RXP RXP_get RXP_set RXP_perm (fun X s1 mo1 s2 mo2 HR => proj2 (proj2 (RXP_models X s1 mo1 s2 mo2 HR)))
                   _ _ _ malloc_pairC CL_P free_pair E0 w0 K ltac:(lia) I HO0) ].
Theorem arm0_R : armRZ 0%N.   Proof. unfold armRZ, z_stepD_allP. instZ @arm0_Rg. Qed.
Theorem arm25_R : armRZ 25%N. Proof. unfold armRZ, z_stepD_allP. instZ @arm25_Rg. Qed.
Theorem arm7_R : armRZ 7%N.   Proof. unfold armRZ, z_stepD_allP. instZk @arm7_Rk 5. Qed.
Theorem arm11_R : armRZ 11%N. Proof. unfold armRZ, z_stepD_allP. instZk @arm11_Rk 5. Qed.
Theorem arm5_R : armRZ 5%N.   Proof. unfold armRZ, z_stepD_allP. instZk @arm5_Rk 5. Qed.
Theorem arm13_R : armRZ 13%N.  Proof. unfold armRZ, z_stepD_allP. instZk @arm13_Rk 5. Qed.
Theorem arm9_R : armRZ 9%N.   Proof. unfold armRZ, z_stepD_allP. instZk @arm9_Rk 5. Qed.
Theorem arm4_R : armRZ 4%N.   Proof. unfold armRZ, z_stepD_allP. instZk @arm4_Rk 5. Qed.
Theorem arm6_R : armRZ 6%N.   Proof. unfold armRZ, z_stepD_allP. instZk @arm6_Rk 5. Qed.
Theorem arm10_R : armRZ 10%N.  Proof. unfold armRZ, z_stepD_allP. instZk @arm10_Rk 5. Qed.
Theorem arm8_R : armRZ 8%N.   Proof. unfold armRZ, z_stepD_allP. instZk @arm8_Rk 5. Qed.
Theorem arm3_R : armRZ 3%N.   Proof. unfold armRZ, z_stepD_allP. instZk @arm3_Rk 5. Qed.
Theorem arm14_R : armRZ 14%N.  Proof. unfold armRZ, z_stepD_allP. instZk @arm14_Rk 1. Qed.
Theorem arm15_R : armRZ 15%N.  Proof. unfold armRZ, z_stepD_allP. instZk @arm15_Rk 1. Qed.
Theorem arm17_R : armRZ 17%N.  Proof. unfold armRZ, z_stepD_allP. instZk @arm17_Rk 1. Qed.
Theorem arm19_R : armRZ 19%N.  Proof. unfold armRZ, z_stepD_allP. instZk @arm19_Rk 1. Qed.
Theorem arm21_R : armRZ 21%N.  Proof. unfold armRZ, z_stepD_allP. instZk @arm21_Rk 1. Qed.
Theorem arm18_R : armRZ 18%N.  Proof. unfold armRZ, z_stepD_allP. instZk @arm18_Rk 1. Qed.
Theorem arm22_R : armRZ 22%N.  Proof. unfold armRZ, z_stepD_allP. instZk @arm22_Rk 1. Qed.
Theorem arm16_R : armRZ 16%N.  Proof. unfold armRZ, z_stepD_allP. instZkO @arm16_RkO 2. Qed.
