(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderNewTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Import -(notations) DslZlib DslZlibS.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation ablk3 := (aptrA*Z*Z)%type.
Lemma in_pre_pay_arenaA : forall (pre LA : list ablk3) b, In b pre -> (4 <= length LA)%nat ->
  In b (A_hsiteS.pay_arenaA (pre ++ LA)).
Proof.
  intros pre LA b Hb L4. unfold A_hsiteS.pay_arenaA.
  rewrite length_app. replace (length pre + length LA - 4)%nat with (length pre + (length LA - 4))%nat by lia.
  rewrite firstn_app_2. apply in_or_app. left. exact Hb.
Qed.
Definition rapA (p n q k : Z) : Prop := p + n <= q \/ q + k <= p.
Definition hdr_rngsA (eok nok cok : bool) (h ex em nz nm cz cm : Z) : list (Z * Z) :=
  (h, 80) :: ((if eok then [(ex, em)] else []) ++ (if nok then [(nz, nm)] else []) ++ (if cok then [(cz, cm)] else [])).
Lemma ranges_apartA_nil : ZtRepA.ranges_apartA [].
Proof. intros i j a b _ Ha. destruct i; discriminate Ha. Qed.
Lemma ranges_apartA_cons : forall r rs, (forall b, In b rs -> fst r + snd r <= fst b \/ fst b + snd b <= fst r) ->
  ZtRepA.ranges_apartA rs -> ZtRepA.ranges_apartA (r :: rs).
Proof.
  intros r rs H RA [|i] [|j] a b NE Ha Hb; cbn [nth_error] in Ha, Hb.
  - exfalso. apply NE. reflexivity.
  - injection Ha as <-. exact (H b (nth_error_In _ _ Hb)).
  - injection Hb as <-. destruct (H a (nth_error_In _ _ Ha)); [right|left]; assumption.
  - apply (RA i j a b); [lia| exact Ha| exact Hb].
Qed.
Lemma hdr_rngs_apartA : forall (eok nok cok : bool) h ex em nz nm cz cm,
  0 <= em -> 0 <= nm -> 0 <= cm ->
  (eok = true -> rapA ex em h 80) -> (nok = true -> rapA nz nm h 80 /\ (eok = true -> rapA nz nm ex em)) ->
  (cok = true -> rapA cz cm h 80 /\ (eok = true -> rapA cz cm ex em) /\ (nok = true -> rapA cz cm nz nm)) ->
  ZtRepA.ranges_apartA (hdr_rngsA eok nok cok h ex em nz nm cz cm).
Proof.
  intros eok nok cok h ex em nz nm cz cm E0 N0 C0 AE AN AC. unfold hdr_rngsA.
  destruct eok, nok, cok; cbn [app];
    repeat match goal with
           | H : true = true -> _ |- _ => specialize (H eq_refl)
           | H : _ /\ _ |- _ => destruct H
           end;
    unfold rapA in *;
    repeat (apply ranges_apartA_cons; [let b := fresh "b" in let Hb := fresh "Hb" in intros b Hb; cbn [In] in Hb;
                                       repeat (destruct Hb as [Hb|Hb]; [subst b; cbn [fst snd]; lia|]); destruct Hb|]);
    apply ranges_apartA_nil.
Qed.
Lemma hdr_rngs_inA : forall (eok nok cok : bool) h ex em nz nm cz cm (pre : list ablk3) hb,
  In hb pre -> ab3_addr hb + 16 <= h -> h + 80 <= ab3_addr hb + ab3_size hb ->
  (eok = true -> exists b, In b pre /\ ab3_addr b <= ex /\ ex + em <= ab3_addr b + ab3_size b) ->
  (nok = true -> exists b, In b pre /\ ab3_addr b <= nz /\ nz + nm <= ab3_addr b + ab3_size b) ->
  (cok = true -> exists b, In b pre /\ ab3_addr b <= cz /\ cz + cm <= ab3_addr b + ab3_size b) ->
  HeaderNewTableA.ranges_in_blocksA (hdr_rngsA eok nok cok h ex em nz nm cz cm) pre.
Proof.
  intros eok nok cok h ex em nz nm cz cm pre hb Hhb H1 H2 BE BN BC r Hr. unfold hdr_rngsA in Hr.
  destruct Hr as [<-|Hr]; [exists hb; cbn [fst snd]; split; [exact Hhb| lia]|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [destruct eok; [destruct Hr as [<-|[]]; exact (BE eq_refl)| destruct Hr]|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [destruct nok; [destruct Hr as [<-|[]]; exact (BN eq_refl)| destruct Hr]|].
  destruct cok; [destruct Hr as [<-|[]]; exact (BC eq_refl)| destruct Hr].
Qed.
Definition osomeA (o : option (list Z)) : bool := match o with Some _ => true | None => false end.
Definition olenA (o : option (list Z)) : Z := match o with Some l => Z.of_nat (length l) | None => 0 end.
Section Region.
Context {rc:runConstT}.
Local Notation AHEAPa := (AMalloc_iface.AHEAP AI).
Lemma nodup_app_apartA {T} (l r:list T) x : List.NoDup(l++r) -> In x l -> In x r -> False.
Proof. induction l as [|y l IH];cbn;[tauto|]. intros nd [<-|ix] rx;apply List.NoDup_cons_iff in nd as [nx nd];[apply nx,in_or_app;now right|now apply IH]. Qed.
  Definition obufA (q : list ablk3) (o : option (list Z)) (a : Z) (m : mem) : Prop :=
    match o with
    | None => q = [] /\ a = 0
    | Some l => exists (pb : aptrA) (Ab : Z), q = [(pb, Ab, 16 + zlength l)] /\ a = Ab + 16
                /\ rw_cells psegsAUS m (Ab + 16) [CB (length l) (to_bytes l)]
                /\ Forall (fun v => 0 <= v < 256) l /\ zlength l <= 256
    end.
  Definition a8A_bufsA (pre : list ablk3) (hb : ablk3) (m : mem) (ex nm cm : option (list Z)) (exa nma cma : Z) : Prop :=
    exists qe qn qc, pre = qc ++ qn ++ qe ++ [hb] /\ obufA qe ex exa m /\ obufA qn nm nma m /\ obufA qc cm cma m.
Lemma bounds F R s pre base lb m b :
 AHEAPa (ac_L F) R (psa_m s) (LBa F (pre++base) lb) m -> In b pre ->
 0<=ab3_addr b /\ ab3_addr b+ab3_size b<=ATOP.
Proof.
 intros h x. pose proof (blkA_range AI _ _ _ F (pre++base) lb m b h (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_or_app _ _ _ (or_introl x))))))) as (r & _ & top).
 pose proof (ABase.ablk_lin _ _ r). unfold ABase.KLS,ABase.AIMG_HI in *;lia.
Qed.
  Lemma pre_apart_genA : forall F RNG s pre LA2 LBL m q1 b1 q2 b2 q3,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> pre = q1 ++ b1 :: q2 ++ b2 :: q3 ->
    ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
  Proof.
    intros F RNG s pre LA2 LBL m q1 b1 q2 b2 q3 HP E.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
    rewrite map_app in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_r in ND.
    rewrite E in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [map] in ND.
    apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros X. apply NI. rewrite X. apply in_map. apply in_or_app. right. left. reflexivity. }
    assert (IN1 : In (to_ablock b1) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. rewrite E.
      apply in_or_app. right. left. reflexivity. }
    assert (IN2 : In (to_ablock b2) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. rewrite E.
      apply in_or_app. right. right. apply in_or_app. right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1 IN2 NE) as D.
    destruct b1 as [[p1 A1] k1], b2 as [[p2 A2] k2]. unfold ab3_addr, ab3_size. cbn in D |- *. lia.
  Qed.
  Lemma pre_old_apartA : forall F RNG s pre LA2 LBL m b1 b2,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> In b1 pre -> In b2 LA2 ->
    ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
  Proof.
    intros F RNG s pre LA2 LBL m b1 b2 HP H1 H2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
    rewrite map_app in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND.
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros X. exact (nodup_app_apartA _ _ _ ND (in_map _ _ _ H1) ltac:(rewrite X; apply in_map; exact H2)). }
    assert (IN1 : In (to_ablock b1) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. exact H1. }
    assert (IN2 : In (to_ablock b2) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. right. exact H2. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1 IN2 NE) as D.
    destruct b1 as [[p1 A1] k1], b2 as [[p2 A2] k2]. unfold ab3_addr, ab3_size. cbn in D |- *. lia.
  Qed.
  Lemma obufA_facts : forall F RNG s pre LA2 LBL m q o a,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> actx_siteA F -> (forall b, In b q -> In b pre) ->
    obufA q o a m -> o <> None ->
    exists b, q = [b] /\ In b pre /\ a = ab3_addr b + 16 /\ ab3_size b = 16 + olenA o /\ 0 <= ab3_addr b
              /\ ab3_addr b + ab3_size b <= ATOP.
  Proof.
    intros F RNG s pre LA2 LBL m q [l|] a HP AOK SUB OB NN; [| exfalso; exact (NN eq_refl)].
    destruct OB as (pb & Ab & -> & -> & _ & _ & _). exists (pb, Ab, 16 + zlength l).
    pose proof (bounds F RNG s pre LA2 LBL m (pb, Ab, 16 + zlength l) HP (SUB _ (or_introl eq_refl))) as (B0 & BT).
    split; [reflexivity|]. split; [exact (SUB _ (or_introl eq_refl))|]. unfold ab3_addr, ab3_size, olenA, zlength in *.
    cbn [fst snd] in *. lia.
  Qed.
End Region.
