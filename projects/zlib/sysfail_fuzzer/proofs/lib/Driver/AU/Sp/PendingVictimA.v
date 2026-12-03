(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzCloseRunS GzStateBlkA GzReadM GzWriteRun.
Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzStateAU GzCallAU GzRepsCAU DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS KillKitSA LibRepAP GzRhinvCAU PendingFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU ArmStmtSAUx.
Open Scope Z_scope.
#[local] Abbreviation ablk3 := (AsanCtrl.aptr * Z * Z)%type.

Definition location (LA LBL : list ablk3) (p : Z) : Prop :=
  in_lib_arenaA LA p 112 \/ exists b, In b LBL /\ ab3_addr b = p /\ 112 <= ab3_size b.

Lemma geometry {rc : runConstT} AI F rng st m LA LBL p :
  AMalloc_iface.AHEAP AI (ac_L F) rng st (LBa F LA LBL) m -> location LA LBL p ->
  (forall b a, In b LA -> 16 <= ab3_size b -> ab3_addr b <= a < ab3_addr b + 16 -> ~ (p <= a < p + 112)) /\
  (forall pv, in_lib_arenaA LA pv 112 -> pv <> p -> forall a, pv <= a < pv + 112 -> ~ (p <= a < p + 112)).
Proof.
  intros HP loc.
  assert (distinct : forall b c, In b LA -> In c LBL -> b <> c).
  { intros b c Hb Hc E. pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite !map_app in ND. apply NoDup_app_remove_l in ND.
    apply (KillKitSA.nodup_app_apartK _ _ (to_ablock b) (to_ablock c) ND (in_map _ _ _ Hb) (in_map _ _ _ Hc)). now rewrite E. }
  assert (apart : forall b c, In b LA -> (In c LA \/ In c LBL) -> b <> c ->
      ab3_addr b + ab3_size b <= ab3_addr c \/ ab3_addr c + ab3_size c <= ab3_addr b).
  { intros b c Hb Hc different. assert (B : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; now left).
    assert (C : In c (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; now apply in_or_app).
    pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (In_LBa_l F LA LBL b B) (In_LBa_l F LA LBL c C)
      (PendingFrameA.to_ablock_injA b c different)) as H. destruct b as [[bb ba] bn], c as [[cb ca] cn]. exact H. }
  assert (pay : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b LA).
  { intros b H. apply In_lib_arenaA, LibRepAP.pay_arenaA_sub. exact H. }
  destruct loc as [(c & Hc & P & Len)|(c & Hc & P & Len)].
  - specialize (pay _ Hc) as inside. split.
    + intros b a Hb size cell. destruct (ablk3_eq_dec b c) as [->|NE]; [lia|].
      pose proof (apart _ _ Hb (or_introl inside) NE). lia.
    + intros pv (b & Hb & PV & size) ne a cell. destruct (ablk3_eq_dec b c) as [->|NE]; [lia|].
      pose proof (apart _ _ (pay _ Hb) (or_introl inside) NE). lia.
  - split.
    + intros b a Hb size cell. pose proof (apart _ _ Hb (or_intror Hc) (distinct _ _ Hb Hc)). lia.
    + intros pv (b & Hb & PV & size) _ a cell. pose proof (apart _ _ (pay _ Hb) (or_intror Hc) (distinct _ _ (pay _ Hb) Hc)). lia.
Qed.

Lemma gz_ready m L p g :
  GzStateAU.gz_handle_invA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA (GzCallAU.gz_whinvA DAUSImg.psegsAUS) m L p g ->
  List.NoDup (gz_blks g) -> GzCloseRunS.gzclose_ok g.
Proof.
  intros (R & HR & HW) ND. destruct R as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
    & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & MSG & _) & BUF & MODE & _).
  split; [exact ND|]. split; [|split].
  - destruct MODE as [read|write].
    + left. split; [exact read|exact (proj1 (GzRhinvCAU.gz_rhinv_model_CA _ _ _ _ (HR read)))].
    + right. split; [exact write|exact (proj1 (proj2 (HW write)))].
  - intros size. apply BUF. unfold GzStateP.gz_bufs. rewrite size. reflexivity.
  - intros err. unfold GzStateAU.msg_okA in MSG. destruct (gz_msg g) as [|b bs]; [reflexivity|]. exfalso. exact (proj1 MSG err).
Qed.

Lemma slot_gzip m d ps LA LBL HA i g : LibRepFullA.librepFullAH HA m d ps LA LBL -> dinv d ->
  h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> location LA LBL (nthN i ps 0) /\ GzCloseRunS.gzclose_ok g.
Proof.
  intros (_ & (_ & slots) & _ & PM & _ & _ & len & _) inv slot.
  rewrite nthN_nth in slot. rewrite nthN_nth. assert (idx : (N.to_nat i < 16)%nat).
  { destruct (Nat.lt_ge_cases (N.to_nat i) 16); [assumption|]. rewrite nth_overflow in slot by lia. discriminate. }
  pose proof (slots _ idx) as (_ & _ & data). rewrite slot in data. destruct data as (hinv & _).
  split.
  - right. destruct hinv as (R & _). unfold GzStateAU.gzrepA in R. do 18 destruct R as [? R].
    destruct R as [(b & Lookup & pos & bytes) _]. exists b. split; [eapply LibRepAP.bmapA_In; exact Lookup|]. split; [exact pos|change (112 <= snd b); change (248 <= snd b) in bytes; lia].
  - apply (gz_ready _ _ _ _ hinv). pose proof (Permutation_NoDup PM (proj2 (di_ids _ inv))) as ND.
    pose proof (KillKitSA.nodup_flat_map_nthA (fun e => obj_blksA (h_p e)) (d_h d) (N.to_nat i) h_empty ltac:(lia) ND) as N.
    cbn beta in N. rewrite slot in N. exact N.
Qed.


Lemma slot_stream m d ps LA LBL HA i : LibRepFullA.librepFullAH HA m d ps LA LBL ->
  ((exists z ds, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds)) \/
   (exists z iz, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z iz))) ->
  location LA LBL (nthN i ps 0).
Proof.
  intros (_ & (_ & slots) & _ & _ & _ & _ & len & _) [(z & ds & E)|(z & iz & E)];
    left; rewrite nthN_nth in E; rewrite nthN_nth;
    assert (idx : (N.to_nat i < 16)%nat)
      by (destruct (Nat.lt_ge_cases (N.to_nat i) 16); [assumption|]; rewrite nth_overflow in E by lia; discriminate);
    pose proof (slots _ idx) as (_ & _ & data); rewrite E in data; exact (proj1 data).
Qed.

Lemma slot_fresh m d ps LA LBL HA i o (nb : list (N * (AsanCtrl.aptr * Z))) : LibRepFullA.librepFullAH HA m d ps LA LBL ->
  h_p (nthN i (d_h d) h_empty) = Some o ->
  (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
  Forall (fun b => ~ In b (map fst nb)) (obj_blksA (Some o)).
Proof.
  intros (_ & _ & _ & PM & _) slot fresh. apply Forall_forall. intros b Hb Hn.
  rewrite nthN_nth in slot. rewrite <- slot in Hb.
  pose proof (LibRepAP.slot_ids_inA _ _ _ b PM Hb) as Hin.
  apply in_map_iff in Hin as (x & E & Hx). exact (fresh b x Hn Hx E).
Qed.
