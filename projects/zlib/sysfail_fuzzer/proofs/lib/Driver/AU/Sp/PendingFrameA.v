(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU ArmStmtSAUx.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PendingStreamA ArmKeepKitSAU.

Section PushLB.
Context {rc : runConstT}.
 
Definition pushlbA (F : actxA) (NL : list ablk3) : actxA :=
  ACTXA (ac_sp F) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F ++ NL) (ac_fk F) (ac_pay F) (ac_cfg F) (ac_lo F)
        (ac_ab F) (ac_L F).

Lemma actx_site_pushlbA : forall F NL, actx_siteA F -> actx_siteA (pushlbA F NL).
Proof.
  intros F NL (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16).
  unfold actx_siteA, pushlbA, V_A in *. cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L].
  repeat (split; [first [assumption| (apply in_or_app; left; assumption)]|]). exact A16.
Qed.

Lemma fpA_pushlbA : forall F NL RNG, fpA F RNG -> fpA (pushlbA F NL) RNG.
Proof. intros F NL RNG H. exact H. Qed.

 
Lemma lba_pushlb_permA : forall F NL LA LBL0,
  Permutation (LBa F LA (NL ++ LBL0)) (map to_ablock (ac_lb (pushlbA F NL) ++ LA ++ LBL0) ++ ac_fk (pushlbA F NL)).
Proof.
  intros F NL LA LBL0. unfold LBa, pushlbA. cbn [ac_lb ac_fk].
  apply Permutation_app_tail. apply Permutation_map. rewrite <- app_assoc. apply Permutation_app_head.
  apply Permutation_app_swap_app.
Qed.

Lemma aclient_pushlbA : forall AI F NL W a, aclientA AI F W a -> aclientA AI (pushlbA F NL) W a.
Proof.
  intros AI F NL W a HC. unfold aclientA in *. cbn [pushlbA ac_lb].
  destruct HC as [H|[(b & Hb & Hr)|H]]; [left; exact H| right; left| right; right; exact H].
  exists b. split; [apply in_or_app; left; exact Hb| exact Hr].
Qed.
End PushLB.

 
Lemma bmapA_app_inA : forall nb NL X Y b, lbl_relA nb NL -> In b (map fst nb) -> bmapA (nb ++ X) (NL ++ Y) b = bmapA nb NL b.
Proof.
  induction nb as [|[i [p n]] nb IH]; intros [|blk NL] X Y b Hr Hin; cbn in Hr, Hin |- *; try contradiction.
  destruct (N.eqb_spec i b) as [->|NE]; [reflexivity|].
  destruct Hr as (_ & _ & Hr). apply IH; [exact Hr| destruct Hin as [E|Hin]; [exfalso; apply NE; exact E| exact Hin]].
Qed.

Lemma to_ablock_injA : forall (b b' : ablk3), b <> b' -> to_ablock b <> to_ablock b'.
Proof.
  intros [[p A] n] [[p' A'] n'] NE E. apply NE. unfold to_ablock in E. injection E as E1 E2 E3. subst. reflexivity.
Qed.

Section PendingFrame.
  Context {rc : runConstT}.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (AMalloc_iface.AHEAP AI).
  Lemma minvKc_pushA : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG i pv (d : DS) bl s m c
      LA NL LBL0,
    MemInvKcA L1 hp AI F RNG i pv d s m c LA (NL ++ LBL0) ->
    L2 m (sd_blocks d bl) (set_nthN i (pws c) pv) LA LBL0 ->
    MemInvKcA L2 hp AI (pushlbA F NL) RNG i pv (sd_blocks d bl) s m c LA LBL0.
  Proof.
    intros L1 L2 F RNG i pv d bl s m c LA NL LBL0 (errv & V & REL & WF & CH & SCR & HP & _ & REST) L2'.
    exists errv. split; [exact V|]. split; [exact REL|]. split; [destruct WF; constructor; assumption|].
    split; [exact CH|]. split; [exact SCR|].
    split; [eapply (AMalloc_iface.AI_perm AI); [exact (lba_pushlb_permA F NL LA LBL0)| exact HP]|].
    split; [exact L2'| exact REST].
  Qed.

   
  Lemma minvo_unpushA : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F NL RNG (d : DS) s m c LA LBL
      errv,
    MemInvAo L1 hp AI (pushlbA F NL) RNG d s m c LA LBL errv -> L2 m d (pws c) LA (NL ++ LBL) ->
    MemInvAo L2 hp AI F RNG d s m c LA (NL ++ LBL) errv.
  Proof.
    intros L1 L2 F NL RNG d s m c LA LBL errv (V & REL & WF & CH & SCR & HP & _ & REST) L2'.
    split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH|]. split; [exact SCR|].
    split; [eapply (AMalloc_iface.AI_perm AI);
            [exact (Permutation_sym (lba_pushlb_permA F NL LA LBL))| exact HP]|].
    split; [exact L2'| exact REST].
  Qed.

   
   
   
  Lemma srep_of_remapA : forall m nb NL X Y X' Y' HA pv o, lbl_relA nb NL -> Permutation (map fst nb) (obj_blksA (Some o)) ->
    PendingStreamA.srep_ofA m (bmapA (nb ++ X) (NL ++ Y)) HA pv o -> PendingStreamA.srep_ofA m (bmapA (nb ++ X') (NL ++ Y')) HA pv o.
  Proof.
    intros m nb NL X Y X' Y' HA pv o LR PM SR. pose proof LibRepFullA.rep_lawsA_full as (_ & _ & SDM & SIM & _).
    assert (HL : forall b, In b (obj_blksA (Some o)) -> bmapA (nb ++ X') (NL ++ Y') b = bmapA (nb ++ X) (NL ++ Y) b).
    { intros b Hb. assert (Hn : In b (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
      rewrite (bmapA_app_inA nb NL X' Y' b LR Hn), (bmapA_app_inA nb NL X Y b LR Hn). reflexivity. }
    destruct o as [bs|bs|z ds|z st|gz|fd]; cbn in SR, HL |- *; try contradiction.
    - eapply SDM; [exact SR| exact HL].
    - eapply SIM; [exact SR| exact HL].
  Qed.

  

  Lemma pend_keep_killA : forall F2 RNG RNG2 st st2 LA LBL0 LBL2 (m' m2 : mem) (nb : list (N * (aptrA * Z))) NL bl0 pv p0 o,
    AHEAPa (ac_L F2) RNG st (LBa F2 LA LBL0) m' -> AHEAPa (ac_L F2) RNG2 st2 (LBa F2 LA LBL2) m2 ->
    (forall blk, In blk NL -> In blk (ac_lb F2)) ->
    presFA AI F2 (fun _ => False) m' m2 -> presArA LA p0 m' m2 ->
    (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F2 ++ LA) a -> wview psegsAUS m' (Mem.wa a) <> None -> wview psegsAUS m2 (Mem.wa a) <> None) ->
    lbl_relA nb NL -> Permutation (map fst nb) (obj_blksA (Some o)) ->
    in_lib_arenaA LA pv 112 -> (forall a, pv <= a < pv + 112 -> ~ (p0 <= a < p0 + 112)) ->
    keepsA m' m2 (with_shadowA (fun a => fp_strmA pv a \/ fp_blksA (bmapA (nb ++ bl0) (NL ++ LBL0)) (obj_blksA (Some o)) a)).
  Proof.
    intros F2 RNG RNG2 st st2 LA LBL0 LBL2 m' m2 nb NL bl0 pv p0 o HP HP2 INL PR PA WK LRn PM IA SAP.
    destruct IA as ([[pp Ap] np] & HBp & EBp & RBp).
    unfold ab3_addr, ab3_size in EBp, RBp. cbn [fst snd] in EBp, RBp.
    assert (INp : In (pp, Ap, np) LA)
      by (apply A_minvA.In_lib_arenaA; apply LibRepAP.pay_arenaA_sub; exact HBp).
    assert (LBp : In (pp, Ap, np) (ac_lb F2 ++ LA ++ LBL0)) by (apply in_or_app; right; apply in_or_app; left; exact INp).
    assert (LB2p : In (pp, Ap, np) (ac_lb F2 ++ LA ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; exact INp).
     
    assert (GB : forall b blk, In b (obj_blksA (Some o)) -> bmapA (nb ++ bl0) (NL ++ LBL0) b = Some blk ->
                   In blk (ac_lb F2) /\ In blk (ac_lb F2 ++ LA ++ LBL0) /\ In blk (ac_lb F2 ++ LA ++ LBL2)).
    { intros b blk Hb Eb. assert (Hn : In b (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
      rewrite (bmapA_app_inA nb NL bl0 LBL0 b LRn Hn) in Eb.
      pose proof (INL _ (LibRepAP.bmapA_In _ _ _ _ Eb)) as Hc.
      split; [exact Hc| split; apply in_or_app; left; exact Hc]. }
    intros a Ha P. unfold with_shadowA in P.
    destruct P as [[Hs|(b & blk & Hb & Eb & Rb)]|(a' & [Hs|(b & blk & Hb & Eb & Rb)] & ->)].
    - unfold fp_strmA in Hs. split.
      + apply PA; [exists (pp, Ap, np); split; [exact INp| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]|].
        apply SAP. exact Hs.
      + apply WK; [exact Ha|]. exists (pp, Ap, np). split; [apply in_or_app; right; exact INp| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
    - destruct (GB b blk Hb Eb) as (Hc & _ & _). apply PR; [exact Ha|]. right; left. exists blk. split; [exact Hc| exact Rb].
    - unfold fp_strmA in Hs.
      destruct (ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pp Ap np a' HP
                  (In_LBa_l _ _ _ _ LBp) HP2 (In_LBa_l _ _ _ _ LB2p) ltac:(lia)) as [E W].
      split; [exact E| intros _; exact W].
    - destruct (GB b blk Hb Eb) as (_ & G1 & G2). destruct blk as [[pq Aq] nq]. unfold ab3_addr, ab3_size in Rb. cbn [fst snd] in Rb.
      destruct (ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq Aq nq a' HP
                  (In_LBa_l _ _ _ _ G1) HP2 (In_LBa_l _ _ _ _ G2) Rb) as [E W].
      split; [exact E| intros _; exact W].
  Qed.

   
   
   
End PendingFrame.
