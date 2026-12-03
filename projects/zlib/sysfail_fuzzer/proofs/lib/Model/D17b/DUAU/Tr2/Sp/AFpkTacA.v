(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require ArmFrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require AFpZoneA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section FpkTacA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

   
  Lemma fpA_fpk_mi : forall librep hp AI gs F R R' Rx d s m c LA LBL errv,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI gs F Rx d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) R R' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.fpA F R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.fpA F R'.
  Proof.
    intros librep hp AI gs F R R' Rx d s m c LA LBL errv MI AOK FK FP.
    destruct MI as (_ & _ & _ & _ & _ & HP & _).
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F R R' Rx _ _ m AOK HP FK FP).
  Qed.

   
  Lemma stack_sh_zapart : forall F lo n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) <= lo ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) lo n.
  Proof.
    intros F lo n (S1 & S2 & _) H. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hi.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.AFpZoneA.shadow_of_shad in H.
    enough (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad ATOP
            <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (ac_lo F)) by lia.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad. apply Z.add_le_mono_l.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.shr3_mono. lia.
  Qed.

   
  Lemma stack_sp_zapart : forall F k n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> ((0 <=? k) && (k <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A))%bool = true ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - k) n.
  Proof.
    intros F k n AOK K. apply andb_prop in K. destruct K as [K1 K2]. apply Z.leb_le in K1, K2.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.AFpZoneA.stack_zapart F _ n AOK).
    destruct AOK as (_ & _ & S3 & _). lia.
  Qed.

  

  Lemma fkp_sh_zapart : forall librep hp AI gs F c A n R d s m vc LA LBL errv lo k,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI gs
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.push_fkA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) A n)) R d s m vc LA LBL errv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of A <= lo -> lo + k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (A + n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) lo k.
  Proof.
    intros until k. intros MI H1 H2. destruct MI as (_ & _ & _ & _ & _ & HP & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & FKZ).
    edestruct FKZ as (Z1 & Z2 & _); [apply in_or_app; right; left; reflexivity|].
    cbn [ac_L push_fkA] in *.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_fake;
      rewrite <- !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.AFpZoneA.shadow_of_shad in *.
    - enough (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F)) <= shadow_of A) by lia.
      unfold shadow_of. apply Z.add_le_mono_r. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.shr3_mono. lia.
    - enough (shadow_of (A + n) <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F) + 11571200))
        by lia.
      unfold shadow_of. apply Z.add_le_mono_r. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.shr3_mono. lia.
  Qed.

   
  Lemma fkp_zapart : forall librep hp AI gs F c A n R d s m vc LA LBL errv lo k,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI gs
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.push_fkA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) A n)) R d s m vc LA LBL errv ->
    A <= lo -> lo + k <= A + n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) lo k.
  Proof.
    intros until k. intros MI H1 H2. destruct MI as (_ & _ & _ & _ & _ & HP & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & FKZ).
    edestruct FKZ as (Z1 & Z2 & _); [apply in_or_app; right; left; reflexivity|].
    cbn [ac_L push_fkA] in *.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.AFpZoneA.fake_zapart AI _ _ _ _ _ lo k HP); lia.
  Qed.

  Lemma fkp_zapart_c : forall librep hp AI gs F c A n R d s m vc lo k,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.MemInvAc librep hp AI gs
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.push_fkA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) A n)) R d s m vc ->
    A <= lo -> lo + k <= A + n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) lo k.
  Proof.
    intros until k. intros MC H1 H2.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff _ _ _ _ _ _ _ _ _ _) MC)
      as (LA & LBL & errv & MO).
    exact (fkp_zapart _ _ _ _ F c A n R d s m vc LA LBL errv lo k MO H1 H2).
  Qed.

   
  Lemma fkp_sh_zapart_c : forall librep hp AI gs F c A n R d s m vc lo k,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.MemInvAc librep hp AI gs
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.push_fkA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) A n)) R d s m vc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of A <= lo -> lo + k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (A + n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) lo k.
  Proof.
    intros until k. intros MC H1 H2.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff _ _ _ _ _ _ _ _ _ _) MC)
      as (LA & LBL & errv & MO).
    exact (fkp_sh_zapart _ _ _ _ F c A n R d s m vc LA LBL errv lo k MO H1 H2).
  Qed.

  Lemma heap_of_mc : forall librep hp AI gs F Rx d s m c,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.MemInvAc librep hp AI gs F Rx d s m c ->
    exists st LB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) Rx st (LB ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) m.
  Proof.
    intros until c. intros MC.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff _ _ _ _ _ _ _ _ _ _) MC)
      as (LA & LBL & errv & (_ & _ & _ & _ & _ & HP & _)).
    eexists; eexists; exact HP.
  Qed.

  

  Lemma blk_rng_mi : forall librep hp AI gs F R d s m c LA LBL errv
      (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI gs F R d s m c LA LBL errv ->
    In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_size b)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b))
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_size b + 7)).
  Proof.
    intros until b. intros MI Hb. destruct MI as (_ & _ & _ & _ & _ & HP & _).
    destruct b as [[p A] n].
    assert (IN : In (to_ablock (p, A, n)) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F))
      by (apply in_or_app; left; apply in_map; exact Hb).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN)
      as (_ & _ & R1 & R2 & _).
    split; [exact R1| exact R2].
  Qed.

   
  Lemma heap_of_mi : forall librep hp AI gs F Rx d s m c LA LBL errv,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI gs F Rx d s m c LA LBL errv ->
    exists st LB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) Rx st (LB ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) m.
  Proof. intros until errv. intros (_ & _ & _ & _ & _ & HP & _). eexists; eexists; exact HP. Qed.
End FpkTacA.



Ltac fpk_site :=
  first [ eassumption
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.actx_okA_site; eassumption
         
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.actx_site_pushA;
          [ eassumption
          | change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 3) with 512; eassumption ] ].

Ltac zclosed t :=
  lazymatch t with
  | Zpos _ => idtac
  | Z0 => idtac
  | Zneg _ => idtac
  | Z.add ?a ?b => zclosed a; zclosed b
  | Z.sub ?a ?b => zclosed a; zclosed b
  | Z.mul ?a ?b => zclosed a; zclosed b
  | Z.shiftr ?a ?b => zclosed a; zclosed b
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of ?a => zclosed a
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad ?a => zclosed a
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI => idtac
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB => idtac
  | _ => is_const t    
  end.

Ltac zapk_V F HA k :=
  let V1 := fresh "VZ" in let V2 := fresh "VZ" in let V3 := fresh "VZ" in let V4 := fresh "VZ" in
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.AFpZoneA.V_zapart _ F _ _ _ _ ltac:(fpk_site) HA)
    as (V1 & V2 & V3 & V4);
  lazymatch k with 1 => exact V1 | 2 => exact V2 | 3 => exact V3 | 4 => exact V4 end.



Ltac zapk_heapV F k :=
  first [ match goal with HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L ?G) _ _ (_ ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_fk ?G) _ |- _ =>
            zapk_V G HA k end
        | match goal with MI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo _ _ _ _ ?G _ _ _ _ _ _ _ _ |- _ =>
            let st := fresh "st" in let LB := fresh "LB" in let HA := fresh "HA" in
            destruct (heap_of_mi _ _ _ _ _ _ _ _ _ _ _ _ _ MI) as (st & LB & HA); zapk_V G HA k end
        | match goal with MC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.MemInvAc _ _ _ _ ?G _ _ _ _ _ |- _ =>
            let st := fresh "st" in let LB := fresh "LB" in let HA := fresh "HA" in
            destruct (heap_of_mc _ _ _ _ _ _ _ _ _ _ MC) as (st & LB & HA); zapk_V G HA k end ].

 
Ltac clear_props :=
  repeat match goal with H : ?T |- _ => lazymatch type of T with Prop => clear H end end.

 
Ltac zapk_ablk :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart _ ?lo ?n =>
      match goal with B : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk ?a ?b |- _ =>
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_ablk;
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk_sub a b lo (lo + n) B); clear_props; lia
      end
  end.

 
 
Ltac zpow_closed :=
  repeat match goal with |- context [2 ^ ?e] => zclosed e; let v := eval vm_compute in (2 ^ e) in change (2 ^ e) with v end.

Ltac zapk_fksh_side :=
  clear_props;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in *; zpow_closed;
  rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.

 
Ltac zapk_fksh A :=
  first [ match goal with MI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
            eapply (fkp_sh_zapart _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _ _ MI); zapk_fksh_side end
        | match goal with MC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.MemInvAc _ _ _ _ _ _ _ _ _ _ |- _ =>
            eapply (fkp_sh_zapart_c _ _ _ _ _ _ A _ _ _ _ _ _ _ _ MC); zapk_fksh_side end ].

 
Ltac zapk_fk A :=
  first [ match goal with MI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
            eapply (fkp_zapart _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _ _ MI); zapk_fksh_side end
        | match goal with MC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.MemInvAc _ _ _ _ _ _ _ _ _ _ |- _ =>
            eapply (fkp_zapart_c _ _ _ _ _ _ A _ _ _ _ _ _ _ _ MC); zapk_fksh_side end ].

Ltac zapk :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart ?L ?lo ?n =>
      tryif has_evar (lo, n) then fail 0 "zapk: the range is not known yet (carry the range hypothesis first: rngk_sub)"
      else
      first [ (zclosed lo; zclosed n;
               first [ (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img; vm_compute; discriminate)
                     | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_low; vm_compute; discriminate) ])
            | lazymatch lo with
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_lo ?F =>
                  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.AFpZoneA.stack_zapart F lo n);
                  [fpk_site| apply Z.le_refl]
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_lo ?F) => apply (stack_sh_zapart F lo n); [fpk_site| apply Z.le_refl]
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_sp ?F - ?k => zclosed k; apply (stack_sp_zapart F k n); [fpk_site| reflexivity]
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_sp ?F + ?k => zclosed k; apply (stack_sp_zapart F (- k) n); [fpk_site| reflexivity]
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.V_A ?F => zapk_heapV F 1
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.V_A ?F) => zapk_heapV F 2
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_fr ?F => zapk_heapV F 3
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_fr ?F) => zapk_heapV F 4
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of ?A => zapk_fksh A
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of ?A + _ => zapk_fksh A
              | Z.shiftr ?A 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB => zapk_fksh A
              | Z.shiftr ?A 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB + _ => zapk_fksh A
              | ?A + _ => first [ zapk_ablk | zapk_fk A ]
              | ?A => first [ zapk_ablk | zapk_fk A ]
              end
            | idtac "ZAPK-OPEN:" lo n; fail 1 ]
  end.

Ltac fptr :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le _ _ =>
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_trans
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans
  end.

Ltac fprf :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le _ _ =>
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl
  end.

Ltac rngk LE :=
  lazymatch type of LE with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le _ _ =>
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact LE|]
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| | zapk]
  end.



Ltac rngkx LE X :=
  lazymatch type of LE with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le _ _ =>
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact LE| exact X]
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact X| zapk]
  end.

 
Ltac fptr_as A B C :=
  lazymatch type of A with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le _ _ =>
      lazymatch type of B with
      | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le _ _ =>
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_trans _ _ _ A B) as C
      | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ A B) as C
      end
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      lazymatch type of B with
      | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le _ _ =>
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_r _ _ _ _ A B) as C
      | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ A B) as C
      end
  end.

Ltac rngk_in LE H :=
  lazymatch type of LE with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le _ _ =>
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE) in H
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk ?L _ ?R' =>
      lazymatch type of H with
      | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng _ ?lo ?n =>
          let H' := fresh H in
          assert (H' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng R' lo n)
            by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact H| zapk]);
          clear H; rename H' into H
      end
  end.



Ltac rngk_sub LE X :=
  let Y := fresh "RKX" in
  pose proof X as Y; rngk_in LE Y; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact Y| |].

Ltac fpAk LE :=
  lazymatch type of LE with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le _ _ =>
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ArmFrameA.fpA_mono; [exact LE|]
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      first [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk; [fpk_site| eassumption| exact LE|]
            | eapply fpA_fpk_mi; [eassumption| fpk_site| exact LE|]
            | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc; [fpk_site| eassumption| exact LE|]
             
            | match goal with MI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo _ _ _ _ ?F2 _ _ _ _ _ _ _ _
                              |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.fpA _ ?R' =>
                change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.fpA F2 R'); eapply fpA_fpk_mi; [exact MI| fpk_site| exact LE|]
              end ]
  end.
