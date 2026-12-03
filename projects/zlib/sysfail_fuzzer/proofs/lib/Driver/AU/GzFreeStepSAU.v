(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad STree AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation HB p A n :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n).

Section GzFreeStepSAU.
  Context {rc : runConstT}.

   
   
   
   
  Lemma implMDA_liftP_bindS : forall {A B ptr TT HH} RNG (ma : Monad.M PStateA A) (f : A -> MD PStateA ptr TT HH B)
      (d : dstate ptr TT HH) s (Q1 : A -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG ma s Q1 ms ->
    (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMDA RNG' (f a d) s' Q ms') ->
    implMDA RNG (bindD (liftP ma) f d) s Q ms.
  Proof.
    intros A B ptr TT HH RNG ma f d s Q1 Q ms H K. unfold bindD, liftP.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => snd p = d /\ Q1 (fst p) s' RNG' ms')).
    - eapply implMDA_bind; [exact H|]. intros a s' RNG' ms' HQ. apply implMDA_ret. apply evtF_done.
      split; [reflexivity| exact HQ].
    - intros [a d'] s' RNG' ms' [E HQ]. cbn [fst snd] in E, HQ |- *. subst d'. apply K. exact HQ.
  Qed.

   
  Lemma gfs_assocS : forall {ptr TT HH A B C} RNG (m0 : MD PStateA ptr TT HH A) (f : A -> MD PStateA ptr TT HH B)
      (g : B -> MD PStateA ptr TT HH C) (d : dstate ptr TT HH) s
      (Q : C * dstate ptr TT HH -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (bindD m0 (fun a => bindD (f a) g) d) s Q ms -> implMDA RNG (bindD (bindD m0 f) g d) s Q ms.
  Proof. intros ptr TT HH A B C. exact (ZliftSKitF.implMF_assoc_l psegsAUS (at_nodeA psegsAUS) fstepS). Qed.

  Lemma gfs_getS : forall {ptr TT HH B} RNG (g : dstate ptr TT HH -> MD PStateA ptr TT HH B) (d : dstate ptr TT HH) s
      (Q : B * dstate ptr TT HH -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (g d d) s Q ms -> implMDA RNG (bindD getD g d) s Q ms.
  Proof. intros ptr TT HH B RNG g d s Q ms H. exact H. Qed.

  Lemma gfs_modifyS : forall {ptr TT HH B} RNG (f : dstate ptr TT HH -> dstate ptr TT HH)
      (g : unit -> MD PStateA ptr TT HH B) (d : dstate ptr TT HH) s
      (Q : B * dstate ptr TT HH -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (g tt (f d)) s Q ms -> implMDA RNG (bindD (modify f) g d) s Q ms.
  Proof. intros ptr TT HH B RNG f g d s Q ms H. exact H. Qed.

   
   
   
  Lemma implMDA_afreeS : forall RNG (p : aptrA) (s : PStateA)
      (Q : unit -> PStateA -> footprint -> machine_state -> Prop) ms,
    implS psegsAUS RNG (aembed ATOP (afree (psa_m s) (Some p)))
          (epostF (fun (r : astate) RNG' ms' => Q tt (set_ma r s) RNG' ms')) ms ->
    implMDA RNG (afreeD p) s Q ms.
  Proof.
    intros RNG p s Q ms H. unfold afreeD.
    eapply (implMDA_bind RNG mget _ s (fun s0 s' RNG' ms' => s0 = s /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    { apply implMDA_get. apply evtF_done. repeat split; reflexivity. }
    cbv beta. intros s0 s1 RNG1 ms1 (-> & -> & -> & ->).
    eapply (implMDA_bind RNG (amembed _) _ s (fun (x : astate) s' RNG' ms' => s' = s /\ Q tt (set_ma x s) RNG' ms')).
    { unfold implMDA. apply implS_amembed. eapply implF_epost_mono; [exact H|].
      cbv beta. intros r RNG' ms' Hr. split; [reflexivity| exact Hr]. }
    cbv beta. intros st' s2 RNG2 ms2 [-> H2].
    apply implMDA_upd. apply evtF_done. exact H2.
  Qed.

   
   
   
  Variable AI : AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).

  Lemma gz_free_stepA : forall {TT HH B} (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : dstate aptrA TT HH)
      (LBs : list ablock) (b : N) (pid : aptrA) (n0 A n lo : Z) (l : list zev)
      (k : unit -> MD PStateA aptrA TT HH B)
      (Q : B * dstate aptrA TT HH -> PStateA -> footprint -> machine_state -> Prop),
    blk_lookup b (d_blocks d) = Some (pid, n0) ->
    AMalloc_iface.AHEAP AI L RNG (psa_m st) LBs m -> In (HB pid A n) LBs ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) ->
    ATOP + 4096 <= lo -> lo <= bv_unsigned sp - ABase.AFREE_STACK ->
    tp = Z_to_bv 64 ABase.ATP -> a0 = Z_to_bv 64 A ->
    bv_unsigned sp + 16 < ABase.al_top L -> bv_unsigned s0 <= bv_unsigned sp ->
    In [ABase.AFREE_PC; bv_unsigned ra] (ABase.al_U L) -> rng RNG lo (ABase.al_top L - lo) ->
    4096 <= bv_unsigned ra -> bv_unsigned ra <> ABase.AFREE_PC -> bv_unsigned sp mod 16 = 0 ->
    (forall (st' : PStateA) (RNG' : footprint)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       AFpZone.fpk L RNG RNG' -> psa_so st' = psa_so st ->
       mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
       AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) (ABase.lb_remove pid LBs) (bv_unsigned sp) m m' ->
       AMalloc_iface.AHEAP AI L RNG' (psa_m st') (ABase.lb_remove pid LBs) m' ->
       implMDA RNG' (bindD (replayD (amallocD RESV) afreeD l) k (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    implMDA RNG (bindD (replayD (amallocD RESV) afreeD (ZF b :: l)) k d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ABase.AFREE_SYM) fc None m (seg_rom psegsAUS)).
  Proof.
    intros TT HH B L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LBs b pid n0 A n lo l k Q LK HA INB MI ST LOA LOS TP A0 STOP S0L U2 FSTK RA4 RAN SP16 K.
     
    cbn [replayD]. apply gfs_assocS. apply gfs_getS. rewrite LK. apply gfs_assocS.
    eapply (implMDA_liftP_bindS RNG (afreeD pid) _ d st
              (fun (u : unit) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => psa_so s' = psa_so st
                 /\ AMalloc_iface.afree_post (AMalloc_iface.aci AI) (AMalloc_iface.AHEAP AI) L RNG
                      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (psa_m st) LBs pid lo m (psa_m s') RNG' ms')).
    - apply implMDA_afreeS.
      eapply implF_epost_mono.
      + eapply (AMalloc_iface.AI_free AI L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (psa_m st) LBs pid A n lo []).
        * exact HA.
        * exact INB.
        * exact MI.
        * exact ST.
        * exact LOA.
        * exact LOS.
        * exact TP.
        * exact A0.
        * left. split; [exact STOP|]. split; [apply ABase.uc_stop; lia|]. split; [cbn; lia|].
          split; [exact U2| exact FSTK].
        * lia.
        * exact RA4.
        * exact RAN.
        * exact SP16.
        * eapply rng_sub; [exact FSTK| lia| lia].
      + cbv beta. intros r RNG' ms' PO. split; [reflexivity| exact PO].
    - intros [] s' RNG' ms' [SOE PO].
      destruct PO as (LE & t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                      & EMS & MI2 & ST2 & HPR & HA2).
      subst ms'. cbv beta.
      apply gfs_assocS. apply gfs_modifyS. cbv beta.
      eapply K; [exact LE| exact SOE| exact MI2| exact ST2| exact HPR| exact HA2].
  Qed.

   
   
   
  

  Lemma gz_blk_shadow_sameA : forall (L : alayout) (RNG : footprint) st (LBs : list ablock) (m : mem)
      (L' : alayout) (RNG' : footprint) st' (LBs' : list ablock) (m' : mem) (pid : aptrA) (A n x : Z),
    AMalloc_iface.AHEAP AI L RNG st LBs m -> AMalloc_iface.AHEAP AI L' RNG' st' LBs' m' ->
    In (HB pid A n) LBs -> In (HB pid A n) LBs' ->
    A <= x < A + n ->
    m' (wa (shadow_of x)) = m (wa (shadow_of x)).
  Proof.
    intros L RNG st LBs m L' RNG' st' LBs' m' pid A n x HA HA' IN IN' Hx.
    destruct (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN) as (_ & RG & _ & _ & SH & _).
    destruct (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA' IN') as (_ & _ & _ & _ & SH' & _).
    destruct RG as (_ & _ & _ & A16).
    set (g := (x - A) / 8).
    assert (G0 : 0 <= g) by (apply Z.div_pos; lia).
    assert (G1 : 8 * g < n) by (unfold g; Z.div_mod_to_equations; lia).
    assert (E : shadow_of x = AsanEmbed.shad A + g).
    { rewrite Shadow.shad_div. unfold shadow_of, g. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E0 : AsanEmbed.ASHOFF = SHB) by reflexivity. Z.div_mod_to_equations. lia. }
    rewrite E. rewrite (SH g G0 G1), (SH' g G0 G1). reflexivity.
  Qed.

   
  Lemma gz_pres_blockA : forall (L : alayout) (RNG : footprint) st (LBs0 : list ablock) (m0 : mem)
      (LB : list ablock) (sp : Z) (m m' : mem) (b : ablock) (a : Z),
    AMalloc_iface.AHEAP AI L RNG st LBs0 m0 -> In b LBs0 -> In b LB ->
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) LB sp m m' ->
    ABase.ab_addr b <= a < ABase.ab_addr b + ABase.ab_size b ->
    m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None).
  Proof.
    intros L RNG st LBs0 m0 LB sp m m' b a HA Hb0 Hb HP Hr.
    destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hb0) as (B1 & B2 & B3).
    pose proof (@ATOP_range rc) as R.
    assert (I0 : 0 <= ABase.AIMG_HI) by (vm_compute; discriminate).
    assert (T47 : ATOP_MAX <= 2 ^ 47) by (vm_compute; discriminate).
    exact (HP a ltac:(lia) (or_intror (or_intror (or_introl (ex_intro _ b (conj Hb Hr)))))).
  Qed.
End GzFreeStepSAU.
