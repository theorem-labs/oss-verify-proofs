(*                      (           ,                       ; api r2         , ASAN+UBSAN pin                     , lps         ):
                              ,                 11-15 ASan+UBSan text                             (            unreplayed edition, md5                                 ) by
                       module paths only (           's              rules, kits keeping their sub-folder; AddrA -> AddrAU,
   DAImg -> DAUImg).
   RETARGET r1: no address literal. The one number, 11571200 (fkp_sh_zapart's bound on the fake region), is
   AsanW/AFake_iface.FAKESZ's value, the same in the r2 AU AFake_iface (a size, not an address). ArmFrameA's use (the Ltac fpAk
   cites ArmFrameA.fpA_mono, a lemma about ArmStmtA.fpA alone) resolves to the AU reduced Tr2/Sp/ArmFrameA, which keeps
   fpA_mono with the same statement, so no statement here changes (                   (b)). *)
(* b6 (                ), seat of               both twin of                   (template md5         ); made by                         *)
(*         (the release path,                     ;        's recipe       , NEW): the arm files' switch from
   ITreeAU2.fp_le to AsanW/AFpZone.fpk. Each file that uses these declares, after its imports,
     Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW.AFpZone.fpk_of_le :
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW.AFpZone.fpk.
   so a chain mixing the two closes with fpk_trans (a Coercion takes no export locality, and a global one would reach
   every file that requires this one). Each tactic reads the goal, or the relation's type, and picks the fp_le lemma
   or the fpk one:
   - fptr: a relation by composition (fp_le_trans / fpk_trans), two goals for its two halves;
   - fprf: reflexivity;
   - rngk LE: a footprint range across LE (rng_fp_le / rng_fpk with its zone side closed by AFpZone.zap), one goal;
   - fpAk LE: an action's fpA across LE (ArmFrameA.fpA_mono / AFpZoneA.fpA_fpk r2 with the heap at any footprint,
     taken from a hypothesis, a MemInvAo or a MemInvAc), one goal;
   - fptr_as A B C / rngk_in LE H: the same in hypotheses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmFrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AFpZoneA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section FpkTacA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** fpA across fpk, the heap (at any footprint) taken from the arm's opened invariant *)
  Lemma fpA_fpk_mi : forall librep hp AI gs F R R' Rx d s m c LA LBL errv,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI gs F Rx d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) R R' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F R'.
  Proof.
    intros librep hp AI gs F R R' Rx d s m c LA LBL errv MI AOK FK FP.
    destruct MI as (_ & _ & _ & _ & _ & HP & _).
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F R R' Rx _ _ m AOK HP FK FP).
  Qed.

  (** the stack's shadow from its low end up is apart from the zone (AFpZoneA.stack_zapart's shadow twin) *)
  Lemma stack_sh_zapart : forall F lo n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) lo n.
  Proof.
    intros F lo n (S1 & S2 & _) H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hi.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.shadow_of_shad in H.
    enough (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad ATOP
            <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (ac_lo F)) by lia.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad. apply Z.add_le_mono_l.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.shr3_mono. lia.
  Qed.

  (** a range from k bytes below the arm's sp (k at most the arm's stack) lies in the stack: apart from the zone *)
  Lemma stack_sp_zapart : forall F k n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> ((0 <=? k) && (k <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A))%bool = true ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - k) n.
  Proof.
    intros F k n AOK K. apply andb_prop in K. destruct K as [K1 K2]. apply Z.leb_le in K1, K2.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.stack_zapart F _ n AOK).
    destruct AOK as (_ & _ & S3 & _). lia.
  Qed.

  (** the shadow of a pushed fake frame (push_fkA F (fake block c A n)): inside the fake region's shadow by
      AMalloc_iface.AI_zone, so apart from the zone (AFpZone.zapart_fake) *)
  Lemma fkp_sh_zapart : forall librep hp AI gs F c A n R d s m vc LA LBL errv lo k,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI gs
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.push_fkA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) A n)) R d s m vc LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of A <= lo -> lo + k <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A + n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) lo k.
  Proof.
    intros until k. intros MI H1 H2. destruct MI as (_ & _ & _ & _ & _ & HP & _).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & FKZ).
    edestruct FKZ as (Z1 & Z2 & _); [apply in_or_app; right; left; reflexivity|].
    cbn [ac_L push_fkA] in *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_fake;
      rewrite <- !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.shadow_of_shad in *.
    - enough (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F)) <= shadow_of A) by lia.
      unfold shadow_of. apply Z.add_le_mono_r. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.shr3_mono. lia.
    - enough (shadow_of (A + n) <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F) + 11571200))
        by lia.
      unfold shadow_of. apply Z.add_le_mono_r. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.shr3_mono. lia.
  Qed.

  (** a range inside a pushed fake frame (client memory in the fake region: AFpZoneA.fake_zapart) *)
  Lemma fkp_zapart : forall librep hp AI gs F c A n R d s m vc LA LBL errv lo k,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI gs
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.push_fkA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) A n)) R d s m vc LA LBL errv ->
    A <= lo -> lo + k <= A + n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) lo k.
  Proof.
    intros until k. intros MI H1 H2. destruct MI as (_ & _ & _ & _ & _ & HP & _).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & FKZ).
    edestruct FKZ as (Z1 & Z2 & _); [apply in_or_app; right; left; reflexivity|].
    cbn [ac_L push_fkA] in *.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fake_zapart AI _ _ _ _ _ lo k HP); lia.
  Qed.

  Lemma fkp_zapart_c : forall librep hp AI gs F c A n R d s m vc lo k,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc librep hp AI gs
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.push_fkA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) A n)) R d s m vc ->
    A <= lo -> lo + k <= A + n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) lo k.
  Proof.
    intros until k. intros MC H1 H2.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff _ _ _ _ _ _ _ _ _ _) MC)
      as (LA & LBL & errv & MO).
    exact (fkp_zapart _ _ _ _ F c A n R d s m vc LA LBL errv lo k MO H1 H2).
  Qed.

  (** the same from the closed invariant MemInvAc *)
  Lemma fkp_sh_zapart_c : forall librep hp AI gs F c A n R d s m vc lo k,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc librep hp AI gs
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.push_fkA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) A n)) R d s m vc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of A <= lo -> lo + k <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A + n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) lo k.
  Proof.
    intros until k. intros MC H1 H2.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff _ _ _ _ _ _ _ _ _ _) MC)
      as (LA & LBL & errv & MO).
    exact (fkp_sh_zapart _ _ _ _ F c A n R d s m vc LA LBL errv lo k MO H1 H2).
  Qed.

  Lemma heap_of_mc : forall librep hp AI gs F Rx d s m c,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc librep hp AI gs F Rx d s m c ->
    exists st LB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) Rx st (LB ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) m.
  Proof.
    intros until c. intros MC.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff _ _ _ _ _ _ _ _ _ _) MC)
      as (LA & LBL & errv & (_ & _ & _ & _ & _ & HP & _)).
    eexists; eexists; exact HP.
  Qed.

  (** a heap block of the arm's list, and its shadow, in the footprint the invariant is at (AMalloc_iface.AI_block):
      the way a heap block's shadow comes back after a free (       's recipe) *)
  Lemma blk_rng_mi : forall librep hp AI gs F R d s m c LA LBL errv
      (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI gs F R d s m c LA LBL errv ->
    In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b))
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b + 7)).
  Proof.
    intros until b. intros MI Hb. destruct MI as (_ & _ & _ & _ & _ & HP & _).
    destruct b as [[p A] n].
    assert (IN : In (to_ablock (p, A, n)) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F))
      by (apply in_or_app; left; apply in_map; exact Hb).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN)
      as (_ & _ & R1 & R2 & _).
    split; [exact R1| exact R2].
  Qed.

  (** the heap out of an arm invariant, for the closers below *)
  Lemma heap_of_mi : forall librep hp AI gs F Rx d s m c LA LBL errv,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI gs F Rx d s m c LA LBL errv ->
    exists st LB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) Rx st (LB ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) m.
  Proof. intros until errv. intros (_ & _ & _ & _ & _ & HP & _). eexists; eexists; exact HP. Qed.
End FpkTacA.

(** a zone side, by the SHAPE of its range only (no conversion and no computation on open terms, and no lia: the arm
    walks carry ~400 hypotheses and large local definitions, where vm_compute and a full-context lia ran past 400 s and
    15-18 GB, builds r10c / r10i):
    - closed numbers (the image or its shadow): computed;
    - from the stack's low end, or its shadow's: AFpZoneA.stack_zapart / stack_sh_zapart;
    - V, ac_fr and their shadows: AFpZoneA.V_zapart, the heap from a hypothesis or an arm invariant.
    Any other range is closed at its site (or carried as a whole-range hypothesis first: rngk_sub). *)
Ltac fpk_site :=
  first [ eassumption
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_okA_site; eassumption
        (* a pushed class-3 frame (push_fkA F (FKBa 3 F')): actx_site_pushA from actx_okA F and ablk F' (F' + 512) *)
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_site_pushA;
          [ eassumption
          | change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 3) with 512; eassumption ] ].

Ltac zclosed t :=
  lazymatch t with
  | Zpos _ => idtac
  | Z0 => idtac
  | Zneg _ => idtac
  | Z.add ?a ?b => zclosed a; zclosed b
  | Z.sub ?a ?b => zclosed a; zclosed b
  | Z.mul ?a ?b => zclosed a; zclosed b
  | Z.shiftr ?a ?b => zclosed a; zclosed b
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of ?a => zclosed a
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad ?a => zclosed a
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI => idtac
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB => idtac
  | _ => is_const t   (* a named numeric constant (e.g. Ck6aStmtF.IMGSH6A_RLO) *)
  end.

Ltac zapk_V F HA k :=
  let V1 := fresh "VZ" in let V2 := fresh "VZ" in let V3 := fresh "VZ" in let V4 := fresh "VZ" in
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.V_zapart _ F _ _ _ _ ltac:(fpk_site) HA)
    as (V1 & V2 & V3 & V4);
  lazymatch k with 1 => exact V1 | 2 => exact V2 | 3 => exact V3 | 4 => exact V4 end.

(* any context G whose heap is at hand: F itself, or a pushed context of F (push_fkA keeps ac_L, ac_fr and V_A,
   so V_zapart at G closes F's goal by conversion) *)
Ltac zapk_heapV F k :=
  first [ match goal with HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L ?G) _ _ (_ ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk ?G) _ |- _ =>
            zapk_V G HA k end
        | match goal with MI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo _ _ _ _ ?G _ _ _ _ _ _ _ _ |- _ =>
            let st := fresh "st" in let LB := fresh "LB" in let HA := fresh "HA" in
            destruct (heap_of_mi _ _ _ _ _ _ _ _ _ _ _ _ _ MI) as (st & LB & HA); zapk_V G HA k end
        | match goal with MC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc _ _ _ _ ?G _ _ _ _ _ |- _ =>
            let st := fresh "st" in let LB := fresh "LB" in let HA := fresh "HA" in
            destruct (heap_of_mc _ _ _ _ _ _ _ _ _ _ MC) as (st & LB & HA); zapk_V G HA k end ].

(** linear side goals in a context cleared of every Prop hypothesis: a lia that cannot see the ~400 hypotheses *)
Ltac clear_props :=
  repeat match goal with H : ?T |- _ => lazymatch type of T with Prop => clear H end end.

(** client memory: a hypothesis ablk a b around the range (AFpZone.zapart_ablk) *)
Ltac zapk_ablk :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart _ ?lo ?n =>
      match goal with B : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk ?a ?b |- _ =>
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_ablk;
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_sub a b lo (lo + n) B); clear_props; lia
      end
  end.

(** the shadow of a pushed fake frame at A (fkp_sh_zapart, the frame from a MemInvAo of the pushed context) *)
(* closed powers (fk_fsize c = 2 ^ (6 + c)) computed, so lia sees numbers *)
Ltac zpow_closed :=
  repeat match goal with |- context [2 ^ ?e] => zclosed e; let v := eval vm_compute in (2 ^ e) in change (2 ^ e) with v end.

Ltac zapk_fksh_side :=
  clear_props;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in *; zpow_closed;
  rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.

(* the invariant's context may be a set-variable (F2 := push_fkA F (FKBa 3 F')): eapply unfolds it *)
Ltac zapk_fksh A :=
  first [ match goal with MI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
            eapply (fkp_sh_zapart _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _ _ MI); zapk_fksh_side end
        | match goal with MC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc _ _ _ _ _ _ _ _ _ _ |- _ =>
            eapply (fkp_sh_zapart_c _ _ _ _ _ _ A _ _ _ _ _ _ _ _ MC); zapk_fksh_side end ].

(* a client range inside a pushed fake frame at A *)
Ltac zapk_fk A :=
  first [ match goal with MI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
            eapply (fkp_zapart _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _ _ MI); zapk_fksh_side end
        | match goal with MC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc _ _ _ _ _ _ _ _ _ _ |- _ =>
            eapply (fkp_zapart_c _ _ _ _ _ _ A _ _ _ _ _ _ _ _ MC); zapk_fksh_side end ].

Ltac zapk :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart ?L ?lo ?n =>
      tryif has_evar (lo, n) then fail 0 "zapk: the range is not known yet (carry the range hypothesis first: rngk_sub)"
      else
      first [ (zclosed lo; zclosed n;
               first [ (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img; vm_compute; discriminate)
                     | (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_low; vm_compute; discriminate) ])
            | lazymatch lo with
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo ?F =>
                  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.stack_zapart F lo n);
                  [fpk_site| apply Z.le_refl]
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo ?F) => apply (stack_sh_zapart F lo n); [fpk_site| apply Z.le_refl]
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp ?F - ?k => zclosed k; apply (stack_sp_zapart F k n); [fpk_site| reflexivity]
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp ?F + ?k => zclosed k; apply (stack_sp_zapart F (- k) n); [fpk_site| reflexivity]
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A ?F => zapk_heapV F 1
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A ?F) => zapk_heapV F 2
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fr ?F => zapk_heapV F 3
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fr ?F) => zapk_heapV F 4
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of ?A => zapk_fksh A
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of ?A + _ => zapk_fksh A
              | Z.shiftr ?A 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB => zapk_fksh A
              | Z.shiftr ?A 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + _ => zapk_fksh A
              | ?A + _ => first [ zapk_ablk | zapk_fk A ]
              | ?A => first [ zapk_ablk | zapk_fk A ]
              end
            | idtac "ZAPK-OPEN:" lo n; fail 1 ]
  end.

Ltac fptr :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le _ _ =>
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_trans
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans
  end.

Ltac fprf :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le _ _ =>
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl
  end.

Ltac rngk LE :=
  lazymatch type of LE with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le _ _ =>
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE|]
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| | zapk]
  end.

(** a range goal from the range hypothesis X across LE; X is used before the zone side, so a goal whose range is
    still an evar takes X's *)
Ltac rngkx LE X :=
  lazymatch type of LE with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le _ _ =>
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact X]
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact X| zapk]
  end.

(** the same in hypotheses: a composed relation named C; a range hypothesis H carried across LE in place *)
Ltac fptr_as A B C :=
  lazymatch type of A with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le _ _ =>
      lazymatch type of B with
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le _ _ =>
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_trans _ _ _ A B) as C
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ A B) as C
      end
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      lazymatch type of B with
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le _ _ =>
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_r _ _ _ _ A B) as C
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ A B) as C
      end
  end.

Ltac rngk_in LE H :=
  lazymatch type of LE with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le _ _ =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE) in H
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk ?L _ ?R' =>
      lazymatch type of H with
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ ?lo ?n =>
          let H' := fresh H in
          assert (H' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' lo n)
            by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact H| zapk]);
          clear H; rename H' into H
      end
  end.

(** a sub-range of a range hypothesis X across LE: X is carried first (its own range, so zapk sees no evar), then
    ExecF.rng_sub leaves its two bounds *)
Ltac rngk_sub LE X :=
  let Y := fresh "RKX" in
  pose proof X as Y; rngk_in LE Y; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact Y| |].

Ltac fpAk LE :=
  lazymatch type of LE with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le _ _ =>
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.fpA_mono; [exact LE|]
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk _ _ _ =>
      first [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk; [fpk_site| eassumption| exact LE|]
            | eapply fpA_fpk_mi; [eassumption| fpk_site| exact LE|]
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc; [fpk_site| eassumption| exact LE|]
            (* the invariant is a pushed context's (F2 := push_fkA F ..), whose fpA is F's *)
            | match goal with MI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo _ _ _ _ ?F2 _ _ _ _ _ _ _ _
                              |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA _ ?R' =>
                change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F2 R'); eapply fpA_fpk_mi; [exact MI| fpk_site| exact LE|]
              end ]
  end.
