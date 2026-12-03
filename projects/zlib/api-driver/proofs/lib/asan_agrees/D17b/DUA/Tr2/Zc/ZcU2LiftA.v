(* unit-d            (ZC on ASan, W5): one pass of uncompress2's loop under the loop's zliftD over the ASan allocator,
   the twin of                's Seam (u2_iter) at implMDA: the pass's inflate call (ZcU2LiftU.u2_m1) as its own zliftD,
   then the rest (u2_m2) from the D-state it leaves, with the call's ghost tick, schedule and configuration in the
   continuation (zliftD_post_runA, from ZLiftSplitA's replay laws as ZcLiftA.zliftD_seqA). The model terms are
   ZcU2LiftU's own (machine-free). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate Uncompr GzHeader InflateHead HarnessFacts.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ZLiftSplitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcLiftA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2LogU ZcU2LiftU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad DslPrimD ZHooksD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
Module ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZLiftSplitA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.

Section CarryU2.
  Context {rc : runConstT}.
  Variable dmalloc : Z -> Monad.M PStateA (option aptrA).
  Variable dfree : aptrA -> Monad.M PStateA unit.

  (** zliftD of a run that returns: the post also holds the run's result and its D-state's counter, schedule and
      configuration (U's ZcU2LiftU.zliftD_post_run) *)
  Lemma zliftD_post_runA : forall {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DS) a g RNG s Q ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    implMDA RNG (zliftD dmalloc dfree req garb m d) s Q ms ->
    implMDA RNG (zliftD dmalloc dfree req garb m d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ fst r = a /\ d_alloc_n (snd r) = zg_tick g
                            /\ d_sched32 (snd r) = d_sched32 d /\ d_cfg (snd r) = d_cfg d) ms.
  Proof.
    intros A req garb m d a g RNG s Q ms E H.
    apply (proj1 (ZS.zliftD_runA dmalloc dfree req garb m d a g RNG s Q ms E)) in H.
    apply (proj2 (ZS.zliftD_runA dmalloc dfree req garb m d a g RNG s _ ms E)).
    apply ZS.implMDA_bindD_invA in H. apply (ZS.replayD_keepsA dmalloc dfree) in H.
    eapply ZS.implMDA_bindD_fwdA; [exact H|]. cbv beta.
    intros [] D' s' RNG' ms' ((ES1 & EC1 & EN1) & H'). cbn [snd fst] in ES1, EC1, EN1, H'.
    change (implMDA RNG' (retD a (sd_alloc_n D' (zg_tick g))) s' Q ms') in H'.
    change (evtF psegs RNG' (Q (a, sd_alloc_n D' (zg_tick g)) s' RNG') ms') in H'.
    change (implMDA RNG' (retD a (sd_alloc_n D' (zg_tick g))) s'
              (fun r s'0 RNG'0 ms'0 => Q r s'0 RNG'0 ms'0 /\ fst r = a /\ d_alloc_n (snd r) = zg_tick g
                                      /\ d_sched32 (snd r) = d_sched32 d /\ d_cfg (snd r) = d_cfg d) ms').
    apply (IK.implMDA_ret RNG' (a, sd_alloc_n D' (zg_tick g)) s'). eapply evtF_mono; [exact H'|].
    intros ms1 HQ. split; [exact HQ|]. cbn [fst snd]. destruct D'; cbn in ES1, EC1 |- *.
    split; [reflexivity|]. split; [reflexivity|]. split; assumption.
  Qed.

  (** ** One pass under the loop's zliftD (U's ZcU2LiftU.u2_iter) *)
  Variable B : Type.
  Variable REST : zhooks zghost -> u2st -> SM zghost B.
  Hypothesis RU : forall t sc cf x i, ZcU2LogU.unif t sc cf (REST (hooksD req_zc G0) x) i.

  Theorem u2_iterA : forall source n x (d : DS) RNG s Q1 Q ms, 0 < n ->
    implMDA RNG (zliftD dmalloc dfree req_zc G0 (ZcU2LiftU.u2_m1 source x) d) s Q1 ms ->
    (forall a1 g1 d1 s1 RNG1 ms1,
       ZcU2LiftU.u2_m1 source x (hooksD req_zc G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a1, g1) ->
       Q1 (a1, d1) s1 RNG1 ms1 -> d_alloc_n d1 = zg_tick g1 -> d_sched32 d1 = d_sched32 d -> d_cfg d1 = d_cfg d ->
       implMDA RNG1 (zliftD dmalloc dfree req_zc G0 (ZcU2LiftU.u2_m2 B REST source n x a1) d1) s1 Q ms1) ->
    implMDA RNG (zliftD dmalloc dfree req_zc G0 (ZcU2LiftU.u2_m B REST source n x) d) s Q ms.
  Proof.
    intros source n x d RNG s Q1 Q ms Hn H1 K.
    set (t := d_alloc_n d) in *. set (sc := d_sched32 d) in *. set (cf := d_cfg d) in *.
    destruct (ZcU2LogU.inflate_hm_unif t sc cf (u2_s x) (ZcU2LiftU.u2_zc source x) Z_NO_FLUSH gz_header_zero 0)
      as (a1 & i1 & D1 & E1L).
    pose proof (E1L []) as E1. rewrite app_nil_r in E1.
    assert (U2 : ZcU2LogU.unif t sc cf (ZcU2LiftU.u2_m2 B REST source n x a1 (hooksD req_zc G0)) i1).
    { unfold ZcU2LiftU.u2_m2. apply ZcU2LogU.unif_sbind; [| intros b j; apply RU].
      destruct (u2_err (ZcU2LiftU.u2_next x (fst a1)) =? Z_OK);
        [apply (ZcU2LogU.hloop_unif t sc cf (Z.to_nat (n - 1))); reflexivity| apply ZcU2LogU.unif_sret]. }
    destruct U2 as (a2 & i2 & D2 & E2L).
    assert (EB : sbind (uncompress2_hbody ivar_16 (hooksD req_zc G0) source x)
                   (fun x' => sret (u2_err x' =? Z_OK, x')) (ZLogCompress.gh t sc cf 0 [])
                 = Prog.MRet ((u2_err (ZcU2LiftU.u2_next x (fst a1)) =? Z_OK, ZcU2LiftU.u2_next x (fst a1)),
                              ZLogCompress.gh t sc cf i1 D1)).
    { rewrite (ZLogFacts.sbind_run _ _ _ _ _ (ZcU2LiftU.u2_hbody_run _ source x _ a1 _ E1)). reflexivity. }
    assert (EM : ZcU2LiftU.u2_m B REST source n x (hooksD req_zc G0) (ZLogCompress.gh t sc cf 0 [])
                 = ZcU2LiftU.u2_m2 B REST source n x a1 (hooksD req_zc G0) (ZLogCompress.gh t sc cf i1 D1)).
    { unfold ZcU2LiftU.u2_m, uncompress2_hloop at 1. rewrite sloopZ_step by exact Hn. cbv beta.
      rewrite (ZcU2LiftU.sbind_run2 _ _ _ _ _ _ EB). reflexivity. }
    assert (E : ZcU2LiftU.u2_m B REST source n x (hooksD req_zc G0) (mkG t sc cf [])
                = Prog.MRet (a2, mkG (ZLogCompress.tk t i2) sc cf (D2 ++ D1))).
    { change (mkG t sc cf []) with (ZLogCompress.gh t sc cf 0 []). rewrite EM. exact (E2L D1). }
    assert (E2 : ZcU2LiftU.u2_m2 B REST source n x a1 (hooksD req_zc G0)
                   (mkG (zg_tick (ZLogCompress.gh t sc cf i1 D1)) sc cf [])
                 = Prog.MRet (a2, mkG (ZLogCompress.tk t i2) sc cf D2)).
    { pose proof (E2L []) as X. rewrite app_nil_r in X. exact X. }
    pose proof (zliftD_post_runA req_zc G0 (ZcU2LiftU.u2_m1 source x) d a1 (ZLogCompress.gh t sc cf i1 D1) RNG s Q1 ms
                  E1 H1) as H1'.
    apply (ZcLiftA.zliftD_seqA dmalloc dfree req_zc G0 (ZcU2LiftU.u2_m1 source x) (ZcU2LiftU.u2_m2 B REST source n x)
             (ZcU2LiftU.u2_m B REST source n x) d a1 (ZLogCompress.gh t sc cf i1 D1) a2 (ZLogCompress.tk t i2) D2 RNG s _ Q ms
             E1 E E2 H1').
    intros d1 s1 RNG1 ms1 (HQ & _ & Et & Es & Ec). cbn [fst snd] in Et, Es, Ec.
    exact (K a1 (ZLogCompress.gh t sc cf i1 D1) d1 s1 RNG1 ms1 E1 HQ Et Es Ec).
  Qed.
End CarryU2.
