(** * DU/Zc/ZcU2LiftU: uncompress2's model loop, one inflate call at a time (unit-d, ZC_U). Machine-free.

    uncompress2's loop is part of ONE zliftD (ZcStmtDU.uncompress2_stmtU's model). Each pass calls inflate, whose
    contract (ZiStmtHkU.inflate_stmtU_h) is its own zliftD, because the call may allocate the window. [u2_iter] splits
    the loop's zliftD at one pass's inflate call with ZcLift.zliftD_seq; the three runs zliftD_seq needs come from the
    uniform runs of ZcU2LogU (the result does not depend on the log). [zliftD_post_run] adds to a zliftD's post the
    run's result and tick, which an inflate post does not state. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader
     InflateHead HarnessFacts.
Import -(notations) ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader InflateHead HarnessFacts.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress.   (* sbind_run, gh, tk: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcLift. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LogU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** ** The pass spelled out: the refills, the call, the update (InflateHead.uncompress2_hbody) *)
Definition u2_ao (x : u2st) : Z :=
  if u2_avail_out x =? 0 then (if U2_MAX <? u2_left x then U2_MAX else wrap32 (u2_left x)) else u2_avail_out x.
Definition u2_lf (x : u2st) : Z := if u2_avail_out x =? 0 then wrap64 (u2_left x - u2_ao x) else u2_left x.
Definition u2_ai (x : u2st) : Z :=
  if u2_avail_in x =? 0 then (if U2_MAX <? u2_len x then U2_MAX else wrap32 (u2_len x)) else u2_avail_in x.
Definition u2_ln (x : u2st) : Z := if u2_avail_in x =? 0 then wrap64 (u2_len x - u2_ai x) else u2_len x.
Definition u2_zc (source : list Z) (x : u2st) : ZCall :=
  mkZCall (zfirstn (u2_ai x) (zskipn (u2_in_pos x) source)) (u2_ao x) (u2_z x).
(** the state after the pass, from the call's result *)
Definition u2_next (x : u2st) (r : inflate_state * ZRet) : u2st :=
  mkU2 (fst r) (zr_strm (snd r)) (u2_ln x) (u2_lf x) (u2_in_pos x + zr_consumed (snd r))
       (wrap32 (u2_ai x - zr_consumed (snd r))) (wrap32 (u2_ao x - zlength (zr_output (snd r))))
       (List.rev_append (zr_output (snd r)) (u2_out_rev x)) (zr_rc (snd r)).

Lemma u2_hbody_run : forall (hk : zhooks zghost) source x g0 a1 g1,
  InflateHead.inflate_hm ivar_16 hk (u2_s x) (u2_zc source x) Z_NO_FLUSH gz_header_zero g0 = Prog.MRet (a1, g1) ->
  uncompress2_hbody ivar_16 hk source x g0 = Prog.MRet (u2_next x (fst a1), g1).
Proof.
  intros hk source x g0 a1 g1 E.
  assert (E0 : inflate_h0 ivar_16 hk (u2_s x) (u2_zc source x) Z_NO_FLUSH g0 = Prog.MRet (fst a1, g1))
    by (unfold inflate_h0; rewrite (ZLogFacts.sbind_run _ _ _ _ _ E); reflexivity).
  unfold uncompress2_hbody. unfold u2_zc, u2_ao, u2_ai in E0. unfold u2_next, u2_lf, u2_ln, u2_ao, u2_ai.
  destruct (u2_avail_out x =? 0); destruct (u2_avail_in x =? 0); cbv beta iota zeta in E0 |- *;
    rewrite (ZLogFacts.sbind_run _ _ _ _ _ E0); destruct a1 as [[s zr] hd]; reflexivity.
Qed.

(** a bind's first part run to its result *)
Lemma sbind_run2 : forall {A B C} (m : SM zghost A) (f : A -> SM zghost B) (k : B -> SM zghost C) (g : zghost) a g1,
  m g = Prog.MRet (a, g1) -> sbind (sbind m f) k g = sbind (f a) k g1.
Proof. intros A B C m f k g a g1 Hm. unfold sbind. rewrite Hm. reflexivity. Qed.

(** ** zliftD: a pointwise-equal model; the run's result and tick in the post *)
Section Seam.
  Context {St ptr TT HH : Type} (segs : list Segment).
  #[local] Abbreviation DSX := (dstate ptr TT HH).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.

  Lemma zliftD_ext : forall {A} req garb (m m' : zhooks zghost -> SM zghost A) (d : DSX) s Q ms,
    (forall g, m (hooksD req garb) g = m' (hooksD req garb) g) ->
    implM segs (zliftD dmalloc dfree req garb m' d) s Q ms -> implM segs (zliftD dmalloc dfree req garb m d) s Q ms.
  Proof.
    intros A req garb m m' d s Q ms E H. unfold zliftD in *.
    apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in H |- *. rewrite E. exact H.
  Qed.

  Lemma zliftD_post_run : forall {A} req garb (m : zhooks zghost -> SM zghost A) (d : DSX) a g s Q ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    implM segs (zliftD dmalloc dfree req garb m d) s Q ms ->
    implM segs (zliftD dmalloc dfree req garb m d) s
      (fun r s' ms' => Q r s' ms' /\ fst r = a /\ d_alloc_n (snd r) = zg_tick g /\ d_sched32 (snd r) = d_sched32 d
                       /\ d_cfg (snd r) = d_cfg d) ms.
  Proof.
    intros A req garb m d a g s Q ms E H.
    apply (proj1 (ZcLift.zliftD_unfold segs dmalloc dfree req garb m d a g s Q ms E)) in H.
    apply (proj2 (ZcLift.zliftD_unfold segs dmalloc dfree req garb m d a g s _ ms E)).
    eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact H|].
    intros u D' s' ms' (S1 & S2 & S3) H'.
    apply ZcLift.implMD_modify_r in H'. apply ZcLift.implMD_modify_l.
    assert (H2 : evt segs (Q (a, sd_alloc_n D' (zg_tick g)) s') ms') by exact H'.
    unfold retD. apply implM_ret. eapply evt_mono; [exact H2|]. intros ms1 HQ.
    split; [exact HQ|]. cbn [fst snd]. destruct D'; cbn in *. split; [reflexivity|]. split; [reflexivity|]. split; assumption.
  Qed.

  (** ** One pass of uncompress2's loop under the loop's zliftD. [REST] is what the model does after the loop; its runs
      are uniform. The pass's inflate call is [u2_m1]; after it, [u2_m2] is another trip or [REST] *)
  Variable B : Type.
  Variable REST : zhooks zghost -> u2st -> SM zghost B.
  Hypothesis RU : forall t sc cf x i, ZcU2LogU.unif t sc cf (REST (hooksD req_zc G0) x) i.

  Definition u2_m (source : list Z) (n : Z) (x : u2st) : zhooks zghost -> SM zghost B :=
    fun hk => sbind (uncompress2_hloop ivar_16 hk source n x) (REST hk).
  Definition u2_m1 (source : list Z) (x : u2st) : zhooks zghost -> SM zghost ((inflate_state * ZRet) * gz_header) :=
    fun hk => InflateHead.inflate_hm ivar_16 hk (u2_s x) (u2_zc source x) Z_NO_FLUSH gz_header_zero.
  Definition u2_m2 (source : list Z) (n : Z) (x : u2st) (a1 : (inflate_state * ZRet) * gz_header) :
      zhooks zghost -> SM zghost B :=
    fun hk => sbind (if u2_err (u2_next x (fst a1)) =? Z_OK then uncompress2_hloop ivar_16 hk source (n - 1) (u2_next x (fst a1))
                     else sret (u2_next x (fst a1))) (REST hk).

  Theorem u2_iter : forall source n x (d : DSX) s Q1 Q ms, 0 < n ->
    implM segs (zliftD dmalloc dfree req_zc G0 (u2_m1 source x) d) s Q1 ms ->
    (forall a1 g1 d1 s1 ms1,
       u2_m1 source x (hooksD req_zc G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a1, g1) ->
       Q1 (a1, d1) s1 ms1 -> d_alloc_n d1 = zg_tick g1 -> d_sched32 d1 = d_sched32 d -> d_cfg d1 = d_cfg d ->
       implM segs (zliftD dmalloc dfree req_zc G0 (u2_m2 source n x a1) d1) s1 Q ms1) ->
    implM segs (zliftD dmalloc dfree req_zc G0 (u2_m source n x) d) s Q ms.
  Proof.
    intros source n x d s Q1 Q ms Hn H1 K.
    set (t := d_alloc_n d) in *. set (sc := d_sched32 d) in *. set (cf := d_cfg d) in *.
    destruct (ZcU2LogU.inflate_hm_unif t sc cf (u2_s x) (u2_zc source x) Z_NO_FLUSH gz_header_zero 0) as (a1 & i1 & D1 & E1L).
    pose proof (E1L []) as E1. rewrite app_nil_r in E1.
    assert (U2 : ZcU2LogU.unif t sc cf (u2_m2 source n x a1 (hooksD req_zc G0)) i1).
    { unfold u2_m2. apply ZcU2LogU.unif_sbind; [| intros b j; apply RU].
      destruct (u2_err (u2_next x (fst a1)) =? Z_OK);
        [apply (ZcU2LogU.hloop_unif t sc cf (Z.to_nat (n - 1))); reflexivity| apply ZcU2LogU.unif_sret]. }
    destruct U2 as (a2 & i2 & D2 & E2L).
    assert (EB : sbind (uncompress2_hbody ivar_16 (hooksD req_zc G0) source x)
                   (fun x' => sret (u2_err x' =? Z_OK, x')) (ZLogCompress.gh t sc cf 0 [])
                 = Prog.MRet ((u2_err (u2_next x (fst a1)) =? Z_OK, u2_next x (fst a1)), ZLogCompress.gh t sc cf i1 D1)).
    { rewrite (ZLogFacts.sbind_run _ _ _ _ _ (u2_hbody_run _ source x _ a1 _ E1)). reflexivity. }
    assert (EM : u2_m source n x (hooksD req_zc G0) (ZLogCompress.gh t sc cf 0 [])
                 = u2_m2 source n x a1 (hooksD req_zc G0) (ZLogCompress.gh t sc cf i1 D1)).
    { unfold u2_m, uncompress2_hloop at 1. rewrite sloopZ_step by exact Hn. cbv beta.
      rewrite (sbind_run2 _ _ _ _ _ _ EB). reflexivity. }
    assert (E : u2_m source n x (hooksD req_zc G0) (mkG t sc cf [])
                = Prog.MRet (a2, mkG (ZLogCompress.tk t i2) sc cf (D2 ++ D1))).
    { change (mkG t sc cf []) with (ZLogCompress.gh t sc cf 0 []). rewrite EM. exact (E2L D1). }
    assert (E2 : u2_m2 source n x a1 (hooksD req_zc G0) (mkG (zg_tick (ZLogCompress.gh t sc cf i1 D1)) sc cf [])
                 = Prog.MRet (a2, mkG (ZLogCompress.tk t i2) sc cf D2)).
    { pose proof (E2L []) as X. rewrite app_nil_r in X. exact X. }
    pose proof (zliftD_post_run req_zc G0 (u2_m1 source x) d a1 (ZLogCompress.gh t sc cf i1 D1) s Q1 ms E1 H1) as H1'.
    apply (ZcLift.zliftD_seq segs dmalloc dfree req_zc G0 (u2_m1 source x) (u2_m2 source n x) (u2_m source n x) d
             a1 (ZLogCompress.gh t sc cf i1 D1) a2 (ZLogCompress.tk t i2) D2 s _ Q ms E1 E E2 H1').
    intros d1 s1 ms1 (HQ & _ & Et & Es & Ec). cbn [fst snd] in Et, Es, Ec.
    exact (K a1 (ZLogCompress.gh t sc cf i1 D1) d1 s1 ms1 E1 HQ Et Es Ec).
  Qed.
End Seam.
