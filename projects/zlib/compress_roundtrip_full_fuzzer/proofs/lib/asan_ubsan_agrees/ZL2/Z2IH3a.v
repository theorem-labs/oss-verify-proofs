(** * ZL2.Z2IH3a — IH3 context (i), first call (pc-inflate,           , DRAFT r0). At ZL2/Z2Inst.zo2, after a session
    with unread input left and no Z_STREAM_END yet, the next call with no new input at a flush other than Z_BLOCK /
    Z_TREES moves (takes a byte, gives a byte, or ends). From ZL2/Z2LeaveZ.zstep_moves (the leave reasons, gd/ovl/ih3)
    on the zero-junk twin (Z2IHC.reach_rj, Z2Junk.zstep_rj), and IH2 for the codes. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require IRepS IJunkRS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.J1Frame asan_ubsan_agrees.ZL2.I3Init asan_ubsan_agrees.ZL2.I4bRun plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface plain_halts.ZL2.RtGlueJ1 plain_halts.ZL2.RtGlueIrun
  asan_ubsan_agrees.ZL2.Z2Inst asan_ubsan_agrees.ZL2.Z2Glue asan_ubsan_agrees.ZL2.Z2Junk asan_ubsan_agrees.ZL2.Z2IHC asan_ubsan_agrees.ZL2.Z2LeaveZ.
Import ListNotations.
Local Open Scope Z_scope.

Lemma ifeed_snoc : forall zo s0 ops o, ifeed_ok zo s0 ops -> io_extra o = [] -> ifeed_ok zo s0 (ops ++ [o]).
Proof.
  intros zo s0 ops o [F G] Ho. split.
  - apply Forall_app. split; [exact F|]. constructor; [|constructor]. cbv beta. rewrite Ho. vm_compute.
    intros X; discriminate X.
  - intros ops1 o' ops2 E Hne. destruct ops2 as [|x ops2'] eqn:E2.
    + apply app_inj_tail in E. destruct E as [_ E]. subst o'. exfalso. exact (Hne Ho).
    + destruct (exists_last (l := x :: ops2') ltac:(discriminate)) as (ops3 & y & E3). rewrite E3 in E.
      replace (ops1 ++ o' :: ops3 ++ [y]) with ((ops1 ++ o' :: ops3) ++ [y]) in E
        by (rewrite <- app_assoc; reflexivity).
      apply app_inj_tail in E. destruct E as [E _]. exact (G ops1 o' ops3 E Hne).
Qed.

Section S.
Context {ptr : Type}.
Variables (p : ptr) (junk : list Z) (grant : ptr * list Z) (ie : istate ptr -> Z).
Variable cu : list Z -> Z -> Z * list Z * Z.

Lemma call_moves : forall iwb s inb ao fl rc s1 used outb,
  iwb_ok iwb -> ireach (zo2 p junk grant ie cu) (iW junk p iwb) s -> inb <> [] -> 1 <= ao ->
  i_call (zo2 p junk grant ie cu) s inb ao fl = (rc, s1, used, outb) ->
  (rc = RZ_OK \/ rc = RZ_BUF_ERROR) -> fl <> RZ_BLOCK -> fl <> RZ_TREES ->
  obs_moved (rc, used, rlen outb) = true.
Proof.
  intros iwb s inb ao fl rc s1 used outb Hk Hr Hne Hao Hc Hrc HB HT.
  destruct (reach_rj p junk grant ie cu iwb Hk s Hr) as [t HJ].
  destruct (zo2_call_step p junk grant ie cu s inb ao fl rc s1 used outb Hc) as [m E].
  destruct grant as [pw jw].
  pose proof (zstep_rj t s inb ao (Some (pw, jw)) fl HJ) as R. rewrite E in R.
  destruct (zstep ivar_ref t inb ao (Some (pw, jw)) fl) as [[[[j1 v1] q1] d1] n1] eqn:E1.
  unfold RQ, zq_st, zq_obs in R. cbn [fst snd] in R. destruct R as [_ Eo].
  injection Eo as Ev Eq Ed. subst v1 q1 d1.
  pose proof HJ as (SM & _ & _ & ZS & _).
  assert (Hrc' : rc = Z_OK \/ rc = Z_BUF_ERROR) by exact Hrc.
  destruct (zstep_moves t inb ao pw jw fl j1 used outb rc n1 SM ZS E1 Hrc' HB HT) as [U|O].
  - unfold obs_moved. assert (L : 0 < zlength inb) by (destruct inb; [contradiction | cbn; unfold zlength; cbn; lia]).
    rewrite U. destruct (zlength inb =? 0) eqn:Z0; [apply Z.eqb_eq in Z0; lia | reflexivity].
  - unfold obs_moved. replace (rlen outb) with ao by (unfold rlen; unfold zlength in O; lia).
    destruct (ao =? 0) eqn:Z0; [apply Z.eqb_eq in Z0; lia|]. rewrite orb_true_r. reflexivity.
Qed.

Theorem ih3_first_moves : IH2 (zo2 p junk grant ie cu) ->
  forall f w enc X iwb s0 ops s u obs outs o more s' u' obs' outs',
    J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init (zo2 p junk grant ie cu) iwb = (RZ_OK, s0) ->
    Forall harness_iop ops -> (exists rest, ifed ops ++ rest = enc) ->
    irun (zo2 p junk grant ie cu) s0 [] ops = (s, u, obs, outs) -> u <> [] ->
    io_extra o = [] -> harness_iop o -> io_fl o <> RZ_BLOCK -> io_fl o <> RZ_TREES ->
    irun (zo2 p junk grant ie cu) s u (o :: more) = (s', u', obs', outs') ->
    ifeed_ok (zo2 p junk grant ie cu) s0 ops ->
    existsb obs_moved obs' = true.
Proof.
  intros H2 f w enc X iwb s0 ops s u obs outs o more s' u' obs' outs' HF Hrt Hi Hops Hfed Hrun Hu Hx Ho HB HT Hm Hfd.
  cbn [irun] in Hm.
  destruct (i_call (zo2 p junk grant ie cu) s (u ++ io_extra o) (io_ao o) (io_fl o)) as [[[rc s1] used] outb] eqn:Ec.
  destruct (irun (zo2 p junk grant ie cu) s1 (skipn (Z.to_nat used) (u ++ io_extra o)) more) as [[[s2 u2] obs2] outs2].
  injection Hm as <- <- <- <-. cbn [existsb].
  pose proof (irun_snoc _ ops o s0 [] s u obs outs rc s1 used outb Hrun Ec) as Hs.
  assert (Hops' : Forall harness_iop (ops ++ [o])) by (apply Forall_app; split; [exact Hops | constructor; [exact Ho | constructor]]).
  assert (Hfed' : exists rest, ifed (ops ++ [o]) ++ rest = enc).
  { destruct Hfed as [rest Hr]. exists rest. unfold ifed in *. rewrite map_app, concat_app. cbn. rewrite Hx. cbn.
    rewrite app_nil_r. exact Hr. }
  destruct (H2 f w enc X iwb s0 (ops ++ [o]) _ _ _ _ HF Hrt Hi Hops' Hfed' Hs (ifeed_snoc _ s0 ops o Hfd Hx))
    as [Hc _].
  rewrite map_app in Hc. apply Forall_app in Hc. destruct Hc as [_ Hc]. inversion Hc as [|c0 l0 Hc0 _]; subst.
  cbn [obs_code] in Hc0.
  destruct Hc0 as [Ek|[Eb|Ee]].
  - pose proof (j1_window_of_frame f w enc X HF) as Hw.
    destruct (irun_reach _ f w iwb s0 (ihc_zo2 p junk grant ie cu) Hw Hrt Hi ops s0 [] s u obs outs
                (IR0 _ s0) (Forall_nil _) Hops Hrun) as (Hr & _).
    rewrite (zo2_init_s p junk grant ie cu iwb RZ_OK s0 Hi) in Hr.
    rewrite Hx, app_nil_r in Ec.
    rewrite (call_moves iwb s u (io_ao o) (io_fl o) rc s1 used outb (rt_iwb_ok_ok f w iwb Hw Hrt) Hr Hu
               ltac:(destruct Ho as (_ & Ha & _); lia) Ec (or_introl Ek) HB HT).
    reflexivity.
  - pose proof (j1_window_of_frame f w enc X HF) as Hw.
    destruct (irun_reach _ f w iwb s0 (ihc_zo2 p junk grant ie cu) Hw Hrt Hi ops s0 [] s u obs outs
                (IR0 _ s0) (Forall_nil _) Hops Hrun) as (Hr & _).
    rewrite (zo2_init_s p junk grant ie cu iwb RZ_OK s0 Hi) in Hr.
    rewrite Hx, app_nil_r in Ec.
    rewrite (call_moves iwb s u (io_ao o) (io_fl o) rc s1 used outb (rt_iwb_ok_ok f w iwb Hw Hrt) Hr Hu
               ltac:(destruct Ho as (_ & Ha & _); lia) Ec (or_intror Eb) HB HT).
    reflexivity.
  - subst rc. unfold obs_moved. rewrite Z.eqb_refl, orb_true_r. reflexivity.
Qed.

End S.
