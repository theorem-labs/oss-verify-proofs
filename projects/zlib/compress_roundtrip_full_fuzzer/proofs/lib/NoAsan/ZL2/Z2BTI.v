(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2BTI — IH3 at context (i), every flush (       ,           , DRAFT r0): Z2BTStmt.IH3_CTX_I at Z2Inst.zo2
    with K = 511, from IH2.  A call at Z_NO_FLUSH / Z_SYNC_FLUSH / Z_FINISH moves (pc-inflate's Z2IH3a.call_moves);
    a Z_BLOCK / Z_TREES call that does not move lowers bphi of the zo2 state (Z2BTCall.bt_call_i on the zero-junk
    twin, Z2Junk), and bphi < 512.  So 512 calls with no new input include one that moves. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateInvCall
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts Core.ZlibSpec.zmodel.InflateIeq Core.ZlibSpec.zmodel.InflateIeqApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS Core.GzI.IRealSL
  Core.GzI.IRepS Core.GzI.IJunkRS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.I3Init
  Core.ZL2.I4bRun Core.ZL2.RtLoop Core.ZL2.RtGlueIface Core.ZL2.RtGlueJ1 Core.ZL2.RtGlueIrun NoAsan.ZL2.Z2Inst
  NoAsan.ZL2.Z2Glue NoAsan.ZL2.Z2Junk NoAsan.ZL2.Z2IHC NoAsan.ZL2.Z2IH3a Core.ZL2.Z2BTStmt Core.ZL2.Z2BTCall.
Import ListNotations.
Local Open Scope Z_scope.

Lemma SEQ_bphi : forall s1 s2, SEQ s1 s2 -> bphi s2 = bphi s1.
Proof. intros s1 s2 [C _]. unfold icoreq in C. unfold bphi. injection C; intros; congruence. Qed.

(** One zstep at a flush stop from a model state with input and room that takes and gives no byte lowers bphi. *)
Theorem zstep_bt : forall {ptr} (i : istate ptr) inb ao pw jw fl i' used out rc m,
  smodS (ii_x i) -> ZSOK (ii_z i) ->
  zstep ivar_ref i inb ao (Some (pw, jw)) fl = (i', used, out, rc, m) ->
  (rc = Z_OK \/ rc = Z_BUF_ERROR) -> (fl = Z_BLOCK \/ fl = Z_TREES) ->
  used = 0 -> zlength out = 0 -> 1 <= zlength inb -> 1 <= ao ->
  bphi (ii_x i') < bphi (ii_x i).
Proof.
  intros ptr i inb ao pw jw fl i' used out rc m SM ZS E Hrc HF Hu Ho Hin Hao. pose proof SM as (U & W & _ & _).
  unfold zstep in E. destruct (izc_ok inb ao) eqn:EK; cbn [negb] in E.
  2:{ injection E as E1 E2 E3 E4 E5. subst rc. destruct Hrc as [X|X]; discriminate X. }
  destruct (ZCz_of_ok _ i inb ao EK ZS) as [ZC _].
  cbv beta iota zeta in E.
  assert (Lin : zlength (zc_input (izc i inb ao)) = zlength inb).
  { unfold izc, zlength. cbn [zc_input]. rewrite length_map. reflexivity. }
  assert (K : forall ans w0, ifin i w0 (fst (inflate_p ivar_ref ans (ii_x i) (izc i inb ao) fl)) = (i', used, out, rc, m) ->
              bphi (ii_x i') < bphi (ii_x i)).
  { intros ans w0 F. destruct (inflate_p ivar_ref ans (ii_x i) (izc i inb ao) fl) as [[s1 zr] asked] eqn:EP.
    unfold ifin in F. cbn [fst] in F. injection F as F1 F2 F3 F4 F5.
    rewrite <- F2 in Hu. rewrite <- F3 in Ho. rewrite <- F4 in Hrc. rewrite <- F1. cbn [ii_x].
    destruct (inflateStateCheck (ii_x i)) eqn:HC.
    - exfalso. unfold inflate_p in EP. rewrite HC in EP. injection EP as E1 E2 E3. rewrite <- E2 in Hrc. cbn in Hrc.
      destruct Hrc as [X|X]; discriminate X.
    - exact (proj2 (bt_call_i ivar_ref ans (ii_x i) (izc i inb ao) fl s1 zr asked eq_refl U ZC W HC HF EP Hrc Hu Ho
                     ltac:(rewrite Lin; exact Hin) Hao)). }
  revert E. destruct (ii_w i) as [w1|]; intros E; [exact (K None _ E)|].
  revert E. destruct (snd (inflate_p ivar_ref None (ii_x i) (izc i inb ao) fl)) as [n|]; intros E.
  - exact (K _ _ E).
  - exact (K None _ E).
Qed.

Section S.
Context {ptr : Type}.
Variables (p : ptr) (junk : list Z) (grant : ptr * list Z) (ie : istate ptr -> Z).
Variable cu : list Z -> Z -> Z * list Z * Z.
Local Notation zo := (zo2 p junk grant ie cu).

Definition zbphi (s : istate ptr) : Z := bphi (ii_x s).

Lemma zbphi_range : forall iwb s, iwb_ok iwb -> ireach zo (iW junk p iwb) s -> 0 <= zbphi s < 512.
Proof.
  intros iwb s Hk Hr. destruct (reach_rj p junk grant ie cu iwb Hk s Hr) as [t HJ].
  pose proof HJ as (SM & SQ & _). unfold zbphi. rewrite (SEQ_bphi _ _ SQ).
  apply bt_range. exact (proj1 SM).
Qed.

(** A Z_BLOCK / Z_TREES call with unread input that moves nothing lowers zbphi. *)
Lemma call_bt : forall iwb s inb ao fl rc s1 used outb,
  iwb_ok iwb -> ireach zo (iW junk p iwb) s -> inb <> [] -> 1 <= ao ->
  i_call zo s inb ao fl = (rc, s1, used, outb) ->
  (rc = RZ_OK \/ rc = RZ_BUF_ERROR) -> (fl = RZ_BLOCK \/ fl = RZ_TREES) ->
  obs_moved (rc, used, rlen outb) = false ->
  zbphi s1 < zbphi s.
Proof.
  intros iwb s inb ao fl rc s1 used outb Hk Hr Hne Hao Hc Hrc HF Hm.
  destruct (reach_rj p junk grant ie cu iwb Hk s Hr) as [t HJ].
  destruct (zo2_call_step p junk grant ie cu s inb ao fl rc s1 used outb Hc) as [m E].
  destruct grant as [pw jw].
  pose proof (zstep_rj t s inb ao (Some (pw, jw)) fl HJ) as R. rewrite E in R.
  destruct (zstep ivar_ref t inb ao (Some (pw, jw)) fl) as [[[[j1 v1] q1] d1] n1] eqn:E1.
  unfold RQ, zq_st, zq_obs in R. cbn [fst snd] in R. destruct R as [RJ1 Eo].
  injection Eo as Ev Eq Ed. subst v1 q1 d1.
  pose proof HJ as (SM & SQ & _ & ZS & _). pose proof RJ1 as (_ & SQ1 & _).
  unfold obs_moved in Hm. apply orb_false_iff in Hm as [Hm Hend]. apply orb_false_iff in Hm as [Hu Ho].
  apply negb_false_iff in Hu. apply negb_false_iff in Ho. apply Z.eqb_eq in Hu. apply Z.eqb_eq in Ho.
  assert (Lin : 1 <= zlength inb) by (destruct inb; [contradiction | unfold zlength; cbn; lia]).
  pose proof (zstep_bt t inb ao pw jw fl j1 used outb rc n1 SM ZS E1 Hrc HF Hu Ho Lin Hao) as D.
  unfold zbphi. rewrite (SEQ_bphi _ _ SQ1), (SEQ_bphi _ _ SQ). exact D.
Qed.

Lemma ih3_i_aux : IH2 zo ->
  forall f w enc X iwb s0, J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
  forall more ops s u obs outs s' u' obs' outs',
    Forall harness_iop ops -> (exists rest, ifed ops ++ rest = enc) ->
    irun zo s0 [] ops = (s, u, obs, outs) -> u <> [] -> ifeed_ok zo s0 ops ->
    Forall (fun o => io_extra o = [] /\ harness_iop o) more ->
    zbphi s < Z.of_nat (length more) ->
    irun zo s u more = (s', u', obs', outs') ->
    existsb obs_moved obs' = true.
Proof.
  intros H2 f w enc X iwb s0 HF Hrt Hi.
  pose proof (j1_window_of_frame f w enc X HF) as Hw. pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hk.
  induction more as [|o more IH]; intros ops s u obs outs s' u' obs' outs' Hops Hfed Hrun Hu Hfd Hmore Hlen Hm.
  - destruct (irun_reach _ f w iwb s0 (ihc_zo2 p junk grant ie cu) Hw Hrt Hi ops s0 [] s u obs outs
                (IR0 _ s0) (Forall_nil _) Hops Hrun) as (Hr & _).
    rewrite (zo2_init_s p junk grant ie cu iwb RZ_OK s0 Hi) in Hr.
    pose proof (zbphi_range iwb s Hk Hr). cbn [length] in Hlen. lia.
  - inversion Hmore as [|o0 more0 [Hx Ho] Hmore' E0]; subst o0 more0.
    cbn [irun] in Hm.
    destruct (i_call zo s (u ++ io_extra o) (io_ao o) (io_fl o)) as [[[rc s1] used] outb] eqn:Ec.
    destruct (irun zo s1 (skipn (Z.to_nat used) (u ++ io_extra o)) more) as [[[s2 u2] obs2] outs2] eqn:Er.
    injection Hm as <- <- <- <-. cbn [existsb].
    destruct (obs_moved (rc, used, rlen outb)) eqn:Mv; [reflexivity | cbn [orb]].
    pose proof (irun_snoc _ ops o s0 [] s u obs outs rc s1 used outb Hrun Ec) as Hs.
    assert (Hops' : Forall harness_iop (ops ++ [o])) by (apply Forall_app; split; [exact Hops | constructor; [exact Ho | constructor]]).
    assert (Hfed' : exists rest, ifed (ops ++ [o]) ++ rest = enc).
    { destruct Hfed as [rest Hr]. exists rest. unfold ifed in *. rewrite map_app, concat_app. cbn. rewrite Hx. cbn.
      rewrite app_nil_r. exact Hr. }
    pose proof (ifeed_snoc _ s0 ops o Hfd Hx) as Hfd'.
    destruct (H2 f w enc X iwb s0 (ops ++ [o]) _ _ _ _ HF Hrt Hi Hops' Hfed' Hs Hfd') as [Hc _].
    rewrite map_app in Hc. apply Forall_app in Hc. destruct Hc as [_ Hc]. inversion Hc as [|c0 l0 Hc0 _]; subst.
    cbn [obs_code] in Hc0.
    assert (Hrc : rc = RZ_OK \/ rc = RZ_BUF_ERROR).
    { destruct Hc0 as [Ek|[Eb|Ee]]; [left; exact Ek | right; exact Eb |].
      exfalso. subst rc. unfold obs_moved in Mv. rewrite Z.eqb_refl, orb_true_r in Mv. discriminate Mv. }
    destruct (irun_reach _ f w iwb s0 (ihc_zo2 p junk grant ie cu) Hw Hrt Hi ops s0 [] s u obs outs
                (IR0 _ s0) (Forall_nil _) Hops Hrun) as (Hr & _).
    rewrite (zo2_init_s p junk grant ie cu iwb RZ_OK s0 Hi) in Hr.
    rewrite Hx, app_nil_r in Ec, Er, Hs.
    assert (Hao : 1 <= io_ao o) by (destruct Ho as (_ & Ha & _); lia).
    destruct (Z.eq_dec (io_fl o) RZ_BLOCK) as [FB|FB]; [| destruct (Z.eq_dec (io_fl o) RZ_TREES) as [FT|FT]].
    3:{ exfalso. pose proof (call_moves p junk grant ie cu iwb s u (io_ao o) (io_fl o) rc s1 used outb Hk Hr Hu Hao Ec
                               Hrc FB FT) as M. rewrite M in Mv. discriminate Mv. }
    all: assert (HF' : io_fl o = RZ_BLOCK \/ io_fl o = RZ_TREES) by (first [left; exact FB | right; exact FT]).
    all: pose proof (call_bt iwb s u (io_ao o) (io_fl o) rc s1 used outb Hk Hr Hu Hao Ec Hrc HF' Mv) as D.
    all: unfold obs_moved in Mv; apply orb_false_iff in Mv as [Mv _]; apply orb_false_iff in Mv as [Mu _];
         apply negb_false_iff in Mu; apply Z.eqb_eq in Mu; subst used; cbn [Z.to_nat skipn] in Er, Hs.
    all: exact (IH (ops ++ [o]) s1 u (obs ++ [(rc, 0, rlen outb)]) (outs ++ outb) s2 u2 obs2 outs2 Hops' Hfed' Hs Hu Hfd'
                   Hmore' ltac:(cbn [length] in Hlen; lia) Er).
Qed.

Theorem ih3_ctx_i : IH2 zo -> IH3_CTX_I zo 511.
Proof.
  intros H2 f w enc X iwb s0 ops s u obs outs more s' u' obs' outs' HF Hrt Hi Hops Hfed Hrun Hu Hlen Hmore Hm Hfd.
  pose proof (j1_window_of_frame f w enc X HF) as Hw. pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hk.
  destruct (irun_reach _ f w iwb s0 (ihc_zo2 p junk grant ie cu) Hw Hrt Hi ops s0 [] s u obs outs
              (IR0 _ s0) (Forall_nil _) Hops Hrun) as (Hr & _).
  rewrite (zo2_init_s p junk grant ie cu iwb RZ_OK s0 Hi) in Hr.
  pose proof (zbphi_range iwb s Hk Hr) as RG.
  apply (ih3_i_aux H2 f w enc X iwb s0 HF Hrt Hi more ops s u obs outs s' u' obs' outs' Hops Hfed Hrun Hu Hfd Hmore);
    [rewrite Hlen; lia | exact Hm].
Qed.

End S.
