(** * ZL2.Z2IH3All — r9 IH3P at        RT zops zo2 for EVERY class, closed (pc-inflate,           ;        (C),
      r9 rider R-3). NEW.

    IH3P P zo2 511 for every class P (so at enc64 and at enclong, with K = 511 <= 1022), over live types:
    - context (i), unread input:         ZL2/Z2BTI.ih3_ctx_i with IH2P in place of IH2 (IH2P at every class is
      ZL2/Z2IH2All.ih2p_all; the frame, its class and its data bound are fixed along the induction);
    - contexts (ii) and (iii): the UB zrun-level tops UB.ZL2.Z2IH3U.ii_zero_u / iii_zero_u, carried to live zrun by
      ZL2/Z2Xport.zrun_agree at the budget instance B_of |enc| (as Z2Xport.z1all_live carries z1_all_u): [ii_zero_live]
      / [iii_zero_live]; the harness run is read at the reference machine as live ZL2/Z2IH3iiZ / Z2IH3iiiZ read it
      (Z2Glue.irun_zrun, the junk handle by Z2Junk.junk_irrel, the feeding rule by Z2IH2All.feed_of_ifeed). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  InflateInvW InflateInvCall HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS IRealSL IRepS IJunkRS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.J1Frame plain_halts.ZL2.J1FrameE2 plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface plain_halts.ZL2.RtGlueJ1 plain_halts.ZL2.RtGlueIrun
  asan_agrees.ZL2.DhRt asan_agrees.ZL2.I3Init asan_agrees.ZL2.I3Top asan_agrees.ZL2.I4bRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import Z2Inst Z2Glue Z2Junk Z2IHC Z2IH3a Z2BTStmt Z2BTCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import Z2Top64S Z2Xport Z2IH2All.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Z2BTI Z2IH2 Z2IH3iiR Z2IH3iiZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1Frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1FrameE2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Top.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3iiR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3U.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module UJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.J1Frame expanded *)
(* kitfix4 alias stage: Module UJE := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.J1FrameE2 expanded *)
(* kitfix4 alias stage: Module UG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface expanded *)
(* kitfix4 alias stage: Module UI0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init expanded *)
(* kitfix4 alias stage: Module UT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Top expanded *)
(* kitfix4 alias stage: Module UR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun expanded *)
(* kitfix4 alias stage: Module UBB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud expanded *)
(* kitfix4 alias stage: Module UR3 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3iiR expanded *)
(* kitfix4 alias stage: Module U3 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3U expanded *)

(** ** 1. Transport helpers *)

Lemma x_fp : forall f enc n x, J1FlushPoint2 f enc n x -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1FrameE2.J1FlushPoint2 (f2u f) enc n x.
Proof. intros f enc n x H. destruct f; exact H. Qed.

Section Feed.
Context {ptr : Type}.

(** The feeding rule on ops carries over to ops ++ more when no op of more brings input. *)
Lemma feed_app_more : forall (i : istate ptr) u (ops more : list (@ziopF ptr)),
  (forall ops1 o ops2, ops = ops1 ++ o :: ops2 -> zf_extra o <> [] ->
     snd (fst (fst (zrun ivar_ref i u ops1))) = []) ->
  Forall (fun o => zf_extra o = []) more ->
  (forall ops1 o ops2, ops ++ more = ops1 ++ o :: ops2 -> zf_extra o <> [] ->
     snd (fst (fst (zrun ivar_ref i u ops1))) = []).
Proof.
  intros i u ops more HD Hm ops1 o ops2 E Hne.
  destruct (app_eq_app ops more ops1 (o :: ops2) E) as [l [[E1 E2] | [E1 E2]]].
  - destruct l as [|o' l'].
    + cbn [app] in E2. rewrite <- E2 in Hm. inversion Hm as [|? ? Ho _]; subst. contradiction.
    + cbn [app] in E2. injection E2 as Eo _. subst o'. apply (HD ops1 o l'); [rewrite E1; reflexivity | exact Hne].
  - exfalso. rewrite E2 in Hm. apply Forall_app in Hm as [_ Hm]. inversion Hm as [|? ? Ho _]; subst.
    contradiction.
Qed.

Lemma rooms_ok : forall (ops more : list (@ziopF ptr)),
  Forall (fun o => zlength (zf_extra o) <= RT_PIECE_MAX) ops -> Forall (fun o => zf_extra o = []) more ->
  Forall (fun o => 0 < zf_ao o <= RT_PIECE_MAX) (ops ++ more) ->
  Forall (fun o => zlength (zf_extra o) <= 65536 /\ 0 <= zf_ao o <= 65536) ops
  /\ Forall (fun o => zlength (zf_extra o) <= 65536 /\ 0 <= zf_ao o <= 65536) (ops ++ more).
Proof.
  intros ops more Hfe Hext Hao. unfold RT_PIECE_MAX in *.
  pose proof Hao as Hao'. apply Forall_app in Hao' as [Hao1 Hao2].
  assert (A : Forall (fun o => zlength (zf_extra o) <= 65536 /\ 0 <= zf_ao o <= 65536) ops).
  { apply Forall_forall. intros o Ho. rewrite Forall_forall in Hfe, Hao1.
    specialize (Hfe o Ho). specialize (Hao1 o Ho). cbn beta in Hfe, Hao1. lia. }
  split; [exact A|]. apply Forall_app. split; [exact A|].
  apply Forall_forall. intros o Ho. rewrite Forall_forall in Hext, Hao2.
  specialize (Hext o Ho). specialize (Hao2 o Ho). cbn beta in Hao2. rewrite Hext. unfold zlength. cbn. lia.
Qed.

End Feed.

(** ** 2. Contexts (ii) and (iii) at live zrun, every size *)

Section Live.
Context {ptr : Type}.
Variable p : ptr.

(** Both runs of a session ops then more, at the UB machine of the instance B_of |enc|. *)
Lemma runs_u : forall iwb (ops more : list (@ziopF ptr)) i0 c0 o0 i2 u2 c2 o2,
  iwb_ok iwb ->
  zfeed_ok p iwb ops -> Forall (fun o => zf_extra o = []) more ->
  Forall (fun o => 0 < zf_ao o <= RT_PIECE_MAX) (ops ++ more) ->
  zrun ivar_ref (iW [] p iwb) [] ops = (i0, [], c0, o0) ->
  zrun ivar_ref i0 [] more = (i2, u2, c2, o2) ->
  forall B : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.RtBud,
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zrun B ptr ivar_ref (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iW [] p iwb) [] (map conv ops) = (i0, [], c0, o0)
  /\ exists u2', @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zrun B ptr ivar_ref i0 [] (map conv more) = (i2, u2', c2, o2).
Proof.
  intros iwb ops more i0 c0 o0 i2 u2 c2 o2 Hok (Hfe & Hfd) Hext Hao E0 E2 B.
  destruct (rooms_ok ops more Hfe Hext Hao) as (HF1 & HF2).
  assert (HJ0 : RJ (iW [] p iwb) (iW [] p iwb)) by exact (rj_iW p [] iwb Hok).
  assert (Hu0 : zlength (@nil Z) <= 65536) by (unfold zlength; cbn; lia).
  pose proof (@zrun_agree B ptr ops (iW [] p iwb) [] HJ0 Hu0 HF1 Hfd) as AG1.
  pose proof (@zrun_agree B ptr (ops ++ more) (iW [] p iwb) [] HJ0 Hu0 HF2 (feed_app_more _ _ ops more Hfd Hext))
    as AG2.
  rewrite E0 in AG1.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2IH3iiR.zrun_app ivar_ref (iW [] p iwb) [] ops more), E0, E2 in AG2.
  rewrite <- (x_iW ptr [] p iwb) in AG1, AG2.
  rewrite map_app, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3iiR.zrun_app, AG1 in AG2. cbv beta iota zeta in AG2.
  split; [exact AG1|].
  destruct (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zrun B ptr ivar_ref i0 [] (map conv more)) as [[[j2 v2] d2] q2] eqn:EU2.
  injection AG2 as Ej Ev Ed Eq. apply app_inv_head in Ed. apply app_inv_head in Eq. subst j2 d2 q2.
  exists v2. reflexivity.
Qed.

Lemma facts_u : forall f w enc X,
  J1Frame f w enc X ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.RtGlueIface.rt_iwb_ok (f2u f) w iwb' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwb_ok iwb')
  /\ (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.RtGlueIface.rt_iwb_ok (f2u f) w iwb' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Top.hdr_ok iwb' enc)
  /\ (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.RtGlueIface.rt_iwb_ok (f2u f) w iwb' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwbits iwb' <> 0 ->
        0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1Frame.j1_weff w <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwbits iwb' /\ 0 < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwbits iwb' <= 15).
Proof.
  intros f w enc X HJ. pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  split; [| split].
  - intros iwb' H'. exact (x_iwbok iwb' (rt_iwb_ok_ok f w iwb' Hw (x_rtiwb_back f w iwb' H'))).
  - intros iwb' H'. exact (x_hdr iwb' enc (hdr_ok_of_J1 f w enc X iwb' HJ (x_rtiwb_back f w iwb' H'))).
  - intros iwb' H' Hnz. rewrite x_iwbits, x_weff in *.
    exact (weff_le_iwbits f w iwb' Hw (x_rtiwb_back f w iwb' H') Hnz).
Qed.

Theorem ii_zero_live : forall f w enc X iwb (ops more : list (@ziopF ptr)) i0 c0 o0 i2 u2 c2 o2,
  zlength X + RT_PIECE_MAX < 2 ^ 64 ->
  J1Frame f w enc X -> rt_iwb_ok f w iwb ->
  zfed ops = enc -> Forall (fun o => zf_extra o = []) more ->
  Forall (fun o => 0 < zf_ao o <= RT_PIECE_MAX) (ops ++ more) ->
  Forall (fun o => zf_alloc o <> None) (ops ++ more) ->
  zfeed_ok p iwb ops ->
  zrun ivar_ref (iW [] p iwb) [] ops = (i0, [], c0, o0) -> ~ In Z_STREAM_END c0 ->
  zrun ivar_ref i0 [] more = (i2, u2, c2, o2) -> (512 <= length more)%nat ->
  o2 <> [] \/ In Z_STREAM_END c2.
Proof.
  intros f w enc X iwb ops more i0 c0 o0 i2 u2 c2 o2 HX HJ Hrt Hall Hext Hao Ha Hfeed E0 NE E2 Hlen.
  pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hok.
  pose proof (j1_frame_bytes f w enc X HJ) as Hb.
  set (B := B_of (zlength enc)).
  assert (Hen : zlength enc <= @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.rt_bud B - 6) by (unfold B, B_of; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.rt_bud]; lia).
  destruct (runs_u iwb ops more i0 c0 o0 i2 u2 c2 o2 Hok Hfeed Hext Hao E0 E2 B) as (U0 & u2' & U2).
  destruct (facts_u f w enc X HJ) as (HOK & HHD & HWE).
  unfold RT_PIECE_MAX in HX, Hao.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3U.ii_zero_u B ptr p (f2u f) w enc X iwb (map conv ops) (map conv more) i0 c0 o0 i2 u2' c2 o2 Hen HX
           (x_frame f w enc X HJ) (x_rtiwb f w iwb Hrt) Hb HOK HHD HWE
           ltac:(rewrite zfed_conv; exact Hall)
           ltac:(apply Forall_map; exact Hext)
           ltac:(rewrite <- map_app; apply Forall_map; exact Hao)
           ltac:(rewrite <- map_app; apply Forall_map; exact Ha)
           U0 NE U2 ltac:(rewrite length_map; exact Hlen)).
Qed.

Theorem iii_zero_live : forall f w enc X iwb t n (ops more : list (@ziopF ptr)) i0 c0 o0 i2 u2 c2 o2,
  zlength X + RT_PIECE_MAX < 2 ^ 64 ->
  J1Frame f w enc X -> rt_iwb_ok f w iwb ->
  J1FlushPoint2 f enc n (firstn t X) -> (t <= length X)%nat ->
  zfed ops = firstn n enc -> Forall (fun o => zf_extra o = []) more ->
  Forall (fun o => 0 < zf_ao o <= RT_PIECE_MAX) (ops ++ more) ->
  Forall (fun o => zf_alloc o <> None) (ops ++ more) ->
  zfeed_ok p iwb ops ->
  zrun ivar_ref (iW [] p iwb) [] ops = (i0, [], c0, o0) -> (length o0 < t)%nat ->
  zrun ivar_ref i0 [] more = (i2, u2, c2, o2) -> (512 <= length more)%nat ->
  o2 <> [].
Proof.
  intros f w enc X iwb t n ops more i0 c0 o0 i2 u2 c2 o2 HX HJ Hrt Hfp Ht Hall Hext Hao Ha Hfeed E0 Hlt E2 Hlen.
  pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hok.
  pose proof (j1_frame_bytes f w enc X HJ) as Hb.
  set (B := B_of (zlength enc)).
  assert (Hen : zlength enc <= @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.rt_bud B - 6) by (unfold B, B_of; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.rt_bud]; lia).
  destruct (runs_u iwb ops more i0 c0 o0 i2 u2 c2 o2 Hok Hfeed Hext Hao E0 E2 B) as (U0 & u2' & U2).
  destruct (facts_u f w enc X HJ) as (HOK & HHD & HWE).
  unfold RT_PIECE_MAX in HX, Hao.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3U.iii_zero_u B ptr p (f2u f) w enc X iwb t n (map conv ops) (map conv more) i0 c0 o0 i2 u2' c2 o2 Hen HX
           (x_frame f w enc X HJ) (x_rtiwb f w iwb Hrt) Hb HOK HHD HWE (x_fp f enc n (firstn t X) Hfp) Ht
           ltac:(rewrite zfed_conv; exact Hall)
           ltac:(apply Forall_map; exact Hext)
           ltac:(rewrite <- map_app; apply Forall_map; exact Hao)
           ltac:(rewrite <- map_app; apply Forall_map; exact Ha)
           U0 Hlt U2 ltac:(rewrite length_map; exact Hlen)).
Qed.

End Live.

(** ** 3. IH3P at zo2 *)

Section S.
Context {ptr : Type}.
Variables (p : ptr) (junk : list Z) (grant : ptr * list Z) (ie : istate ptr -> Z).
Variable cu : list Z -> Z -> Z * list Z * Z.
Local Notation zo := (zo2 p junk grant ie cu).

(** Context (i): Z2BTI.ih3_i_aux with IH2P at the frame class (the frame and its class are fixed). *)
Lemma ih3_i_auxP : forall P, IH2P P zo ->
  forall f w enc X iwb s0, J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
  P enc -> rlen X + RT_PIECE_MAX < 2 ^ 64 ->
  forall more ops s u obs outs s' u' obs' outs',
    Forall harness_iop ops -> (exists rest, ifed ops ++ rest = enc) ->
    irun zo s0 [] ops = (s, u, obs, outs) -> u <> [] -> ifeed_ok zo s0 ops ->
    Forall (fun o => io_extra o = [] /\ harness_iop o) more ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2BTI.zbphi s < Z.of_nat (length more) ->
    irun zo s u more = (s', u', obs', outs') ->
    existsb obs_moved obs' = true.
Proof.
  intros P H2 f w enc X iwb s0 HF Hrt Hi HP HXb.
  pose proof (j1_window_of_frame f w enc X HF) as Hw. pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hk.
  induction more as [|o more IH]; intros ops s u obs outs s' u' obs' outs' Hops Hfed Hrun Hu Hfd Hmore Hlen Hm.
  - destruct (irun_reach _ f w iwb s0 (ihc_zo2 p junk grant ie cu) Hw Hrt Hi ops s0 [] s u obs outs
                (IR0 _ s0) (Forall_nil _) Hops Hrun) as (Hr & _).
    rewrite (zo2_init_s p junk grant ie cu iwb RZ_OK s0 Hi) in Hr.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2BTI.zbphi_range p junk grant ie cu iwb s Hk Hr). cbn [length] in Hlen. lia.
  - inversion Hmore as [|o0 more0 [Hx Ho] Hmore' E0]; subst o0 more0.
    cbn [irun] in Hm.
    destruct (i_call zo s (u ++ io_extra o) (io_ao o) (io_fl o)) as [[[rc s1] used] outb] eqn:Ec.
    destruct (irun zo s1 (skipn (Z.to_nat used) (u ++ io_extra o)) more) as [[[s2 u2] obs2] outs2] eqn:Er.
    injection Hm as <- <- <- <-. cbn [existsb].
    destruct (obs_moved (rc, used, rlen outb)) eqn:Mv; [reflexivity | cbn [orb]].
    pose proof (irun_snoc _ ops o s0 [] s u obs outs rc s1 used outb Hrun Ec) as Hs.
    assert (Hops' : Forall harness_iop (ops ++ [o]))
      by (apply Forall_app; split; [exact Hops | constructor; [exact Ho | constructor]]).
    assert (Hfed' : exists rest, ifed (ops ++ [o]) ++ rest = enc).
    { destruct Hfed as [rest Hr]. exists rest. unfold ifed in *. rewrite map_app, concat_app. cbn. rewrite Hx. cbn.
      rewrite app_nil_r. exact Hr. }
    pose proof (ifeed_snoc _ s0 ops o Hfd Hx) as Hfd'.
    destruct (H2 f w enc X iwb s0 (ops ++ [o]) _ _ _ _ HF Hrt Hi Hops' Hfed' Hs Hfd' HP HXb) as [Hc _].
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
    all: pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2BTI.call_bt p junk grant ie cu iwb s u (io_ao o) (io_fl o) rc s1 used outb Hk Hr Hu Hao Ec Hrc
                       HF' Mv) as D.
    all: unfold obs_moved in Mv; apply orb_false_iff in Mv as [Mv _]; apply orb_false_iff in Mv as [Mu _];
         apply negb_false_iff in Mu; apply Z.eqb_eq in Mu; subst used; cbn [Z.to_nat skipn] in Er, Hs.
    all: exact (IH (ops ++ [o]) s1 u (obs ++ [(rc, 0, rlen outb)]) (outs ++ outb) s2 u2 obs2 outs2 Hops' Hfed' Hs Hu
                   Hfd' Hmore' ltac:(cbn [length] in Hlen; lia) Er).
Qed.

Theorem ih3p_all : forall P : list Z -> Prop, IH3P P zo 511.
Proof.
  intros P f w enc X iwb s0 ops s u obs outs more s' u' obs' outs' HJ Hrt Hi0 Hops Hrest Hrun NE Hctx Hlen Hmore
    Hrun2 Hfd HP HXb.
  pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hok.
  destruct u as [|b u0].
  2:{ (* context (i) *)
    pose proof Hi0 as Hi0'.
    rewrite (zo2_i_init p junk grant ie cu iwb Hok) in Hi0'. injection Hi0' as Es0.
    destruct (irun_reach _ f w iwb s0 (ihc_zo2 p junk grant ie cu) Hw Hrt Hi0 ops s0 [] s (b :: u0) obs outs
                (IR0 _ s0) (Forall_nil _) Hops Hrun) as (Hr & _).
    rewrite (zo2_init_s p junk grant ie cu iwb RZ_OK s0 Hi0) in Hr.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2BTI.zbphi_range p junk grant ie cu iwb s Hok Hr) as RG.
    apply (ih3_i_auxP P (ih2p_all p junk grant ie cu (junk_irrel p junk) (z1all_live ptr p) P) f w enc X iwb s0 HJ
             Hrt Hi0 HP HXb more ops s (b :: u0) obs outs s' u' obs' outs' Hops Hrest Hrun ltac:(discriminate) Hfd
             Hmore); [rewrite Hlen; lia | exact Hrun2]. }
  rewrite (zo2_i_init p junk grant ie cu iwb Hok) in Hi0. injection Hi0 as <-.
  pose proof (feed_of_ifeed p junk grant ie cu (junk_irrel p junk) iwb ops Hok Hfd) as Hzf.
  pose proof (irun_zrun p junk grant ie cu ops (iW junk p iwb) []) as Z1. rewrite Hrun in Z1.
  pose proof (irun_zrun p junk grant ie cu more s []) as Z2. rewrite Hrun2 in Z2.
  set (zops := map (to_zf grant) ops) in *. set (zmore := map (to_zf grant) more) in *.
  assert (ZF : zrun ivar_ref (iW junk p iwb) [] (zops ++ zmore)
               = (s', u', map obs_code obs ++ map obs_code obs', outs ++ outs'))
    by (rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2IH3iiR.zrun_app, Z1, Z2; reflexivity).
  destruct (junk_irrel p junk iwb zops Hok) as (J1 & J2 & J3).
  destruct (junk_irrel p junk iwb (zops ++ zmore) Hok) as (K1 & K2 & K3).
  rewrite Z1 in J1, J2, J3. rewrite ZF in K1, K2, K3. cbn [fst snd] in J1, J2, J3, K1, K2, K3.
  destruct (zrun ivar_ref (iW [] p iwb) [] zops) as [[[i0 u0] c0] o0] eqn:E0. cbn [fst snd] in J1, J2, J3.
  subst u0 c0 o0.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2IH3iiR.zrun_app ivar_ref (iW [] p iwb) [] zops zmore), E0 in K1, K2, K3.
  destruct (zrun ivar_ref i0 [] zmore) as [[[i2 u2] c2] o2] eqn:E2. cbn [fst snd] in K1, K2, K3.
  apply app_inv_head in K2. apply app_inv_head in K3. subst c2 o2.
  assert (Hext : Forall (fun o => zf_extra o = []) zmore).
  { unfold zmore. apply Forall_map. eapply Forall_impl; [| exact Hmore]. intros o (Ho & _). exact Ho. }
  assert (Hops' : Forall harness_iop (ops ++ more)).
  { apply Forall_app. split; [exact Hops|]. eapply Forall_impl; [| exact Hmore]. intros o (_ & Ho). exact Ho. }
  assert (Hao : Forall (fun o => 0 < zf_ao o <= RT_PIECE_MAX) (zops ++ zmore)).
  { unfold zops, zmore. rewrite <- map_app. apply Forall_map. eapply Forall_impl; [| exact Hops'].
    intros o (_ & Ho & _). cbn. lia. }
  assert (Ha : Forall (fun o => zf_alloc o <> None) (zops ++ zmore)).
  { unfold zops, zmore. rewrite <- map_app. apply Forall_map. apply Forall_forall. intros o _. cbn. discriminate. }
  assert (Hlen' : (512 <= length zmore)%nat) by (unfold zmore; rewrite length_map, Hlen; lia).
  assert (HX : zlength X + RT_PIECE_MAX < 2 ^ 64) by (unfold rlen in HXb; unfold zlength; exact HXb).
  destruct Hctx as [Hu | [Hall | H3]].
  - exfalso. apply Hu. reflexivity.
  - (* context (ii) *)
    assert (Hall' : zfed zops = enc) by (unfold zops; rewrite <- ifed_zfed; exact Hall).
    assert (NE' : ~ In Z_STREAM_END (map obs_code obs)) by exact NE.
    destruct (ii_zero_live p f w enc X iwb zops zmore i0 (map obs_code obs) outs i2 u2 (map obs_code obs') outs' HX HJ
                Hrt Hall' Hext Hao Ha Hzf E0 NE' E2 Hlen') as [Ho | He].
    + exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2IH3iiZ.moved_of_outs _ _ _ _ _ _ _ _ Hrun2 Ho).
    + exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2IH3iiZ.moved_of_end obs' He).
  - (* context (iii) *)
    destruct H3 as (t & n & Hfp & Ht & Hfed & Hlt).
    assert (Hall' : zfed zops = firstn n enc) by (unfold zops; rewrite <- ifed_zfed; exact Hfed).
    pose proof (iii_zero_live p f w enc X iwb t n zops zmore i0 (map obs_code obs) outs i2 u2 (map obs_code obs') outs'
                  HX HJ Hrt Hfp Ht Hall' Hext Hao Ha Hzf E0 Hlt E2 Hlen') as Ho.
    exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2IH3iiZ.moved_of_outs _ _ _ _ _ _ _ _ Hrun2 Ho).
Qed.

End S.

(** ** 4. The two r9 classes (rider R-3), K = 511 <= 1022 *)

Theorem ih3p_64_zo2 : forall (ptr : Type) (p : ptr) junk grant ie cu,
  exists K, (K <= 1022)%nat /\ IH3P enc64 (zo2 p junk grant ie cu) K.
Proof. intros ptr p junk grant ie cu. exists 511%nat. split; [lia | exact (ih3p_all p junk grant ie cu enc64)]. Qed.

Theorem ih3p_long_zo2 : forall (ptr : Type) (p : ptr) junk grant ie cu,
  exists K, (K <= 1022)%nat /\ IH3P enclong (zo2 p junk grant ie cu) K.
Proof. intros ptr p junk grant ie cu. exists 511%nat. split; [lia | exact (ih3p_all p junk grant ie cu enclong)]. Qed.
