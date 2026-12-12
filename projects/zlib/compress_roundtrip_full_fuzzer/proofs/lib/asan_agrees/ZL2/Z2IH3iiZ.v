(** * ZL2.Z2IH3iiZ — IH3 (ii) at       's RT zops (ZL2/Z2Inst.zo2), for the "small" frames of ZL2/Z2IH2 (pc-inflate,
              , DRAFT r0): after a session that fed all of enc and read it all without ending, 512 more no-input
    harness calls give a byte or answer Z_STREAM_END ([obs_moved]).

    The run is read at the reference machine as Z2IH2 reads IH2: Z2Glue.irun_zrun, the junk handle by
    Z2Junk.junk_irrel, windowBits 0 / 16 / 32 through the twin of Z1fW0d (zrun_w0h), the one-call decodes and the base
    as in Z2IH2.z1_small.        's (d0) / form (C) are the named hypotheses of Z2IH3iiS. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.J1Frame plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface plain_halts.ZL2.RtGlueJ1 asan_agrees.ZL2.DhRt asan_agrees.ZL2.I3Init asan_agrees.ZL2.I4bRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import Z2Inst Z2Glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require I3Top I3Raw Z1fZ31 Z1fInit Z1fW0d Z1fW0c I3bTopC Z2Slow Z2IH2 Z2Junk
  I4bS2l31 Z1fS2n31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W Require ZS2n Z5Fin Z5Close ZW0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.I3bL1 Require RtTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Z2IH3iiR Z2IH3iiS.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module WN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W.ZS2n expanded *)

(** IH3 at context (ii) with nothing unread (the unread case is context (i)), as RtGlueIface states IH3 otherwise. *)
Definition IH3_CTX_II_ON (P : list Z -> list Z -> Prop) (zo : zops) (K : nat) : Prop :=
  forall f w enc X iwb s0 ops s obs outs more s' u' obs' outs',
    P enc X ->
    J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
    Forall harness_iop ops -> ifed ops = enc ->
    irun zo s0 [] ops = (s, [], obs, outs) -> ~ In RZ_STREAM_END (map obs_code obs) ->
    length more = S K -> Forall (fun o => io_extra o = [] /\ harness_iop o) more ->
    irun zo s [] more = (s', u', obs', outs') ->
    existsb obs_moved obs' = true.

(** ** Reading obs_moved off a run *)

Lemma moved_of_outs : forall zo s u ops s' u' obs outs, irun zo s u ops = (s', u', obs, outs) -> outs <> [] ->
  existsb obs_moved obs = true.
Proof.
  intros zo s u ops. revert s u. induction ops as [|o ops IH]; intros s u s' u' obs outs E Hn.
  - cbn in E. injection E as _ _ _ <-. exfalso. apply Hn. reflexivity.
  - cbn [irun] in E. destruct (i_call zo s (u ++ io_extra o) (io_ao o) (io_fl o)) as [[[rc s1] used] outb].
    destruct (irun zo s1 (skipn (Z.to_nat used) (u ++ io_extra o)) ops) as [[[s2 u2] obs2] outs2] eqn:E2.
    injection E as _ _ <- <-. cbn [existsb].
    destruct outb as [|b outb].
    + cbn [app] in Hn. rewrite (IH _ _ _ _ _ _ E2 Hn). apply orb_true_r.
    + unfold obs_moved, rlen. cbn [length]. rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat (length outb)) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbn. rewrite orb_true_r. reflexivity.
Qed.

Lemma moved_of_end : forall obs, In RZ_STREAM_END (map obs_code obs) -> existsb obs_moved obs = true.
Proof.
  induction obs as [|[[c used] n] obs IH]; intros H; [contradiction|].
  cbn [map] in H. destruct H as [E | H].
  - cbn [obs_code] in E. subst c. cbn [existsb]. unfold obs_moved. rewrite Z.eqb_refl, !orb_true_r. reflexivity.
  - cbn [existsb]. rewrite (IH H). apply orb_true_r.
Qed.

Section Small.
Context {ptr : Type}.
Variables (p : ptr) (junk : list Z) (grant : ptr * list Z) (ie : istate ptr -> Z).
Variable cu : list Z -> Z -> Z * list Z * Z.
Hypothesis HC : Z2IH3iiS.BT_STOP_DECR_S.
Hypothesis HR : Z2IH3iiS.BT_RANGE.

(** The one-call decodes and the base, as in Z2IH2.z1_small. *)
Lemma z1_dec : forall f w enc X iwb, Z2IH2.small enc X -> J1Frame f w enc X -> rt_iwb_ok f w iwb ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W.ZS2n.zdecH (iW [] p iwb) enc X.
Proof.
  intros f w enc X iwb' (Hen & HX) HJ Hrt'.
  pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  pose proof (j1_frame_bytes f w enc X HJ) as Hb.
  unfold RT_PIECE_MAX in *.
  assert (HL4 : zlength enc + 4 < 2 ^ 32) by lia.
  assert (Hx31 : zlength X < 2 ^ 31) by lia.
  assert (Hx0 : 0 <= zlength X < 2 ^ 31) by (pose proof (zlength_nonneg X); lia).
  pose proof (rt_iwb_ok_ok f w iwb' Hw Hrt') as Hok'.
  destruct (RtTop.rt_dist_stmt3 f w enc X iwb' HJ Hrt' Hen (zlength X) (conj (Z.le_refl _) Hx31)) as (s' & z' & E & _).
  destruct Hok' as [Hzg | [Hr | Hau]].
  - exact (I3Top.i3_zga_zero iwb' enc X s' z' (or_introl Hzg) Hb HL4 Hx0 (hdr_ok_of_J1 f w enc X iwb' HJ Hrt') E ptr p).
  - exact (I3Raw.i3_raw_zero iwb' enc X s' z' Hr Hb HL4 Hx0 E ptr p).
  - exact (I3Top.i3_zga_zero iwb' enc X s' z' (or_intror Hau) Hb HL4 Hx0 (hdr_ok_of_J1 f w enc X iwb' HJ Hrt') E ptr p).
Qed.

Lemma z1_base : forall f w enc X iwb, Z2IH2.small enc X -> J1Frame f w enc X -> rt_iwb_ok f w iwb ->
  iwbits iwb <> 0 -> I4bS2l31.BaseD31 (2 ^ iwbits iwb) (iW [] p iwb) enc X.
Proof.
  intros f w enc X iwb' Hsm HJ Hrt' Hnz. pose proof Hsm as (Hen & HX).
  pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  pose proof (j1_frame_bytes f w enc X HJ) as Hb.
  unfold RT_PIECE_MAX in *.
  assert (HL : zlength enc < 2 ^ 32) by lia.
  pose proof (rt_iwb_ok_ok f w iwb' Hw Hrt') as Hok'.
  destruct (weff_le_iwbits f w iwb' Hw Hrt' Hnz) as (Hwe & HWB).
  pose proof (Z1fInit.hstartF_iW ptr [] p iwb' Hok' Hnz) as HSt.
  pose proof (Z2Slow.dec_slow_closed (iwbits iwb') HWB ptr (iW [] p iwb') enc X HSt (z1_dec f w enc X iwb' Hsm HJ Hrt'))
    as Ds.
  destruct Hok' as [Hzg | [Hr | Hau]].
  - exact (I3bTopC.i3b_topz31c ptr p f w enc X iwb' (iwbits iwb') HWB (Z5Fin.TRAV_of_14 Z5Close.TRAV14_ok) HSt Ds
             HJ Hrt' Hen (or_introl Hzg) Hb HL (hdr_ok_of_J1 f w enc X iwb' HJ Hrt') Hwe).
  - exact (I3bTopC.i3b_topz31c_raw ptr p f w enc X iwb' (iwbits iwb') HWB (Z5Fin.TRAV_of_14 Z5Close.TRAV14_ok) HSt
             Ds HJ Hrt' Hen Hr Hb HL Hwe).
  - exact (I3bTopC.i3b_topz31c ptr p f w enc X iwb' (iwbits iwb') HWB (Z5Fin.TRAV_of_14 Z5Close.TRAV14_ok) HSt Ds
             HJ Hrt' Hen (or_intror Hau) Hb HL (hdr_ok_of_J1 f w enc X iwb' HJ Hrt') Hwe).
Qed.

(** (ii) at the zero-junk handle, every harness windowBits. *)
Lemma ii_zero : forall f w enc X iwb (ops more : list (@ziopF ptr)) i0 c0 o0 i2 u2 c2 o2,
  Z2IH2.small enc X -> J1Frame f w enc X -> rt_iwb_ok f w iwb ->
  zfed ops = enc -> Forall (fun o => zf_extra o = []) more ->
  Forall (fun o => 0 < zf_ao o <= RT_PIECE_MAX) (ops ++ more) ->
  Forall (fun o => zf_alloc o <> None) (ops ++ more) ->
  zrun ivar_ref (iW [] p iwb) [] ops = (i0, [], c0, o0) -> ~ In Z_STREAM_END c0 ->
  zrun ivar_ref i0 [] more = (i2, u2, c2, o2) -> (512 <= length more)%nat ->
  o2 <> [] \/ In Z_STREAM_END c2.
Proof.
  intros f w enc X iwb ops more i0 c0 o0 i2 u2 c2 o2 Hsm HJ Hrt Hall Hext Hao Ha E0 NE E2 Hlen.
  pose proof Hsm as (Hen & HX).
  pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  pose proof (j1_frame_bytes f w enc X HJ) as Hb.
  pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hok.
  unfold RT_PIECE_MAX in *.
  assert (HL : zlength enc < 2 ^ 32) by lia.
  assert (Hx31 : zlength X < 2 ^ 31) by lia.
  assert (Hao' : Forall (fun o => 0 < zf_ao o < 2 ^ 32) (ops ++ more))
    by (eapply Forall_impl; [| exact Hao]; intros o Ho; cbn beta in Ho; lia).
  assert (Hxo : Forall (fun o => zlength X + zf_ao o < 2 ^ 31) (ops ++ more))
    by (eapply Forall_impl; [| exact Hao]; intros o Ho; cbn beta in Ho; lia).
  destruct (Z.eq_dec (iwbits iwb) 0) as [H0 | Hnz].
  - (* windowBits 0 / 16 / 32: the twin *)
    destruct (Z1fW0d.j1_kc f w enc X iwb HJ Hrt Hok H0 Hb) as (Hrt2 & _).
    pose proof (Z1fW0d.kcF_rng iwb enc) as Kr.
    set (kc := Z1fW0d.kcF iwb enc) in *.
    destruct (Z1fW0d.twin_wb iwb kc (Z1fW0d.iwb0_cases iwb Hok H0) Kr) as (Tr & Tb & Tz).
    pose proof (Z1fW0d.iW_twin ptr [] p iwb kc H0 Tr Tb) as Et.
    destruct (Z1fW0d.iW_S0h ptr [] p iwb enc Hok H0 Hb) as (HS0 & B0).
    assert (Hnz2 : iwbits (iwb + kc) <> 0) by (rewrite Tb; lia).
    pose proof (z1_base f w enc X (iwb + kc) Hsm HJ Hrt2 Hnz2) as B2. rewrite Tb in B2.
    pose proof (z1_dec f w enc X (iwb + kc) Hsm HJ Hrt2) as D2.
    pose proof (Z1fInit.hstartF_iW ptr [] p (iwb + kc) (iwb_zga_ok _ Tz) ltac:(rewrite Tb; lia)) as HSt.
    rewrite Tb in HSt.
    set (i00 := iW [] p iwb) in *.
    assert (EF1 : [] ++ [] ++ zfed ops ++ [] = enc) by (cbn [app]; rewrite app_nil_r; exact Hall).
    assert (EF2 : [] ++ [] ++ zfed (ops ++ more) ++ [] = enc).
    { cbn [app]. rewrite app_nil_r. unfold zfed in *. rewrite map_app, concat_app.
      fold (zfed more). rewrite (Z2IH3iiS.zfed_nil_extra more Hext), app_nil_r. exact Hall. }
    destruct (Z1fW0c.zrun_w0h ivar_ref ops i00 [] (Z1fW0c.hof enc) kc enc [] [] HS0 Hb eq_refl EF1
                ltac:(intros _; rewrite B0; reflexivity)) as (R1 & R2 & R3).
    destruct (Z1fW0c.zrun_w0h ivar_ref (ops ++ more) i00 [] (Z1fW0c.hof enc) kc enc [] [] HS0 Hb eq_refl EF2
                ltac:(intros _; rewrite B0; reflexivity)) as (Q1 & Q2 & Q3).
    rewrite E0 in R1, R2, R3. cbn [fst snd] in R1, R2, R3.
    rewrite (Z2IH3iiR.zrun_app ivar_ref i00 [] ops more), E0, E2 in Q1, Q2, Q3. cbn [fst snd] in Q1, Q2, Q3.
    destruct (zrun ivar_ref (ZW0.iwb i00 kc) [] ops) as [[[ik uk] ck] ok] eqn:Ek. cbn [fst snd] in R1, R2, R3.
    subst uk ck ok. rewrite (Z2IH3iiR.zrun_app ivar_ref (ZW0.iwb i00 kc) [] ops more), Ek in Q1, Q2, Q3.
    destruct (zrun ivar_ref ik [] more) as [[[ik2 uk2] ck2] ok2] eqn:Ek2. cbn [fst snd] in Q1, Q2, Q3.
    apply app_inv_head in Q2. apply app_inv_head in Q3. subst ck2 ok2.
    rewrite <- Et in Ek.
    assert (Dk : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W.ZS2n.zdecH (iW [] p (iwb + kc)) enc X) by exact D2.
    exact (Z2IH3iiS.ii_ref_seqz31 (2 ^ kc) kc ltac:(lia) (Z.le_refl _) HC HR ptr (iW [] p (iwb + kc)) enc X ops more ik
             c0 o0 ik2 uk2 c2 o2 HSt Dk B2 Hx31 Hb HL Hall Hext Hao' Hxo Ha Ek NE Ek2 Hlen).
  - destruct (weff_le_iwbits f w iwb Hw Hrt Hnz) as (_ & HWB).
    exact (Z2IH3iiS.ii_ref_seqz31 (2 ^ iwbits iwb) (iwbits iwb) HWB (Z.le_refl _) HC HR ptr (iW [] p iwb) enc X ops
             more i0 c0 o0 i2 u2 c2 o2 (Z1fInit.hstartF_iW ptr [] p iwb Hok Hnz) (z1_dec f w enc X iwb Hsm HJ Hrt)
             (z1_base f w enc X iwb Hsm HJ Hrt Hnz) Hx31 Hb HL Hall Hext Hao' Hxo Ha E0 NE E2 Hlen).
Qed.

Theorem ih3_ctx_ii_small : IH3_CTX_II_ON Z2IH2.small (zo2 p junk grant ie cu) 511.
Proof.
  intros f w enc X iwb s0 ops s obs outs more s' u' obs' outs' Hsm HJ Hrt Hi0 Hops Hfed Hrun NE Hlen Hmore Hrun2.
  pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hok.
  rewrite (zo2_i_init p junk grant ie cu iwb Hok) in Hi0. injection Hi0 as <-.
  pose proof (irun_zrun p junk grant ie cu ops (iW junk p iwb) []) as Z1. rewrite Hrun in Z1.
  pose proof (irun_zrun p junk grant ie cu more s []) as Z2. rewrite Hrun2 in Z2.
  set (zops := map (to_zf grant) ops) in *. set (zmore := map (to_zf grant) more) in *.
  assert (ZF : zrun ivar_ref (iW junk p iwb) [] (zops ++ zmore)
               = (s', u', map obs_code obs ++ map obs_code obs', outs ++ outs'))
    by (rewrite Z2IH3iiR.zrun_app, Z1, Z2; reflexivity).
  destruct (Z2Junk.junk_irrel p junk iwb zops Hok) as (J1 & J2 & J3).
  destruct (Z2Junk.junk_irrel p junk iwb (zops ++ zmore) Hok) as (K1 & K2 & K3).
  rewrite Z1 in J1, J2, J3. rewrite ZF in K1, K2, K3. cbn [fst snd] in J1, J2, J3, K1, K2, K3.
  destruct (zrun ivar_ref (iW [] p iwb) [] zops) as [[[i0 u0] c0] o0] eqn:E0. cbn [fst snd] in J1, J2, J3.
  subst u0 c0 o0.
  rewrite (Z2IH3iiR.zrun_app ivar_ref (iW [] p iwb) [] zops zmore), E0 in K1, K2, K3.
  destruct (zrun ivar_ref i0 [] zmore) as [[[i2 u2] c2] o2] eqn:E2. cbn [fst snd] in K1, K2, K3.
  apply app_inv_head in K2. apply app_inv_head in K3. subst c2 o2.
  assert (Hall : zfed zops = enc) by (unfold zops; rewrite <- ifed_zfed; exact Hfed).
  assert (Hext : Forall (fun o => zf_extra o = []) zmore).
  { unfold zmore. apply Forall_map. eapply Forall_impl; [| exact Hmore]. intros o (Ho & _). exact Ho. }
  assert (Hops' : Forall harness_iop (ops ++ more)).
  { apply Forall_app. split; [exact Hops|]. eapply Forall_impl; [| exact Hmore]. intros o (_ & Ho). exact Ho. }
  assert (Hao : Forall (fun o => 0 < zf_ao o <= RT_PIECE_MAX) (zops ++ zmore)).
  { unfold zops, zmore. rewrite <- map_app. apply Forall_map. eapply Forall_impl; [| exact Hops'].
    intros o (_ & Ho & _). cbn. lia. }
  assert (Ha : Forall (fun o => zf_alloc o <> None) (zops ++ zmore)).
  { unfold zops, zmore. rewrite <- map_app. apply Forall_map. apply Forall_forall. intros o _. cbn. discriminate. }
  assert (NE' : ~ In Z_STREAM_END (map obs_code obs)) by exact NE.
  assert (Hlen' : (512 <= length zmore)%nat) by (unfold zmore; rewrite length_map, Hlen; lia).
  destruct (ii_zero f w enc X iwb zops zmore i0 (map obs_code obs) outs i2 u2 (map obs_code obs') outs' Hsm HJ Hrt
              Hall Hext Hao Ha E0 NE' E2 Hlen') as [Ho | He].
  - exact (moved_of_outs _ _ _ _ _ _ _ _ Hrun2 Ho).
  - exact (moved_of_end obs' He).
Qed.

End Small.
