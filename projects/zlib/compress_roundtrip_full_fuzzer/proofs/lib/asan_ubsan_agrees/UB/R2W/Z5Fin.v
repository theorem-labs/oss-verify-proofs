(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of            (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.Z5Fin — Z1 from S2, every window answer (pc-inflate,           ; Z1's 5d)

    [Z1_full]: Z1's five conclusions for any session, from S2_stmt. A session with no NULL answer that matters is its
    granted twin (UB.R2W.Z5Z1.Z1_granted). Otherwise it is its granted twin up to the first call that asks for the window,
    has none, and gets NULL; that call and every later one return Z_MEM_ERROR, and the output is the granted twin's
    up to that call (       's UB.R2.ZB3Null.zi_run_den). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZB3Null.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Den.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Z1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2n.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRet.
Import ListNotations.
Local Open Scope Z_scope.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section Fin.
Context {ptr : Type}.

Lemma zi_fed_app : forall (a b : list (@ziop ptr)), zi_fed (a ++ b) = zi_fed a ++ zi_fed b.
Proof. intros a b. unfold zi_fed. rewrite map_app, concat_app. reflexivity. Qed.
Lemma zi_fed_cons : forall (o : @ziop ptr) l, zi_fed (o :: l) = zop_extra o ++ zi_fed l.
Proof. intros. reflexivity. Qed.
Lemma zi_fed_nil : zi_fed (@nil (@ziop ptr)) = [].
Proof. reflexivity. Qed.

Lemma zi_run_len : forall ops (i : istate ptr) u i' u' c o, zi_run i u ops = (i', u', c, o) ->
  zlength u' <= zlength (u ++ zi_fed ops).
Proof.
  induction ops as [|o0 ops IH]; intros i u i' u' c o E.
  - cbn in E. injection E as _ <- _ _. rewrite app_nil_r. lia.
  - cbn [zi_run] in E. revert E.
    destruct (zi_step i (u ++ zop_extra o0) (zop_ao o0) (zop_alloc o0)) as [[[[i1 us] ob] rc] m]. cbv beta iota.
    destruct (zi_run i1 (skipn (Z.to_nat us) (u ++ zop_extra o0)) ops) as [[[i2 u2] c2] o2] eqn:R. intros E.
    injection E as _ <- _ _. pose proof (IH _ _ _ _ _ _ R) as L.
    pose proof (zlength_skipn_le (Z.to_nat us) (u ++ zop_extra o0)) as L2.
    change (zi_fed (o0 :: ops)) with (zop_extra o0 ++ zi_fed ops). rewrite app_assoc.
    rewrite !zlength_app in *. lia.
Qed.

(** I4a: the distance bound D and the session's window WB; any start handle with i0's facts (UB.R2W.ZS2n.HStart). *)
Variables (D WB : Z).
(** Z5Z1's granted sessions, gathered. *)
Variable GR : forall (i : istate ptr) (F x : list Z) (ops : list ziop) (i' : istate ptr) (u codes outs : list Z),
    UB.R2W.ZS2n.HStart WB i -> UB.R2W.ZS2n.zdecH i F x -> UB.R2W.ZS2n.BaseD D i F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    (exists rest, zi_fed ops ++ rest = F) ->
    Forall (fun o => 0 < zop_ao o < 2 ^ 64) ops ->
    Forall (fun o => zlength x + zop_ao o < 2 ^ 64) ops ->
    Forall (fun o => zop_alloc o <> None) ops ->
    zi_run i [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zi_fed ops = F)
    /\ (zi_fed ops = F -> u = [] -> In Z_STREAM_END codes).

Theorem Z1_fullH : forall (i : istate ptr) (F x : list Z) (ops : list ziop) (i' : istate ptr) (u codes outs : list Z),
  UB.R2W.ZS2n.HStart WB i -> UB.R2W.ZS2n.zdecH i F x -> UB.R2W.ZS2n.BaseD D i F x ->
  Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
  (exists rest, zi_fed ops ++ rest = F) ->
  Forall (fun o => 0 < zop_ao o < 2 ^ 64) ops ->
  Forall (fun o => zlength x + zop_ao o < 2 ^ 64) ops ->
  zi_run i [] ops = (i', u, codes, outs) ->
  (Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END \/ c = Z_MEM_ERROR) codes
   /\ (Forall (fun o => zop_alloc o <> None) ops -> ~ In Z_MEM_ERROR codes))
  /\ (exists y, outs ++ y = x)
  /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zi_fed ops = F)
  /\ (zi_fed ops = F -> u = [] -> In Z_STREAM_END codes \/ In Z_MEM_ERROR codes).
Proof.
  intros i F x ops i' u codes outs HS Dd HBs HB HL Hf Hao Hx Er.
  (* route (b) (         ): izc_ok leaves 4 bytes of room, which HL does not give; the one call reaching
     Z_STREAM_END says F has them (a failing izc_ok returns at once, with another code) *)
  assert (HL4 : zlength F + 4 < rt_bud).
  { destruct (Dd (ii_s i, @nil Z)) as (i1 & msg & EZ).
    destruct (Z.ltb_spec (zlength F + 4) (rt_bud)) as [X | X]; [exact X|]. exfalso.
    assert (Hko : izc_ok F (zlength x) = false)
      by (unfold izc_ok; unfold zlength in X; rewrite (proj2 (Z.ltb_ge _ _) X); reflexivity).
    unfold zi_step in EZ. rewrite Hko in EZ. cbn [negb] in EZ. injection EZ as _ _ _ ER _. discriminate ER. }
  set (d := (ii_s i, @nil Z)).
  assert (G : forall ops0 i0' u0 c0 o0, (exists rest, zi_fed ops0 ++ rest = F) ->
            Forall (fun o => 0 < zop_ao o < 2 ^ 64) ops0 -> Forall (fun o => zlength x + zop_ao o < 2 ^ 64) ops0 ->
            zi_run i [] (map (grant d) ops0) = (i0', u0, c0, o0) ->
            Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) c0
            /\ (exists y, o0 ++ y = x)
            /\ (In Z_STREAM_END c0 -> o0 = x /\ u0 = [] /\ zi_fed ops0 = F)
            /\ (zi_fed ops0 = F -> u0 = [] -> In Z_STREAM_END c0)).
  { intros ops0 i0' u0 c0 o0 Hf0 Ha0 Hx0 E0.
    rewrite <- (zi_fed_grant d ops0). rewrite <- (zi_fed_grant d ops0) in Hf0.
    exact (GR i F x (map (grant d) ops0) i0' u0 c0 o0 HS Dd HBs HB HL Hf0 (grant_ao d ops0 Ha0) (grant_x d x ops0 Hx0)
             (grant_some d ops0) E0). }
  destruct (split_den d ops i [])
    as [Eq | (ops1 & o & ops2 & n & i1 & u1 & c1 & o1 & -> & Hn & R1 & R1g & W1 & A1)].
  - rewrite Eq in Er. destruct (G ops i' u codes outs Hf Hao Hx Er) as (C1 & C2 & C3 & C4).
    split; [split|].
    + eapply Forall_impl; [| exact C1]. intros c Hc. cbv beta in Hc |- *.
      destruct Hc as [H|[H|H]]; [left | right; left | right; right; left]; exact H.
    + intros _ Hm. rewrite Forall_forall in C1. destruct (C1 _ Hm) as [X | [X | X]]; cbv in X; discriminate X.
    + split; [exact C2|]. split; [exact C3|]. intros Hfed Hu. left. exact (C4 Hfed Hu).
  - rewrite zi_run_app, R1 in Er. cbv beta iota in Er.
    revert Er. destruct (zi_run i1 u1 (o :: ops2)) as [[[i2 u2] c2] o2] eqn:R2. intros Er. injection Er as <- <- <- <-.
    destruct Hf as (rest & Hf). rewrite <- Hf in HL, HL4.
    assert (Hlen : zlength (u1 ++ zi_fed (o :: ops2)) + 4 < rt_bud).
    { pose proof (zi_run_len ops1 i [] i1 u1 c1 o1 R1) as L. cbn [app] in L.
      rewrite zi_fed_app, !zlength_app in HL4. rewrite zlength_app. pose proof (zlength_nonneg rest). lia. }
    apply Forall_app in Hao as (Hao1 & Hao2). apply Forall_app in Hx as (Hx1 & Hx2).
    assert (Hops : Forall (fun o => 0 <= zop_ao o < 2 ^ 64) (o :: ops2)).
    { eapply Forall_impl; [| exact Hao2]. intros o0 Ho0. cbv beta in Ho0 |- *. lia. }
    destruct (zi_run_den i1 u1 o ops2 n W1 Hn Hlen Hops A1 i2 u2 c2 o2 R2) as (C2 & _ & _ & _ & K).
    destruct (zi_step i1 (u1 ++ zop_extra o) (zop_ao o) (Some d)) as [[[[ig ug] og] cg] mg] eqn:Gs.
    destruct (K (fst d) (snd d) ig ug og cg mg Gs) as (Eo & Eu).
    assert (Rg : zi_run i [] (map (grant d) (ops1 ++ [o]))
                 = (ig, skipn (Z.to_nat ug) (u1 ++ zop_extra o), c1 ++ [cg], o1 ++ (og ++ []))).
    { rewrite map_app, zi_run_app, R1g. cbv beta iota. cbn [map zi_run].
      change (zop_extra (grant d o)) with (zop_extra o). change (zop_ao (grant d o)) with (zop_ao o).
      replace (zop_alloc (grant d o)) with (Some d) by (unfold grant; cbn; rewrite Hn; reflexivity).
      rewrite Gs. cbv beta iota. cbn [zi_run]. reflexivity. }
    rewrite !app_nil_r in Rg.
    assert (Hf1 : exists rest1, zi_fed (ops1 ++ [o]) ++ rest1 = F).
    { exists (zi_fed ops2 ++ rest). rewrite <- Hf. rewrite !zi_fed_app, !zi_fed_cons, zi_fed_nil.
      rewrite app_nil_r, !app_assoc. reflexivity. }
    assert (Ha1 : Forall (fun o => 0 < zop_ao o < 2 ^ 64) (ops1 ++ [o])).
    { apply Forall_app. split; [exact Hao1|]. inversion Hao2; subst. constructor; [assumption | constructor]. }
    assert (Hx1' : Forall (fun o => zlength x + zop_ao o < 2 ^ 64) (ops1 ++ [o])).
    { apply Forall_app. split; [exact Hx1|]. inversion Hx2; subst. constructor; [assumption | constructor]. }
    destruct (G (ops1 ++ [o]) _ _ _ _ Hf1 Ha1 Hx1' Rg) as (C1g & C2g & C3g & C4g).
    subst o2 u2 c2.
    split; [split|].
    + apply Forall_app. split.
      * apply Forall_app in C1g as (C1g & _). eapply Forall_impl; [| exact C1g]. intros c Hc. cbv beta in Hc |- *.
        destruct Hc as [H|[H|H]]; [left | right; left | right; right; left]; exact H.
      * apply Forall_forall. intros c Hc. apply repeat_spec in Hc. subst c. right; right; right; reflexivity.
    + intros Hall. exfalso. apply Forall_app in Hall as (_ & Hall). inversion Hall; subst. contradiction.
    + split; [exact C2g|]. split.
      * intros Hin. apply in_app_or in Hin as [Hin | Hin].
        -- destruct (C3g (in_or_app _ _ _ (or_introl Hin))) as (Ox & U0 & Fd).
           assert (E2 : zi_fed ops2 = []).
           { rewrite <- Fd in Hf. rewrite !zi_fed_app, !zi_fed_cons, zi_fed_nil in Hf.
             apply (f_equal (@length Z)) in Hf. rewrite !length_app in Hf. cbn [length] in Hf.
             apply length_zero_iff_nil. lia. }
           split; [exact Ox|]. split; [rewrite U0, E2; reflexivity|].
           rewrite <- Fd. rewrite !zi_fed_app, !zi_fed_cons, zi_fed_nil, E2. reflexivity.
        -- apply repeat_spec in Hin. discriminate Hin.
      * intros _ _. right. apply in_or_app. right. cbn. left. reflexivity.
Qed.

End Fin.

(** Z1 at every window (I4a), with        's room hypothesis (YES       ): from any start handle with i0's facts at
    wbits WB, a one call that decodes F to x and whose run is within D, every session agrees with that call. *)
Definition Z1W_stmt {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops : list ziop) (i' : istate ptr) (u codes outs : list Z),
    UB.R2W.ZS2n.HStart WB i -> UB.R2W.ZS2n.zdecH i F x -> UB.R2W.ZS2n.BaseD D i F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    (exists rest, zi_fed ops ++ rest = F) ->
    Forall (fun o => 0 < zop_ao o < 2 ^ 64) ops ->
    Forall (fun o => zlength x + zop_ao o < 2 ^ 64) ops ->
    zi_run i [] ops = (i', u, codes, outs) ->
    (Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END \/ c = Z_MEM_ERROR) codes
     /\ (Forall (fun o => zop_alloc o <> None) ops -> ~ In Z_MEM_ERROR codes))
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zi_fed ops = F)
    /\ (zi_fed ops = F -> u = [] -> In Z_STREAM_END codes \/ In Z_MEM_ERROR codes).

Theorem Z1W_final : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> UB.R2W.ZS2n.TRAV -> leave_ui_stmt ->
  forall ptr : Type, (Z1W_stmt (ptr := ptr)) D WB.
Proof.
  intros D WB HWB HDW T L ptr. pose proof (UB.R2W.ZS2n.S2_finalW D WB HWB HDW T L ptr) as S2.
  destruct T as (TGZ & TPH & TPHC & _ & _ & _ & _ & _ & _ & TKEEP & _).
  pose proof (UB.R2W.ZS2n.KEEP_at TKEEP WB ltac:(lia)) as K.
  intros i F x ops i' u codes outs HS Dd HBs HB HL Hf Hao Hx Er.
  exact (Z1_fullH D WB (UB.R2W.Z5Z1.Z1_grantedH WB HWB L TGZ TPH TPHC K D S2) i F x ops i' u codes outs HS Dd HBs HB HL Hf
           Hao Hx Er).
Qed.

(** TRAV's last fact, T_RETRET, holds for every machine and flush (UB.R2.ZRet.RETRET_dispatch). *)
Lemma T_RETRET_ok : UB.R2W.ZS2n.T_RETRET.
Proof. intros w rc w1 E. exact (UB.R2.ZRet.RETRET_dispatch _ _ w rc w1 E). Qed.

(** TRAV without T_RETRET:        's fourteen traversal facts. *)
Definition TRAV14 : Prop :=
  UB.R2W.ZS2n.T_GZ /\ UB.R2W.ZS2n.T_PH /\ UB.R2W.ZS2n.T_PHC /\ UB.R2W.ZS2n.T_WIN /\ UB.R2W.ZS2n.T_OF /\ UB.R2W.ZS2n.T_PRE /\ UB.R2W.ZS2n.T_QH /\ UB.R2W.ZS2n.T_partner
  /\ UB.R2W.ZS2n.T_exit /\ UB.R2W.ZS2n.T_KEEP /\ UB.R2W.ZS2n.T_RET /\ UB.R2W.ZS2n.T_NOIN /\ UB.R2W.ZS2n.T_LEAVELEN /\ UB.R2W.ZS2n.T_more.

Lemma TRAV_of_14 : TRAV14 -> UB.R2W.ZS2n.TRAV.
Proof.
  intros (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14).
  exact (conj T1 (conj T2 (conj T3 (conj T4 (conj T5 (conj T6 (conj T7 (conj T8 (conj T9 (conj T10 (conj T11
           (conj T12 (conj T13 (conj T14 T_RETRET_ok)))))))))))))).
Qed.

Theorem Z1W_final14 : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV14 -> leave_ui_stmt ->
  forall ptr : Type, (Z1W_stmt (ptr := ptr)) D WB.
Proof. intros D WB HWB HDW T L. exact (Z1W_final D WB HWB HDW (TRAV_of_14 T) L). Qed.

End RtBudS.
