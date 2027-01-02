(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* p2u-port (       ): ZL2L/RtEnvLXClient.v                                  -> ZL2L/RtEnvLXClientU.v *)
(** * ZL2L.RtEnvLXClientU — the M2 files' client and frame laws (RtM3's L_fdrop / L_fclient / L_cmono / L_csub /
      L_cframe / L_cown, and the M2 step files' L_cstate / L_cwl / L_fdrop2) at zlib-98kb's round-trip instance,
      RtEnvLXU r2's [rt_env] / [rt_frame] / [rt_client] (          ,           ;           s2b, "m3 at RtEnvLXU").
      NEW.  On ZL2L/RtEnvLawsU' helpers (rt_block, rt_sep, fp_of_rblk, outside_rin, stk_wmono_r) and W5P/P/Zh_kit's
      lx_env_munch / lx_pres_of_munch / lx_pres_sub, as RtEnvLawsU proves GzEnvLaws' env_laws.
    r1 (          ,           ,           s1): over RtEnvLXU r3, whose [rt_client] has a third case, an empty range
    in the image's static data.  [rx_csub] and [rx_fclient] take the case directly; [rx_cwl] drops the empty client
    ranges from the write list first ([outside_filter_ne]): an empty range is no write, and lx's
    [rclient_write_ok] does not admit every static address. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec ubsan_halts.Lib.Ceiling ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface ubsan_halts.Malloc.CeilWin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2L.RtEnvLawsU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageU.rtu_psegs.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].

Lemma outside_app_x : forall W1 W2 a, outside W1 a /\ outside W2 a -> outside (W1 ++ W2) a.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 a [H1 H2]; cbn [app outside] in *; [exact H2|].
  destruct H1 as [K H1]. split; [exact K| exact (IH W2 a (conj H1 H2))].
Qed.

Lemma outside_app_l : forall W1 W2 a, outside (W1 ++ W2) a -> outside W1 a /\ outside W2 a.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 a H; cbn [app outside] in *; [split; [exact I| exact H]|].
  destruct H as [K H]. destruct (IH W2 a H) as [H1 H2]. split; [split; [exact K| exact H1]| exact H2].
Qed.

(** empty ranges are no writes: a footprint may drop them *)
Lemma outside_filter_ne : forall X a, outside (List.filter (fun iv : Z * Z => fst iv <? snd iv) X) a -> outside X a.
Proof.
  induction X as [|[l h] X IH]; intros a H; [exact I|].
  change (outside ((l, h) :: X) a) with (~ (l <= a < h) /\ outside X a).
  change (outside (if l <? h then (l, h) :: List.filter (fun iv : Z * Z => fst iv <? snd iv) X
                   else List.filter (fun iv : Z * Z => fst iv <? snd iv) X) a) in H.
  revert H. destruct (l <? h) eqn:E; intros H.
  - change (outside ((l, h) :: List.filter (fun iv : Z * Z => fst iv <? snd iv) X) a)
      with (~ (l <= a < h) /\ outside (List.filter (fun iv : Z * Z => fst iv <? snd iv) X) a) in H.
    destruct H as [H1 H2]. split; [exact H1| exact (IH a H2)].
  - apply Z.ltb_ge in E. split; [std_lia__| exact (IH a H)].
Qed.

Lemma forall_filter_ne : forall (P : Z * Z -> Prop) X, Forall P X ->
  Forall (fun iv => P iv /\ fst iv < snd iv) (List.filter (fun iv : Z * Z => fst iv <? snd iv) X).
Proof.
  intros P X H. induction H as [|iv X Hiv HX IH]; [constructor|].
  change (List.filter (fun iv0 : Z * Z => fst iv0 <? snd iv0) (iv :: X))
    with (if fst iv <? snd iv then iv :: List.filter (fun iv0 : Z * Z => fst iv0 <? snd iv0) X
          else List.filter (fun iv0 : Z * Z => fst iv0 <? snd iv0) X).
  destruct (fst iv <? snd iv) eqn:E; [|exact IH].
  apply Z.ltb_lt in E. constructor; [exact (conj Hiv E)| exact IH].
Qed.

Lemma rin_app_or : forall X1 X2 a, rin_ivs (X1 ++ X2) a -> rin_ivs X1 a \/ rin_ivs X2 a.
Proof.
  induction X1 as [|iv X1 IH]; intros X2 a H; cbn [app rin_ivs] in *; [right; exact H|].
  destruct H as [H|H]; [left; left; exact H|]. destruct (IH X2 a H) as [K|K]; [left; right; exact K| right; exact K].
Qed.

Lemma rin_none : forall X a, Forall (fun iv => a < fst iv \/ snd iv <= a) X -> ~ rin_ivs X a.
Proof.
  induction X as [|iv X IH]; intros a H; cbn [rin_ivs]; [tauto|].
  inversion H as [|? ? H1 H2]; subst. intros [K|K]; [lia| exact (IH a H2 K)].
Qed.

Lemma rin_in : forall X a, rin_ivs X a -> exists iv, In iv X /\ fst iv <= a < snd iv.
Proof.
  induction X as [|iv X IH]; intros a H; cbn [rin_ivs] in H; [contradiction|].
  destruct H as [H|H]; [exists iv; split; [left; reflexivity| exact H]|].
  destruct (IH a H) as (iv' & Hi & Ha). exists iv'. split; [right; exact Hi| exact Ha].
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma rx_cmono : forall c s sp sp' a n,
  rt_client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> rt_client c s sp' a n.
Proof. intros c s sp sp' a n [[H1 H2]|H] Hsp; [left; lia| right; exact H]. Qed.

Lemma rx_cstate : forall c s s' sp a n, rt_client c s sp a n -> rt_client c s' sp a n.
Proof. intros c s s' sp a n H. exact H. Qed.

Lemma rx_csub : forall c s sp A n A2 n2, rt_client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  rt_client c s sp A2 n2.
Proof.
  intros c s sp A n A2 n2 [[H1 H2]|[(b & Hb & H1 & H2)|(E0 & H1 & H2)]] K1 K2 K3; [left; lia| |].
  - right; left. exists b. split; [exact Hb| lia].
  - right; right. split; [lia| split; lia].
Qed.

Lemma rx_cframe : forall c s m O (sp : word) tp lo s' (sp' : word) A n,
  rt_env c s m O sp tp lo -> bv_unsigned sp' <= A -> A + n <= bv_unsigned sp -> rt_client c s' sp' A n.
Proof.
  intros c s m O sp tp lo s' sp' A n [(errv & ENV) _] H1 H2.
  pose proof ENV as (_ & _ & _ & _ & _ & _ & SPB & _). left. lia.
Qed.

Lemma rx_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  rt_env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> rt_client c s fp A n.
Proof.
  intros c s0 s m O sp tp lo fp A n [(errv & ENV) _] H1 H2.
  pose proof ENV as (_ & _ & _ & _ & _ & _ & SPB & _). left. lia.
Qed.

Lemma rx_fclient : forall c s s' m m' sp X a n,
  rt_frame c s s' m m' sp X -> rt_client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  GzCall.agree_on m m' a n /\ rt_client c s' sp a n.
Proof.
  intros c s s' m m' sp X a n (P & _) Hc Ho. split; [| exact Hc].
  intros x Hx. pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. change (Z.of_N 64) with 64 in R.
  assert (LC : lx_client (rc_lb c) (bv_unsigned sp) X (bv_unsigned x)).
  { split; [exact (proj1 (outside_rin X _) (Ho _ Hx))|].
    destruct Hc as [[H1 H2]|[(b & Hb & H1 & H2)|(E0 & _ & _)]]; [left; lia| |exfalso; lia].
    right; left. exists b. split; [exact Hb| lia]. }
  destruct (P (bv_unsigned x) ltac:(lia) LC) as [E _].
  unfold wa in E. rewrite Z_to_bv_bv_unsigned in E. exact E.
Qed.

(** a byte the caller keeps lies outside the free stack [lo, sp) *)
Lemma rx_kept_not_free : forall c s0 m0 O sp0 tp lo (sp : word) a,
  rt_env c s0 m0 O sp0 tp lo ->
  (bv_unsigned sp <= a \/ in_block (rc_lb c) a \/ ((symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < 0x40000 /\ ~ ralloc_static a)) ->
  bv_unsigned sp <= a \/ a < lo.
Proof.
  intros c s0 m0 O sp0 tp lo sp a [E _] Hc.
  pose proof E as (errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LOG & _).
  try (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.GLOBALS_TOP in LOG).
  destruct Hc as [Hc|[(b & Hb & Hab)|(Hs & _)]]; [left; exact Hc| |right; lia].
  destruct (rt_block c s0 m0 O sp0 tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & _).
  right. lia.
Qed.

Lemma rx_fdrop : forall c s s' m m' sp X, rt_frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, rt_env c s0 m0 O sp0 tp lo
                             /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  rt_frame c s s' m m' sp [].
Proof.
  intros c s s' m m' sp X (P & S1 & S2) (s0 & m0 & O & sp0 & tp & lo & E & HX).
  split; [| exact (conj S1 S2)].
  eapply lx_pres_sub; [exact P|]. intros a (_ & Hc). split; [| exact Hc].
  apply rin_none. eapply Forall_impl; [| exact HX]. intros [l h] [Hl Hh]. cbn [fst snd] in *.
  destruct (rx_kept_not_free c s0 m0 O sp0 tp lo sp a E Hc); lia.
Qed.

Lemma rx_fdrop2 : forall c s s' m m' sp X1 X2, rt_frame c s s' m m' sp (X1 ++ X2) ->
  (exists s0 m0 O sp0 tp lo, rt_env c s0 m0 O sp0 tp lo
                             /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X2) ->
  rt_frame c s s' m m' sp X1.
Proof.
  intros c s s' m m' sp X1 X2 (P & S1 & S2) (s0 & m0 & O & sp0 & tp & lo & E & HX).
  split; [| exact (conj S1 S2)].
  eapply lx_pres_sub; [exact P|]. intros a (Hn & Hc). split; [| exact Hc].
  intros Hin. destruct (rin_app_or X1 X2 a Hin) as [K|K]; [exact (Hn K)|].
  revert K. apply rin_none. eapply Forall_impl; [| exact HX]. intros [l h] [Hl Hh]. cbn [fst snd] in *.
  destruct (rx_kept_not_free c s0 m0 O sp0 tp lo sp a E Hc); lia.
Qed.

(** writes in the free stack, in client ranges and in the owned blocks keep [env]; the client ranges are the
    frame (RtM2DStep / RtM2DStepF's L_cwl) *)
Lemma rx_cwl : forall c s m m' O sp tp lo (Xc : list (Z * Z)),
  rt_env c s m O sp tp lo -> Forall (fun iv => rt_client c s sp (fst iv) (snd iv - fst iv)) Xc ->
  munch ((lo, bv_unsigned sp) :: Xc ++ fp_of raddr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  rt_env c s m' O sp tp lo /\ rt_frame c s s m m' sp Xc.
Proof.
  intros c s m m' O sp tp lo Xc [E LOSP] HXc MU WM MI'. pose proof E as (errv & ENV).
  pose proof ENV as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI).
  try (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.GLOBALS_TOP in LOG).
  pose proof (forall_filter_ne _ Xc HXc) as HXn.
  assert (MUn : munch ((lo, bv_unsigned sp) :: List.filter (fun iv : Z * Z => fst iv <? snd iv) Xc ++ fp_of raddr O) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [K Hx].
    split; [exact K|]. destruct (outside_app_l _ _ _ Hx) as [H1 H2].
    apply outside_app_x. split; [exact (outside_filter_ne _ _ H1)| exact H2]. }
  split.
  - split; [| exact LOSP]. exists errv.
    eapply lx_env_munch; [exact RHEAP_frame_proof| exact ENV| exact MUn| exact WM| exact MI'
                         | exact (stk_wmono_r _ _ _ _ ST WM)| exact SPB| |].
    + constructor; [left; cbn [fst]; lia|]. apply Forall_app. split.
      * eapply Forall_impl; [| exact HXn]. intros [A2 B2] [Hc HN]. cbn [fst snd] in *. unfold rclient_write_ok.
        cbn [fst snd].
        destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|(E0 & _ & _)]]; [left; lia| |exfalso; lia].
        right; right. exists b2. split; [apply in_or_app; right; exact Hb2| lia].
      * apply Forall_forall. intros iv Hiv. destruct (fp_of_rblk O iv Hiv) as (b & Hb & ->). right; right.
        exists b. split; [apply in_or_app; left; exact Hb| cbn [fst snd]; lia].
    + intros a Ha. cbn [outside]. split; [lia|]. apply outside_app_x. split.
      * apply (proj2 (outside_rin _ a)). apply rin_none. eapply Forall_impl; [| exact HXn].
        intros [A2 B2] [Hc HN]. cbn [fst snd] in *.
        destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|(E0 & _ & _)]]; [lia| |exfalso; lia].
        destruct (rt_block c s m O sp tp lo b2 E ltac:(apply in_or_app; right; exact Hb2)) as (_ & _ & K1 & K2).
        lia.
      * apply outside_of_forall_r. intros iv Hiv. destruct (fp_of_rblk O iv Hiv) as (b & Hb & ->). cbn [fst snd].
        destruct (rt_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2). lia.
  - split; [| split; reflexivity].
    eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a (Hx & Hc). cbn [outside]. split.
    + destruct (rx_kept_not_free c s m O sp tp lo sp a (conj E LOSP) Hc); lia.
    + apply outside_app_x. split; [exact (proj2 (outside_rin _ a) Hx)|].
      apply outside_of_forall_r. intros iv Hiv. destruct (fp_of_rblk O iv Hiv) as (b1 & Hb1 & ->). cbn [fst snd].
      destruct (rt_block c s m O sp tp lo b1 E ltac:(apply in_or_app; left; exact Hb1)) as (_ & _ & K1 & K2).
      destruct Hc as [Hc|[(b2 & Hb2 & Hab)|(Hs & _)]].
      * lia.
      * destruct (rt_sep c s m O sp tp lo b1 b2 E Hb1 Hb2); lia.
      * lia.
Qed.

End WithCeiling.
