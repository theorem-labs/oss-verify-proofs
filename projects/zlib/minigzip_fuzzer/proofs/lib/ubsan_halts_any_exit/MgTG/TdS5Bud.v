(** * MgTG.TdS5Bud —         (minigzip (b), 2026-11-03): an S5 session's output bound, from piece E's budget

    [GzDA.E_Inst.gd_E1] (deflate's per-call budget law, at [dinvq]; [GzDA.E_Pot.ebud]) read on [MgS5Sess.s5_call]:
    - [s5_call_bud]: a Z_NO_FLUSH or Z_FINISH call writes at most the budget it spends plus 12 per byte it uses;
    - [s5_run_bud]: so a run of such calls from a [dinvq] state writes at most its budget plus 12 per byte fed;
    - [s5_dout]: from deflateInit2's state (budget 23, [GzDA.E_Reset.ebud_fresh]; [dinvq] at a level and strategy in
      range), fed at most MG_MAXSIZE bytes, at most [S5B] = 23 + 12 * MG_MAXSIZE bytes.
    This is the output bound TdGzWrite's deflate loop takes as [DOUT] (fit item 3 of                             ):
    the facts were already proved for gzio (GzDA/E_Inst), so it needs no new deflate work. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz Br_dpq DA_PathBr E_Pot E_Core E_Reset E_Inst.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DSpecsI.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess MgS5Call.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma zlen_app_b3 : forall (a b : list Z), zlen (a ++ b) = zlen a + zlen b.
Proof. intros a b. unfold zlen. rewrite length_app. lia. Qed.

Lemma zlen_skipn_b3 : forall (l : list Z) k, 0 <= k <= zlen l -> zlen (skipn (Z.to_nat k) l) = zlen l - k.
Proof. intros l k H. unfold zlen in *. rewrite length_skipn. lia. Qed.

Lemma zlen_nn_b3 : forall (l : list Z), 0 <= zlen l.
Proof. intros l. unfold zlen. lia. Qed.

(** The two flushes a minigzip session uses. *)
Definition nf_or_fin (fl : Z) : Prop := fl = Z_NO_FLUSH \/ fl = Z_FINISH.

Lemma nf_or_fin_range : forall fl, nf_or_fin fl -> 0 <= fl <= Z_BLOCK.
Proof. intros fl [-> | ->]; vm_compute; split; intro H; discriminate H. Qed.

Lemma nf_or_fin_echarge : forall fl, nf_or_fin fl -> echarge fl = 0.
Proof. intros fl [-> | ->]; reflexivity. Qed.

(** One call: the output and the budget left are at most the budget plus 12 per byte used. *)
Lemma s5_call_bud : forall (x : deflate_state) (inb : list Z) (ao fl : Z),
  dinvq x -> zlen inb < 2 ^ 31 -> 0 <= ao < 2 ^ 31 -> nf_or_fin fl ->
  zlen (s5_out (fst (s5_call x inb ao fl))) + ebud (fst (s5_call x inb ao fl))
    <= ebud x + 12 * s5_used (fst (s5_call x inb ao fl))
  /\ 0 <= ebud (fst (s5_call x inb ao fl)).
Proof.
  intros x inb ao fl Hq Hl Ha Hf.
  pose proof (gd_E1 unit (mkDState x tt tt tt tt tt) inb ao fl Hq (nf_or_fin_range fl Hf) Hl Ha) as E.
  rewrite gd_deflate_s5 in E. cbv beta iota in E. cbn [dd_x set_dx] in E.
  rewrite (nf_or_fin_echarge fl Hf) in E. destruct E as [E1 E2]. unfold zlen. split; lia.
Qed.

(** A run: the output, the budget left and 12 per unread byte are at most the budget plus 12 per byte fed. *)
Lemma s5_run_bud : forall (ops : list s5op) (x : deflate_state) (u : list Z) (xe : deflate_state)
    (ue codes outs : list Z),
  dinvq x -> 0 <= ebud x ->
  Forall (fun o => 0 <= op_ao o < 2 ^ 31 /\ nf_or_fin (op_flush o)) ops ->
  zlen u + zlen (s5_fed ops) < 2 ^ 31 ->
  s5_run x u ops = (xe, ue, codes, outs) ->
  zlen outs + ebud xe + 12 * zlen ue <= ebud x + 12 * (zlen u + zlen (s5_fed ops)) /\ 0 <= ebud xe.
Proof.
  induction ops as [|o ops IH]; intros x u xe ue codes outs Hq Hb Hops Hl E.
  - cbn [s5_run] in E. injection E as <- <- <- <-. change (s5_fed []) with (@nil Z).
    change (zlen (@nil Z)) with 0. split; lia.
  - inversion Hops as [|? ? [Hao Hfl] Hops']; subst.
    cbn [s5_run] in E.
    destruct (s5_run (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)))
                (skipn (Z.to_nat (s5_used (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)))))
                   (u ++ op_extra o)) ops) as [[[x2 u2] codes2] out2] eqn:E2.
    injection E as <- <- <- <-.
    change (s5_fed (o :: ops)) with (op_extra o ++ s5_fed ops) in Hl |- *.
    rewrite !zlen_app_b3 in Hl |- *.
    pose proof (zlen_nn_b3 u). pose proof (zlen_nn_b3 (op_extra o)). pose proof (zlen_nn_b3 (s5_fed ops)).
    assert (Hinb : zlen (u ++ op_extra o) < 2 ^ 31) by (rewrite zlen_app_b3; lia).
    pose proof (s5_call_facts x (u ++ op_extra o) (op_ao o) (op_flush o) Hq Hinb Hao
                  (nf_or_fin_range _ Hfl)) as F.
    cbv zeta in F. destruct F as (Fq & Fu & _).
    destruct (s5_call_bud x (u ++ op_extra o) (op_ao o) (op_flush o) Hq Hinb Hao Hfl) as [B1 B2].
    set (r1 := s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)) in *.
    assert (Hu2 : zlen (skipn (Z.to_nat (s5_used (fst r1))) (u ++ op_extra o))
                  = zlen (u ++ op_extra o) - s5_used (fst r1)) by (apply zlen_skipn_b3; lia).
    rewrite zlen_app_b3 in Hu2, Fu.
    destruct (IH (fst r1) (skipn (Z.to_nat (s5_used (fst r1))) (u ++ op_extra o)) x2 u2 codes2 out2 Fq B2 Hops'
                ltac:(rewrite Hu2; lia) E2) as [I1 I2].
    rewrite Hu2 in I1.
    split; [| exact I2].
    rewrite !zlen_app_b3. lia.
Qed.

(** One call's output is bytes ([DA_PathBr.deflate_core_dinv]'s [dpost_ok]; the set-up of [MgS5Call.s5_call_facts]). *)
Lemma s5_call_outb : forall (x : deflate_state) (inb : list Z) (ao fl : Z),
  dinvq x -> zlen inb < 2 ^ 31 -> 0 <= ao < 2 ^ 31 -> 0 <= fl <= Z_BLOCK ->
  Forall (fun b => 0 <= b < 256) (s5_out (fst (s5_call x inb ao fl))).
Proof.
  intros x inb ao fl HQ Hn Hao Hfl.
  set (zc := dcall (ds_strm x) inb ao).
  assert (Ezc : call_strm (ds_strm x) inb ao = cstrm_of_call zc) by reflexivity.
  assert (Hin : zc_input zc = map (fun v => v mod 256) inb) by reflexivity.
  assert (Hao' : zc_avail_out zc = ao) by reflexivity.
  assert (HL : zlength (zc_input zc) < 2 ^ 31) by (rewrite Hin, zlength_map_mod; exact Hn).
  assert (HA : zc_avail_out zc < 2 ^ 31) by (rewrite Hao'; lia).
  assert (HZ : dcall_wf zc).
  { unfold dcall_wf. split; [exact (dinv_zok x (proj1 HQ))|]. rewrite Hao', Hin, zlength_map_mod.
    split; [lia|]. split; [unfold zlen in *; lia| apply bytes_okP_map_mod]. }
  unfold s5_call. rewrite Ezc.
  destruct (deflate_core_dinv x zc fl (proj1 HQ) HZ Hfl HL HA) as (_ & _ & DP).
  unfold dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & _ & _ & _ & _ & OB & _).
  unfold s5_out. unfold cs_output in OB. rewrite rev_append_rev, app_nil_r in OB. exact OB.
Qed.

(** A run's output is bytes. *)
Lemma s5_run_outb : forall (ops : list s5op) (x : deflate_state) (u : list Z) (xe : deflate_state)
    (ue codes outs : list Z),
  dinvq x ->
  Forall (fun o => 0 <= op_ao o < 2 ^ 31 /\ nf_or_fin (op_flush o)) ops ->
  zlen u + zlen (s5_fed ops) < 2 ^ 31 ->
  s5_run x u ops = (xe, ue, codes, outs) ->
  Forall (fun b => 0 <= b < 256) outs.
Proof.
  induction ops as [|o ops IH]; intros x u xe ue codes outs Hq Hops Hl E.
  - cbn [s5_run] in E. injection E as <- <- <- <-. constructor.
  - inversion Hops as [|? ? [Hao Hfl] Hops']; subst.
    cbn [s5_run] in E.
    destruct (s5_run (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)))
                (skipn (Z.to_nat (s5_used (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)))))
                   (u ++ op_extra o)) ops) as [[[x2 u2] codes2] out2] eqn:E2.
    injection E as <- <- <- <-.
    change (s5_fed (o :: ops)) with (op_extra o ++ s5_fed ops) in Hl.
    rewrite !zlen_app_b3 in Hl.
    pose proof (zlen_nn_b3 u). pose proof (zlen_nn_b3 (op_extra o)). pose proof (zlen_nn_b3 (s5_fed ops)).
    assert (Hinb : zlen (u ++ op_extra o) < 2 ^ 31) by (rewrite zlen_app_b3; lia).
    pose proof (s5_call_facts x (u ++ op_extra o) (op_ao o) (op_flush o) Hq Hinb Hao
                  (nf_or_fin_range _ Hfl)) as F.
    cbv zeta in F. destruct F as (Fq & Fu & _).
    pose proof (s5_call_outb x (u ++ op_extra o) (op_ao o) (op_flush o) Hq Hinb Hao (nf_or_fin_range _ Hfl)) as B1.
    set (r1 := s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)) in *.
    assert (Hu2 : zlen (skipn (Z.to_nat (s5_used (fst r1))) (u ++ op_extra o))
                  = zlen (u ++ op_extra o) - s5_used (fst r1)) by (apply zlen_skipn_b3; lia).
    rewrite zlen_app_b3 in Hu2, Fu.
    pose proof (IH (fst r1) (skipn (Z.to_nat (s5_used (fst r1))) (u ++ op_extra o)) x2 u2 codes2 out2 Fq Hops'
                  ltac:(rewrite Hu2; lia) E2) as I1.
    apply Forall_app. split; [exact B1| exact I1].
Qed.

(** deflateInit2's state: its budget. *)
Lemma s5_dinit_bud : forall Gj cs lv st, ebud (dinitG2_of Gj cs lv st) = 23.
Proof. intros Gj cs lv st. apply ebud_fresh; reflexivity. Qed.

Definition S5B : Z := 23 + 12 * MG_MAXSIZE.

Lemma S5B_lt : S5B < 2 ^ 61.
Proof. unfold S5B, MG_MAXSIZE. lia. Qed.

(** TdGzWrite's [DOUT] at deflateInit2's state, the level and strategy in range. *)
Theorem s5_dout : forall (Gj : N -> Z -> Z) (cs : cstrm) (lv st : Z), 0 <= lv <= 9 -> 0 <= st <= 4 ->
  forall (ops : list s5op) (x : deflate_state) (u codes outs : list Z),
  s5_run (dinitG2_of Gj cs lv st) [] ops = (x, u, codes, outs) ->
  Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ op_flush o = Z_NO_FLUSH) ops ->
  zlen (s5_fed ops) <= MG_MAXSIZE -> zlen outs <= S5B.
Proof.
  intros Gj cs lv st Hlv Hst ops x u codes outs E Hops Hf.
  assert (Hq : dinvq (dinitG2_of Gj cs lv st)) by (unfold dinitG2_of; apply dinvq_init; [exact Hlv| exact Hst]).
  assert (Hops' : Forall (fun o => 0 <= op_ao o < 2 ^ 31 /\ nf_or_fin (op_flush o)) ops).
  { eapply Forall_impl; [| exact Hops]. intros o [H1 H2]. split; [lia| left; exact H2]. }
  destruct (s5_run_bud ops (dinitG2_of Gj cs lv st) [] x u codes outs Hq ltac:(rewrite s5_dinit_bud; lia) Hops'
              ltac:(change (zlen (@nil Z)) with 0; unfold MG_MAXSIZE in Hf; lia) E) as [H1 H2].
  rewrite s5_dinit_bud in H1. change (zlen (@nil Z)) with 0 in H1. pose proof (zlen_nn_b3 u).
  unfold S5B. lia.
Qed.

(** #2049 (       m5): [s5_dout] for a run of Z_NO_FLUSH and Z_FINISH calls (gzclose's last calls too): the size
    bound the write path needs for lps's position test (a write ending past 2^63 - 1 is refused). NEW. *)
Theorem s5_dout2 : forall (Gj : N -> Z -> Z) (cs : cstrm) (lv st : Z), 0 <= lv <= 9 -> 0 <= st <= 4 ->
  forall (ops : list s5op) (x : deflate_state) (u codes outs : list Z),
  s5_run (dinitG2_of Gj cs lv st) [] ops = (x, u, codes, outs) ->
  Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops ->
  zlen (s5_fed ops) <= MG_MAXSIZE -> zlen outs <= S5B.
Proof.
  intros Gj cs lv st Hlv Hst ops x u codes outs E Hops Hf.
  assert (Hq : dinvq (dinitG2_of Gj cs lv st)) by (unfold dinitG2_of; apply dinvq_init; [exact Hlv| exact Hst]).
  assert (Hops' : Forall (fun o => 0 <= op_ao o < 2 ^ 31 /\ nf_or_fin (op_flush o)) ops).
  { eapply Forall_impl; [| exact Hops]. intros o [H1 H2]. split; [lia| exact H2]. }
  destruct (s5_run_bud ops (dinitG2_of Gj cs lv st) [] x u codes outs Hq ltac:(rewrite s5_dinit_bud; lia) Hops'
              ltac:(change (zlen (@nil Z)) with 0; unfold MG_MAXSIZE in Hf; lia) E) as [H1 H2].
  rewrite s5_dinit_bud in H1. change (zlen (@nil Z)) with 0 in H1. pose proof (zlen_nn_b3 u).
  unfold S5B. lia.
Qed.
