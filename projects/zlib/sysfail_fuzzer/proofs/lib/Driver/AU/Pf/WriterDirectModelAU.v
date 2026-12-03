(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun GzWriteRunPf GzCompRunPf GzWritePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterContinuationAU.
Import ListNotations.
Open Scope Z_scope.

Lemma gwdA_granted_lt : forall (es : list ZHooksD.zev) (t : Z) (own granted : list N) (b : N),
  GzRunS.gz_events_ok t own granted es -> 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2 ^ 32 ->
  In b (GzRunS.gz_granted es) -> Z.of_N b < t + Z.of_nat (GzRunS.gz_ntick es).
Proof.
  induction es as [| e es IH]; intros t own granted b EV T0 TN HB; [destruct HB |].
  destruct e as [x r | i | x]; cbn [GzRunS.gz_events_ok GzRunS.gz_granted GzRunS.gz_ntick] in EV, HB, TN |- *.
  - destruct EV as (EX & EV).
    assert (EM : DslBytes.m32 (t + 1) = t + 1).
    { rewrite DslBytes.m32_mod. unfold DslBytes.two32. apply Z.mod_small. lia. }
    rewrite EM in EV. destruct HB as [EB | HB].
    + rewrite <- EB, EX, Z2N.id by lia. lia.
    + pose proof (IH (t + 1) own (x :: granted) b EV ltac:(lia) ltac:(lia) HB). lia.
  - destruct EV as (_ & EV).
    assert (EM : DslBytes.m32 (t + 1) = t + 1).
    { rewrite DslBytes.m32_mod. unfold DslBytes.two32. apply Z.mod_small. lia. }
    rewrite EM in EV. pose proof (IH (t + 1) own granted b EV ltac:(lia) ltac:(lia) HB). lia.
  - destruct EV as (_ & EV). exact (IH t own granted b EV T0 TN HB).
Qed.

Lemma gwdA_za_granted : forall (es : list ZHooksD.zev) (x : N) (req : Z),
  In (ZHooksD.ZA x req) es -> In x (GzRunS.gz_granted es).
Proof.
  induction es as [| e es IH]; intros x req H; [destruct H |].
  destruct H as [E | H].
  - subst e. cbn [GzRunS.gz_granted]. left. reflexivity.
  - destruct e as [y r | i | y]; cbn [GzRunS.gz_granted]; [right | |]; exact (IH x req H).
Qed.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

Lemma gwdA_size8 : forall g, gz_wok g -> gz_size g <> 0 -> 8 <= gz_size g.
Proof. intros g W NZ. pose proof W as (_ & W1 & _ & _ & _ & _ & _ & _ & _ & ZN). destruct (ZN NZ) as (SZ & _). lia. Qed.

Definition wdk (f : nat) (len put n : Z) (x : Z * gzst * list Z) (hk : GH) : SMG (Z * gzst) :=
  let '(r, g, src) := x in
  let k := n - gz_avail_in g in
  let g := gz_set_pos (SysState.s64 (gz_pos g + k)) g in
  let len := len - k in
  if r =? -1 then ZIface.sret (if gz_again g =? 0 then 0 else put - len, gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g))
  else if len =? 0 then ZIface.sret (put, gz_set_next_in (GpBuf 0) g)
  else wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f g src len put.

Lemma wdir_S_eq : forall (hk : GH) f g src len put,
  wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) g src len put
  = ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m (gz_set_avail_in (Z.min UINT_MAX len) g) src
                    ZW_NO_FLUSH)
      (fun x => wdk f len put (Z.min UINT_MAX len) x hk).
Proof. intros. reflexivity. Qed.

Lemma gwdA_loop_eq : forall (hk : GH) g src len, 0 < len < 2 ^ 31 ->
  wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len)) g src len len
  = ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m (gz_set_avail_in len g) src ZW_NO_FLUSH)
      (fun x => wdk (Z.to_nat len) len len len x hk).
Proof.
  intros hk g src len HL. rewrite wdir_S_eq.
  replace (Z.min UINT_MAX len) with len by (unfold UINT_MAX; lia). reflexivity.
Qed.

Lemma wdk_lfr : forall f len put n x, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => wdk f len put n x hk).
Proof.
  intros f len put n [[r g] src]. unfold wdk. cbv beta iota zeta.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret|].
  destruct (_ =? 0); [apply GzRunFacts.gz_lfr_ret| apply GzWriteRunPf.lfr_wdir_loop].
Qed.

Lemma gwdA_wdk_fail_eq : forall f len put n g2 src' (hk : GH),
  wdk f len put n (-1, g2, src') hk
  = ZIface.sret (if gz_again g2 =? 0 then 0 else put - (len - (n - gz_avail_in g2)),
                 gz_set_next_in (GpBuf 0)
                   (gz_set_avail_in 0 (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2))).
Proof. intros. reflexivity. Qed.

Lemma gwdA_wdk_done_eq : forall f len put n r g2 src' (hk : GH),
  r <> -1 -> len - (n - gz_avail_in g2) = 0 ->
  wdk f len put n (r, g2, src') hk
  = ZIface.sret (put, gz_set_next_in (GpBuf 0) (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2)).
Proof.
  intros f len put n r g2 src' hk Hr H0. unfold wdk. cbv beta iota zeta.
  rewrite (proj2 (Z.eqb_neq _ _) Hr), H0. reflexivity.
Qed.

Lemma gwdA_wdk_runL : forall f len put x own, fst (fst x) = 0 \/ fst (fst x) = -1 ->
  (fst (fst x) = 0 -> gz_avail_in (snd (fst x)) = 0) ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => wdk f len put len x hk) own (fun _ _ => True).
Proof.
  intros f len put [[r g] src] own RR DR. cbn [fst snd] in RR, DR.
  destruct RR as [R0 | R1]; subst r.
  - assert (E : forall hk : GH, wdk f len put len (0, g, src) hk
                 = ZIface.sret (put, gz_set_next_in (GpBuf 0)
                                       (gz_set_pos (SysState.s64 (gz_pos g + (len - gz_avail_in g))) g))).
    { intros hk. apply gwdA_wdk_done_eq; [discriminate |]. rewrite (DR eq_refl). lia. }
    intros gh SW.
    destruct (GzRunFacts.gz_runL_ret 1 1 ZHooksD.G0
                (put, gz_set_next_in (GpBuf 0) (gz_set_pos (SysState.s64 (gz_pos g + (len - gz_avail_in g))) g))
                own (fun _ _ => True) ltac:(lia) ltac:(lia) I gh SW) as (y & gh' & es & E1 & REST).
    exists y, gh', es. split; [| exact REST].
    exact (eq_trans (f_equal (fun k : SMG (Z * gzst) => k gh) (E HK)) E1).
  - intros gh SW.
    destruct (GzRunFacts.gz_runL_ret 1 1 ZHooksD.G0
                (if gz_again g =? 0 then 0 else put - (len - (len - gz_avail_in g)),
                 gz_set_next_in (GpBuf 0)
                   (gz_set_avail_in 0 (gz_set_pos (SysState.s64 (gz_pos g + (len - gz_avail_in g))) g)))
                own (fun _ _ => True) ltac:(lia) ltac:(lia) I gh SW) as (y & gh' & es & E1 & REST).
    exists y, gh', es. split; [| exact REST].
    exact (eq_trans (f_equal (fun k : SMG (Z * gzst) => k gh) (gwdA_wdk_fail_eq f len put len g src HK)) E1).
Qed.

Definition wk3 (a : Z) (src : list Z) (len : Z) (x : Z * gzst * list Z) (hk : GH) : SMG (Z * gzst) :=
  let '(r2, g, _) := x in
  if r2 =? -1 then ZIface.sret (0, g)
  else wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len)) (gz_set_next_in (GpAt a) g) src len len.

Lemma gwdA_dir_m_a0 : forall (hk : GH) g a src len, gz_avail_in g = 0 -> forall gh,
  WriterContinuationAU.wr_dir_mA hk g a src len gh
  = wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len)) (gz_set_next_in (GpAt a) g) src len len gh.
Proof.
  intros hk g a src len A0 gh. unfold WriterContinuationAU.wr_dir_mA. rewrite A0. cbn [Z.eqb].
  unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind]. reflexivity.
Qed.

Lemma gwdA_dir_m_nz : forall (hk : GH) g a src len gh x gh', gz_avail_in g <> 0 ->
  gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZW_NO_FLUSH gh = Prog.MRet (x, gh') ->
  WriterContinuationAU.wr_dir_mA hk g a src len gh
  = ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZW_NO_FLUSH)
      (fun x => wk3 a src len x hk) gh.
Proof.
  intros hk g a src len gh x gh' A0 E. unfold WriterContinuationAU.wr_dir_mA. rewrite (proj2 (Z.eqb_neq _ _) A0).
  unfold gz_comp_m, ZIface.sbind. rewrite E. cbn [Prog.mbind fst snd].
  destruct x as [[r g2] e2]. unfold ZIface.sret. cbn [Prog.mbind fst snd]. reflexivity.
Qed.

Lemma gwdA_wk3_ok_eq : forall a src len g2 e2 (hk : GH),
  wk3 a src len (0, g2, e2) hk
  = wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len)) (gz_set_next_in (GpAt a) g2) src len len.
Proof. intros. reflexivity. Qed.

Lemma gwdA_wk3_fail_eq : forall a src len g2 e2 (hk : GH),
  wk3 a src len (-1, g2, e2) hk = ZIface.sret (0, g2).
Proof. intros. reflexivity. Qed.

Lemma wk3_lfr : forall a src len x, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => wk3 a src len x hk).
Proof.
  intros a src len [[r g] e]. unfold wk3. cbv beta iota.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret| apply GzWriteRunPf.lfr_wdir_loop].
Qed.

Lemma gwdA_wk3_runL : forall a src len x, GzWriteRun.gz_wokw (snd (fst x)) ->
  (fst (fst x) = 0 \/ fst (fst x) = -1) -> (fst (fst x) <> -1 -> gz_size (snd (fst x)) <> 0) ->
  0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => wk3 a src len x hk) (gz_blks (snd (fst x))) (fun _ _ => True).
Proof.
  intros a src len [[r g] e] WW RR NZ LN LS BS. cbn [fst snd] in WW, RR, NZ |- *.
  destruct RR as [R0 | R1]; subst r.
  2: { intros gh SW.
       destruct (GzRunFacts.gz_runL_ret 1 1 ZHooksD.G0 (0, g) (gz_blks g) (fun _ _ => True) ltac:(lia) ltac:(lia) I
                   gh SW) as (y & gh' & es & E1 & REST).
       exists y, gh', es. split; [| exact REST].
       exact (eq_trans (f_equal (fun k : SMG (Z * gzst) => k gh) (gwdA_wk3_fail_eq a src len g e HK)) E1). }
  specialize (NZ ltac:(discriminate)).
  destruct WW as [W X].
  pose proof (GzWritePf.GzWdir_q2.wokr_of_wok g W) as WR.
  pose proof WR as (_ & _ & _ & _ & _ & A2 & Rs2 & F2 & _).
  assert (WR' : GzWritePf.GzWdir_q2.wokr (gz_set_next_in (GpAt a) g)).
  { apply (GzWritePf.GzWdir_q2.wokr_frame g); try reflexivity;
      [intros q _ H; exact H | exact A2 | exact Rs2 | exact F2 | exact WR]. }
  assert (WX' : GzWriteRun.gz_wokx (gz_set_next_in (GpAt a) g))
    by exact (GzCompRunPf.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl X).
  pose proof (GzWritePf.GzWdir_q3.wdir_runLd (S (Z.to_nat len)) (gz_set_next_in (GpAt a) g) src len len
                (gz_blks (gz_set_next_in (GpAt a) g)) WR' WX' (ex_intro _ a eq_refl) LN (Z.le_refl _) LS BS NZ
                (Permutation_refl _)) as RD.
  intros gh SW.
  destruct (RD gh SW) as (y & gh' & es & E & EL & Es & Ec & EV & Et & En & RQ & PK & SW' & _).
  cbv beta in En.
  exists y, gh', es.
  split; [exact (eq_trans (f_equal (fun k : SMG (Z * gzst) => k gh) (gwdA_wk3_ok_eq a src len g e HK)) E) |].
  split; [exact EL |]. split; [exact Es |]. split; [exact Ec |].
  split; [exact EV |]. split; [exact Et |]. split; [exact En |]. split; [exact RQ |]. split; [exact PK |].
  split; [exact SW' | exact I].
Qed.
