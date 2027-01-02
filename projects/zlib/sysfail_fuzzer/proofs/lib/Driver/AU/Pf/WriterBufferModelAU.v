(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWritePf GzWriteRun GzWriteRunPf GzRunNoWf GzWriteRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzCompRunNoWf GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_in_append.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg ZliftSKitA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

Definition gzw_g1A (g : gzst) : gzst := if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g.
Definition gzw_haveA (g : gzst) : Z := ptr_off (gz_next_in (gzw_g1A g)) + gz_avail_in (gzw_g1A g).
Definition gzw_copyA (g : gzst) (len : Z) : Z := Z.min ((gz_size (gzw_g1A g) - gzw_haveA g) mod (UINT_MAX + 1)) len.
Definition gzw_bstepA (g : gzst) (src : list Z) (len : Z) : gzst :=
  let g1 := gzw_g1A g in
  let g2 := gz_set_in (buf_set (gz_in g1) (splice (buf_bytes (gz_in g1)) (gzw_haveA g) (zfirst (gzw_copyA g len) src)))
              g1 in
  gz_set_pos (SysState.s64 (gz_pos g2 + gzw_copyA g len)) (gz_set_avail_in (gz_avail_in g2 + gzw_copyA g len) g2).

Definition wbkA (f : nat) (src : list Z) (len put : Z) (rg : Z * gzst) (hk : GH) : SMG (Z * gzst) :=
  let '(r, g) := rg in
  if r =? -1 then ZIface.sret (if gz_again g =? 0 then 0 else put - len, g)
  else wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f g src len put.

Lemma bufA_size8 : forall g, gz_wok g -> gz_size g <> 0 -> 8 <= gz_size g.
Proof. intros g W NZ. pose proof W as (_ & W1 & _ & _ & _ & _ & _ & _ & _ & ZN). destruct (ZN NZ) as (SZ & _). lia. Qed.

Lemma bufA_copy : forall g len, gz_wok g -> gz_size g <> 0 -> 0 <= len ->
  0 <= gzw_haveA g <= gz_size g /\ gzw_copyA g len = Z.min (gz_size g - gzw_haveA g) len
  /\ (gz_avail_in g = 0 -> gzw_haveA g = 0).
Proof.
  intros g len W NZ L0. pose proof W as (_ & W1 & W2 & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN NZ) as (SZ & _ & INC & _).
  unfold gzw_copyA, gzw_haveA, gzw_g1A.
  destruct (Z.eqb_spec (gz_avail_in g) 0) as [A0|A0].
  - cbn [gz_next_in gz_set_next_in gz_avail_in gz_size ptr_off]. rewrite A0.
    rewrite Z.mod_small by (unfold UINT_MAX; lia). split; [lia|]. split; [reflexivity| lia].
  - destruct INC as [(A & _)|(q & EN & Q0 & AP & QA)]; [exfalso; exact (A0 A)|].
    rewrite EN. cbn [ptr_off].
    rewrite Z.mod_small by (unfold UINT_MAX; lia). split; [lia|]. split; [reflexivity| lia].
Qed.

Lemma bufA_facts : forall g src len, GzWriteRun.gz_wokw g -> gz_size g <> 0 -> 0 < len -> len <= zlen src ->
  byte_list src ->
  GzWriteRun.gz_wokw (gzw_bstepA g src len) /\ gz_blks (gzw_bstepA g src len) = gz_blks g
  /\ gz_size (gzw_bstepA g src len) = gz_size g /\ 0 <= gzw_copyA g len <= len.
Proof.
  intros g src len WW NZ L LS BS.
  destruct (GzWritePf.GzWbuf_p2.wbuf_step g src len (gzw_g1A g) (gzw_haveA g) (gzw_copyA g len) _
              (gzw_bstepA g src len) WW NZ L LS BS eq_refl eq_refl eq_refl eq_refl eq_refl) as (W & B & _ & S & C & _).
  split; [exact W|]. split; [exact B|]. split; [exact S | exact C].
Qed.

Lemma bufA_wbk_lfr : forall f src len put rg, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => wbkA f src len put rg hk).
Proof.
  intros f src len put [r g]. unfold wbkA. cbv beta iota.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret| apply GzWriteRunPf.lfr_wbuf_loop].
Qed.

Lemma bufA_S_eq : forall (hk : GH) f g src len put,
  wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) g src len put
  = if len - gzw_copyA g len =? 0 then ZIface.sret (put, gzw_bstepA g src len)
    else ZIface.sbind (gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m (gzw_bstepA g src len) ZW_NO_FLUSH)
           (fun rg => wbkA f (zskip (gzw_copyA g len) src) (len - gzw_copyA g len) put rg hk).
Proof. intros. reflexivity. Qed.

Lemma bufA_wbk_runL : forall f src len put rg,
  GzWriteRun.gz_wokw (snd rg) -> (fst rg <> -1 -> gz_size (snd rg) <> 0) ->
  0 < len <= put -> len <= zlen src -> byte_list src ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => wbkA f src len put rg hk) (gz_blks (snd rg)) (fun _ _ => True).
Proof.
  intros f src len put [r g] W NZ L LS BS. cbn [fst snd] in W, NZ |- *. unfold wbkA. cbv beta iota.
  destruct (Z.eqb_spec r (-1)) as [E | E].
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | exact I].
  - apply (GzCompRunNoWf.gz_runL_of_runLd_nowf (GzWritePf.GzWbuf_p2.wbt put) 1);
      [intros r0; unfold GzWritePf.GzWbuf_p2.wbt; destruct (fst r0 <? put); lia |].
    eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := GzWritePf.GzWbuf_p2.wbt put) (j := 1);
      [lia | intros r0 k0 _; split; [lia | exact I] |].
    exact (GzWriteRunNoWf.wbuf_runLd_nowf f g src len put (gz_blks g) W (NZ E) (Permutation_refl _) L LS BS).
Qed.

Lemma bufA_wok_ni0 : forall g, gz_wok g -> gz_avail_in g = 0 -> gz_wok (gz_set_next_in (GpBuf 0) g).
Proof.
  intros g W A0. pose proof W as (_ & W8 & _ & _ & _ & WAG & WRS & WFN & _ & _).
  apply (GzCompRunPf.wok_frame g (gz_set_next_in (GpBuf 0) g));
    [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | reflexivity | intros q _ H; exact H | exact WAG | exact WRS | exact WFN | | | exact W].
  - intros _. left. split; [exact A0 | right; exists 0; split; [reflexivity |]].
    cbn [gz_want gz_set_next_in]. clear - W8. lia.
  - intros _. exact A0.
Qed.

Lemma bufA_zfirst_len : forall c l, 0 <= c <= zlen l -> zlen (zfirst c l) = c.
Proof.
  intros c l Hc. unfold zlen, zfirst in *. rewrite List.length_firstn.
  rewrite Nat.min_l by lia. lia.
Qed.

Lemma bufA_byte_list_zfirst : forall c l, byte_list l -> byte_list (zfirst c l).
Proof.
  intros c l H. unfold byte_list, zfirst in *. rewrite <- (firstn_skipn (Z.to_nat c) l) in H.
  apply Forall_app in H. exact (proj1 H).
Qed.

Lemma bufA_byte_list_zskip : forall c l, byte_list l -> byte_list (zskip c l).
Proof.
  intros c l H. unfold byte_list, zskip in *. rewrite <- (firstn_skipn (Z.to_nat c) l) in H.
  apply Forall_app in H. exact (proj2 H).
Qed.

Lemma bufA_zlen_zskip : forall c l, 0 <= c <= zlen l -> zlen (zskip c l) = zlen l - c.
Proof. intros c l Hc. unfold zlen, zskip in *. rewrite List.length_skipn. lia. Qed.

Lemma bufA_splice_nil : forall l off, 0 <= off <= zlen l -> splice l off [] = l.
Proof.
  intros l off H. unfold splice, zfirst, zskip, zlen in *. cbn [length app]. rewrite Z.add_0_r.
  apply firstn_skipn.
Qed.

Lemma bufA_bstep_append_eq : forall g src len, 0 <= gzw_copyA g len <= zlen src ->
  gzw_bstepA g src len =
  gz_set_pos (SysState.s64 (gz_pos g + zlen (zfirst (gzw_copyA g len) src)))
    (gz_set_avail_in (gz_avail_in g + zlen (zfirst (gzw_copyA g len) src))
       (gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) (gzw_haveA g) (zfirst (gzw_copyA g len) src)))
          (gz_set_next_in (if gz_avail_in g =? 0 then GpBuf 0 else gz_next_in g) g))).
Proof.
  intros g src len HC. rewrite bufA_zfirst_len by exact HC.
  unfold gzw_bstepA. cbv zeta. unfold gzw_g1A.
  destruct (gz_avail_in g =? 0); reflexivity.
Qed.

Lemma bufA_bstep_zero : forall g src len, gzw_copyA g len = 0 -> gz_avail_in g <> 0 ->
  0 <= gzw_haveA g <= zlen (buf_bytes (gz_in g)) -> -2^63 <= gz_pos g < 2^63 ->
  gzw_bstepA g src len = g.
Proof.
  intros g src len C0 A0 HB PS.
  unfold gzw_bstepA. cbv zeta. rewrite C0.
  unfold gzw_g1A. rewrite (proj2 (Z.eqb_neq _ _) A0). cbv beta iota.
  change (zfirst 0 src) with (@nil Z). rewrite bufA_splice_nil by exact HB.
  assert (EB : buf_set (gz_in g) (buf_bytes (gz_in g)) = gz_in g) by (destruct (gz_in g) as [[b s]|]; reflexivity).
  rewrite EB. cbn [gz_pos gz_avail_in gz_set_in]. rewrite !Z.add_0_r.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.G_in_append.s64_id by exact PS.
  destruct g. reflexivity.
Qed.

Section WriterBufferModelAU.
  Context {rc:RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation liftAU := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).

  Lemma bufA_run_eq : forall {A} (m m' : GH -> SMG A) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m HK (ZHooksS.gs0 d) = m' HK (ZHooksS.gs0 d) ->
    implMDA RNG (liftAU m' d) st Q ms -> implMDA RNG (liftAU m d) st Q ms.
  Proof.
    intros A m m' d RNG st Q ms E H.
    rewrite (ZliftSKitP.zliftS_gs0 (ModelA.amallocD RESV) ModelA.afreeD A ZHooksD.G0 m d).
    rewrite (ZliftSKitP.zliftS_gs0 (ModelA.amallocD RESV) ModelA.afreeD A ZHooksD.G0 m' d) in H.
    rewrite E. exact H.
  Qed.

  Lemma bufA_ret : forall (A : Type) (x : A) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    ExecF.evtF psegsAUS RNG (Q (x, d) st RNG) ms -> implMDA RNG (liftAU (fun _ => ZIface.sret x) d) st Q ms.
  Proof.
    intros A x d RNG st Q ms H.
    exact (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG A ZHooksD.G0 (fun _ => ZIface.sret x) x d st
             Q ms eq_refl H).
  Qed.

  Lemma bufA_done : forall f g src len put (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    len - gzw_copyA g len = 0 ->
    ExecF.evtF psegsAUS RNG (Q ((put, gzw_bstepA g src len), d) st RNG) ms ->
    implMDA RNG (liftAU (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) g src len put) d)
      st Q ms.
  Proof.
    intros f g src len put d RNG st Q ms H0 HQ.
    apply (bufA_run_eq _ (fun _ => ZIface.sret (put, gzw_bstepA g src len)) d RNG st Q ms);
      [| exact (bufA_ret _ _ d RNG st Q ms HQ)].
    cbv beta. rewrite bufA_S_eq, (proj2 (Z.eqb_eq _ 0) H0). reflexivity.
  Qed.

  Lemma bufA_pass_eq : forall f g src len put (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    len - gzw_copyA g len <> 0 ->
    implMDA RNG (liftAU (fun hk => ZIface.sbind
                                   (gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m (gzw_bstepA g src len)
                                      ZW_NO_FLUSH)
                                   (fun rg => wbkA f (zskip (gzw_copyA g len) src) (len - gzw_copyA g len) put rg hk))
                   d) st Q ms ->
    implMDA RNG (liftAU (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) g src len put) d)
      st Q ms.
  Proof.
    intros f g src len put d RNG st Q ms Hne H.
    apply (bufA_run_eq _ (fun hk => ZIface.sbind
                                     (gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m (gzw_bstepA g src len)
                                        ZW_NO_FLUSH)
                                     (fun rg => wbkA f (zskip (gzw_copyA g len) src) (len - gzw_copyA g len) put rg hk))
             d RNG st Q ms); [| exact H].
    cbv beta. rewrite bufA_S_eq, (proj2 (Z.eqb_neq _ 0) Hne). reflexivity.
  Qed.

  Lemma bufA_wbk_fail : forall f src len put g2 (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    ExecF.evtF psegsAUS RNG (Q ((if gz_again g2 =? 0 then 0 else put - len, g2), d) st RNG) ms ->
    implMDA RNG (liftAU (fun hk => wbkA f src len put (-1, g2) hk) d) st Q ms.
  Proof.
    intros f src len put g2 d RNG st Q ms H.
    apply (bufA_run_eq _ (fun _ => ZIface.sret (if gz_again g2 =? 0 then 0 else put - len, g2)) d RNG st Q ms);
      [reflexivity | exact (bufA_ret _ _ d RNG st Q ms H)].
  Qed.

  Lemma bufA_wbk_ok : forall f src len put r g2 (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    r <> -1 ->
    implMDA RNG (liftAU (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f g2 src len put) d)
      st Q ms ->
    implMDA RNG (liftAU (fun hk => wbkA f src len put (r, g2) hk) d) st Q ms.
  Proof.
    intros f src len put r g2 d RNG st Q ms Hr H.
    apply (bufA_run_eq _ (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f g2 src len put)
             d RNG st Q ms); [| exact H].
    cbv beta. unfold wbkA. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) Hr). reflexivity.
  Qed.
End WriterBufferModelAU.
