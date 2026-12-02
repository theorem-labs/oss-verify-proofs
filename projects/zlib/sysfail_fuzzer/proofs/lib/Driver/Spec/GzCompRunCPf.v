(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateState DeflateGz GzHeader Api14 DeflateHdrpDef
  RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunS GzRunFacts GzPathS GzErrorRun StrError
  GzDinvFacts GzWriteRunPf GzWriteRun GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflDrain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSizeInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWokC GzWritePf GzCompRunPf.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
 
Lemma req_okT_of_bool_c : forall b r, ((1 <=? r) && (r <=? 8388640)) = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b r).
Proof. intros b r H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1, H2. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT]. split; assumption. Qed.

 
Lemma strerror_len : forall e, (List.length (StrError.strerror_m e) <= 40)%nat.
Proof.
  intros e. unfold StrError.strerror_m.
  assert (B : forallb (fun s => Nat.leb (List.length (StrError.bytes_of_string s)) 40) StrError.errmsg_strings = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in B.
  set (n := Z.to_nat (StrError.strerror_idx e)).
  destruct (Nat.lt_ge_cases n (List.length StrError.errmsg_strings)) as [L|L].
  - apply Nat.leb_le. apply B. apply nth_In. exact L.
  - rewrite (nth_overflow _ _ L). cbn. lia.
Qed.

Lemma msg_corrupt_len : (List.length MSG_CORRUPT <= 40)%nat.
Proof. vm_compute. lia. Qed.


 
Lemma bind00 : forall {A B} garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  GzRunFacts.gz_runL 0 0 garb m own R1 -> (forall a kept, R1 a kept -> GzRunFacts.gz_runL 0 0 garb (k a) kept R) ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof. intros A B garb m k own R1 R H1 H2. exact (GzRunFacts.gz_runL_bind 0 0 0 0 garb m k own R1 R (Z.le_refl 0) H1 H2). Qed.

Lemma Forall_firstn_c : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (firstn n l).
Proof. intros P n. induction n as [|n IH]; intros [|x l] H; cbn; try constructor; inversion H; subst; auto. Qed.
Lemma Forall_skipn_c : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (skipn n l).
Proof. intros P n. induction n as [|n IH]; intros [|x l] H; cbn; try constructor; auto; inversion H; subst; auto. Qed.

 
Definition wo_rel (g g' : gzst) : Prop :=
  g' = g \/ exists nx, g' = gz_set_next nx (gz_set_again 0 g) /\ gz_next g <= nx <= ptr_off (gz_next_out g).

Lemma wr_out_runL : forall garb fuel g own, byte_list (buf_bytes (gz_out g)) ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => wr_out hk fuel g) own (fun r kept => kept = own /\ wo_rel g (snd r)).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros g own BL.
  - cbn [wr_out]. apply GzRunFacts.gz_runL_ret; [lia | lia | split; [reflexivity | left; reflexivity]].
  - cbn [wr_out]. destruct (gz_next g <? ptr_off (gz_next_out g)) eqn:LT.
    2: { apply GzRunFacts.gz_runL_ret; [lia | lia | split; [reflexivity | left; reflexivity]]. }
    apply Z.ltb_lt in LT.
    set (bs := zfirst (Z.min (ptr_off (gz_next_out g) - gz_next g) WMAX) (zskip (gz_next g) (buf_bytes (gz_out g)))).
    assert (BS : Forall (fun b => 0 <= b < 256) bs).
    { unfold bs, zfirst, zskip. apply Forall_firstn_c, Forall_skipn_c. exact BL. }
    assert (LB : ZIface.zlength bs <= ptr_off (gz_next_out g) - gz_next g).
    { unfold bs, zfirst, ZIface.zlength. rewrite length_firstn. unfold WMAX. lia. }
    unfold write0.
    eapply bind00 with (R1 := fun rg kept => kept = own /\ (fst rg = -1 \/ 0 <= fst rg <= ZIface.zlength bs)
                                            /\ snd rg = gz_set_again 0 g).
    + eapply bind00 with (R1 := fun _ kept => kept = own); [apply GzRunFacts.gz_runL_set_errno; reflexivity|].
      intros [] kept ->.
      eapply bind00 with (R1 := fun r kept => kept = own /\ (r = -1 \/ 0 <= r <= ZIface.zlength bs)).
      * apply GzRunFacts.gz_runL_write_res; [exact BS | intros r Hr; split; [reflexivity | exact Hr]].
      * intros r kept (-> & Hr). apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [reflexivity|]. split; [exact Hr | reflexivity].
    + intros [r g1] kept (-> & Hr & E1). cbn [fst snd] in Hr, E1. subst g1. destruct (r <? 0) eqn:RN.
      * apply GzRunFacts.gz_runL_ret; [lia | lia | split; [reflexivity|]]. right. exists (gz_next g).
        split; [destruct g; reflexivity | lia].
      * apply Z.ltb_ge in RN.
        eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply IH; destruct g; exact BL].
        intros a kept (-> & WR). split; [reflexivity|]. right.
        destruct WR as [E|(nx & E & B1)].
        -- exists (gz_next g + r). rewrite E. split; [destruct g; reflexivity | lia].
        -- exists nx. rewrite E. split; [destruct g; reflexivity|]. destruct g; cbn in B1. cbn. lia.
Qed.

 
Lemma msg_req_ok : forall g s b, GzPathS.gz_path_ok g -> (List.length s <= 40)%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s)).
Proof.
  intros g s b P L. apply req_okT_of_bool_c. unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in P. unfold gz_msg_size.
  apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.

 
 

Lemma runLd_ret : forall {A} (n : A -> Z) j garb (a : A) own R, 0 <= n a -> 0 <= j -> R a own ->
  GzRunFacts.gz_runLd n j garb (fun _ => ZIface.sret a) own R.
Proof.
  intros A n j garb a own R N0 J0 HR gh SW. exists a, gh, [].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact I|]. split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|].
  split; [cbn; lia|]. split; [exact SW | exact HR].
Qed.

Lemma runLd_weaken_rel : forall {A} (n f : A -> Z) j j' garb (m : GH -> SMG A) own R R',
  j <= j' -> (forall a kept, R a kept -> n a <= f a /\ R' a kept) ->
  GzRunFacts.gz_runLd n j garb m own R -> GzRunFacts.gz_runLd f j' garb m own R'.
Proof.
  intros A n f j j' garb m own R R' Hj HF H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & SW' & R0).
  destruct (HF a _ R0) as (NF & R1).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|].
  split; [exact EV|]. split; [exact T|]. split; [lia|]. split; [exact Q|]. split; [lia|].
  split; [exact SW' | exact R1].
Qed.

Lemma runLd_of_runL : forall {A} n (f : A -> Z) j garb (m : GH -> SMG A) own R,
  GzRunFacts.gz_runL n j garb m own R -> (forall a kept, R a kept -> n <= f a) -> GzRunFacts.gz_runLd f j garb m own R.
Proof.
  intros A n f j garb m own R H HF.
  apply (runLd_weaken_rel (fun _ => n) f j j garb m own R R); [lia | intros a kept HR; split; [exact (HF a kept HR) | exact HR] |].
  exact H.
Qed.

 
Lemma gz_runL_wit : forall {A} n j garb (m : GH -> SMG A) own R, GzRunFacts.gz_runL n j garb m own R ->
  GzRunFacts.gz_runL n j garb m own (fun a kept => R a kept /\ exists gh gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')).
Proof.
  intros A n j garb m own R H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & SW' & R0).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact N|]. split; [exact Q|]. split; [exact P|]. split; [exact SW'|].
  split; [exact R0 | exists gh, gh'; exact E].
Qed.

 
Lemma runLd_bind_gen : forall {A B} (n1 : A -> Z) j1 (n2 : A -> B -> Z) (j2 d : A -> Z) (N : B -> Z) J garb
    (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  (forall a b, n1 a + n2 a b <= N b) -> j1 <= J -> (forall a, d a + j2 a <= J) ->
  GzRunFacts.gz_runLd n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept ->
     Z.of_nat (length kept) - Z.of_nat (length own) <= d a /\ GzRunFacts.gz_runLd (n2 a) (j2 a) garb (k a) kept R) ->
  GzRunFacts.gz_runLd N J garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 j1 n2 j2 d N J garb m k own R1 R HN HJ1 HJ2 H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & Q1 & P1 & SW1 & HR1).
  destruct (H2 a _ HR1) as (DL & H2').
  destruct (H2' gh1 SW1) as (b & gh2 & es2 & E2 & L2 & S2 & C2 & EV2 & T2 & N2 & Q2 & P2 & SW2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [rewrite S2, S1; reflexivity|]. split; [rewrite C2, C1; reflexivity|].
  split.
  { apply GzRunFacts.gz_events_ok_app. split; [exact EV1|]. rewrite <- T1.
    eapply GzRunFacts.gz_events_ok_mono2; [exact EV2 | | intros x []].
    intros x Hx. destruct (GzRunFacts.gz_kept_incl es1 own x Hx) as [Hx'|Hx']; [left; exact Hx'|].
    right. rewrite app_nil_r. apply in_rev. rewrite rev_involutive. exact Hx'. }
  split; [rewrite T2, T1, GzRunFacts.gz_tick_end_app; reflexivity|].
  split; [rewrite GzRunFacts.gz_ntick_app, Nat2Z.inj_add; specialize (HN a b); lia|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2]|].
  split.
  { rewrite GzRunFacts.gz_peak_app. rewrite GzRunFacts.gz_peak_shift.
    pose proof (GzRunFacts.gz_net_le_kept es1 own) as NK. specialize (HJ2 a). lia. }
  split; [exact SW2|]. rewrite GzRunS.gz_kept_app. exact HR2.
Qed.

 
Lemma runLd_bind_add : forall {A B} (n1 : A -> Z) j1 (n2 : A -> B -> Z) j2 (N : B -> Z) garb
    (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  0 <= j2 -> (forall a b, n1 a + n2 a b <= N b) ->
  GzRunFacts.gz_runLd n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept -> GzRunFacts.gz_runLd (n2 a) j2 garb (k a) kept R) ->
  GzRunFacts.gz_runLd N (j1 + j2) garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 j1 n2 j2 N garb m k own R1 R J2 HN H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & Q1 & P1 & SW1 & HR1).
  destruct (H2 a _ HR1 gh1 SW1) as (b & gh2 & es2 & E2 & L2 & S2 & C2 & EV2 & T2 & N2 & Q2 & P2 & SW2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [rewrite S2, S1; reflexivity|]. split; [rewrite C2, C1; reflexivity|].
  split.
  { apply GzRunFacts.gz_events_ok_app. split; [exact EV1|]. rewrite <- T1.
    eapply GzRunFacts.gz_events_ok_mono2; [exact EV2 | | intros x []].
    intros x Hx. destruct (GzRunFacts.gz_kept_incl es1 own x Hx) as [Hx'|Hx']; [left; exact Hx'|].
    right. rewrite app_nil_r. apply in_rev. rewrite rev_involutive. exact Hx'. }
  split; [rewrite T2, T1, GzRunFacts.gz_tick_end_app; reflexivity|].
  split; [rewrite GzRunFacts.gz_ntick_app, Nat2Z.inj_add; specialize (HN a b); lia|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2]|].
  split; [exact (GzRunFacts.gz_peak_app_le es1 es2 j1 j2 P1 P2 J2)|].
  split; [exact SW2|]. rewrite GzRunS.gz_kept_app. exact HR2.
Qed.


 


Definition wokB (g : gzst) : Prop :=
  gz_mode g = GZ_WRITE

  /\ 8 <= gz_want g /\ 2 * gz_want g <= 8388640
  /\ (gz_direct g = 0 \/ gz_direct g = 1)
  /\ 0 <= gz_skip g
  /\ (gz_again g = 0 \/ gz_again g = 1) /\ (gz_reset g = 0 \/ gz_reset g = 1) /\ (gz_finish g = 0 \/ gz_finish g = 1)

  /\ (gz_size g = 0 -> gz_in g = None /\ gz_out g = None /\ gz_strm g = GzNoStrm /\ gz_avail_in g = 0)
  /\ (gz_size g <> 0 ->
        gz_size g = gz_want g
        /\ (exists b bs, gz_in g = Some (b, bs) /\ zlen bs = 2 * gz_want g /\ byte_list bs)
        /\ ((gz_avail_in g = 0 /\ exists q, gz_next_in g = GpBuf q /\ 0 <= q <= 2 * gz_want g)
            \/ (exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ 0 < gz_avail_in g /\ q + gz_avail_in g <= 2 * gz_want g))
        /\ (gz_direct g = 1 -> gz_out g = None /\ gz_strm g = GzNoStrm)
        /\ (gz_direct g = 0 ->
              exists b os z ds q,
                gz_out g = Some (b, os) /\ zlen os = gz_want g /\ byte_list os
                /\ gz_strm g = GzDef z ds
                /\ DeflateState.ds_gzhead ds = 0
                /\ DeflateState.ds_w_size ds = 32768 /\ DeflateState.ds_lit_bufsize ds = 16384
                /\ DeflateHdrpDef.HDRP GzHeader.gz_header_zero ds
                /\ gz_next_out g = GpBuf q /\ 0 <= gz_next g /\ gz_next g <= q /\ q <= gz_size g
                /\ gz_avail_out g = gz_size g - q)).

Definition wokBw (g : gzst) : Prop := wokB g /\ GzWriteRun.gz_wokx g.

 
Lemma gz_dinv_call_B : forall (g : gzst) (z : zstrm) (ds : DeflateState.deflate_state),
  wokB g -> gz_strm g = GzDef z ds -> GzDinvFacts.gz_dinv z ds ->
  RefDeflateRel.zcall_ok (mkZCall (in_src g []) (gz_avail_out g) z).
Proof.
  intros g z ds WOK HS (_ & _ & (A0 & _) & (TI & TO & DT) & _).
  destruct g. unfold wokB in WOK. cbn in WOK, HS.
  destruct WOK as (Mo & W2 & WB & Di & Sk & Ag & Rs & Fi & S0 & SN).
  assert (NZ : gz_size <> 0).
  { intros E. destruct (S0 E) as (_ & _ & E2 & _). rewrite HS in E2. discriminate E2. }
  destruct (SN NZ) as (Esz & (bi & bs & EI & LI & BI) & HP & D1 & D0).
  assert (DZ : gz_direct = 0).
  { destruct Di as [Di|Di]; [exact Di|]. destruct (D1 Di) as (_ & E2). rewrite HS in E2. discriminate E2. }
  destruct (D0 DZ) as (bo & os & z' & ds' & q & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q0 & Q1 & Q2 & Eao).
  unfold RefDeflateRel.zcall_ok. cbn [zc_strm zc_avail_out zc_input].
  split; [split; [exact TI| split; [exact TO| split; [cbn; clear - A0 Q0 Q1 Q2 Eao Esz W2 WB; lia | exact DT]]]|].
  unfold in_src. cbn. rewrite EI. cbn [buf_bytes].
  assert (HQ : exists q1, gz_next_in = GpBuf q1 /\ 0 <= q1)
    by (destruct HP as [(_ & q1 & EN & QQ)|(q1 & EN & Q10 & _)]; exists q1; (split; [exact EN | lia])).
  destruct HQ as (q1 & EN & Q10). rewrite EN. unfold zfirst, zskip. unfold byte_list, zlen in *.
  split; [clear - Q0 Q1 Q2 Eao Esz W2 WB; lia|].
  split.
  - unfold zlength. rewrite length_firstn, length_skipn. lia.
  - apply Forall_firstn_c. apply Forall_skipn_c. exact BI.
Qed.

 
 



Definition in_okv (ni : gzptr) (ai w s : Z) : Prop :=
  (ai = 0 /\ exists q, ni = GpBuf q /\ 0 <= q <= 2 * w)
  \/ (exists q, ni = GpBuf q /\ 0 <= q /\ 0 < ai /\ q + ai <= s).

Lemma in_okv_adv : forall ni ai w s c, in_okv ni ai w s -> s <= 2 * w -> 0 <= c -> c <= ai ->
  in_okv (ptr_add ni c) (ai - c) w s.
Proof.
  intros ni ai w s c H SW C0 C1.
  destruct H as [(A0 & (q & E & Q))|(q & E & Q0 & AP & QA)]; subst ni.
  - assert (c = 0) by lia. subst c. left. split; [lia|]. exists q. cbn [ptr_add]. rewrite Z.add_0_r. split; [reflexivity | lia].
  - cbn [ptr_add]. destruct (Z.eq_dec c ai) as [EC|EC].
    + left. split; [lia|]. exists (q + c). split; [reflexivity | lia].
    + right. exists (q + c). split; [reflexivity | lia].
Qed.

Lemma wok_in : forall g, wokB g ->
  (gz_size g <> 0 -> in_okv (gz_next_in g) (gz_avail_in g) (gz_want g) (2 * gz_want g)) /\ (gz_size g = 0 -> gz_avail_in g = 0).
Proof.
  intros g (_ & _ & _ & _ & _ & _ & _ & _ & Z0 & ZN). split.
  - intros H. destruct (ZN H) as (_ & _ & INC & _). exact INC.
  - intros H. destruct (Z0 H) as (_ & _ & _ & A). exact A.
Qed.

Lemma wok_avail_nn : forall g, wokB g -> 0 <= gz_avail_in g.
Proof.
  intros g W. destruct (wok_in g W) as (I1 & I0). destruct (Z.eq_dec (gz_size g) 0) as [E|E].
  - rewrite (I0 E). lia.
  - destruct (I1 E) as [(A & _)|(q & _ & _ & A & _)]; lia.
Qed.

Lemma wok_frame : forall g g',
  gz_mode g' = gz_mode g -> gz_want g' = gz_want g -> gz_direct g' = gz_direct g -> gz_skip g' = gz_skip g ->
  gz_size g' = gz_size g -> gz_in g' = gz_in g -> gz_out g' = gz_out g -> gz_strm g' = gz_strm g ->
  gz_next_out g' = gz_next_out g -> gz_avail_out g' = gz_avail_out g ->
  (forall q, gz_next_out g = GpBuf q -> 0 <= gz_next g <= q -> 0 <= gz_next g' <= q) ->
  (gz_again g' = 0 \/ gz_again g' = 1) -> (gz_reset g' = 0 \/ gz_reset g' = 1) -> (gz_finish g' = 0 \/ gz_finish g' = 1) ->
  (gz_size g' <> 0 -> in_okv (gz_next_in g') (gz_avail_in g') (gz_want g') (2 * gz_want g')) ->
  (gz_size g' = 0 -> gz_avail_in g' = 0) ->
  wokB g -> wokB g'.
Proof.
  intros g g' E1 E2 E3 E4 E5 E6 E7 E8 E9 E11 NX A R F INC A0 W.
  destruct W as (M & W1 & W2 & D & S & _ & _ & _ & Z0 & ZN).
  rewrite E2, E5 in INC. rewrite E5 in A0.
  unfold wokB. rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E11.
  split; [exact M|]. split; [exact W1|]. split; [exact W2|]. split; [exact D|]. split; [exact S|].
  split; [exact A|]. split; [exact R|]. split; [exact F|].
  split.
  - intros H. destruct (Z0 H) as (I0 & O0 & S0 & _). split; [exact I0|]. split; [exact O0|]. split; [exact S0 | exact (A0 H)].
  - intros H. destruct (ZN H) as (SZ & IN & _ & D1 & D0). split; [exact SZ|]. split; [exact IN|]. split; [exact (INC H)|].
    split; [exact D1|]. intros DZ.
    destruct (D0 DZ) as (b & os & z & ds & q & EO & LO & BO & ES & GH0 & EW & EL & HD & ENO & N0 & NQ & QS & AO).
    exists b, os, z, ds, q. split; [exact EO|]. split; [exact LO|]. split; [exact BO|]. split; [exact ES|].
    split; [exact GH0|]. split; [exact EW|]. split; [exact EL|]. split; [exact HD|]. split; [exact ENO|].
    destruct (NX q ENO (conj N0 NQ)) as (N0' & NQ'). split; [exact N0'|]. split; [exact NQ'|]. split; [exact QS | exact AO].
Qed.

Lemma wokx_frame : forall g g', gz_err g' = gz_err g -> gz_msg g' = gz_msg g -> gz_strm g' = gz_strm g ->
  gz_path g' = gz_path g -> GzWriteRun.gz_wokx g -> GzWriteRun.gz_wokx g'.
Proof.
  intros g g' E1 E2 E3 E4 (XA & XB & XC). unfold GzWriteRun.gz_wokx. rewrite E1, E2, E3.
  split; [exact XA|]. split; [exact XB|]. unfold GzPathS.gz_path_ok in *. rewrite E4. exact XC.
Qed.

 
Definition cr (g g' : gzst) : Prop :=
  gz_self g' = gz_self g /\ gz_size g' = gz_size g /\ gz_want g' = gz_want g /\ gz_in g' = gz_in g
  /\ gz_skip g' = gz_skip g /\ gz_direct g' = gz_direct g
  /\ 0 <= gz_avail_in g' <= gz_avail_in g /\ (gz_avail_in g = 0 -> gz_next_in g' = gz_next_in g)
   
  /\ (gz_s32 (gz_err g) -> gz_s32 (gz_err g'))
   
  /\ gz_pos g' = gz_pos g /\ gz_have g' = gz_have g.

Lemma cr_trans : forall a b c, cr a b -> cr b c -> cr a c.
Proof.
  intros a b c (E1 & E2 & E3 & E4 & E5 & E6 & A1 & N1 & R1 & P1 & H1) (F1 & F2 & F3 & F4 & F5 & F6 & A2 & N2 & R2 & P2 & H2).
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split; [congruence|]. split; [congruence|]. split; [lia|].
  split; [intros H; rewrite N2 by lia; exact (N1 H)|]. split; [intros H; exact (R2 (R1 H))|]. split; congruence.
Qed.

Lemma cr_of_eq : forall g g', wokB g -> gz_self g' = gz_self g -> gz_size g' = gz_size g -> gz_want g' = gz_want g ->
  gz_in g' = gz_in g -> gz_skip g' = gz_skip g -> gz_direct g' = gz_direct g -> gz_avail_in g' = gz_avail_in g ->
  gz_next_in g' = gz_next_in g -> gz_err g' = gz_err g -> gz_pos g' = gz_pos g -> gz_have g' = gz_have g -> cr g g'.
Proof.
  intros g g' W E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11. pose proof (wok_avail_nn g W) as A.
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact E5|].
  split; [exact E6|]. split; [lia|]. split; [intros _; exact E8|]. split; [rewrite E9; exact (fun H => H)|].
  split; [exact E10 | exact E11].
Qed.

Lemma cr_s32 : forall g g', cr g g' -> gz_s32 (gz_err g) -> gz_s32 (gz_err g').
Proof. intros g g' (_ & _ & _ & _ & _ & _ & _ & _ & R & _) H. exact (R H). Qed.

 
Definition bf (g g' : gzst) : Prop := gz_pos g' = gz_pos g /\ gz_skip g' = gz_skip g /\ gz_have g' = gz_have g.

Lemma cr_bf : forall g g', cr g g' -> bf g g'.
Proof. intros g g' (_ & _ & _ & _ & Ek & _ & _ & _ & _ & Ep & Eh). split; [exact Ep|]. split; [exact Ek | exact Eh]. Qed.

Lemma bf_trans : forall a b c, bf a b -> bf b c -> bf a c.
Proof. intros a b c (P1 & K1 & H1) (P2 & K2 & H2). split; [congruence|]. split; congruence. Qed.

Lemma bf_wrel_b : forall g (r : Z * gzst) kept, GzWriteRun.wrel g r kept -> bf g (snd r) -> GzWriteRun.wrel_b g r kept.
Proof.
  intros g r kept W (Ep & Ek & Eh). split; [exact W|].
  unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. rewrite Ep, Ek, Eh. split; [exact (fun H => H) | lia].
Qed.

 
Lemma gz_error_m_err : forall g err msg alloc,
  gz_err (gz_error_m g err msg alloc) = err \/ gz_err (gz_error_m g err msg alloc) = Z_MEM_ERROR.
Proof.
  intros g err [s|] alloc; cbn [gz_error_m]; [| left; reflexivity].
  destruct (err =? Z_MEM_ERROR); [left; reflexivity|]. destruct alloc; [left | right]; reflexivity.
Qed.

 
Ltac s32_const := unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity.

Lemma s32_mem : gz_s32 Z_MEM_ERROR.
Proof. s32_const. Qed.

 
Definition dl_rel (g g' : gzst) : Prop := wokBw g' /\ gz_blks g' = gz_blks g /\ cr g g'.

Lemma dl_refl : forall g, wokBw g -> dl_rel g g.
Proof.
  intros g WW. split; [exact WW|]. split; [reflexivity|].
  apply cr_of_eq; [exact (proj1 WW) | reflexivity .. ].
Qed.

Lemma dl_trans : forall a b c, dl_rel a b -> dl_rel b c -> dl_rel a c.
Proof.
  intros a b c (_ & B1 & C1) (W2 & B2 & C2). split; [exact W2|]. split; [congruence|]. exact (cr_trans a b c C1 C2).
Qed.

 
Lemma dl_again : forall v g, (v = 0 \/ v = 1) -> wokBw g -> dl_rel g (gz_set_again v g).
Proof.
  intros v g V WW. pose proof WW as (W & X). pose proof W as (_ & _ & _ & _ & _ & _ & R & F & _).
  destruct (wok_in g W) as (I1 & I0).
  split; [split|].
  - apply (wok_frame g); try reflexivity; [intros q _ H; exact H | exact V | exact R | exact F | exact I1 | exact I0 | exact W].
  - apply (wokx_frame g); try reflexivity. exact X.
  - split; [reflexivity|]. apply cr_of_eq; [exact W | reflexivity ..].
Qed.

Lemma dl_reset : forall v g, (v = 0 \/ v = 1) -> wokBw g -> dl_rel g (gz_set_reset v g).
Proof.
  intros v g V WW. pose proof WW as (W & X). pose proof W as (_ & _ & _ & _ & _ & A & _ & F & _).
  destruct (wok_in g W) as (I1 & I0).
  split; [split|].
  - apply (wok_frame g); try reflexivity; [intros q _ H; exact H | exact A | exact V | exact F | exact I1 | exact I0 | exact W].
  - apply (wokx_frame g); try reflexivity. exact X.
  - split; [reflexivity|]. apply cr_of_eq; [exact W | reflexivity ..].
Qed.

Lemma dl_finish : forall v g, (v = 0 \/ v = 1) -> wokBw g -> dl_rel g (gz_set_finish v g).
Proof.
  intros v g V WW. pose proof WW as (W & X). pose proof W as (_ & _ & _ & _ & _ & A & R & _ & _).
  destruct (wok_in g W) as (I1 & I0).
  split; [split|].
  - apply (wok_frame g); try reflexivity; [intros q _ H; exact H | exact A | exact R | exact V | exact I1 | exact I0 | exact W].
  - apply (wokx_frame g); try reflexivity. exact X.
  - split; [reflexivity|]. apply cr_of_eq; [exact W | reflexivity ..].
Qed.

 
Lemma wo_keep : forall g g1, wokBw g -> wo_rel g g1 -> dl_rel g g1.
Proof.
  intros g g1 WW [E|(nx & E & B)]; subst g1; [apply dl_refl; exact WW|].
  pose proof WW as (W & X). pose proof W as (_ & _ & _ & _ & _ & _ & R & F & _).
  destruct (wok_in g W) as (I1 & I0).
  split; [split|].
  - apply (wok_frame g); try reflexivity;
      [intros q EQ H; rewrite EQ in B; cbn [ptr_off] in B; cbn [gz_next gz_set_next]; lia
      | left; reflexivity | exact R | exact F | exact I1 | exact I0 | exact W].
  - apply (wokx_frame g); try reflexivity. exact X.
  - split; [reflexivity|]. apply cr_of_eq; [exact W | reflexivity ..].
Qed.

 
Definition ao_fix (g : gzst) : gzst :=
  if gz_avail_out g =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g) g)) else g.

Lemma wok_out0 : forall g, wokB g -> wokB (gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g) g))).
Proof.
  intros g W. destruct W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  unfold wokB.
  split; [exact MD|]. split; [exact W1|]. split; [exact W2|]. split; [exact DR|]. split; [exact SK|].
  split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
  split; [exact Z0|].
  intros NZ. destruct (ZN NZ) as (SZ & IN & INC & D1 & D0).
  split; [exact SZ|]. split; [exact IN|]. split; [exact INC|]. split; [exact D1|].
  intros DZ. destruct (D0 DZ) as (bo & os & z & ds & q & EO & LO & BO & ES & GH0 & EW & EL & HD & ENO & N0 & NQ & QS & AO).
  exists bo, os, z, ds, 0.
  split; [exact EO|]. split; [exact LO|]. split; [exact BO|]. split; [exact ES|].
  split; [exact GH0|]. split; [exact EW|]. split; [exact EL|]. split; [exact HD|]. split; [reflexivity|].
  cbn [gz_next gz_set_next gz_size gz_set_next_out gz_set_avail_out gz_avail_out].
  split; [lia|]. split; [lia|]. split; [lia | lia].
Qed.

Lemma ao_keep : forall g, wokBw g -> dl_rel g (ao_fix g).
Proof.
  intros g WW. unfold ao_fix. destruct (gz_avail_out g =? 0); [|apply dl_refl; exact WW].
  pose proof WW as (W & X). split; [split|].
  - apply wok_out0. exact W.
  - apply (wokx_frame g); try reflexivity. exact X.
  - split; [reflexivity|]. apply cr_of_eq; [exact W | reflexivity ..].
Qed.

 
Lemma gm_wcfg : forall z ds inp ao flush ds' zr, GzDinvFacts.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
  RefDeflateRel.zcall_ok (mkZCall inp ao z) -> 0 <= flush < 16 ->
  DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush = (ds', zr) ->
  DeflateState.ds_w_size ds' = DeflateState.ds_w_size ds /\ DeflateState.ds_lit_bufsize ds' = DeflateState.ds_lit_bufsize ds.
Proof.
  intros z ds inp ao flush ds' zr DV GH0 ZC HF E. pose proof DV as (DI0 & LB & AD & _).
  destruct (GzDinvFacts.DI_status ds DI0) as (N1 & N2 & N3 & N4).
  rewrite (ZdDeflGzU.deflate_gm_null GzHeader.gz_header_zero ds (mkZCall inp ao z) flush GH0 N1 N2 N3 N4) in E.
  injection E as E1 _.
  pose proof (DeflInvCore.dcore_entry (DeflateState.ds_w_size ds) (DeflateState.ds_hash_size ds)
                (DeflateState.ds_lit_bufsize ds * 4) (zlength inp) ao (zs_total_out z) ds (mkZCall inp ao z) DI0 ZC AD
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as D.
  destruct (DeflInvCore.core_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds LB _ HF _ D)
    as (_ & D1 & _).
  rewrite E1 in D1.
  pose proof (DeflInvCore.co_ws _ _ _ _ _ _ _ D1) as W. pose proof (DeflInvCore.co_pbl _ _ _ _ _ _ _ D1) as P.
  split; [exact W | lia].
Qed.

Lemma reset14m_wcfg : forall ds zc ds' zr, Api14.deflateReset14_m ds zc = (ds', zr) ->
  DeflateState.ds_w_size ds' = DeflateState.ds_w_size ds /\ DeflateState.ds_lit_bufsize ds' = DeflateState.ds_lit_bufsize ds.
Proof.
  intros ds zc ds' zr E. unfold Api14.deflateReset14_m in E.
  destruct (Api14.deflateReset14 (DeflateState.set_strm ds (DeflateState.cstrm_of_call zc))) as [s1 rc] eqn:E1.
  cbv beta iota in E. injection E as <- _.
  pose proof (GzSizeInv.deflateReset14_wcfg _ _ _ E1) as WC. unfold GzSizeInv.gz_wcfg in WC.
  injection WC as W L. cbn [DeflateState.ds_w_size DeflateState.ds_lit_bufsize DeflateState.set_strm] in W, L.
  split; assumption.
Qed.

 
Lemma wok_strm : forall g z ds z' ds', wokB g -> gz_strm g = GzDef z ds ->
  DeflateState.ds_gzhead ds' = 0 -> DeflateHdrpDef.HDRP GzHeader.gz_header_zero ds' ->
  DeflateState.ds_w_size ds' = 32768 -> DeflateState.ds_lit_bufsize ds' = 16384 ->
  wokB (gz_set_strm (GzDef z' ds') g).
Proof.
  intros g z ds z' ds' W ES GH0 HD EW EL.
  destruct W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  unfold wokB.
  split; [exact MD|]. split; [exact W1|]. split; [exact W2|]. split; [exact DR|]. split; [exact SK|].
  split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
  split.
  { intros E. destruct (Z0 E) as (_ & _ & E2 & _). rewrite ES in E2. discriminate E2. }
  intros NZ. destruct (ZN NZ) as (SZ & IN & INC & D1 & D0).
  split; [exact SZ|]. split; [exact IN|]. split; [exact INC|].
  split; [intros E; destruct (D1 E) as (_ & E2); rewrite ES in E2; discriminate E2|].
  intros DZ. destruct (D0 DZ) as (bo & os & z0 & ds0 & q & EO & LO & BO & ES0 & _ & _ & _ & _ & ENO & N0 & NQ & QS & AO).
  exists bo, os, z', ds', q.
  split; [exact EO|]. split; [exact LO|]. split; [exact BO|]. split; [reflexivity|].
  split; [exact GH0|]. split; [exact EW|]. split; [exact EL|]. split; [exact HD|]. split; [exact ENO|].
  split; [exact N0|]. split; [exact NQ|].
  split; [exact QS | exact AO].
Qed.

Lemma blks_strm_eq : forall g z ds z' ds', gz_strm g = GzDef z ds -> gz_def_blks ds' = gz_def_blks ds ->
  gz_blks (gz_set_strm (GzDef z' ds') g) = gz_blks g.
Proof.
  intros g z ds z' ds' ES BL. unfold gz_blks.
  change (gz_strm_blks (gz_strm (gz_set_strm (GzDef z' ds') g))) with (gz_def_blks ds').
  rewrite ES, BL. reflexivity.
Qed.

 
Lemma rs_keep : forall g, wokBw g -> dl_rel g (reset_strm g).
Proof.
  intros g WW. pose proof WW as (W & XA & XB & XC). unfold reset_strm.
  destruct (gz_strm g) as [|z ds|z st] eqn:ES; [apply dl_refl; exact WW | | apply dl_refl; exact WW].
  destruct (XB z ds eq_refl) as (CK & DV).
  pose proof W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  assert (NZ : gz_size g <> 0) by (intros E; destruct (Z0 E) as (_ & _ & E2 & _); rewrite ES in E2; discriminate E2).
  destruct (ZN NZ) as (SZ & IN & INC & D1 & D0).
  assert (DZ : gz_direct g = 0)
    by (destruct DR as [DR|DR]; [exact DR | destruct (D1 DR) as (_ & E2); rewrite ES in E2; discriminate E2]).
  destruct (D0 DZ) as (bo & os & z0 & ds0 & q & EO & LO & BO & ES0 & GH0 & EW & EL & HD & ENO & N0 & NQ & QS & AO).
  rewrite ES in ES0. injection ES0 as E1 E2. subst z0 ds0.
  destruct (GzDinvFacts.reset14m_keep z ds DV GH0 CK) as (DV' & GH' & CK' & HD' & BL').
  destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER. cbn [fst snd] in DV', GH', CK', HD', BL'.
  destruct (reset14m_wcfg ds (mkZCall [] 0 z) ds' zr ER) as (EW' & EL'). rewrite EW in EW'. rewrite EL in EL'.
  split; [split|].
  - apply (wok_strm g z ds); assumption.
  - unfold GzWriteRun.gz_wokx. split; [exact XA|]. split; [|exact XC].
    intros z1 ds1 E. change (GzDef (zr_strm zr) ds' = GzDef z1 ds1) in E. injection E as E1 E2. subst z1 ds1.
    split; [exact CK' | exact DV'].
  - split; [apply (blks_strm_eq g z ds); assumption|]. apply cr_of_eq; [exact W | reflexivity ..].
Qed.

 
Lemma zlen_nn : forall l, 0 <= zlen l.
Proof. intros l. unfold zlen. lia. Qed.

Lemma zlen_splice : forall l off src, 0 <= off -> off + zlen src <= zlen l -> zlen (splice l off src) = zlen l.
Proof.
  intros l off src H1 H2. unfold splice, zfirst, zskip, zlen in *.
  rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

Lemma byte_list_splice : forall l off src, byte_list l -> byte_list src -> byte_list (splice l off src).
Proof.
  intros l off src B1 B2. unfold splice, byte_list, zfirst, zskip in *.
  apply Forall_app; split; [apply Forall_firstn_c; exact B1|].
  apply Forall_app; split; [exact B2 | apply Forall_skipn_c; exact B1].
Qed.

Lemma zlen_in_src : forall g, 0 <= gz_avail_in g -> zlen (in_src g []) <= gz_avail_in g.
Proof.
  intros g A. unfold in_src, zfirst, zlen. destruct (gz_next_in g); rewrite length_firstn; lia.
Qed.

 
Lemma wok_intro_def : forall g,
  gz_mode g = GZ_WRITE -> 8 <= gz_want g -> 2 * gz_want g <= 8388640 -> gz_direct g = 0 -> 0 <= gz_skip g ->
  (gz_again g = 0 \/ gz_again g = 1) -> (gz_reset g = 0 \/ gz_reset g = 1) -> (gz_finish g = 0 \/ gz_finish g = 1) ->
  gz_size g = gz_want g ->
  (exists b bs, gz_in g = Some (b, bs) /\ zlen bs = 2 * gz_want g /\ byte_list bs) ->
  in_okv (gz_next_in g) (gz_avail_in g) (gz_want g) (2 * gz_want g) ->
  (exists b os z ds q, gz_out g = Some (b, os) /\ zlen os = gz_want g /\ byte_list os /\ gz_strm g = GzDef z ds
     /\ DeflateState.ds_gzhead ds = 0 /\ DeflateState.ds_w_size ds = 32768 /\ DeflateState.ds_lit_bufsize ds = 16384
     /\ DeflateHdrpDef.HDRP GzHeader.gz_header_zero ds
     /\ gz_next_out g = GpBuf q /\ 0 <= gz_next g /\ gz_next g <= q /\ q <= gz_size g /\ gz_avail_out g = gz_size g - q) ->
  wokB g.
Proof.
  intros g M W1 W2 D S A R F SZ IN INC OUT. unfold wokB.
  split; [exact M|]. split; [exact W1|]. split; [exact W2|]. split; [left; exact D|]. split; [exact S|].
  split; [exact A|]. split; [exact R|]. split; [exact F|].
  split; [intros H; exfalso; lia|]. intros _. split; [exact SZ|]. split; [exact IN|]. split; [exact INC|].
  split; [intros H; rewrite D in H; discriminate H|]. intros _. exact OUT.
Qed.

 
Lemma ds_keep : forall g flush g' ext' rc made, wokBw g -> 0 <= flush <= 5 ->
  defl_step g [] flush = (g', ext', rc, made) -> dl_rel g g' /\ ext' = [].
Proof.
  intros g flush g' ext' rc made WW FL ED.
  pose proof WW as (W & XA & XB & XC).
  unfold defl_step in ED. destruct (gz_strm g) as [|z ds|z st] eqn:ES.
  1,3: injection ED as E1 E2 _ _; subst g' ext'; split; [apply dl_refl; exact WW | reflexivity].
  destruct (XB z ds eq_refl) as (CK & DV).
  pose proof W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  assert (NZ : gz_size g <> 0) by (intros E; destruct (Z0 E) as (_ & _ & E2 & _); rewrite ES in E2; discriminate E2).
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & INC & D1 & D0).
  assert (DZ : gz_direct g = 0)
    by (destruct DR as [DR|DR]; [exact DR | destruct (D1 DR) as (_ & E2); rewrite ES in E2; discriminate E2]).
  destruct (D0 DZ) as (bo & os & z0 & ds0 & q & EO & LO & BO & ES0 & GH0 & EW & EL & HD & ENO & N0 & NQ & QS & AO).
  rewrite ES in ES0. injection ES0 as E1 E2. subst z0 ds0.
  assert (ZC : RefDeflateRel.zcall_ok (mkZCall (in_src g []) (gz_avail_out g) z))
    by (exact (gz_dinv_call_B g z ds W ES DV)).
  destruct (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z) flush)
    as [ds' zr] eqn:EG.
  destruct (GzDinvFacts.defl_gm_keep z ds (in_src g []) (gz_avail_out g) flush ds' zr DV GH0 CK ZC ltac:(lia) EG)
    as (DV' & GH' & CK' & HD' & BL' & LO' & LC' & BO').
  destruct (gm_wcfg z ds (in_src g []) (gz_avail_out g) flush ds' zr DV GH0 ZC ltac:(lia) EG) as (EWd & ELd).
  unfold in_adv in ED. cbv beta iota zeta in ED.
  injection ED as Eg Ee _ _.
  split.
  2: { rewrite <- Ee. destruct (gz_next_in g); [reflexivity | unfold zskip; apply skipn_nil]. }
  assert (LI' : zlen (in_src g []) <= gz_avail_in g) by (apply zlen_in_src; exact (wok_avail_nn g W)).
  assert (FE : gz_self g' = gz_self g /\ gz_path_blk g' = gz_path_blk g /\ gz_mode g' = gz_mode g
               /\ gz_want g' = gz_want g /\ gz_direct g' = gz_direct g /\ gz_skip g' = gz_skip g
               /\ gz_size g' = gz_size g /\ gz_in g' = gz_in g /\ gz_again g' = gz_again g
               /\ gz_reset g' = gz_reset g /\ gz_finish g' = gz_finish g /\ gz_next g' = gz_next g
               /\ gz_err g' = gz_err g /\ gz_msg g' = gz_msg g /\ gz_path g' = gz_path g
               /\ gz_pos g' = gz_pos g /\ gz_have g' = gz_have g)
    by (rewrite <- Eg; repeat split).
  destruct FE as (Fself & Fpb & Fmode & Fwant & Fdir & Fskip & Fsize & Fin & Fag & Frs & Ffn & Fnext & Ferr & Fmsg & Fpath
                  & Fpos & Fhave).
  assert (Eni : gz_next_in g' = ptr_add (gz_next_in g) (zr_consumed zr)) by (rewrite <- Eg; reflexivity).
  assert (Eai : gz_avail_in g' = gz_avail_in g - zr_consumed zr) by (rewrite <- Eg; reflexivity).
  assert (Eno : gz_next_out g' = GpBuf (ptr_off (gz_next_out g) + zlen (zr_output zr))) by (rewrite <- Eg; reflexivity).
  rewrite ENO in Eno. cbn [ptr_off] in Eno.
  assert (Eao : gz_avail_out g' = gz_avail_out g - zlen (zr_output zr)) by (rewrite <- Eg; reflexivity).
  assert (Eout : gz_out g' = buf_set (gz_out g) (splice (buf_bytes (gz_out g)) (ptr_off (gz_next_out g)) (zr_output zr)))
    by (rewrite <- Eg; reflexivity).
  rewrite EO, ENO in Eout. cbn [buf_set buf_bytes ptr_off] in Eout.
  assert (Est : gz_strm g' = GzDef (zr_strm zr) ds') by (rewrite <- Eg; reflexivity).
  pose proof (zlen_nn (zr_output zr)) as ZO.
  split; [split|split].
  - apply wok_intro_def.
    + rewrite Fmode; exact MD.
    + rewrite Fwant; exact W1.
    + rewrite Fwant; exact W2.
    + rewrite Fdir; exact DZ.
    + rewrite Fskip; exact SK.
    + rewrite Fag; exact AG.
    + rewrite Frs; exact RS.
    + rewrite Ffn; exact FN.
    + rewrite Fsize, Fwant; exact SZ.
    + exists bi, bs. rewrite Fin, Fwant. split; [exact EI|]. split; [exact LI | exact BI].
    + rewrite Eni, Eai, Fwant. apply in_okv_adv; [exact INC | lia | lia | lia].
    + exists bo, (splice os q (zr_output zr)), (zr_strm zr), ds', (q + zlen (zr_output zr)).
      rewrite Eout, Est, Eno, Eao, Fnext, Fsize, Fwant.
      split; [reflexivity|]. split; [rewrite zlen_splice; [exact LO | lia | lia]|].
      split; [apply byte_list_splice; [exact BO | exact BO']|].
      split; [reflexivity|]. split; [exact GH'|]. split; [rewrite EWd; exact EW|]. split; [rewrite ELd; exact EL|].
      split; [exact HD'|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. split; [lia | lia].
  - unfold GzWriteRun.gz_wokx. rewrite Ferr, Fmsg. split; [exact XA|]. split.
    + intros z' ds'' E. rewrite Est in E. injection E as E1 E2. subst z' ds''. split; [exact CK' | exact DV'].
    + unfold GzPathS.gz_path_ok. rewrite Fpath. exact XC.
  - unfold gz_blks. rewrite Fself, Fpb, Fin, Eout, Fmsg, Est, EO, ES. cbn [gz_strm_blks]. rewrite BL'. reflexivity.
  - split; [exact Fself|]. split; [exact Fsize|]. split; [exact Fwant|]. split; [exact Fin|]. split; [exact Fskip|].
    split; [exact Fdir|]. split; [rewrite Eai; lia|].
    split; [| split; [rewrite Ferr; exact (fun H => H) | split; [exact Fpos | exact Fhave]]].
    intros A0. rewrite Eni. assert (C0 : zr_consumed zr = 0) by lia. rewrite C0.
    destruct (gz_next_in g); cbn [ptr_add]; rewrite Z.add_0_r; reflexivity.
Qed.

 
 

Lemma dloop_runL : forall fuel g flush ret own, wokBw g -> 0 <= flush <= 5 ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => dloop hk fuel g [] flush ret) own
    (fun r kept => kept = own /\ snd r = [] /\ dl_rel g (snd (fst r))).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g flush ret own WW FL.
  - cbn [dloop]. apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | apply dl_refl; exact WW].
  - cbn [dloop].
    eapply bind00 with (R1 := fun og kept => kept = own /\ wo_rel g (snd og)).
    { destruct (_ || _).
      - apply wr_out_runL.
        pose proof (proj1 WW) as (_ & _ & _ & _ & _ & _ & _ & _ & Z0 & ZN).
        destruct (Z.eq_dec (gz_size g) 0) as [E|E].
        + destruct (Z0 E) as (_ & O0 & _). rewrite O0. apply Forall_nil.
        + destruct (ZN E) as (_ & _ & _ & D1 & D0). destruct (gz_direct g =? 0) eqn:DZ.
          * apply Z.eqb_eq in DZ. destruct (D0 DZ) as (bo & os & _ & _ & _ & EO & _ & BO & _). rewrite EO. exact BO.
          * apply Z.eqb_neq in DZ. pose proof (proj1 WW) as (_ & _ & _ & DR & _).
            destruct DR as [DR|DR]; [contradiction|]. destruct (D1 DR) as (O0 & _). rewrite O0. apply Forall_nil.
      - apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | left; reflexivity]. }
    intros [ok g1] kept (-> & WR). cbn [snd] in WR. cbv beta iota.
    pose proof (wo_keep g g1 WW WR) as D1.
    destruct ok; cbn [negb].
    2: { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact D1]. }
    change (if gz_avail_out g1 =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1))
            else g1) with (ao_fix g1).
    pose proof (dl_trans _ _ _ D1 (ao_keep g1 (proj1 D1))) as D2.
    destruct (defl_step (ao_fix g1) [] flush) as [[[g3 ext3] rc] made] eqn:ED.
    destruct (ds_keep (ao_fix g1) flush g3 ext3 rc made (proj1 D2) FL ED) as (D3 & ->).
    pose proof (dl_trans _ _ _ D2 D3) as D4.
    destruct (rc =? ZW_STREAM_ERROR).
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact D4]. }
    destruct (made =? 0).
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact D4]. }
    eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply (IH g3 flush rc own (proj1 D4) FL)].
    intros a k (E1 & E2 & D5). split; [exact E1|]. split; [exact E2 | exact (dl_trans _ _ _ D4 D5)].
Qed.

 
Lemma wr_direct_runL : forall fuel g own, wokBw g ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => wr_direct hk fuel g []) own
    (fun r kept => kept = own /\ snd r = [] /\ dl_rel g (snd (fst r))).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g own WW.
  - cbn [wr_direct]. apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | apply dl_refl; exact WW].
  - cbn [wr_direct]. destruct (gz_avail_in g =? 0) eqn:A0.
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | apply dl_refl; exact WW]. }
    apply Z.eqb_neq in A0. pose proof WW as (W & X).
    destruct (wok_in g W) as (I1 & I0).
    assert (NZ : gz_size g <> 0) by (intros E; exact (A0 (I0 E))).
    pose proof W as (_ & W1 & _ & _ & _ & _ & R & F & _ & ZN).
    destruct (ZN NZ) as (SZ & (bi & bs & EI & _ & BI) & _ & _ & _).
    destruct (I1 NZ) as [(A1 & _)|(q & ENI & Q0 & AP & QA)]; [contradiction|].
    set (bs1 := zfirst (Z.min (gz_avail_in g) WMAX) (in_src g [])).
    assert (BS : Forall (fun b => 0 <= b < 256) bs1).
    { unfold bs1, in_src. rewrite ENI, EI. cbn [buf_bytes]. unfold zfirst, zskip.
      apply Forall_firstn_c, Forall_firstn_c, Forall_skipn_c. exact BI. }
    assert (LB : ZIface.zlength bs1 <= gz_avail_in g).
    { unfold bs1, zfirst, ZIface.zlength. rewrite length_firstn. pose proof (wok_avail_nn g W). lia. }
    unfold write0.
    eapply bind00 with (R1 := fun rg kept => kept = own /\ (fst rg = -1 \/ 0 <= fst rg <= ZIface.zlength bs1)
                                            /\ snd rg = gz_set_again 0 g).
    + eapply bind00 with (R1 := fun _ kept => kept = own); [apply GzRunFacts.gz_runL_set_errno; reflexivity|].
      intros [] kept ->.
      eapply bind00 with (R1 := fun r kept => kept = own /\ (r = -1 \/ 0 <= r <= ZIface.zlength bs1)).
      * apply GzRunFacts.gz_runL_write_res; [exact BS | intros r Hr; split; [reflexivity | exact Hr]].
      * intros r kept (-> & Hr). apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [reflexivity|]. split; [exact Hr | reflexivity].
    + intros [r g1] kept (-> & Hr & E1). cbn [fst snd] in Hr, E1. subst g1.
      pose proof (dl_again 0 g (or_introl eq_refl) WW) as DA.
      destruct (r <? 0) eqn:RN.
      * apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact DA].
      * apply Z.ltb_ge in RN.
        assert (R0 : 0 <= r <= gz_avail_in g) by lia.
        unfold in_adv. change (gz_next_in (gz_set_again 0 g)) with (gz_next_in g). rewrite ENI. cbv beta iota zeta.
        set (g2 := gz_set_avail_in (gz_avail_in (gz_set_again 0 g) - r) (gz_set_next_in (ptr_add (GpBuf q) r) (gz_set_again 0 g))).
        pose proof (proj1 DA) as (WA & XA').
        assert (D2 : dl_rel (gz_set_again 0 g) g2).
        { split; [split|].
          - apply (wok_frame (gz_set_again 0 g)); try reflexivity.
            + intros q' _ H; exact H.
            + left; reflexivity.
            + exact R.
            + exact F.
            + intros _. change (in_okv (ptr_add (GpBuf q) r) (gz_avail_in g - r) (gz_want g) (2 * gz_want g)).
              apply in_okv_adv;
                [right; exists q; split; [reflexivity|]; split; [exact Q0|]; split; [exact AP | exact QA] | lia | lia | lia].
            + intros E. exfalso. exact (NZ E).
            + exact WA.
          - apply (wokx_frame (gz_set_again 0 g)); try reflexivity. exact XA'.
          - split; [reflexivity|].
            split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            split; [reflexivity|].
            split; [change (0 <= gz_avail_in g - r <= gz_avail_in g); lia|].
            split; [intros E; exfalso; exact (A0 E)|]. split; [exact (fun H => H)|]. split; reflexivity. }
        eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply (IH g2 own (proj1 D2))].
        intros a k (E1 & E2 & D3). split; [exact E1|]. split; [exact E2|]. exact (dl_trans _ _ _ (dl_trans _ _ _ DA D2) D3).
Qed.

 
 

Lemma gz_error_m_wokw6 : forall g err msg alloc, wokBw g -> wokBw (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc (W & _ & B & C).
  destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & m & -> & HM & _).
  split; [exact W|]. split; [exact HM|]. split; [exact B | exact C].
Qed.

Lemma len_errmsg : forall g e m, (length (gz_blks (gz_set_errmsg e m g)) <= S (length (gz_blks g)))%nat.
Proof.
  intros g e m. rewrite (Permutation_length (GzErrorRun.blks_errmsg e m g)), (Permutation_length (GzErrorRun.gz_blks_msg g)).
  rewrite !length_app. destruct m; destruct (gz_msg g); cbn [GzErrorRun.msgblk length]; lia.
Qed.

Lemma dl_if_again : forall g g1 (c : bool), dl_rel g g1 -> dl_rel g (if c then gz_set_again 1 g1 else g1).
Proof. intros g g1 c D. destruct c; [exact (dl_trans _ _ _ D (dl_again 1 g1 (or_intror eq_refl) (proj1 D))) | exact D]. Qed.

Lemma dl_if_fin : forall g g1 (c1 c2 : bool), dl_rel g g1 ->
  dl_rel g (if c1 then (if c2 then gz_set_reset 1 g1 else gz_set_finish 1 g1) else g1).
Proof.
  intros g g1 c1 c2 D. destruct c1; [|exact D]. destruct c2.
  - exact (dl_trans _ _ _ D (dl_reset 1 g1 (or_intror eq_refl) (proj1 D))).
  - exact (dl_trans _ _ _ D (dl_finish 1 g1 (or_intror eq_refl) (proj1 D))).
Qed.

Lemma gzerr_runL : forall g0 g err s own, dl_rel g0 g -> Permutation (gz_blks g0) own -> (length s <= 40)%nat ->
  gz_s32 err ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err (Some s)) own
    (fun g1 kept => wokBw g1 /\ Permutation (gz_blks g1) kept /\ cr g0 g1
                    /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1).
Proof.
  intros g0 g err s own (WW & BL & C0) P LS SE.
  assert (P' : Permutation (gz_blks g) own) by (rewrite BL; exact P).
  eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply GzErrorRun.gz_error_runL].
  - intros g1 kept (P1 & alloc & E1). subst g1.
    pose proof (gz_error_m_wokw6 g err (Some s) alloc WW) as W1.
    pose proof (gz_error_m_err g err (Some s) alloc) as EE.
    destruct (GzErrorRun.gz_error_m_errmsg g err (Some s) alloc) as (e & m & EQ & _ & _).
    rewrite EQ in W1, P1, EE |- *.
    assert (Se : gz_s32 e)
      by (change (gz_err (gz_set_errmsg e m g)) with e in EE; destruct EE as [-> | ->]; [exact SE | exact s32_mem]).
    split; [exact W1|]. split; [exact P1|].
    split.
    { eapply cr_trans; [exact C0|]. pose proof (wok_avail_nn g (proj1 WW)) as A.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [change (0 <= gz_avail_in g <= gz_avail_in g); lia|].
      split; [intros _; reflexivity|]. split; [intros _; exact Se|]. split; reflexivity. }
    rewrite <- (Permutation_length P1), <- (Permutation_length P'). pose proof (len_errmsg g e m). lia.
  - exact (proj1 (proj2 WW)).
  - exact P'.
  - intros s' E b. injection E as <-. apply msg_req_ok; [exact (proj2 (proj2 (proj2 WW))) | exact LS].
Qed.

Lemma werr_runL : forall g0 g own, dl_rel g0 g -> Permutation (gz_blks g0) own ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => werr hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) own
    (fun g1 kept => wokBw g1 /\ Permutation (gz_blks g1) kept /\ cr g0 g1
                    /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1).
Proof.
  intros g0 g own D P. unfold werr.
  eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun _ kept => kept = own);
    [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
  intros e kept ->. apply gzerr_runL; [apply dl_if_again; exact D | exact P | apply strerror_len | s32_const].
Qed.

 
Definition err_rel (g0 : gzst) (own : list N) (ext : list Z) (r : Z * gzst * list Z) (kept : list N) : Prop :=
  wokBw (snd (fst r)) /\ Permutation (gz_blks (snd (fst r))) kept /\ cr g0 (snd (fst r))
  /\ snd r = ext /\ fst (fst r) = -1 /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1.

Lemma ret_err : forall g0 own (ext : list Z) g1 kept,
  wokBw g1 /\ Permutation (gz_blks g1) kept /\ cr g0 g1 /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1 ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun _ => ZIface.sret (-1, g1, ext)) kept (err_rel g0 own ext).
Proof.
  intros g0 own ext g1 kept (W & P & C & L). apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold err_rel. cbn [fst snd].
  split; [exact W|]. split; [exact P|]. split; [exact C|]. split; [reflexivity|]. split; [reflexivity | exact L].
Qed.

Lemma err_ret_runL : forall g0 g err s own (ext : list Z), dl_rel g0 g -> Permutation (gz_blks g0) own ->
  (length s <= 40)%nat -> gz_s32 err ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err (Some s)) (fun g1 => ZIface.sret (-1, g1, ext))) own
    (err_rel g0 own ext).
Proof.
  intros g0 g err s own ext D P LS SE.
  eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0); [lia | lia | lia | apply (gzerr_runL g0 g err s own D P LS SE) |].
  intros g1 kept H. apply ret_err. exact H.
Qed.

 
 

Definition rc_rel (g : gzst) (own : list N) (r : Z * gzst * list Z) (kept : list N) : Prop :=
  wokBw (snd (fst r)) /\ Permutation (gz_blks (snd (fst r))) kept /\ cr g (snd (fst r)) /\ snd r = []
  /\ ((fst (fst r) = 0 /\ kept = own) \/ (fst (fst r) = -1 /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1)).
Definition ntk (r : Z * gzst * list Z) : Z := if fst (fst r) =? -1 then 1 else 0.

Lemma ntk_nn : forall r, 0 <= ntk r.
Proof. intros r. unfold ntk. destruct (_ =? _); lia. Qed.

Lemma ntk_le1 : forall r, ntk r <= 1.
Proof. intros r. unfold ntk. destruct (_ =? _); lia. Qed.

Lemma err_to_rc : forall g own (r : Z * gzst * list Z) kept, err_rel g own [] r kept -> 1 <= ntk r /\ rc_rel g own r kept.
Proof.
  intros g own r kept (W & P & C & E & R & L). split; [unfold ntk; rewrite R, Z.eqb_refl; lia|].
  split; [exact W|]. split; [exact P|]. split; [exact C|]. split; [exact E|]. right. split; [exact R | exact L].
Qed.

Lemma rc_shift : forall g g' own r kept, cr g g' -> rc_rel g' own r kept -> rc_rel g own r kept.
Proof.
  intros g g' own r kept C (W & P & C' & E & D). split; [exact W|]. split; [exact P|]. split; [exact (cr_trans _ _ _ C C')|].
  split; [exact E | exact D].
Qed.

Lemma tail_runLd : forall g flush own, wokBw g -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd ntk 1 ZHooksD.G0
    (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] flush) own (rc_rel g own).
Proof.
  intros g flush own WW FL P. unfold gz_comp_tail.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? ZW_NO_FLUSH)).
  { apply runLd_ret; [apply ntk_nn | lia |].
    split; [exact WW|]. split; [exact P|]. split; [exact (proj2 (proj2 (dl_refl g WW)))|]. split; [reflexivity|].
    left. split; reflexivity. }
  cbv zeta.
  assert (D0 : dl_rel g (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g))).
  { destruct (gz_reset g =? 0); [apply dl_refl; exact WW|].
    pose proof (rs_keep g WW) as R1. exact (dl_trans _ _ _ R1 (dl_reset 0 _ (or_introl eq_refl) (proj1 R1))). }
  revert D0. generalize (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)). intros g0 D0.
  eapply (runLd_bind_gen (fun _ => 0) 0 (fun _ b => ntk b) (fun _ => 1) (fun _ => 0) ntk 1);
    [intros; cbv beta; lia | lia | intros; cbv beta; lia
    | apply GzRunFacts.gz_runLd_of_runL; apply dloop_runL; [exact (proj1 D0) | exact FL] |].
  intros [[co g1] ext1] kept (-> & E1 & D1). cbn [snd fst] in E1, D1. subst ext1.
  split; [cbv beta; lia|].
  pose proof (dl_trans _ _ _ D0 D1) as D2.
  cbv beta iota.
  destruct co as [|rt|].
  - apply runLd_ret; [apply ntk_nn | lia |].
    assert (D3 : dl_rel g (if flush =? ZW_FINISH then gz_set_reset 1 g1 else g1)).
    { destruct (flush =? ZW_FINISH); [exact (dl_trans _ _ _ D2 (dl_reset 1 g1 (or_intror eq_refl) (proj1 D2))) | exact D2]. }
    destruct D3 as (W3 & B3 & C3). cbn [fst snd].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact C3|]. split; [reflexivity|]. left; split; reflexivity.
  - eapply runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun _ kept => kept = own);
           [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
         intros e kept ->. cbv zeta.
         apply (err_ret_runL g); [apply dl_if_fin, dl_if_again; exact D2 | exact P | apply strerror_len
                                 | s32_const]. }
    intros r k' H. apply err_to_rc. exact H.
  - eapply runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         apply (err_ret_runL g); [exact D2 | exact P | exact msg_corrupt_len | s32_const]. }
    intros r k' H. apply err_to_rc. exact H.
Qed.

 
Section CompK.
  Local Open Scope sm_scope.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  Variable gzerr_m : gzst -> Z -> option (list Z) -> SM G gzst.
  Variable strerror_m : Z -> list Z.
  Definition comp_k (ext : list Z) (flush : Z) (rg : Z * gzst) : SM G (Z * gzst * list Z) :=
    let '(r0, g) := rg in
    if r0 =? -1 then sret (-1, g, ext)
    else if negb (gz_direct g =? 0) then
      do og <- wr_direct hk (S (Z.to_nat (gz_avail_in g))) g ext ;
      let '(ok, g, ext) := og in
      if ok then sret (0, g, ext) else (do g <- werr hk gzerr_m strerror_m g ; sret (-1, g, ext))
    else if gz_finish g =? 0 then gz_comp_tail hk gzerr_m strerror_m g ext flush
    else
      let g := gz_set_finish 0 g in
      if (gz_avail_in g =? 0) && (flush =? ZW_FINISH) then gz_comp_tail hk gzerr_m strerror_m g ext flush
      else
        do rf <- gz_comp_tail hk gzerr_m strerror_m (gz_set_avail_in 0 g) [] ZW_FINISH ;
        let '(r1, g1, _) := rf in
        let g := gz_set_avail_in (gz_avail_in g) g1 in
        if r1 =? -1 then sret (-1, g, ext) else gz_comp_tail hk gzerr_m strerror_m g ext flush.
End CompK.

Lemma comp_x_k : forall {G : Type} (hk : ZHooksS.gzhooks G) gzerr strerr g ext flush,
  gz_comp_x hk gzerr strerr g ext flush
  = ZIface.sbind (if gz_size g =? 0 then gz_init_m hk gzerr g else ZIface.sret (0, g)) (comp_k hk gzerr strerr ext flush).
Proof. intros. reflexivity. Qed.

Lemma comp_k_runLd : forall g flush own, wokBw g -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd ntk 1 ZHooksD.G0
    (fun hk => comp_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m [] flush (0, g)) own (rc_rel g own).
Proof.
  intros g flush own WW FL P. unfold comp_k. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (negb (gz_direct g =? 0)) eqn:DN.
  - eapply (runLd_bind_gen (fun _ => 0) 0 (fun _ b => ntk b) (fun _ => 1) (fun _ => 0) ntk 1);
      [intros; cbv beta; lia | lia | intros; cbv beta; lia
      | apply GzRunFacts.gz_runLd_of_runL; apply wr_direct_runL; exact WW |].
    intros [[ok g1] ext1] kept (-> & E1 & D1). cbn [fst snd] in E1, D1. subst ext1. split; [cbv beta; lia|].
    cbv beta iota. destruct ok.
    + apply runLd_ret; [apply ntk_nn | lia |]. destruct D1 as (W1 & B1 & C1). cbn [fst snd].
      split; [exact W1|]. split; [rewrite B1; exact P|]. split; [exact C1|]. split; [reflexivity|]. left; split; reflexivity.
    + eapply runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
      2: { apply GzRunFacts.gz_runLd_of_runL.
           eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0); [lia | lia | lia | apply (werr_runL g g1 own D1 P) |].
           intros g2 kept2 H. apply ret_err. exact H. }
      intros r k' H. apply err_to_rc. exact H.
  - destruct (gz_finish g =? 0).
    + apply tail_runLd; assumption.
    + cbv zeta.
      pose proof (dl_finish 0 g (or_introl eq_refl) WW) as (WF & BF & CF).
      assert (PF : Permutation (gz_blks (gz_set_finish 0 g)) own) by (rewrite BF; exact P).
      destruct ((gz_avail_in (gz_set_finish 0 g) =? 0) && (flush =? ZW_FINISH)).
      * eapply runLd_weaken_rel; [apply Z.le_refl | | apply tail_runLd; [exact WF | exact FL | exact PF]].
        intros r k' H. split; [lia | exact (rc_shift _ _ _ _ _ CF H)].
      * set (gf := gz_set_finish 0 g) in *.
        pose proof (proj1 WF) as WokF. destruct (wok_in gf WokF) as (I1 & I0).
        pose proof (wok_avail_nn gf WokF) as AF.
        assert (DA : dl_rel gf (gz_set_avail_in 0 gf)).
        { pose proof WokF as (_ & Wa & _ & _ & _ & A1 & R1' & F1 & _ & ZNF).
          split; [split|].
          - apply (wok_frame gf); try reflexivity.
            + intros q _ H; exact H.
            + exact A1.
            + exact R1'.
            + exact F1.
            + intros NZ. change (in_okv (gz_next_in gf) 0 (gz_want gf) (2 * gz_want gf)).
              destruct (ZNF NZ) as (SZF & _).
              destruct (I1 NZ) as [(_ & H)|(q & E & Q0 & _ & QA)]; [left; split; [reflexivity | exact H]|].
              left. split; [reflexivity|]. exists q. split; [exact E | lia].
            + exact WokF.
          - apply (wokx_frame gf); try reflexivity. exact (proj2 WF).
          - split; [reflexivity|].
            split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            split; [reflexivity|].
            split; [change (0 <= 0 <= gz_avail_in gf); lia|]. split; [intros _; reflexivity|].
            split; [exact (fun H => H)|]. split; reflexivity. }
        eapply (runLd_bind_gen ntk 1 (fun a b => ntk b - ntk a) (fun a => if fst (fst a) =? -1 then 0 else 1)
                  (fun a => if fst (fst a) =? -1 then 1 else 0) ntk 1);
          [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst (fst a) =? -1); lia
          | apply tail_runLd; [exact (proj1 DA) | unfold ZW_FINISH; lia | rewrite (proj1 (proj2 DA)); exact PF] |].
        intros [[r1 g1] ext1] kept (W1 & P1 & C1 & E1 & RR). cbn [fst snd] in W1, P1, C1, E1, RR. subst ext1.
        assert (WR : wokBw (gz_set_avail_in (gz_avail_in gf) g1) /\ cr gf (gz_set_avail_in (gz_avail_in gf) g1)).
        { destruct C1 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
          pose proof W1 as (Wk1 & Wx1). pose proof Wk1 as (_ & _ & _ & _ & _ & A1 & R1' & F1 & _).
          split; [split|].
          - apply (wok_frame g1); try reflexivity.
            + intros q _ H; exact H.
            + exact A1.
            + exact R1'.
            + exact F1.
            + intros NZ. change (in_okv (gz_next_in g1) (gz_avail_in gf) (gz_want g1) (2 * gz_want g1)).
              change (gz_size g1 <> 0) in NZ. rewrite Ez in NZ.
              rewrite (Nx eq_refl), Ew. apply I1. exact NZ.
            + intros E0. change (gz_size g1 = 0) in E0. rewrite Ez in E0. exact (I0 E0).
            + exact Wk1.
          - apply (wokx_frame g1); try reflexivity. exact Wx1.
          - split; [exact Es|]. split; [exact Ez|]. split; [exact Ew|]. split; [exact Ei|]. split; [exact Ek|].
            split; [exact Ed|].
            split; [change (0 <= gz_avail_in gf <= gz_avail_in gf); lia|].
            split; [intros _; exact (Nx eq_refl)|]. split; [exact Er|]. split; [exact Ep | exact Eh]. }
        destruct WR as (WR & CR).
        destruct RR as [(R0 & ->)|(R0 & L1)]; subst r1.
        -- split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
           cbv beta iota zeta. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
           eapply runLd_weaken_rel; [apply Z.le_refl | | apply tail_runLd; [exact WR | exact FL | exact P1]].
           intros r k' H. split.
           ++ assert (N0 : ntk ((0, g1), []) = 0) by reflexivity. rewrite N0. lia.
           ++ exact (rc_shift _ _ _ _ _ (cr_trans _ _ _ CF CR) H).
        -- split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
           cbv beta iota zeta. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
           apply runLd_ret; [unfold ntk; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
           split; [exact WR|]. split; [exact P1|]. split; [exact (cr_trans _ _ _ CF CR)|]. split; [reflexivity|].
           right. split; [reflexivity | exact L1].
Qed.

Lemma comp_x_nz : forall g flush own, wokBw g -> 0 <= flush <= 5 -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd ntk 1 ZHooksD.G0
    (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] flush) own (rc_rel g own).
Proof.
  intros g flush own WW FL NZ P.
  assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
  unfold gz_comp_x. rewrite E.
  exact (comp_k_runLd g flush own WW FL P).
Qed.

 



Module GD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q2.

Definition gz_comp_run_bufs_c_stmt : Prop :=
  forall g ext flush, GzWriteRun.gz_wokwc g -> 0 <= flush <= 5 -> gz_size g <> 0 ->
    (forall a, gz_next_in g = GpAt a -> 0 <= gz_avail_in g < 2 ^ 31 /\ gz_avail_in g <= zlen ext /\ byte_list ext) ->
    ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0
      (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) (gz_blks g)
      (fun r kept => GzWriteRun.wrelc g (fst r) kept /\ (GzWriteRun.gz_wokw g -> GzWriteRun.wrel g (fst r) kept)
                     /\ gz_avail_in (snd (fst r)) <= gz_avail_in g
                     /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 -> exists q1, gz_next_in (snd (fst r)) = GpBuf q1)
                     /\ gz_size (snd (fst r)) = gz_size g
                     /\ (gz_pos (snd (fst r)) = gz_pos g /\ gz_skip (snd (fst r)) = gz_skip g
                         /\ gz_have (snd (fst r)) = gz_have g)).

 
Lemma wokc_of_wokB : forall g, wokB g -> GzWokC.gz_wokc g.
Proof.
  intros g W. unfold wokB in W. unfold GzWokC.gz_wokc.
  destruct W as (M & W1 & W2 & D & S & A & R & F & Z0 & ZN).
  refine (conj M (conj W1 (conj W2 (conj D (conj S (conj A (conj R (conj F (conj Z0 _))))))))).
  intros NZ. destruct (ZN NZ) as (SZ & IN & HP & D1 & D0).
  split; [exact SZ|]. split; [exact IN|]. split; [| split; [exact D1 | exact D0]].
  destruct HP as [(A0 & HB)|(q & E & Q0 & AP & QA)].
  - right. left. split; [exact A0 | exact HB].
  - right. right. exists q. split; [exact E|]. split; [exact Q0|]. split; [exact AP | exact QA].
Qed.

 
Lemma wokB_of_wokc : forall g, GzWokC.gz_wokc g -> (forall a, gz_next_in g <> GpAt a) -> wokB g.
Proof.
  intros g W NA. unfold GzWokC.gz_wokc in W. unfold wokB.
  destruct W as (M & W1 & W2 & D & S & A & R & F & Z0 & ZN).
  refine (conj M (conj W1 (conj W2 (conj D (conj S (conj A (conj R (conj F (conj Z0 _))))))))).
  intros NZ. destruct (ZN NZ) as (SZ & IN & HP & D1 & D0).
  split; [exact SZ|]. split; [exact IN|]. split; [| split; [exact D1 | exact D0]].
  destruct HP as [(a & Ea)|[(A0 & HB)|(q & E & Q0 & AP & QA)]].
  - exfalso. exact (NA a Ea).
  - left. split; [exact A0 | exact HB].
  - right. exists q. split; [exact E|]. split; [exact Q0|]. split; [exact AP | exact QA].
Qed.

 
Lemma wokB_buf : forall g, wokB g -> gz_size g <> 0 -> exists q, gz_next_in g = GpBuf q.
Proof.
  intros g (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN) NZ. destruct (ZN NZ) as (_ & _ & HP & _).
  destruct HP as [(_ & q & E & _)|(q & E & _)]; exists q; exact E.
Qed.

Lemma wokr_of_wokc : forall g, GzWokC.gz_wokc g -> GD.wokr g.
Proof.
  intros g W. unfold GzWokC.gz_wokc in W. unfold GD.wokr.
  destruct W as (M & W1 & W2 & D & S & A & R & F & Z0 & ZN).
  split; [exact M|]. split; [exact W1|]. split; [exact W2|]. split; [exact D|]. split; [exact S|].
  split; [exact A|]. split; [exact R|]. split; [exact F|].
  split; [intros E; destruct (Z0 E) as (I0 & O0 & S0 & _); split; [exact I0|]; split; [exact O0 | exact S0]|].
  intros E. destruct (ZN E) as (SZ & IN & _ & D1 & D0). split; [exact SZ|]. split; [exact IN|]. split; [exact D1 | exact D0].
Qed.

Lemma wokc_of_wokr_at : forall g, GD.wokr g -> gz_size g <> 0 -> (exists a, gz_next_in g = GpAt a) -> GzWokC.gz_wokc g.
Proof.
  intros g (M & W1 & W2 & D & S & A & R & F & Z0 & ZN) NZ HA. unfold GzWokC.gz_wokc.
  split; [exact M|]. split; [exact W1|]. split; [exact W2|]. split; [exact D|]. split; [exact S|].
  split; [exact A|]. split; [exact R|]. split; [exact F|].
  split; [intros E; exfalso; exact (NZ E)|].
  intros E. destruct (ZN E) as (SZ & IN & D1 & D0). split; [exact SZ|]. split; [exact IN|].
  split; [left; exact HA|]. split; [exact D1 | exact D0].
Qed.

Lemma wok_of_wokr_at0 : forall g, GD.wokr g -> gz_avail_in g = 0 -> gz_next_in g = GpAt 0 -> gz_wok g.
Proof.
  intros g (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN) A0 N0. unfold gz_wok.
  split; [exact MD|]. split; [exact W1|]. split; [exact W2|]. split; [exact DR|]. split; [exact SK|].
  split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
  split; [intros E; destruct (Z0 E) as (I0 & O0 & S0); split; [exact I0|]; split; [exact O0|]; split; [exact S0 | exact A0]|].
  intros E. destruct (ZN E) as (SZ & IN & D1 & D0). split; [exact SZ|]. split; [exact IN|].
  split; [left; split; [exact A0 | left; exact N0]|]. split; [exact D1 | exact D0].
Qed.

 
Lemma runL_conj_imp : forall {A} n j garb (m : GH -> SMG A) own (R1 R2 : A -> list N -> Prop) (P : Prop),
  GzRunFacts.gz_runL n j garb m own R1 -> (P -> GzRunFacts.gz_runL n j garb m own R2) ->
  GzRunFacts.gz_runL n j garb m own (fun a k => R1 a k /\ (P -> R2 a k)).
Proof.
  intros A n j garb m own R1 R2 P H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & PK & SW' & HR).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact PK|]. split; [exact SW'|].
  split; [exact HR|]. intros HP.
  destruct (H2 HP gh SW) as (a2 & gh2 & es2 & E2 & L2 & _ & _ & _ & _ & _ & _ & _ & _ & HR2).
  rewrite E in E2. injection E2 as Ea Eg. subst a2 gh2.
  rewrite L in L2. apply app_inv_tail in L2. apply (f_equal (@rev _)) in L2. rewrite !rev_involutive in L2. subst es2.
  exact HR2.
Qed.

 
Theorem gz_comp_run_bufs_c : gz_comp_run_bufs_c_stmt.
Proof.
  intros g ext flush (WC & WX) FL NZ HA HE.
  destruct (gz_next_in g) as [q|a] eqn:EN.
  -  
    assert (E0 : ext = []) by (apply HE; left; intros a E; first [discriminate E | rewrite EN in E; discriminate E]).
    subst ext.
    assert (WB : wokBw g).
    { split; [apply wokB_of_wokc; [exact WC | intros a E; first [discriminate E | rewrite EN in E; discriminate E]]
             | exact WX]. }
    eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
      apply (runL_conj_imp 1 1 ZHooksD.G0 _ (gz_blks g)
               (fun r kept => rc_rel g (gz_blks g) r kept)
               (fun r kept => GzCompRunPf.rc_rel g (gz_blks g) r kept) (GzWriteRun.gz_wokw g))].
    + intros r kept ((W & P & C & _ & _) & HS). destruct W as (Wb & Wx).
      pose proof C as (Cs & Cz & _ & _ & Ck & _ & (Ca0 & Ca) & _ & _ & Cp & Ch).
      split; [| split; [| split; [exact Ca | split; [| split; [exact Cz | split; [exact Cp | split; [exact Ck | exact Ch]]]]]]].
      * unfold GzWriteRun.wrelc. split; [split; [exact (wokc_of_wokB _ Wb) | exact Wx]|].
        split; [exact P|]. split; [exact Cs | exact (cr_s32 _ _ C)].
      * intros WW. destruct (HS WW) as (W2 & P2 & C2 & _ & _). unfold GzWriteRun.wrel.
        split; [exact W2|]. split; [exact P2|]. split; [exact (proj1 C2) | exact (GzCompRunPf.cr_s32 _ _ C2)].
      * intros q1 _ _. apply wokB_buf; [exact Wb | rewrite Cz; exact NZ].
    + apply (GzRunFacts.gz_runL_of_runLd ntk 1 1); [intros r; pose proof (ntk_le1 r); lia|].
      apply comp_x_nz; [exact WB | exact FL | exact NZ | apply Permutation_refl].
    + intros WW. apply (GzRunFacts.gz_runL_of_runLd GzCompRunPf.ntk 1 1); [intros r; pose proof (GzCompRunPf.ntk_le1 r); lia|].
      apply GzCompRunPf.comp_x_nz; [exact WW | exact FL | exact NZ | apply Permutation_refl].
  -  
    assert (DW : GD.dwok g ext).
    { split; [exact (wokr_of_wokc g WC)|]. split; [exact WX|]. split; [exists a; exact EN|].
      destruct (HA a ltac:(first [exact (eq_refl (GpAt a)) | exact EN])) as (A0 & AL & BX). split; [exact A0|]. split; [exact AL | exact BX]. }
    eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
      apply (GzRunFacts.gz_runL_of_runLd GzCompRunPf.ntk 1 1); [intros r; pose proof (GzCompRunPf.ntk_le1 r); lia|];
      apply GD.comp_x_d; [exact DW | exact FL | exact NZ | apply Permutation_refl]].
    intros r kept (W & P & C & _ & _). pose proof W as (Wr & Wx & (a1 & E1) & _).
    pose proof C as (Cs & Cz & _ & _ & Ck & _ & (Ca0 & Ca) & Cn & _ & Cp & Ch).
    assert (NZ1 : gz_size (snd (fst r)) <> 0) by (rewrite Cz; exact NZ).
    split; [| split; [| split; [exact Ca | split; [| split; [exact Cz | split; [exact Cp | split; [exact Ck | exact Ch]]]]]]].
    + unfold GzWriteRun.wrelc. split; [split; [exact (wokc_of_wokr_at _ Wr NZ1 (ex_intro _ a1 E1)) | exact Wx]|].
      split; [exact P|]. split; [exact Cs | exact (GzCompRunPf.cr_s32 _ _ C)].
    + intros (WW & WX0). unfold GzWriteRun.wrel.
      pose proof WW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN). destruct (ZN NZ) as (_ & _ & HP & _).
      try rewrite EN in HP.
      assert (AZ : gz_avail_in g = 0 /\ a = 0).
      { destruct HP as [(A0 & [Ea|(q & Eq & _)])|(q & Eq & _)]; [injection Ea as ->; split; [exact A0 | reflexivity]
        | discriminate Eq | discriminate Eq]. }
      destruct AZ as (A0 & ->).
      assert (A1 : gz_avail_in (snd (fst r)) = 0) by lia.
      assert (N1 : gz_next_in (snd (fst r)) = GpAt 0) by (rewrite (Cn A0); exact EN).
      split; [split; [exact (wok_of_wokr_at0 _ Wr A1 N1) | exact Wx]|].
      split; [exact P|]. split; [exact Cs | exact (GzCompRunPf.cr_s32 _ _ C)].
    + intros q1 E _. first [discriminate E | rewrite EN in E; discriminate E].
Qed.
