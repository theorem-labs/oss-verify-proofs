(* unit-d           , M0 inflate / route (A) phase (c): the decode loop of the two models commutes with the
   translation on every state where W5's own loop invariant (Z/ RefInflateSafeD.WINV) and spec/zmodel's
   (InflateInvC.pinvc, at the translated state) both hold. The pair is kept by every running step (Z/
   RefInflateSafeS1.dispatch_safe, spec/zmodel InfcLoop.dispatch_okc through TrDisp2.tr_dispatch), and it gives
   TrCheck.chk_ok at CHECK: WINV's [common] gives the canonical check when the check is adler32, pinvc's LRNGq the
   output bytes the check reads. *)

From Stdlib Require Import ZArith List Bool Lia.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms0
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms1 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCheck
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrDisp2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeS1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfcLoop.
Module ZD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Module ZS1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeS1.
Module SV0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.
Module SV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.
Module SL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfcLoop.
Open Scope Z_scope.

Local Notation idu := (fun x : unit => x).

(** generic: a loop commutes with a translation that commutes with the step on an invariant the step keeps *)
Lemma tr_iterK_pos_inv : forall {A A' B B'} (I : A -> Prop) (f : A -> A') (g : B -> B') (step : A -> A + B)
    (step' : A' -> A' + B'),
  (forall a, I a -> trSum f g (step a) = step' (f a)) ->
  (forall a a1, I a -> step a = inl a1 -> I a1) ->
  forall p a, I a -> (forall a1, ZI.iterK_pos p step a = inl a1 -> I a1)
                   /\ trSum f g (ZI.iterK_pos p step a) = SI.iterK_pos p step' (f a).
Proof.
  intros A A' B B' I f g step step' HS HI. induction p as [p IH|p IH|]; intros a Ha; cbn [ZI.iterK_pos SI.iterK_pos].
  - rewrite <- (HS a Ha). destruct (step a) as [a1|b] eqn:E1; cbn [trSum].
    2:{ split; [intros a2 X; discriminate X | reflexivity]. }
    pose proof (HI a a1 Ha E1) as Ha1. destruct (IH a1 Ha1) as [P1 Q1]. rewrite <- Q1.
    destruct (ZI.iterK_pos p step a1) as [a2|b] eqn:E2; cbn [trSum].
    2:{ split; [intros a3 X; discriminate X | reflexivity]. }
    exact (IH a2 (P1 a2 eq_refl)).
  - destruct (IH a Ha) as [P1 Q1]. rewrite <- Q1.
    destruct (ZI.iterK_pos p step a) as [a1|b] eqn:E1; cbn [trSum].
    2:{ split; [intros a2 X; discriminate X | reflexivity]. }
    exact (IH a1 (P1 a1 eq_refl)).
  - split; [intros a1 E; exact (HI a a1 Ha E) | exact (HS a Ha)].
Qed.

Lemma tr_iterZ_inv : forall {A A' B B'} (I : A -> Prop) (f : A -> A') (g : B -> B') (step : A -> A + B)
    (step' : A' -> A' + B') (dflt : A -> B) (dflt' : A' -> B'),
  (forall a, I a -> trSum f g (step a) = step' (f a)) ->
  (forall a a1, I a -> step a = inl a1 -> I a1) ->
  (forall a, I a -> g (dflt a) = dflt' (f a)) ->
  forall n a, I a -> g (ZI.iterZ n step dflt a) = SI.iterZ n step' dflt' (f a).
Proof.
  intros A A' B B' I f g step step' dflt dflt' HS HI HD n a Ha. unfold ZI.iterZ, SI.iterZ.
  destruct n as [|p|p]; [exact (HD a Ha)| |exact (HD a Ha)].
  destruct (tr_iterK_pos_inv I f g step step' HS HI p a Ha) as [P Q]. rewrite <- Q.
  destruct (ZI.iterK_pos p step a) as [a1|b] eqn:E; cbn [trSum]; [exact (HD a1 (P a1 eq_refl)) | reflexivity].
Qed.

(** small facts *)
Lemma wrap32_small : forall d, 0 <= d < 2 ^ 32 -> ZI.wrap32 d = d.
Proof.
  intros d Hd. unfold ZI.wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  apply Z.mod_small. exact Hd.
Qed.

Lemma fa_slice_nat : forall (P : Z -> Prop) (a : ZI.parr Z) k ofs,
  (forall i, ofs <= i < ofs + Z.of_nat k -> P (ZI.arr_get a i)) -> Forall P (ZI.arr_slice_nat a ofs k).
Proof.
  intros P a k. induction k as [|k IH]; intros ofs H; cbn [ZI.arr_slice_nat].
  - constructor.
  - constructor; [apply H; lia|]. apply IH. intros i Hi. apply H. lia.
Qed.

(** the istop translation *)
Definition trStop (x : ZA.istop) : SA.istop := match x with ZA.SLeave => SA.SLeave | ZA.SRet rc => SA.SRet rc end.
Definition trLR (p : ZA.istop * ZS.iw) : SA.istop * SS.iw := (trStop (fst p), trW (snd p)).

Section Loop.
  Variables (flush NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.

  (** the joint invariant: W5's on the Z/ state, spec/zmodel's on its translation *)
  Definition JI (w : ZS.iw) : Prop := ZD.WINV w /\ SV.pinvc NI NO WN TOT0 (trW w).

  Lemma JI_chk : forall w, JI w -> ZS.is_mode (ZS.w_s w) = ZS.CHECK -> chk_ok w.
  Proof.
    intros [s c r] [HW HP] E. cbn [ZS.w_s ZS.w_c ZS.w_r] in E.
    unfold ZD.WINV in HW. cbn [ZS.w_s ZS.w_c ZS.w_r] in HW. cbv zeta in HW. destruct HW as (_ & _ & HMF & _).
    rewrite E in HMF. assert (HC : ZD.common s) by exact HMF. clear HMF.
    destruct HP as (_ & HL & _). unfold SV0.LRNGq in HL. cbv zeta in HL. cbn [trW SS.w_s SS.w_c SS.w_r ZS.w_s ZS.w_c ZS.w_r] in HL.
    autorewrite with tr in HL.
    destruct HL as (_ & _ & HNO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HP0 & HL0 & HPL & _ & HLO & HOP
                    & _ & _ & _ & HOB & _).
    unfold chk_ok. cbn [ZS.w_s]. destruct (Z.eq_dec (ZS.is_flags s) 0) as [F|F]; [right | left; exact F].
    split; [exact (proj2 HC F) |].
    unfold chk_slice. cbn [ZS.w_r ZS.w_c]. cbv zeta.
    assert (D : 0 <= ZS.ir_out r - ZS.ir_left r < 2 ^ 32) by lia.
    rewrite (wrap32_small _ D). unfold ZI.arr_slice.
    apply fa_slice_nat. intros i Hi. rewrite Z2Nat.id in Hi by lia. exact (HOB i ltac:(lia)).
  Qed.

  Lemma tr_dispatch_ref : forall w, JI w ->
    trAR idu (ZA.dispatch ZS.ivar_ref flush w) = SA.dispatch SS.ivar_ref flush (trW w).
  Proof.
    intros w HJ. rewrite <- tr_ivar_ref. apply tr_dispatch. intros E. exact (JI_chk w HJ E).
  Qed.

  Lemma JI_step : forall w u w1, JI w -> ZA.dispatch ZS.ivar_ref flush w = ZS.ARun u w1 -> JI w1.
  Proof.
    intros w u w1 HJ E. pose proof HJ as [HW HP]. split.
    - destruct w as [s c r]. pose proof (ZS1.dispatch_safe flush (ZS.mkW s c r) s c r HW (Z.le_refl _)) as D.
      rewrite E in D. destruct D as [D _]. exact D.
    - pose proof (SL.dispatch_okc SS.ivar_ref flush NI NO WN TOT0 NI32 NO32 (trW w) HP) as [_ A].
      rewrite <- (tr_dispatch_ref w HJ) in A. rewrite E in A. cbn [trAR SV.apostc] in A. destruct A as [A _]. exact A.
  Qed.

  Theorem tr_inf_loop : forall w, JI w ->
    trLR (ZA.inf_loop ZS.ivar_ref flush w) = SA.inf_loop SS.ivar_ref flush (trW w).
  Proof.
    intros w HJ. unfold ZA.inf_loop, SA.inf_loop. cbv beta.
    assert (EF : SS.ic_avail_in (SS.w_c (trW w)) = ZS.ic_avail_in (ZS.w_c w)
                 /\ SS.ic_avail_out (SS.w_c (trW w)) = ZS.ic_avail_out (ZS.w_c w)) by (split; reflexivity).
    destruct EF as [E1 E2]. rewrite E1, E2.
    apply (tr_iterZ_inv JI trW trLR); [| | | exact HJ].
    - intros a Ha. cbv beta. rewrite <- (tr_dispatch_ref a Ha).
      destruct (ZA.dispatch ZS.ivar_ref flush a); reflexivity.
    - intros a a1 Ha E. cbv beta in E.
      destruct (ZA.dispatch ZS.ivar_ref flush a) as [u w1|w1|rc w1] eqn:ED; try discriminate E.
      injection E as E. subst a1. exact (JI_step a u w1 Ha ED).
    - intros a _. reflexivity.
  Qed.
End Loop.
