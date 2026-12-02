(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,                 ):                (         ) with the AddrA qualifier wrote no change:
   the text holds no image value. Relabel only: the statements are the 11-15 ones. *)
(*         (B7 AFPR,           , DEV): PrintfL's printf model in AsanW's footprint form, for any post of the run
   (implAMx: the footprint may change between steps, so implAM's fixed-footprint post would not do):
   - printf_model_outsA: Common/PrintfL/Printf_pieces.printf_model_outs: printf_model's run is its pieces sent through
     OUT, then the continuation;
   - stderr_bridgeA: U's DU/Pf/Printf_bridge.stderr_bridge: the pieces through AsanW's OUT_stderr (vfprintf's internal
     buffer), then vfprintf's final flush (D6A/AVfprintfSeA.FLUSH_stderrA), is Spec/Stdio.stderr_fprintf's buffering.
   The proofs are the implM ones with AsanW/MonadF's implF laws. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AVfprintfSeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Section CANSEC1. Context {rc : runConstT}.

Section OutsA.
  Context {St : Type}.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.

  (** a monadic program's run in the footprint form, against any post of its result *)
  Definition implAMx {A} (RNG : footprint) (c : M St A) (s : St) (QF : exc (A * St) -> footprint -> machine_state -> Prop)
      (ms : machine_state) : Prop :=
    implS asegs RNG (c s) QF ms.

  Lemma implAMx_bind_ext : forall {A B} RNG (m : M St A) (f1 f2 : A -> M St B) s QF ms,
    (forall a s' RNG' ms', implAMx RNG' (f1 a) s' QF ms' -> implAMx RNG' (f2 a) s' QF ms') ->
    implAMx RNG (mbind m f1) s QF ms -> implAMx RNG (mbind m f2) s QF ms.
  Proof.
    intros A B RNG m f1 f2 s QF ms Hf H. unfold implAMx, mbind, ebind in *.
    eapply implF_bind_cong; [| exact H].
    intros [|[a s']] RNG' ms' H'; cbn [fst snd] in *; [exact H'| exact (Hf a s' RNG' ms' H')].
  Qed.

  Lemma implAMx_assoc_rev : forall {A B C} RNG (m : M St A) (g : A -> M St B) (f : B -> M St C) s QF ms,
    implAMx RNG (mbind (mbind m g) f) s QF ms -> implAMx RNG (mbind m (fun a => mbind (g a) f)) s QF ms.
  Proof.
    intros A B C RNG m g f s QF ms H. unfold implAMx, mbind, ebind in *.
    apply implF_bind_assoc_rev in H. eapply implF_bind_cong; [| exact H].
    intros [|[a s']] RNG' ms' H'; cbn [ITree.bind fst snd] in *; exact H'.
  Qed.

  Lemma implAMx_ret_l_rev : forall {A B} RNG (v : A) (k : A -> M St B) s QF ms,
    implAMx RNG (mbind (mret v) k) s QF ms -> implAMx RNG (k v) s QF ms.
  Proof. intros A B RNG v k s QF ms H. exact H. Qed.

  Lemma outsk_monoA : forall {B} ps (k1 k2 : M St B) QF,
    (forall s RNG ms, implAMx RNG k1 s QF ms -> implAMx RNG k2 s QF ms) ->
    forall s RNG ms, implAMx RNG (outsk OUT ps k1) s QF ms -> implAMx RNG (outsk OUT ps k2) s QF ms.
  Proof.
    induction ps as [|p ps IH]; intros k1 k2 QF HK s RNG ms H; cbn [outsk] in *; [apply HK; exact H|].
    eapply implAMx_bind_ext; [|exact H]. intros x s' RNG' ms' H'. eapply IH; [exact HK | exact H'].
  Qed.

  Lemma mpad_outsA : forall {B} c w l fl pp (K : unit -> M St B) s RNG QF ms,
    pad_pieces c w l fl = Some pp ->
    implAMx RNG (mbind (mpad OUT c w l fl) K) s QF ms -> implAMx RNG (outsk OUT pp (K tt)) s QF ms.
  Proof.
    intros B c w l fl pp K s RNG QF ms P H. unfold mpad, pad_pieces in *.
    destruct (negb (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) || (w <=? l))%bool.
    - inversion P; subst. cbn [outsk]. apply implAMx_ret_l_rev in H. exact H.
    - destruct (256 <=? w - l); [discriminate|]. inversion P; subst. cbn [outsk].
      eapply implAMx_bind_ext; [|exact H]. intros [] s' RNG' ms' H'. exact H'.
  Qed.

  Lemma conv_tail_outsA : forall {B} cnt fl w p prefix body ps r (K : Z -> M St B) s RNG QF ms,
    tail_pieces cnt fl w p prefix body = Some (ps, r) ->
    implAMx RNG (mbind (conv_tail OUT cnt fl w p prefix body) K) s QF ms -> implAMx RNG (outsk OUT ps (K r)) s QF ms.
  Proof.
    intros B cnt fl w p prefix body ps r K s RNG QF ms T H. unfold conv_tail, tail_pieces in *. cbv zeta in T. cbv zeta in H.
    destruct (INT_MAX - zlength prefix <? Z.max p (zlength body)); [discriminate|].
    destruct (INT_MAX - cnt <? Z.max w (zlength prefix + Z.max p (zlength body))); [discriminate|].
    destruct (pad_pieces 32 _ _ fl) as [p1|] eqn:P1; [|discriminate].
    destruct (pad_pieces 48 _ _ (Z.lxor fl ZERO_PAD)) as [p2|] eqn:P2; [|discriminate].
    destruct (pad_pieces 48 _ _ 0) as [p3|] eqn:P3; [|discriminate].
    destruct (pad_pieces 32 _ _ (Z.lxor fl LEFT_ADJ)) as [p4|] eqn:P4; [|discriminate].
    inversion T; subst. clear T.
    match goal with |- implAMx _ (outsk OUT ?L (K ?rr)) _ _ _ =>
      replace (outsk OUT L (K rr)) with (outsk OUT p1 (OUT prefix ;;; outsk OUT p2 (outsk OUT p3 (OUT body ;;; outsk OUT p4 (K rr)))))
        by (rewrite ?outsk_app; cbn [outsk]; rewrite ?outsk_app; cbn [outsk]; reflexivity) end.
    apply implAMx_assoc_rev in H. apply (mpad_outsA _ _ _ _ _ _ _ _ _ _ P1) in H. cbv beta in H.
    eapply outsk_monoA; [|exact H]. clear H. cbv beta. intros s1 RNG1 ms1 H.
    apply implAMx_assoc_rev in H. eapply implAMx_bind_ext; [|exact H]. clear H. cbv beta. intros x2 s2 RNG2 ms2 H.
    apply implAMx_assoc_rev in H. apply (mpad_outsA _ _ _ _ _ _ _ _ _ _ P2) in H. cbv beta in H.
    eapply outsk_monoA; [|exact H]. clear H. cbv beta. intros s3 RNG3 ms3 H.
    apply implAMx_assoc_rev in H. apply (mpad_outsA _ _ _ _ _ _ _ _ _ _ P3) in H. cbv beta in H.
    eapply outsk_monoA; [|exact H]. clear H. cbv beta. intros s4 RNG4 ms4 H.
    apply implAMx_assoc_rev in H. eapply implAMx_bind_ext; [|exact H]. clear H. cbv beta. intros x5 s5 RNG5 ms5 H.
    apply implAMx_assoc_rev in H. apply (mpad_outsA _ _ _ _ _ _ _ _ _ _ P4) in H. cbv beta in H.
    eapply outsk_monoA; [|exact H]. clear H. cbv beta. intros s6 RNG6 ms6 H.
    apply implAMx_ret_l_rev in H. exact H.
  Qed.

  Lemma conv_int_outsA : forall {B} cnt fl w p xp argi prefix body ps r (K : Z -> M St B) s RNG QF ms,
    int_pieces cnt fl w p xp argi prefix body = Some (ps, r) ->
    implAMx RNG (mbind (conv_int OUT cnt fl w p xp argi prefix body) K) s QF ms -> implAMx RNG (outsk OUT ps (K r)) s QF ms.
  Proof.
    intros B cnt fl w p xp argi prefix body ps r K s RNG QF ms T H. unfold conv_int, int_pieces in *.
    destruct (xp && (p <? 0))%bool; [discriminate|]. cbv zeta in T. cbv zeta in H.
    destruct ((argi =? 0) && (p =? 0))%bool; eapply conv_tail_outsA; eassumption.
  Qed.

  Lemma conv_outsA : forall {B} cnt d a ps r (K : Z -> M St B) s RNG QF ms,
    conv_pieces cnt d a = Some (ps, r) ->
    implAMx RNG (mbind (conv OUT OUTFP cnt d a) K) s QF ms -> implAMx RNG (outsk OUT ps (K r)) s QF ms.
  Proof.
    intros B cnt d a ps r K s RNG QF ms T H. unfold conv, conv_pieces in *. cbv zeta in T. cbv zeta in H.
    destruct a as [str|i|u|dd|i|u].
    - destruct (negb (d_ty d =? T_PTR)); [discriminate|].
      destruct ((d_p d <? 0) && (INT_MAX <=? zlength str))%bool; [discriminate|].
      eapply conv_tail_outsA; eassumption.
    - destruct (negb (d_ty d =? T_INT)); [discriminate|].
      destruct (INTMAX_MAX <? i mod 2 ^ 64);
        [|destruct (negb (Z.land _ MARK_POS =? 0)); [|destruct (negb (Z.land _ PAD_POS =? 0))]];
        eapply conv_int_outsA; eassumption.
    - destruct (negb (d_ty d =? T_UINT)); [discriminate|].
      destruct (d_t d =? 117); eapply conv_int_outsA; eassumption.
    - discriminate.
    - destruct (negb ((d_ty d =? T_LONG) || (d_ty d =? T_LLONG))); [discriminate|].
      destruct (negb ((d_t d =? 100) || (d_t d =? 105))); [discriminate|].
      destruct (INTMAX_MAX <? i mod 2 ^ 64);
        [|destruct (negb (Z.land _ MARK_POS =? 0)); [|destruct (negb (Z.land _ PAD_POS =? 0))]];
        eapply conv_int_outsA; eassumption.
    - destruct (negb ((d_ty d =? T_ULONG) || (d_ty d =? T_ULLONG))); [discriminate|].
      destruct (d_t d =? 117); [eapply conv_int_outsA; eassumption|].
      destruct (negb ((d_t d =? 120) || (d_t d =? 88))); [discriminate|].
      eapply conv_int_outsA; eassumption.
  Qed.

  Lemma printf_loop_outsA : forall {B} fuel s args cnt ps r (k : Z -> M St B) st RNG QF ms,
    printf_pieces_loop fuel s args cnt = Some (ps, r) ->
    implAMx RNG (mbind (printf_loop OUT OUTFP fuel s args cnt) k) st QF ms -> implAMx RNG (outsk OUT ps (k r)) st QF ms.
  Proof.
    induction fuel as [|fuel IH]; intros s args cnt ps r k st RNG QF ms P H; [discriminate|].
    cbn [printf_pieces_loop] in P. cbn [printf_loop] in H.
    destruct s as [|c s1]; [discriminate|].
    destruct (c =? 0). { inversion P; subst. cbn [outsk]. apply implAMx_ret_l_rev in H. exact H. }
    cbv zeta in P. cbv zeta in H. remember (lit_run (c :: s1)) as lit eqn:Hlit. clear Hlit.
    destruct (skipn (Datatypes.length lit) (c :: s1)) as [|c1 s2]; [discriminate|].
    destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate|].
    destruct (0 <? zlength lit).
    - destruct (INT_MAX - cnt <? zlength lit); [discriminate|].
      destruct (printf_pieces_loop fuel (c1 :: s2) args (cnt + zlength lit)) as [[ps' r']|] eqn:R; [|discriminate].
      inversion P; subst. clear P. cbn [outsk].
      apply implAMx_assoc_rev in H. eapply implAMx_bind_ext; [|exact H]. cbv beta. intros x s' RNG' ms' H'.
      eapply IH; [exact R | exact H'].
    - destruct (parse_dir s2) as [[d s3]|]; [|discriminate]. destruct args as [|a args']; [discriminate|].
      destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
      destruct (printf_pieces_loop fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
      inversion P; subst. clear P.
      match goal with |- implAMx _ (outsk OUT ?L (k ?rr)) _ _ _ =>
        replace (outsk OUT L (k rr)) with (outsk OUT [[]] (outsk OUT ps1 (outsk OUT ps2 (k rr)))) by (rewrite <- !outsk_app; reflexivity) end.
      cbn [outsk].
      apply implAMx_assoc_rev in H. eapply implAMx_bind_ext; [|exact H]. cbv beta. intros x s' RNG' ms' H'.
      apply implAMx_assoc_rev in H'. apply (conv_outsA _ _ _ _ _ _ _ _ _ _ C) in H'.
      eapply outsk_monoA; [|exact H']. cbv beta. intros s'' RNG'' ms'' H''. eapply IH; [exact R | exact H''].
  Qed.

  Theorem printf_model_outsA : forall {B} fmt args ps r (k : Z -> M St B) st RNG QF ms,
    printf_pieces fmt args = Some (ps, r) ->
    implAMx RNG (mbind (printf_model OUT OUTFP fmt args) k) st QF ms -> implAMx RNG (outsk OUT ps (k r)) st QF ms.
  Proof. intros B fmt args ps r k st RNG QF ms P H. eapply printf_loop_outsA; [exact P | exact H]. Qed.
End OutsA.

Section StderrBridgeA.
  Context {St : Type}.

  (** the leaves of a (looping) __stdio_write keep the program state *)
  Lemma stdio_write_loop_leavesA : forall fuel fd iov (st : St),
    tforall (fun r => match r with Ok q => snd q = st | Unr => True end) (stdio_write_loop fuel fd iov st).
  Proof.
    induction fuel as [|fuel IH]; intros fd iov st; cbn [stdio_write_loop].
    - cbn. exact I.
    - unfold mbind, msys, enode, ebind. cbn [ITree.bind].
      intros x. destruct (dec_writev (iov_total iov) x) as [k|]; cbn [ITree.bind fst snd].
      + destruct (k =? iov_total iov); [cbn; reflexivity | apply IH].
      + exact I.
  Qed.
  Lemma stdio_writev_leavesA : forall fd buf s (st : St),
    tforall (fun r => match r with Ok q => snd q = st | Unr => True end) (stdio_write fd buf s st).
  Proof.
    intros fd buf s st. unfold stdio_write.
    destruct (WRITE_MAX <? zlength buf + zlength s); [cbn; exact I | apply stdio_write_loop_leavesA].
  Qed.

  Lemma stderr_bridgeA : forall ps buf (st : St) RNG (Q : St -> footprint -> machine_state -> Prop) ms,
    implAMx RNG (outsk OUT_stderr ps FLUSH_stderrA) (buf, st) (ITreeAU2.epostF (fun p RNG' ms' => Q (snd (snd p)) RNG' ms')) ms ->
    implAMx RNG (mbind (stderr_pieces buf ps) (fun b => stdio_write 2 b [])) st
      (ITreeAU2.epostF (fun p RNG' ms' => Q (snd p) RNG' ms')) ms.
  Proof.
    induction ps as [|p ps IH]; intros buf st RNG Q ms H; cbn [outsk stderr_pieces] in H |- *.
    - (* the flush *)
      unfold implAMx in *. rewrite mbind_mret. unfold FLUSH_stderrA, ebind in H.
      eapply (implF_bind_elim _ _ _ RNG _ _ _ _ _ _ (stdio_writev_leavesA 2 buf [] st)); [|exact H].
      intros [|[[] st']] RNG' ms' Hr Hi; cbn in Hi |- *; [apply evtF_done; exact I|].
      exact Hi.
    - destruct (INTERNAL_BUFSIZ - zlength buf <? zlength p) eqn:T.
      + (* flush-and-write piece *)
        unfold implAMx in *. unfold mbind at 1 in H. unfold OUT_stderr in H. rewrite T in H. unfold ebind in H.
        apply implF_bind_assoc_rev in H.
        unfold mbind at 1.
        change ((stdio_write 2 buf p ;;; stderr_pieces [] ps) st)
          with (ebind (stdio_write 2 buf p st) (fun q => stderr_pieces [] ps (snd q))).
        unfold ebind. apply implF_bind_assoc.
        eapply (implF_bind_ext2 _ _ _ RNG _ _ _ _ _ _ _ (stdio_writev_leavesA 2 buf p st)); [|exact H].
        intros [|[[] st']] RNG' ms' Hr Hi; cbn [ITree.bind] in Hi |- *.
        * exact Hi.
        * cbn in Hr. subst st'. apply IH. exact Hi.
      + (* buffered piece *)
        unfold implAMx in *. unfold mbind at 1 in H. unfold OUT_stderr in H. rewrite T in H. cbn [ebind ITree.bind fst snd] in H.
        apply IH. exact H.
  Qed.
End StderrBridgeA.

End CANSEC1.
