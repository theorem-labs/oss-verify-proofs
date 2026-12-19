(*         (H_NOMEM P2, 2026-11-03): ported from        's generic GzLB (gzio,           k1t) to minigzip's
   gzopsMg (GzStW's file calls, the sealed open, GzModelsRS's deflate side) by                         ;
   hand edits after the port are marked [        P2]. *)
(** * GzLB.LBCore — the gz layer's allocating cores at the live budget: gz_init, gz_look (with gz_avail, gz_load)
    (NOENOMEM_TREE_A step 3, item 3; port-small, 2026-10-21)

    Each keeps GzLB/LBHandle's [hinv ibl Y md] of the handle it returns, generic in the inflate model.  gz_init (a
    write handle with [size = 0]) allocates [in], then [out] and the deflate state unless direct; gz_look (a read
    handle) allocates [in], [out] and the inflate state ([I_INIT]) when [size = 0].  Each allocation lands at the head
    of the live list, which is where [hb] wants it; a failure frees what was taken, last first, and ends in gz_error.
    The inflate hypotheses used here: [I_BND] (the handle's bound), [I_INIT], [I_RESET] (gz_look's inflateReset). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzProg GzModelsRS GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBPrim LBInst LBBase LBHandle.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma gz_msg_ok : forall m, Some msg_out_of_memory = Some m -> zlen m <= 4096.
Proof. intros m E. injection E as <-. vm_compute. discriminate. Qed.

Lemma szsum_cons_gpz : forall p n X, szsumG (map gpz ((p, n) :: X)) = n + szsumG (map gpz X).
Proof. reflexivity. Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.
Context {ISof : Type -> Type}.
Variable i_init2_of : forall (St ptr : Type),
  (Z -> Monad.M St (option ptr)) -> (option ptr -> Monad.M St unit) -> (ptr -> Z -> Monad.M St (list Z)) ->
  Monad.M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), (Z -> Monad.M St (option ptr)) -> (ptr -> Z -> Monad.M St (list Z)) -> ISof ptr -> list Z -> Z -> Monad.M St (ISof ptr * Z * list Z * Z * option (list Z)).
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> Monad.M St unit) -> ISof ptr -> Monad.M St Z.
Variable ibl : ISof gptr -> list (gptr * Z).
Variable iok : ISof gptr -> Prop.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

Hypothesis I_BND : forall i, iok i -> (length (ibl i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl i)
  /\ szsumG (map gpz (ibl i)) <= 131072.
Hypothesis I_INIT : forall X, iroom X -> mspecLS LBUDGET (QIp X) (i_init2_of GSt gptr g_malloc g_free g_fresh)
  (fun r s mo => QIp (match r with inl i => ibl i | inr _ => [] end ++ X) s mo /\ (forall i, r = inl i -> iok i)).
Hypothesis I_RESET : forall i, ibl (i_reset_of gptr i) = ibl i.
Hypothesis I_RESET_OK : forall i, iok i -> iok (i_reset_of gptr i).

Local Notation G := (gzst gptr GDS (ISof gptr)).
Local Notation gops := (gops i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hinv := (hinv ibl iok).
Local Notation hb := (hb ibl).
Local Notation hb_facts := (hb_facts ibl iok I_BND).
Local Notation gz_error_LS := (gz_error_LS i_init2_of i_inflate_of i_reset_of i_end_of ibl iok vsnprintf I_BND).

(** The blocks of a handle with no buffers counted and no zlib state. *)
Lemma hb_size0 : forall g : G, g_size g = 0 -> s_z (g_strm g) = ZNone -> hb g = msgbl (g_msg g) ++ hpost g.
Proof. intros g Z0 T0. unfold LBHandle.hb, LBHandle.hpre, bufbl. rewrite Z0, T0. reflexivity. Qed.

Lemma QIp_hb_eq : forall Y (g : G) L s mo, hb g = L -> QIp (L ++ Y) s mo -> QIp (hb g ++ Y) s mo.
Proof. intros Y g L s mo E H. rewrite E. exact H. Qed.

(** A zlib-state update with the same blocks keeps the handle's blocks. *)
Lemma hb_setz : forall (g : G) z, LBHandle.zbl ibl z = LBHandle.zbl ibl (s_z (g_strm g)) -> hb (set_z z g) = hb g.
Proof.
  intros g z E. unfold LBHandle.hb, LBHandle.hpre.
  change (LBHandle.zbl ibl (s_z (g_strm (set_z z g)))) with (LBHandle.zbl ibl z). rewrite E. reflexivity.
Qed.

(** ** gz_init *)

Lemma gz_init_LS : forall Y g, g_size g = 0 ->
  mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gz_init gops g) (fun r => hinv Y GZ_WRITE (Some (fst r))).
Proof.
  intros Y g Z0. apply hinv_pure. intros YB SH. specialize (SH g eq_refl).
  pose proof SH as (EM & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8). cbn [LBHandle.hbo].
  pose proof (hb_facts _ g SH) as (HL & HN & HS).
  pose proof (hb_size0 g Z0 (S2 Z0)) as HBg.
  (* the handle with only [in] or [out] set still owns what [g] owns *)
  assert (HBin : forall b, hb (set_in b g) = hb g)
    by (intros b; rewrite (hb_size0 (set_in b g)) by first [exact Z0 | exact (S2 Z0)]; rewrite HBg; reflexivity).
  assert (HBio : forall b c, hb (set_out c (set_in b g)) = hb g)
    by (intros b c; rewrite (hb_size0 (set_out c (set_in b g))) by first [exact Z0 | exact (S2 Z0)]; rewrite HBg; reflexivity).
  unfold gz_init. cbn [gbind gret gmalloc gfree gfresh gd_init2 LBHandle.gops gzopsMg].
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
    apply room_of; [lia| exact HN| lia| exact YB| lia]. }
  intros [pi|]; cbn [optz app].
  2: { eapply mspecLS_bind; [eapply mspecLS_pre; [apply gz_error_LS; exact gz_msg_ok| intros s mo H; apply hinv_some; eassumption]|].
       intros g'. apply mspecLS_ret. intros s mo [H _]. exact H. }
  eapply mspecLS_bind; [apply g_fresh_LS|]. intros inb. cbv zeta. cbn [g_want g_direct set_in].
  destruct (g_direct g =? 0) eqn:ED.
  - eapply mspecLS_bind.
    { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
      apply (room_of ((pi, g_want g * 2) :: hb g) Y); [cbn [length]; lia| constructor; [cbn [snd]; lia| exact HN]|
        rewrite szsum_cons_gpz; lia| exact YB| lia]. }
    intros [po|]; cbn [optz app].
    2: { eapply mspecLS_seq; [apply g_free_LS|]. intros _.
         eapply mspecLS_bind.
         { eapply mspecLS_pre; [apply gz_error_LS; exact gz_msg_ok|]. intros s mo H.
           apply hinv_some; [rewrite HBin; exact H| exact YB| exact SH]. }
         intros g'. apply mspecLS_ret. intros s mo [H _]. exact H. }
    eapply mspecLS_bind; [apply g_fresh_LS|]. intros outb. cbv zeta. cbn [g_want g_level g_strategy set_in set_out].
    eapply mspecLS_bind.
    { eapply mspecLS_pre; [apply gm_d_init2_LS|]. intros s mo H. split; [exact H|].
      apply (droom_of ((po, g_want g) :: (pi, g_want g * 2) :: hb g) Y); [cbn [length]; lia|
        constructor; [cbn [snd]; lia| constructor; [cbn [snd]; lia| exact HN]]| rewrite !szsum_cons_gpz; lia| exact YB]. }
    intros [d|e]; cbn [app].
    + apply mspecLS_ret. intros s mo H. apply hinv_some; [| exact YB|].
      * assert (Wn : (g_want g =? 0) = false) by (apply Z.eqb_neq; lia).
        apply (QIp_hb_eq Y _ (gr_dblocks d ++ [(po, g_want g); (pi, g_want g * 2)] ++ hb g));
          [| generalize (hb g) H; intros L HL0; rewrite <- !app_assoc; exact HL0].
        rewrite HBg. unfold LBHandle.hb, LBHandle.hpre, bufbl, insz, outsz. cbn. rewrite Wn, EM. reflexivity.
      * unfold hshape. cbn. split; [exact EM|]. split; [exact S1|]. split; [intros C; lia|]. split; [exact S3|].
        split; [right; reflexivity|]. split; [intros _ C; apply Z.eqb_eq in ED; cbn in ED; contradiction|].
        split; [exact S6|]. split; [exact S7| intros ? E; discriminate E].
    + eapply mspecLS_seq; [apply g_free_LS|]. intros _. eapply mspecLS_seq; [apply g_free_LS|]. intros _.
      eapply mspecLS_bind.
      { eapply mspecLS_pre; [apply gz_error_LS; exact gz_msg_ok|]. intros s mo H.
        apply hinv_some; [rewrite HBio; exact H| exact YB|]. unfold hshape; cbn. split; [exact EM|]. split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [intros _ C; apply Z.eqb_eq in ED; contradiction|]. split; [exact S6|]. split; [exact S7| exact S8]. }
      intros g'. apply mspecLS_ret. intros s mo [H _]. exact H.
  - apply mspecLS_ret. intros s mo H. cbn [fst]. apply hinv_some; [| exact YB|].
    + apply Z.eqb_neq in ED. cbn in ED. destruct (S5 ltac:(unfold GZ_WRITE, GZ_READ; lia) ED) as [O0 T0].
      assert (Wn : (g_want g =? 0) = false) by (apply Z.eqb_neq; lia).
      apply (QIp_hb_eq Y _ ([(pi, g_want g * 2)] ++ hb g)); [| exact H].
      rewrite HBg. unfold LBHandle.hb, LBHandle.hpre, bufbl, insz, outsz, gbufz. cbn. rewrite Wn, EM, O0, T0. reflexivity.
    + unfold hshape. cbn. split; [exact EM|]. split; [exact S1|]. split; [intros C; lia|]. split; [exact S3|].
      split; [right; reflexivity|]. split; [exact S5|]. split; [exact S6|]. split; [exact S7| exact S8].
Qed.


Ltac msg_ok := let m := fresh "m" in let E := fresh "E" in
  intros m E; injection E as <-;
  first [ (* [        P2] minigzip's strerror is musl's table (at most 46 bytes) *)
          match goal with |- zlen (GzStrerrorW.gm_strerrorW ?e) <= _ =>
            pose proof (GzStrerrorW.gm_strerrorW_len e); lia end
        | vm_compute; discriminate | cbn; lia].

Lemma szsum_optz : forall (r : option gptr) n, 0 <= n -> szsumG (map gpz (optz r n)) <= n.
Proof. intros [p|] n Hn; unfold szsumG; cbn; lia. Qed.

(** A read handle's update that keeps its blocks: [direct] and [out] may change (the shape's direct-write fact
    does not bind a read handle). *)
Lemma hinv_read_upd : forall Y (g g' : G) s mo, hb g' = hb g -> g_mode g' = g_mode g -> g_msg g' = g_msg g ->
  g_err g' = g_err g -> g_size g' = g_size g -> g_want g' = g_want g ->
  (s_z (g_strm g) = ZNone -> s_z (g_strm g') = ZNone) ->
  ((forall i, s_z (g_strm g) = ZInf i -> iok i) -> forall i, s_z (g_strm g') = ZInf i -> iok i) ->
  g_path g' = g_path g -> hinv Y GZ_READ (Some g) s mo -> hinv Y GZ_READ (Some g') s mo.
Proof.
  intros Y g g' s mo HB EM EG EE EZ EW ET EK EP (H & YB & SH). specialize (SH g eq_refl).
  destruct SH as (S0 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8).
  apply hinv_some; [cbn [LBHandle.hbo] in H; rewrite HB; exact H| exact YB|].
  unfold hshape. rewrite EM, EG, EE, EZ, EW, EP.
  split; [exact S0|]. split; [exact S1|]. split; [intros Hs; apply ET; exact (S2 Hs)|]. split; [exact S3|].
  split; [exact S4|]. split; [intros C; exfalso; apply C; reflexivity|]. split; [exact S6|].
  split; [exact S7| exact (EK S8)].
Qed.

(** ** gz_load, gz_avail *)

Lemma gz_load_loop_LS : forall n Y md g len acc,
  mspecLS LBUDGET (hinv Y md (Some g)) (gz_load_loop gops n g len acc) (fun r => hinv Y md (Some (fst (fst r)))).
Proof.
  induction n as [|n IH]; intros Y md g len acc; cbn [gz_load_loop]; [apply mspecLS_munr|].
  cbn [gbind gret LBHandle.gops gzopsMg gstrerror]. cbv zeta.
  eapply mspecLS_bind; [apply frame_hinv; intros X; apply c_read_LS|].
  intros [[k bs]|e].
  - destruct k as [|kp|kn]; cbv zeta.
    + apply mspecLS_ret. intros s mo H. hinv_conv H.
    + destruct (_ <? len); [apply IH| apply mspecLS_ret; intros s mo H; exact H].
    + destruct (_ <? len); [apply IH| apply mspecLS_ret; intros s mo H; exact H].
  - (* 1.4: a read that answers EAGAIN sets [again]; with bytes already read it is a success *)
    destruct (blocked e); cbn [andb].
    + destruct (negb (zlen acc =? 0)).
      * apply mspecLS_ret. intros s mo H. cbn [fst]. hinv_conv H.
      * eapply mspecLS_bind; [eapply mspecLS_pre; [apply gz_error_LS; msg_ok| intros s mo H; hinv_conv H]|].
        intros g'. apply mspecLS_ret. intros s mo [H _]. exact H.
    + eapply mspecLS_bind; [apply gz_error_LS; msg_ok|]. intros g'. apply mspecLS_ret. intros s mo [H _]. exact H.
Qed.

Lemma gz_load_LS : forall gfuel Y md g len,
  mspecLS LBUDGET (hinv Y md (Some g)) (gz_load gops gfuel g len) (fun r => hinv Y md (Some (fst (fst r)))).
Proof.
  (* 1.4: gz_load clears [again] first *)
  intros gfuel Y md g len. unfold gz_load.
  eapply mspecLS_pre; [apply gz_load_loop_LS| intros s mo H; hinv_conv H].
Qed.

Lemma gz_avail_LS : forall gfuel Y md g,
  mspecLS LBUDGET (hinv Y md (Some g)) (gz_avail gops gfuel g) (fun r => hinv Y md (Some (fst r))).
Proof.
  intros gfuel Y md g. unfold gz_avail. cbn [gbind gret LBHandle.gops gzopsMg]. cbv zeta.
  destruct (negb (_ || _)); [apply mspecLS_ret; intros s mo H; exact H|].
  destruct (negb (g_eof g =? 0)); [apply mspecLS_ret; intros s mo H; exact H|].
  destruct (negb (s_ain (g_strm g) =? 0)).
  all: eapply mspecLS_bind; [eapply mspecLS_pre; [apply gz_load_LS| intros s mo H; hinv_conv H]|].
  all: intros [[g2 got] r]; cbv beta iota; destruct (r =? -1); apply mspecLS_ret; intros s mo H; hinv_conv H.
Qed.

(** ** gz_look *)

Lemma gz_look_LS : forall gfuel Y g,
  mspecLS LBUDGET (hinv Y GZ_READ (Some g)) (gz_look gops gfuel g) (fun r => hinv Y GZ_READ (Some (fst r))).
Proof.
  intros gfuel Y g. unfold gz_look. cbn [gbind gret gmalloc gfree gfresh gi_init2 gi_reset LBHandle.gops gzopsMg].
  eapply mspecLS_bind with (Q1 := fun r => hinv Y GZ_READ (Some (fst r))).
  { destruct (g_size g =? 0) eqn:Z0; [| apply mspecLS_ret; intros s mo H; exact H].
    apply Z.eqb_eq in Z0.
    apply hinv_pure. intros YB SH. specialize (SH g eq_refl).
    pose proof SH as (EM & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8). cbn [LBHandle.hbo].
    pose proof (hb_facts _ g SH) as (HL & HN & HS).
    pose proof (hb_size0 g Z0 (S2 Z0)) as HBg.
    assert (HG : forall s mo, QIp (hb g ++ Y) s mo -> hinv Y GZ_READ (Some g) s mo)
      by (intros s mo H; apply hinv_some; assumption).
    eapply mspecLS_bind.
    { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
      apply room_of; [lia| exact HN| lia| exact YB| lia]. }
    intros [i|]; cbn [optz app].
    - eapply mspecLS_bind.
      { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
        apply (room_of ((i, g_want g) :: hb g) Y); [cbn [length]; lia| constructor; [cbn [snd]; lia| exact HN]|
          rewrite szsum_cons_gpz; lia| exact YB| lia]. }
      intros [o|]; cbn [optz app].
      + cbv iota.
        eapply mspecLS_bind; [apply g_fresh_LS|]. intros inb.
        eapply mspecLS_bind; [apply g_fresh_LS|]. intros outb. cbv zeta.
        eapply mspecLS_bind.
        { eapply mspecLS_pre; [apply (I_INIT ((o, g_want g * 2) :: (i, g_want g) :: hb g ++ Y))| intros s mo H; exact H].
          apply (iroom_of ((o, g_want g * 2) :: (i, g_want g) :: hb g) Y); [cbn [length]; lia|
            constructor; [cbn [snd]; lia| constructor; [cbn [snd]; lia| exact HN]]| rewrite !szsum_cons_gpz; lia|
            exact YB]. }
        intros [is|e]; cbn [app]; apply mspecLS_pure; intros Hok.
        * apply mspecLS_ret. intros s mo H. cbn [fst].
          assert (Wn : (g_want g =? 0) = false) by (apply Z.eqb_neq; lia).
          apply hinv_some; [| exact YB|].
          -- apply (QIp_hb_eq Y _ (ibl is ++ [(o, g_want g * 2); (i, g_want g)] ++ hb g));
               [| generalize (hb g) H; intros L HL0; rewrite <- !app_assoc; exact HL0].
             rewrite HBg. unfold LBHandle.hb, LBHandle.hpre, bufbl, insz, outsz. cbn. rewrite Wn, EM, <- ?app_assoc. reflexivity.
          -- unfold hshape. cbn. split; [exact EM|]. split; [exact S1|]. split; [intros C; lia|]. split; [exact S3|].
             split; [right; reflexivity|]. split; [intros C; exfalso; apply C; reflexivity|]. split; [exact S6|].
             split; [exact S7| intros i' E; injection E as E; subst; exact (Hok _ eq_refl)].
        * eapply mspecLS_seq; [apply g_free_LS|]. intros _. eapply mspecLS_seq; [apply g_free_LS|]. intros _.
          eapply mspecLS_bind.
          { eapply mspecLS_pre; [apply gz_error_LS; exact gz_msg_ok|]. intros s mo H.
            apply hinv_some; [| exact YB|].
            - erewrite hb_size0; [| reflexivity| exact (S2 Z0)]. rewrite HBg in H. exact H.
            - unfold hshape. cbn. split; [exact EM|]. split; [exact S1|]. split; [intros _; exact (S2 Z0)|].
              split; [exact S3|]. split; [left; reflexivity|]. split; [intros C; exfalso; apply C; reflexivity|].
              split; [exact S6|]. split; [exact S7| exact S8]. }
          intros g'. apply mspecLS_ret. intros s mo [H _]. exact H.
      + cbv iota. eapply mspecLS_seq; [apply g_free_none_LS|]. intros _.
        eapply mspecLS_seq; [apply g_free_LS|]. intros _.
        eapply mspecLS_bind; [eapply mspecLS_pre; [apply gz_error_LS; exact gz_msg_ok| exact HG]|].
        intros g'. apply mspecLS_ret. intros s mo [H _]. exact H.
    - eapply mspecLS_bind.
      { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
        apply room_of; [lia| exact HN| lia| exact YB| lia]. }
      intros [o|]; cbn [optz app]; cbv iota.
      + eapply mspecLS_seq; [apply g_free_LS|]. intros _.
        eapply mspecLS_seq; [apply g_free_none_LS|]. intros _.
        eapply mspecLS_bind; [eapply mspecLS_pre; [apply gz_error_LS; exact gz_msg_ok| exact HG]|].
        intros g'. apply mspecLS_ret. intros s mo [H _]. exact H.
      + eapply mspecLS_seq; [apply g_free_none_LS|]. intros _.
        eapply mspecLS_seq; [apply g_free_none_LS|]. intros _.
        eapply mspecLS_bind; [eapply mspecLS_pre; [apply gz_error_LS; exact gz_msg_ok| exact HG]|].
        intros g'. apply mspecLS_ret. intros s mo [H _]. exact H. }
  intros [g1 r1]. cbv beta iota.
  destruct (r1 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  (* 1.4 (gzread.c l.96-177): mode 'G' or a later member goes to gzip at once (after a gz_avail when no input is
     pending); else gz_avail, then the four header bytes decide GZIP or COPY *)
  destruct ((g_direct g1 =? -1) || (g_junk g1 =? 0)).
  - eapply mspecLS_bind with (Q1 := fun r => hinv Y GZ_READ (Some (fst (fst r)))).
    { destruct ((g_junk g1 =? 0) && (s_ain (g_strm g1) =? 0)).
      - eapply mspecLS_bind; [eapply mspecLS_pre; [apply gz_avail_LS| intros s mo H; exact H]|].
        intros [ga ra]. cbv beta iota.
        destruct (ra =? -1); [|destruct (s_ain (g_strm ga) =? 0)]; apply mspecLS_ret; intros s mo H; exact H.
      - apply mspecLS_ret. intros s mo H. exact H. }
    intros [[g2 r2] stop]. cbv beta iota.
    destruct stop; [apply mspecLS_ret; intros s mo H; exact H|].
    destruct (s_z (g_strm g2)) as [|d|is] eqn:Ez; [apply mspecLS_munr| apply mspecLS_munr|].
    apply mspecLS_ret. intros s mo H. cbn [fst] in H |- *.
    apply (hinv_read_upd Y g2); [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| | | reflexivity| exact H].
    + change (hb (set_direct 0 (set_junk (if g_junk g2 =? -1 then 0 else 1)
                                   (set_how GZIP (set_z (ZInf (i_reset_of gptr is)) g2)))))
        with (hb (set_z (ZInf (i_reset_of gptr is)) g2)).
      apply hb_setz. rewrite Ez. cbn [LBHandle.zbl]. apply I_RESET.
    + intros Hz. rewrite Ez in Hz. discriminate Hz.
    + intros K i' E. cbn in E. injection E as E. subst i'. apply I_RESET_OK. exact (K is Ez).
  - eapply mspecLS_bind; [eapply mspecLS_pre; [apply gz_avail_LS| intros s mo H; exact H]|].
    intros [g2 r2]. cbv beta iota.
    destruct (r2 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
    destruct ((s_ain (g_strm g2) =? 0) || (negb (g_again g2 =? 0) && (s_ain (g_strm g2) <? 4)));
      [apply mspecLS_ret; intros s mo H; exact H|].
    cbv zeta.
    destruct (_ && _ && _ && _ && _).
    + destruct (s_z (g_strm g2)) as [|d|is] eqn:Ez; [apply mspecLS_munr| apply mspecLS_munr|].
      apply mspecLS_ret. intros s mo H. cbn [fst] in H |- *.
      apply (hinv_read_upd Y g2); [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| | | reflexivity| exact H].
      * change (hb (set_direct 0 (set_junk 0 (set_how GZIP (set_z (ZInf (i_reset_of gptr is)) g2)))))
          with (hb (set_z (ZInf (i_reset_of gptr is)) g2)).
        apply hb_setz. rewrite Ez. cbn [LBHandle.zbl]. apply I_RESET.
      * intros Hz. rewrite Ez in Hz. discriminate Hz.
      * intros K i' E. cbn in E. injection E as E. subst i'. apply I_RESET_OK. exact (K is Ez).
    + apply mspecLS_ret. intros s mo H. cbn [fst] in H |- *.
      apply (hinv_read_upd Y g2); [reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
        intros Hz; exact Hz| intros K; exact K| reflexivity| exact H].
Qed.

End WithCeiling.
