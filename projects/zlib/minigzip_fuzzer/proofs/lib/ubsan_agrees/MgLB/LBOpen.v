(*         (H_NOMEM P2, 2026-11-03): ported from        's generic GzLB (gzio,           k1t) to minigzip's
   gzopsMg (GzStW's file calls, the sealed open, GzModelsRS's deflate side) by                         ;
   hand edits after the port are marked [        P2]. *)
(** * GzLB.LBOpen — gz_open / gzopen and the gzclose calls at the live budget (NOENOMEM_TREE_A step 3, item 3;
    port-small, 2026-10-21)

    Generic in the inflate model as GzLB/LBHandle is (hypotheses used: [I_BND], [I_END] for gzclose_r).
    - [gz_open_LS]: from [QIp Y], gz_open's handle (or none) satisfies [hinv Y md] for its mode [md], which is read
      or write ([rw_mode]: an append open is a write handle): the state block, then the path, land at the head of
      the live list, which is the handle's [hb] (no buffers, no message, no zlib state).
    - [gzclose_r_LS] / [gzclose_w_LS] / [gzclose_LS]: the handle's blocks go, in [hb]'s order (the zlib state, [out],
      [in], the message, the path, the state block), leaving [QIp Y].  gzclose_w first runs gz_seek_pending and
      gz_comp, taken as section hypotheses in pc-inflate's form ([HSEEK], [HCOMP]; its GzLB/LBWrite closes them). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzProg GzModelsRS GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBPrim LBInst LBBase LBHandle LBCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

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
Hypothesis I_END : forall X i, iok i ->
  mspecLS LBUDGET (QIp (ibl i ++ X)) (i_end_of GSt gptr g_free i) (fun _ => QIp X).

Local Notation G := (gzst gptr GDS (ISof gptr)).
Local Notation gops := (gops i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hinv := (hinv ibl iok).
Local Notation hb := (hb ibl).
Local Notation gz_reset_LS := (gz_reset_LS i_init2_of i_inflate_of i_reset_of i_end_of ibl iok vsnprintf I_BND).

(** gz_error with no new message, on any list around the message: the old one goes. *)
Lemma gz_error_none_LS : forall L R g err,
  (g_msg g <> None -> g_err g <> Z_MEM_ERROR) ->
  mspecLS LBUDGET (QIp (L ++ msgbl (g_msg g) ++ R)) (gz_error gops g err None)
    (fun g' s mo => QIp (L ++ R) s mo /\ hem g g').
Proof.
  intros L R g err S1. unfold gz_error. cbn [gbind gret gfree gmalloc LBHandle.gops gzopsMg].
  eapply mspecLS_bind with (Q1 := fun g1 s mo => g1 = set_msg None g /\ QIp (L ++ R) s mo).
  { destruct (g_msg g) as [[p bs]|] eqn:Em.
    - rewrite (proj2 (Z.eqb_neq _ _) (S1 ltac:(congruence))). cbn [negb msgbl app].
      eapply mspecLS_seq with (R := QIp (L ++ R)); [apply g_free_mid_LS|].
      intros _. apply mspecLS_ret. intros s mo H. split; [reflexivity| exact H].
    - apply mspecLS_ret. intros s mo H. split; [destruct g; cbn in Em |- *; subst; reflexivity| exact H]. }
  intros g1. apply mspecLS_pure_l. intros ->. cbv beta zeta iota.
  (*        (zlib 1.4): gz_error no longer clears x.have, so there is no test left to case on *)
  apply mspecLS_ret. intros s mo H. split; [exact H|]. unfold hem.
  first [destruct g; reflexivity | destruct (_ || _); destruct g; reflexivity].
Qed.

(** ** gz_open *)
(** ** gz_open *)

(** A handle's mode after gz_open: read or write (append opens are write handles). *)
Definition rw_mode (md : Z) : Prop := md = GZ_READ \/ md = GZ_WRITE.

Lemma parse_mode_mode : forall m p pm, parse_mode m p = Some pm ->
  pm_mode pm = pm_mode p \/ pm_mode pm = GZ_READ \/ pm_mode pm = GZ_WRITE \/ pm_mode pm = GZ_APPEND.
Proof.
  induction m as [|c m IH]; intros p pm H; cbn [parse_mode] in H; [injection H as <-; left; reflexivity|].
  repeat (match type of H with context [if ?b then _ else _] => destruct b end); try discriminate H;
    (destruct (IH _ _ H) as [E|E];
     [ cbn [pm_mode pm_set_level pm_set_mode pm_set_cloexec pm_set_excl pm_set_strategy pm_set_direct
            pm_set_nonblock] in E; rewrite E;
       auto
     | tauto ]).
Qed.

Lemma gz_open_LS : forall Y path fd mode, ybound Y -> zlen path <= 4096 ->
  mspecLS LBUDGET (QIp Y) (gz_open gops path fd mode) (fun r s mo => exists md, rw_mode md /\ hinv Y md r s mo).
Proof.
  intros Y path fd mode YB PL. pose proof (zlen_nonneg path) as PL0.
  assert (HN : forall s mo, QIp Y s mo -> exists md, rw_mode md /\ hinv Y md None s mo)
    by (intros s mo H; exists GZ_READ; split; [left; reflexivity|];
        apply hinv_intro; [exact H| exact YB| intros g E; discriminate E]).
  unfold gz_open. cbn [gbind gret gmalloc gfree gsys_fcntl LBHandle.gops gzopsMg].
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply g_malloc_LS; unfold GZ_STATE_SIZE; lia|]. intros s mo H. split; [exact H|].
    apply (room_of [] Y); [cbn; lia| constructor| unfold szsumG; cbn; lia| exact YB| unfold GZ_STATE_SIZE; lia]. }
  intros [p|]; cbn [optz app]; [| apply mspecLS_ret; exact HN].
  assert (HF : mspecLS LBUDGET (QIp ((p, GZ_STATE_SIZE) :: Y)) (mbind (g_free (Some p)) (fun _ => mret None))
                 (fun r s mo => exists md, rw_mode md /\ hinv Y md r s mo))
    by (eapply mspecLS_seq; [apply g_free_LS| intros _; apply mspecLS_ret; exact HN]).
  destruct (parse_mode mode mode0) as [pm|] eqn:Hp; [| exact HF].
  destruct (pm_mode pm =? GZ_NONE) eqn:EN; [exact HF|].
  (* 1.4 (O4): reading can't force transparent ('T'); 'G' has no meaning when writing *)
  destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1)); [exact HF|].
  destruct (negb (pm_mode pm =? GZ_READ) && (pm_direct pm =? -1)); [exact HF|].
  cbv zeta.
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
    apply (room_of [(p, GZ_STATE_SIZE)] Y); [cbn; lia| repeat constructor; unfold GZ_STATE_SIZE; cbn; lia|
      unfold szsumG, GZ_STATE_SIZE; cbn; lia| exact YB| lia]. }
  intros [q|]; cbn [optz app]; [| exact HF].
  set (L0 := (q, zlen path + 1) :: (p, GZ_STATE_SIZE) :: Y).
  eapply mspecLS_bind with (Q1 := fun _ => QIp L0).
  { destruct (fd =? -1); [apply c_open_LS|].
    (* 1.4: a caller's fd takes O_NONBLOCK / FD_CLOEXEC by fcntl (two calls each) *)
    eapply mspecLS_bind with (Q1 := fun _ => QIp L0).
    { destruct (pm_nonblock pm); [| apply mspecLS_ret; intros s mo H; exact H].
      eapply mspecLS_bind; [apply g_sys_fcntl_LS|]. intros fl.
      eapply mspecLS_bind; [apply g_sys_fcntl_LS|]. intros x. apply mspecLS_ret. intros s mo H. exact H. }
    intros _.
    eapply mspecLS_bind with (Q1 := fun _ => QIp L0).
    { destruct (pm_cloexec pm); [| apply mspecLS_ret; intros s mo H; exact H].
      eapply mspecLS_bind; [apply g_sys_fcntl_LS|]. intros fl.
      eapply mspecLS_bind; [apply g_sys_fcntl_LS|]. intros x. apply mspecLS_ret. intros s mo H. exact H. }
    intros _. apply mspecLS_ret. intros s mo H. exact H. }
  intros [fd'|e]; cbv beta iota.
  2: { eapply mspecLS_seq; [apply g_free_LS|]. intros _. exact HF. }
  (* 1.4: the handle has junk and again (both 0 here); direct is 1 only for an auto-detecting read *)
  set (g0 := mkGz p (mkX 0 0 0) (pm_mode pm) fd' (q, path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None [])
               (if (pm_mode pm =? GZ_READ) && (pm_direct pm =? 0) then 1 else pm_direct pm) 0 LOOK 0 0 0 0
               (pm_level pm) (pm_strategy pm) 0 0 0 Z_OK
               None (mkStrm (SrcIn 0) 0 0 0 ZNone) : G).
  assert (H0 : forall md g s mo, hb g = hb g0 -> g_mode g = md -> g_msg g = None -> g_size g = 0 -> g_want g = 8192 ->
                 b_ptr (g_out g) = None -> s_z (g_strm g) = ZNone -> g_path g = (q, path) -> QIp L0 s mo ->
                 hinv Y md (Some g) s mo).
  { intros md g s mo HB EM EG EZ EW EO ET EP H. apply hinv_some; [rewrite HB; exact H| exact YB|].
    unfold hshape. rewrite EM, EG, EZ, EW, EO, ET, EP. cbn [snd].
    split; [reflexivity|]. split; [intros C; exfalso; apply C; reflexivity|]. split; [intros _; reflexivity|]. split; [lia|].
    split; [left; reflexivity|]. split; [intros _ _; split; reflexivity|]. split; [exact PL|].
    split; [intros p0 bs E; discriminate E| intros i E; discriminate E]. }
  eapply mspecLS_bind with (Q1 := fun g1 s mo => exists md, rw_mode md /\ hinv Y md (Some g1) s mo).
  { destruct (pm_mode pm =? GZ_APPEND) eqn:EA.
    - eapply mspecLS_seq; [apply c_lseek_LS|]. intros _. apply mspecLS_ret. intros s mo H. exists GZ_WRITE.
      split; [right; reflexivity|]. apply H0; reflexivity || exact H.
    - apply mspecLS_ret. intros s mo H. exists (pm_mode pm). split.
      + apply Z.eqb_neq in EN, EA. unfold rw_mode.
        destruct (parse_mode_mode _ _ _ Hp) as [E|[E|[E|E]]]; [contradiction| left; exact E| right; exact E| contradiction].
      + apply H0; reflexivity || exact H. }
  intros g1. apply mspecLS_exI. intros md. apply mspecLS_pure_l. intros RW.
  eapply mspecLS_bind with (Q1 := fun g2 => hinv Y md (Some g2)).
  { destruct (g_mode g1 =? GZ_READ).
    - eapply mspecLS_bind; [apply frame_hinv; intros X; apply c_lseek_LS|]. intros r.
      apply mspecLS_ret. intros s mo H. hinv_conv H.
    - apply mspecLS_ret. intros s mo H. exact H. }
  intros g2. eapply mspecLS_bind; [apply gz_reset_LS|]. intros g3.
  apply mspecLS_ret. intros s mo H. exists md. split; [exact RW| exact H].
Qed.

Lemma gzopen_LS : forall Y path mode, ybound Y -> zlen path <= 4096 ->
  mspecLS LBUDGET (QIp Y) (gzopen gops path mode) (fun r s mo => exists md, rw_mode md /\ hinv Y md r s mo).
Proof. intros Y path mode YB PL. unfold gzopen. apply gz_open_LS; assumption. Qed.

(** ** gzclose_r *)

Lemma gzclose_r_LS : forall Y g,
  mspecLS LBUDGET (hinv Y GZ_READ (Some g)) (gzclose_r gops (Some g)) (fun _ => QIp Y).
Proof.
  intros Y g. apply hinv_pure. intros YB SH. specialize (SH g eq_refl).
  pose proof SH as (EM & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8). cbn [LBHandle.hbo].
  unfold gzclose_r. cbn [gbind gret gfree gi_end LBHandle.gops gzopsMg].
  replace (g_mode g =? GZ_READ) with true by (rewrite EM; reflexivity). cbn [negb].
  eapply mspecLS_bind with (Q1 := fun _ => QIp (msgbl (g_msg g) ++ hpost g ++ Y)).
  { rewrite hb_app. unfold LBHandle.hpre, bufbl.
    destruct (g_size g =? 0) eqn:Z0; cbn [negb].
    - apply Z.eqb_eq in Z0. rewrite (S2 Z0). apply mspecLS_ret. intros s mo H. exact H.
    - eapply mspecLS_seq with (R := QIp ((gbufz (g_out g) (outsz g) ++ gbufz (g_in g) (insz g))
                                         ++ msgbl (g_msg g) ++ hpost g ++ Y)).
      + destruct (s_z (g_strm g)) as [|d|is]; [apply mspecLS_munr| apply mspecLS_munr|].
        change (LBHandle.zbl ibl (ZInf is)) with (ibl is).
        rewrite <- (app_assoc (ibl is)). eapply mspecLS_seq; [apply I_END; exact (S8 is eq_refl)|]. intros _.
        apply mspecLS_ret. intros s mo H. exact H.
      + intros _. unfold gbufz. destruct (b_ptr (g_out g)) as [o|]; cbn [app].
        * eapply mspecLS_seq; [apply g_free_LS|]. intros _.
          destruct (b_ptr (g_in g)) as [i|]; cbn [app]; [apply g_free_LS| apply g_free_none_LS].
        * eapply mspecLS_seq; [apply g_free_none_LS|]. intros _.
          destruct (b_ptr (g_in g)) as [i|]; cbn [app]; [apply g_free_LS| apply g_free_none_LS]. }
  intros _. cbv zeta.
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply (gz_error_none_LS [] (hpost g ++ Y) g Z_OK S1)|]. intros s mo H. exact H. }
  intros g1. apply mspecLS_pure. intros HE. rewrite HE. cbn [g_path g_self g_fd set_msg set_err set_x].
  unfold hpost. cbn [app].
  eapply mspecLS_seq; [apply g_free_LS|]. intros _.
  eapply mspecLS_bind; [apply c_close_LS|]. intros rc.
  eapply mspecLS_seq; [apply g_free_LS|]. intros _.
  apply mspecLS_ret. intros s mo H. exact H.
Qed.

(** ** gzclose_w *)

Variable gfuel : nat.
Hypothesis HSEEK : forall Y g, mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gz_seek_pending gops gfuel g)
  (fun r => hinv Y GZ_WRITE (Some (fst r))).
Hypothesis HCOMP : forall Y g flush, mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gz_comp gops gfuel g flush)
  (fun r => hinv Y GZ_WRITE (Some (fst r))).

Lemma gzclose_w_LS : forall Y g,
  mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gzclose_w gops gfuel (Some g)) (fun _ => QIp Y).
Proof.
  intros Y g. apply hinv_pure. intros YB0 SH0. pose proof (SH0 g eq_refl) as (EM0 & _).
  apply mspecLS_pre with (P := hinv Y GZ_WRITE (Some g));
    [| intros s mo H; apply hinv_intro; [exact H| exact YB0| exact SH0]].
  unfold gzclose_w. cbn [gbind gret gfree gd_end LBHandle.gops gzopsMg].
  replace (g_mode g =? GZ_WRITE) with true by (rewrite EM0; reflexivity). cbn [negb].
  eapply mspecLS_bind; [apply HSEEK|]. intros [g1 r1]. cbv beta iota zeta. cbn [fst].
  eapply mspecLS_bind; [apply HCOMP|]. intros [g2 r2]. cbv beta iota zeta. cbn [fst].
  apply hinv_pure. intros YB SH. specialize (SH g2 eq_refl).
  pose proof SH as (EM & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8). cbn [LBHandle.hbo].
  eapply mspecLS_bind with (Q1 := fun _ => QIp (msgbl (g_msg g2) ++ hpost g2 ++ Y)).
  { rewrite hb_app. unfold LBHandle.hpre, bufbl.
    destruct (g_size g2 =? 0) eqn:Z0; cbn [negb].
    - apply Z.eqb_eq in Z0. rewrite (S2 Z0). apply mspecLS_ret. intros s mo H. exact H.
    - eapply mspecLS_seq with (R := QIp (gbufz (g_in g2) (insz g2) ++ msgbl (g_msg g2) ++ hpost g2 ++ Y)).
      + destruct (g_direct g2 =? 0) eqn:ED.
        * eapply mspecLS_seq with (R := QIp ((gbufz (g_out g2) (outsz g2) ++ gbufz (g_in g2) (insz g2))
                                             ++ msgbl (g_msg g2) ++ hpost g2 ++ Y)).
          -- destruct (s_z (g_strm g2)) as [|d|is]; [apply mspecLS_munr| | apply mspecLS_munr].
             eapply mspecLS_seq; [apply gm_d_end_LS|]. intros _. apply mspecLS_ret. intros s mo H. exact H.
          -- intros _. unfold gbufz at 1. destruct (b_ptr (g_out g2)) as [o|]; cbn [app];
               [apply g_free_LS| apply g_free_none_LS].
        * apply Z.eqb_neq in ED. destruct (S5 ltac:(unfold GZ_WRITE, GZ_READ; lia) ED) as [O0 T0].
          rewrite T0. unfold gbufz at 1. rewrite O0. cbn [LBHandle.zbl app]. apply mspecLS_ret. intros s mo H. exact H.
      + intros _. unfold gbufz. destruct (b_ptr (g_in g2)) as [i|]; cbn [app]; [apply g_free_LS| apply g_free_none_LS]. }
  intros _.
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply (gz_error_none_LS [] (hpost g2 ++ Y) g2 Z_OK S1)|]. intros s mo H. exact H. }
  intros g3. apply mspecLS_pure. intros HE. rewrite HE. cbn [g_path g_self g_fd set_msg set_err set_x].
  unfold hpost. cbn [app].
  eapply mspecLS_seq; [apply g_free_LS|]. intros _.
  eapply mspecLS_bind; [apply c_close_LS|]. intros rc. cbv zeta.
  eapply mspecLS_seq; [apply g_free_LS|]. intros _.
  apply mspecLS_ret. intros s mo H. exact H.
Qed.

(** ** gzclose, on a read or write handle (or none): only [Y] is left *)

Lemma gzclose_LS : forall Y md f, rw_mode md ->
  mspecLS LBUDGET (hinv Y md f) (gzclose gops gfuel f) (fun _ => QIp Y).
Proof.
  intros Y md [g|] RW; unfold gzclose; cbn [gret LBHandle.gops gzopsMg];
    [| apply mspecLS_ret; intros s mo (H & _); exact H].
  apply hinv_pure. intros YB SH. pose proof (SH g eq_refl) as (EM & _).
  apply mspecLS_pre with (P := hinv Y md (Some g));
    [| intros s mo H; apply hinv_intro; [exact H| exact YB| exact SH]].
  destruct RW as [->| ->].
  - replace (g_mode g =? GZ_READ) with true by (rewrite EM; reflexivity). apply gzclose_r_LS.
  - replace (g_mode g =? GZ_READ) with false by (rewrite EM; reflexivity). apply gzclose_w_LS.
Qed.

End WithCeiling.
