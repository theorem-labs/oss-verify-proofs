(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling Decode RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts GzLib GzRead GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MApiS MLib MOkP MUniqA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The control fields' facts                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma ctl_ext : forall a b : ctl,
  c_mode a = c_mode b -> c_err a = c_err b -> c_direct a = c_direct b -> c_size a = c_size b ->
  c_want a = c_want b -> c_pos a = c_pos b -> c_have a = c_have b -> c_seek a = c_seek b -> c_skip a = c_skip b ->
  c_how a = c_how b -> c_eof a = c_eof b -> c_past a = c_past b -> c_start a = c_start b ->
  c_level a = c_level b -> c_strategy a = c_strategy b -> c_plen a = c_plen b -> c_junk a = c_junk b -> a = b.
Proof. intros [] []; cbn; intros; subst; reflexivity. Qed.

Local Ltac ctl_eq := apply ctl_ext; cbn; lia.

(** What the read side keeps on the control fields. *)
Definition RC (a : ctl) : Prop :=
  0 < c_want a < 2 ^ 30 /\ (c_how a = LOOK \/ (c_how a = GZIP /\ c_size a <> 0)) /\ c_err a <> Z_STREAM_END
  /\ 0 <= c_have a /\ 0 <= c_skip a /\ c_plen a < 32.

(** Case analysis on a pure control-field computation. *)
Local Ltac ucbn :=
  unfold c_err_ok, u_error, cs_skip14 in *;
  cbn [fst snd orb andb negb c_mode c_err c_direct c_size c_want c_pos c_have c_seek c_skip c_how c_eof c_past c_start
       c_level c_strategy c_plen c_junk cs_err cs_direct cs_size cs_want cs_pos cs_have cs_seek cs_skip cs_how cs_eof
       cs_past cs_level cs_strategy cs_junk] in *.

Local Ltac usplit :=
  repeat (ucbn;
          match goal with
          | |- context [?x =? ?y] => destruct (Z.eqb_spec x y)
          | |- context [?x <? ?y] => destruct (Z.ltb_spec x y)
          | |- context [?x >? ?y] => destruct (Z.gtb_spec x y)
          | |- context [?x >=? ?y] => destruct (Z.geb_spec x y)
          end).

Local Ltac rc_tac :=
  unfold RC, LOOK, GZIP, Z_STREAM_END, Z_BUF_ERROR, Z_OK, Z_DATA_ERROR, Z_STREAM_ERROR in *; usplit; ucbn;
  intuition (try lia).

Lemma u_avail_rc : forall a, RC a -> RC (fst (u_avail a)).
Proof. intros a H. unfold u_avail. rc_tac. Qed.

Lemma u_avail_r : forall a, snd (u_avail a) = 0 \/ snd (u_avail a) = -1.
Proof. intros a. unfold u_avail. usplit; intuition (try lia; try discriminate). Qed.

Lemma u_look_rc : forall a, RC a -> RC (fst (u_look a)).
Proof. intros a H. unfold u_look, u_avail. rc_tac. Qed.

Lemma u_decomp_rc : forall a, RC a -> RC (fst (u_decomp a)).
Proof. intros a H. unfold u_decomp, u_avail. rc_tac. Qed.

Lemma u_fetch_rc : forall a, RC a -> RC (fst (u_fetch a)).
Proof. intros a H. unfold u_fetch, u_look, u_decomp, u_avail. rc_tac. Qed.

Lemma u_skip_have_rc : forall a, RC a -> RC (u_skip_have a).
Proof. intros a H. unfold u_skip_have. rc_tac. Qed.

Lemma u_skip_eof_rc : forall a, RC a -> RC (u_skip_eof a).
Proof. intros a H. unfold u_skip_eof, u_eofchk. rc_tac. Qed.

(** u_fetch_end: a successful fetch with nothing in [out] leaves nothing in [out] and the end set. *)
Lemma u_fetch_end : forall a, c_have a = 0 ->
  c_have (fst (u_fetch a)) = 0 /\ (snd (u_fetch a) = 0 -> c_eof (fst (u_fetch a)) <> 0).
Proof. intros a H. unfold u_fetch, u_look, u_decomp, u_avail. usplit; intuition (try lia; try discriminate). Qed.

Lemma u_fetch_r : forall a, snd (u_fetch a) = 0 \/ snd (u_fetch a) = -1.
Proof. intros a. unfold u_fetch, u_look, u_decomp, u_avail. usplit; intuition (try lia; try discriminate). Qed.

(** What a look keeps: the mode, the error, the want, x.have, the skip and the path's length. *)
Lemma u_look_keep : forall a,
  c_mode (fst (u_look a)) = c_mode a /\ c_err (fst (u_look a)) = c_err a /\ c_want (fst (u_look a)) = c_want a
  /\ c_have (fst (u_look a)) = c_have a /\ c_skip (fst (u_look a)) = c_skip a
  /\ c_plen (fst (u_look a)) = c_plen a /\ c_pos (fst (u_look a)) = c_pos a.
Proof. intros a. unfold u_look, u_avail. usplit; intuition (try lia; try discriminate). Qed.

Lemma u_look_how : forall a, c_how a = LOOK ->
  c_how (fst (u_look a)) = LOOK \/ (c_how (fst (u_look a)) = GZIP /\ snd (u_look a) = 0
                                    /\ c_eof (fst (u_look a)) = c_eof a).
Proof. intros a H. unfold u_look, u_avail. usplit; intuition (try lia; try discriminate). Qed.

Lemma u_look_eof : forall a, c_how (fst (u_look a)) = LOOK -> snd (u_look a) = 0 -> c_eof (fst (u_look a)) <> 0.
Proof. intros a. unfold u_look, u_avail. usplit; intuition (try lia; try discriminate). Qed.

Lemma u_look_r : forall a, snd (u_look a) = 0 \/ snd (u_look a) = -1.
Proof. intros a. unfold u_look, u_avail. usplit; intuition (try lia; try discriminate). Qed.

Lemma u_fetch_keep : forall a,
  c_mode (fst (u_fetch a)) = c_mode a /\ c_want (fst (u_fetch a)) = c_want a
  /\ c_skip (fst (u_fetch a)) = c_skip a /\ c_plen (fst (u_fetch a)) = c_plen a /\ c_pos (fst (u_fetch a)) = c_pos a
  /\ (c_size a <> 0 -> c_size (fst (u_fetch a)) = c_size a).
Proof. intros a. unfold u_fetch, u_look, u_decomp, u_avail. usplit; intuition (try lia). Qed.

Section Read.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).

Hypothesis U_MALLOC : u_malloc ns.
Hypothesis U_IINIT : u_iinit i_init2 ns.

Local Ltac gzr := cbn [gbind gret gunr gzops gmalloc gfree gfresh gsys_read gsys_lseek gi_init2 gi_end gi_reset
                       gstrerror] in *.

(** The model-side facts the read side keeps: no input pending, [again] 0, an inflate state once allocated, and
    the output window inside [out] (with the buffers allocated). *)
Definition BI (g : G) : Prop :=
  x_have (g_x g) <> 0 ->
  0 <= x_next (g_x g) /\ x_next (g_x g) + x_have (g_x g) <= zlen (b_data (g_out g)) /\ g_size g <> 0.
Definition RS (g : G) : Prop :=
  s_ain (g_strm g) = 0 /\ g_again g = 0 /\ (g_size g <> 0 -> exists i, s_z (g_strm g) = ZInf i) /\ BI g.

Lemma ok_malloc : forall n, 0 <= n < 2 ^ 62 -> pspec ns (g_malloc n) (fun r => exists p, r = Some p).
Proof.
  intros n Hn. eapply pspec_mono; [exact (U_MALLOC n Hn)|]. intros [p|] H; [eauto| congruence].
Qed.

Lemma ok_sys_read : forall fd n, pspec ns (g_sys_read fd n) (fun r => r = (0, [])).
Proof.
  intros fd n. unfold g_sys_read. apply pspec_get_bind. intros s.
  destruct (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) && rd_emptyb s fd); [|apply pspec_unr].
  eapply pspec_bind; [apply pspec_true|]. intros B _.
  eapply pspec_bind; [apply pspec_true|]. intros u _.
  eapply pspec_bind; [apply pspec_true|]. intros u' _. apply pspec_ret. reflexivity.
Qed.

(** gz_error (1.4: no have clear), its message allocation never failing. *)
Lemma ok_error : forall (g : G) e msg,
  (forall m, msg = Some m -> zlen (snd (g_path g)) + zlen m + 3 < 2 ^ 62) ->
  pspec ns (gz_error gops g e msg)
    (fun g' => alpha g' = u_error e (alpha g) /\ g_strm g' = g_strm g /\ g_again g' = g_again g
               /\ g_x g' = g_x g /\ g_out g' = g_out g /\ g_size g' = g_size g /\ g_path g' = g_path g).
Proof.
  intros g e msg Hm. unfold gz_error. gzr.
  eapply pspec_bind with (F1 := fun g1 => alpha g1 = alpha g /\ g_strm g1 = g_strm g /\ g_again g1 = g_again g
                                          /\ g_x g1 = g_x g /\ g_out g1 = g_out g /\ g_size g1 = g_size g
                                          /\ g_path g1 = g_path g).
  - destruct (g_msg g) as [[p m]|].
    + eapply pspec_bind; [destruct (negb (g_err g =? Z_MEM_ERROR)); [apply pspec_true| apply pspec_ret; exact I]|].
      intros u _. apply pspec_ret. repeat split.
    + apply pspec_ret. repeat split.
  - intros g1 (A1 & S1 & G1 & X1 & O1 & Z1 & P1). cbv zeta.
    assert (Eg : alpha (set_err e g1) = u_error e (alpha g)) by (unfold u_error; rewrite <- A1; reflexivity).
    destruct msg as [m|].
    2:{ apply pspec_ret. split; [exact Eg|]. repeat split; assumption. }
    destruct (e =? Z_MEM_ERROR).
    { apply pspec_ret. split; [exact Eg|]. repeat split; assumption. }
    eapply pspec_bind; [apply ok_malloc|].
    { pose proof (Hm m eq_refl) as H. change (g_path (set_err e g1)) with (g_path g1). rewrite P1. unfold zlen in *.
      lia. }
    intros p [q ->]. apply pspec_ret. split; [exact Eg|]. repeat split; assumption.
Qed.

(** The read finds the end at once. *)
Lemma ok_load : forall n (g : G) len, pspec ns (gz_load_loop gops n g len []) (fun r => r = (set_eof 1 g, [], 0)).
Proof.
  intros n g len. destruct n as [|n]; cbn [gz_load_loop]; gzr; [apply pspec_unr|].
  unfold c_read. gzr.
  eapply pspec_bind with (F1 := fun x : (Z * list Z) + Z => x = inl (0, [])).
  - eapply pspec_bind; [apply ok_sys_read|]. intros [r bs] E. injection E as -> ->. apply pspec_ret. reflexivity.
  - intros x ->. apply pspec_ret. reflexivity.
Qed.

(** gz_avail on the empty file, no input pending. *)
Lemma ok_avail : forall g : G, RS g ->
  pspec ns (gz_avail gops gfuel g)
    (fun r => alpha (fst r) = fst (u_avail (alpha g)) /\ snd r = snd (u_avail (alpha g)) /\ RS (fst r)
              /\ s_aout (g_strm (fst r)) = s_aout (g_strm g) /\ g_path (fst r) = g_path g).
Proof.
  intros g HR. pose proof HR as (Ha & Hag & Hz & Hb). unfold gz_avail, u_avail, c_err_ok. gzr.
  change (c_err (alpha g)) with (g_err g). change (c_eof (alpha g)) with (g_eof g).
  destruct ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) eqn:Eerr; cbn [negb].
  2:{ apply pspec_ret. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HR|].
      split; reflexivity. }
  destruct (Z.eqb_spec (g_eof g) 0) as [Ee|Ee]; cbn [negb].
  2:{ apply pspec_ret. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HR|].
      split; reflexivity. }
  rewrite Ha. cbn [Z.eqb negb]. unfold gz_load.
  eapply pspec_bind; [apply ok_load|]. intros [[g2 got] r] E. injection E as -> -> ->. cbn [Z.eqb].
  apply pspec_ret. cbn [fst snd].
  split; [reflexivity|]. split; [reflexivity|].
  split; [split; [reflexivity|]; split; [reflexivity|]; split; [exact Hz| exact Hb]|].
  split; reflexivity.
Qed.

(** gz_look on a read handle with nothing pending (1.4: the 'G' / junk = 0 branch, else auto-detect). *)
Lemma ok_look : forall g : G, RS g -> 0 < g_want g < 2 ^ 30 ->
  pspec ns (gz_look gops gfuel g)
    (fun r => alpha (fst r) = fst (u_look (alpha g)) /\ snd r = snd (u_look (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros g HR Hw. pose proof HR as (Ha & Hag & Hz & Hb). unfold gz_look. gzr.
  eapply pspec_bind with (F1 := fun p => alpha (fst p) = (if g_size g =? 0 then cs_size (g_want g) (alpha g)
                                                          else alpha g)
                                        /\ snd p = 0 /\ RS (fst p) /\ g_size (fst p) <> 0 /\ g_path (fst p) = g_path g).
  - destruct (Z.eqb_spec (g_size g) 0) as [E|E].
    + eapply pspec_bind; [apply ok_malloc; lia|]. intros pi [i ->].
      eapply pspec_bind; [apply ok_malloc; lia|]. intros po [o ->]. cbv iota.
      eapply pspec_bind; [apply pspec_true|]. intros inb _.
      eapply pspec_bind; [apply pspec_true|]. intros outb _.
      eapply pspec_bind; [exact U_IINIT|]. intros ri [is ->]. cbv iota.
      apply pspec_ret. cbn [fst snd].
      split; [reflexivity|]. split; [reflexivity|].
      split; [|split; [cbn; lia| reflexivity]].
      split; [reflexivity|]. split; [exact Hag|]. split; [intros _; exists is; reflexivity|].
      intros Hh. exfalso. destruct (Hb Hh) as (_ & _ & Hs). exact (Hs E).
    + apply pspec_ret. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HR|].
      split; [exact E| reflexivity].
  - intros [g1 r1] (A1 & E1 & HR1 & Hs1 & P1). cbn [fst snd] in *. subst r1. cbn [Z.eqb].
    pose proof HR1 as (Ha1 & Hag1 & Hz1 & Hb1).
    assert (Eu : u_look (alpha g)
                 = (if (g_direct g1 =? -1) || (g_junk g1 =? 0) then
                      if g_junk g1 =? 0 then u_avail (alpha g1)
                      else (cs_direct 0 (cs_junk (if g_junk g1 =? -1 then 0 else 1) (cs_how GZIP (alpha g1))), 0)
                    else u_avail (alpha g1))).
    { unfold u_look. cbv zeta. change (c_size (alpha g)) with (g_size g). change (c_want (alpha g)) with (g_want g).
      rewrite <- A1. reflexivity. }
    rewrite Eu.
    destruct ((g_direct g1 =? -1) || (g_junk g1 =? 0)) eqn:Eg; cbv iota.
    + destruct (Z.eqb_spec (g_junk g1) 0) as [Ej|Ej]; cbv iota.
      * (* junk = 0: wait for input; the empty file ends the wait *)
        rewrite Ha1. cbn [andb Z.eqb].
        eapply pspec_bind with (F1 := fun x => snd x = true /\ alpha (fst (fst x)) = fst (u_avail (alpha g1))
                                               /\ snd (fst x) = snd (u_avail (alpha g1)) /\ RS (fst (fst x))
                                               /\ g_path (fst (fst x)) = g_path g).
        -- eapply pspec_bind; [exact (ok_avail g1 HR1)|]. intros [ga ra] (Aa & Ra & HRa & _ & Pa). cbn [fst snd] in *.
           pose proof HRa as (Haa & _). pose proof (u_avail_r (alpha g1)) as Hr.
           destruct (Z.eqb_spec ra (-1)) as [Er|Er].
           ++ apply pspec_ret. cbn [fst snd]. split; [reflexivity|]. split; [exact Aa|]. split; [congruence|].
              split; [exact HRa| congruence].
           ++ rewrite Haa. cbn [Z.eqb]. apply pspec_ret. cbn [fst snd]. split; [reflexivity|]. split; [exact Aa|].
              split; [lia|]. split; [exact HRa| congruence].
        -- intros [[g2 r2] st] (Est & A2 & R2 & HR2 & P2). cbn [fst snd] in *. subst st. apply pspec_ret.
           cbn [fst snd]. split; [exact A2|]. split; [exact R2|]. split; [exact HR2| exact P2].
      * (* a 'G' handle (direct -1, junk <> 0): to gzip at once *)
        replace ((g_junk g1 =? 0) && (s_ain (g_strm g1) =? 0)) with false
          by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; exact Ej).
        cbv iota.
        eapply pspec_bind with (F1 := fun x => x = (g1, 0, false)); [apply pspec_ret; reflexivity|].
        intros x ->. cbv iota.
        destruct (Hz1 Hs1) as [is Ei]. rewrite Ei.
        apply pspec_ret. cbn [fst snd].
        split; [reflexivity|]. split; [reflexivity|].
        split; [|exact P1].
        split; [exact Ha1|]. split; [exact Hag1|]. split; [intros _; eexists; reflexivity| exact Hb1].
    + (* auto-detect: the read finds the end, [how] stays LOOK *)
      eapply pspec_bind; [exact (ok_avail g1 HR1)|]. intros [ga ra] (Aa & Ra & HRa & _ & Pa). cbn [fst snd] in *.
      pose proof HRa as (Haa & _). pose proof (u_avail_r (alpha g1)) as Hr.
      destruct (Z.eqb_spec ra (-1)) as [Er|Er].
      * apply pspec_ret. cbn [fst snd]. split; [exact Aa|]. split; [congruence|]. split; [exact HRa| congruence].
      * rewrite Haa. cbn [Z.eqb orb]. apply pspec_ret. cbn [fst snd]. split; [exact Aa|]. split; [lia|].
        split; [exact HRa| congruence].
Qed.

(** gz_decomp's loop at the end of input (nothing pending, [again] 0): refused after a serious error (its
    gz_avail), else "unexpected end of file" with the previous answer. *)
Lemma ok_decomp_loop : forall n (g : G) user acc had, RS g -> zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_decomp_loop gops gfuel n g user acc had Z_OK)
    (fun r => alpha (fst (fst r)) = (let '(a1, r1) := u_avail (alpha g) in
                                      if r1 =? -1 then a1 else u_error Z_BUF_ERROR a1)
              /\ snd (fst r) = acc
              /\ snd r = (if c_err_ok (alpha g) then Z_OK else c_err (alpha g))
              /\ RS (fst (fst r)) /\ s_aout (g_strm (fst (fst r))) = s_aout (g_strm g)
              /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros n g user acc had HR Hp. pose proof HR as (Ha & Hag & Hz & Hb).
  destruct n as [|n]; cbn [gz_decomp_loop]; gzr; [apply pspec_unr|].
  rewrite Ha. cbn [Z.eqb].
  eapply pspec_bind; [exact (ok_avail g HR)|]. intros [g1 r1] (A1 & R1 & HR1 & O1 & P1). cbn [fst snd] in *.
  pose proof HR1 as (Ha1 & Hag1 & _). pose proof (u_avail_r (alpha g)) as Hr.
  unfold u_avail in A1, R1 |- *. unfold c_err_ok in *. change (c_err (alpha g)) with (g_err g) in *.
  destruct ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) eqn:Eerr; cbn [negb fst snd] in A1, R1 |- *.
  - (* the read found the end: "unexpected end of file" *)
    subst r1. cbn [Z.eqb]. rewrite Ha1, Hag1. cbn [Z.eqb].
    eapply pspec_bind; [apply ok_error|].
    { intros m E. injection E as <-. rewrite P1. unfold zlen in *. cbn. lia. }
    intros g' (A' & S' & G' & X' & O' & Z' & P'). apply pspec_ret. cbn [fst snd].
    split; [rewrite A', A1; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [rewrite S'; exact O1| congruence]].
    split; [rewrite S'; exact Ha1|]. split; [rewrite G'; exact Hag1|].
    pose proof HR1 as (_ & _ & Hz1 & Hb1).
    split; [rewrite Z', S'; exact Hz1|]. unfold BI in *. rewrite X', O', Z'. exact Hb1.
  - (* a serious error: gz_avail refused *)
    subst r1. cbn [Z.eqb]. apply pspec_ret. cbn [fst snd].
    split; [exact A1|]. split; [reflexivity|]. split; [change (g_err g1) with (c_err (alpha g1)); rewrite A1; reflexivity|].
    split; [exact HR1|]. split; [exact O1| exact P1].
Qed.

(** gz_decomp: x.have describes what was produced (nothing), and 0 / -1. *)
Lemma ok_decomp : forall (g : G) user, RS g -> zlen (snd (g_path g)) < 32 -> c_err (alpha g) <> Z_STREAM_END ->
  pspec ns (gz_decomp gops gfuel g user)
    (fun r => alpha (fst (fst r)) = fst (u_decomp (alpha g)) /\ snd r = snd (u_decomp (alpha g))
              /\ RS (fst (fst r)) /\ snd (fst r) = [] /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros g user HR Hp He. unfold gz_decomp. gzr.
  eapply pspec_bind; [exact (ok_decomp_loop gfuel g user [] (s_aout (g_strm g)) HR Hp)|].
  intros [[g1 acc] rc] (A1 & Eacc & Erc & HR1 & O1 & P1). cbn [fst snd] in *. subst acc rc. cbv zeta.
  rewrite O1, Z.sub_diag.
  pose proof HR1 as (Ha1 & Hag1 & Hz1 & Hb1).
  assert (Hrc : ((if c_err_ok (alpha g) then Z_OK else c_err (alpha g)) =? Z_STREAM_END) = false).
  { apply Z.eqb_neq. destruct (c_err_ok (alpha g)); [unfold Z_OK, Z_STREAM_END; lia| exact He]. }
  rewrite Hrc.
  unfold u_decomp. unfold u_avail in A1 |- *.
  destruct (c_err_ok (alpha g)) eqn:Eok; cbn [negb fst snd] in A1 |- *.
  - change (Z_OK =? Z_OK) with true. cbn [Z.eqb].
    destruct user; apply pspec_ret; cbn [fst snd].
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
  - replace (c_err (alpha g) =? Z_OK) with false.
    2:{ symmetry. apply Z.eqb_neq. intros E. unfold c_err_ok in Eok. rewrite E in Eok. discriminate Eok. }
    destruct user; apply pspec_ret; cbn [fst snd].
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
Qed.

Lemma u_decomp_end : forall a,
  c_have (fst (u_decomp a)) = 0 /\ (snd (u_decomp a) = 0 -> c_eof (fst (u_decomp a)) <> 0)
  /\ (snd (u_decomp a) = 0 \/ snd (u_decomp a) = -1).
Proof. intros a. unfold u_decomp, u_avail. usplit; intuition (try lia; try discriminate). Qed.

(** gz_fetch's GZIP round: decompress into [out] from its start. *)
Lemma ok_fetch_gzip : forall (g : G), RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_decomp gops gfuel (set_nout 0 (set_aout (g_size g * 2) g)) false)
    (fun r => alpha (fst (fst r)) = fst (u_decomp (alpha g)) /\ snd r = snd (u_decomp (alpha g))
              /\ RS (fst (fst r)) /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros g HR HC Hp. destruct HC as (_ & _ & He & _).
  eapply pspec_mono; [apply (ok_decomp (set_nout 0 (set_aout (g_size g * 2) g)) false); [exact HR| exact Hp| exact He]|].
  intros r (A & R & H & _ & P). split; [exact A|]. split; [exact R|]. split; [exact H| exact P].
Qed.

(** gz_fetch's loop at GZIP: one decompress round, which ends at the end of input. *)
Lemma ok_fetch_loop_gzip : forall n (g : G), RS g -> RC (alpha g) -> g_how g = GZIP -> zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_fetch_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_decomp (alpha g)) /\ snd r = snd (u_decomp (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hg Hp. destruct n as [|n]; cbn [gz_fetch_loop]; gzr; [apply pspec_unr|].
  rewrite Hg. unfold LOOK, COPY, GZIP. cbn [Z.eqb].
  pose proof (u_decomp_end (alpha g)) as (D1 & D2 & D3).
  eapply pspec_bind with
    (F1 := fun x => alpha (fst (fst x)) = fst (u_decomp (alpha g)) /\ snd (fst x) = snd (u_decomp (alpha g))
                    /\ RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g /\ snd x = (snd (fst x) =? -1)).
  - eapply pspec_bind; [apply (ok_fetch_gzip g HR HC Hp)|]. intros [[gb outb] rb] (Ab & Rb & HRb & Pb).
    cbn [fst snd] in *.
    destruct (Z.eqb_spec rb (-1)) as [Erb|Erb]; apply pspec_ret; cbn [fst snd]; (split; [exact Ab|]).
    + split; [congruence|]. split; [exact HRb|]. split; [exact Pb|]. reflexivity.
    + split; [lia|]. split; [exact HRb|]. split; [exact Pb|]. reflexivity.
  - intros [[gb rb] done] (Ab & Rb & HRb & Pb & Ed). cbn [fst snd] in *. subst done.
    destruct (Z.eqb_spec rb (-1)) as [Erb|Erb]; cbv iota.
    + apply pspec_ret. cbn [fst snd]. split; [exact Ab|]. split; [exact Rb|]. split; [exact HRb| exact Pb].
    + pose proof HRb as (Hab & _).
      change (x_have (g_x gb)) with (c_have (alpha gb)). change (g_eof gb) with (c_eof (alpha gb)).
      rewrite Ab, D1, Hab. cbn [Z.eqb negb andb orb].
      replace (c_eof (fst (u_decomp (alpha g))) =? 0) with false by (symmetry; apply Z.eqb_neq; apply D2; lia).
      cbn [andb orb]. apply pspec_ret. cbn [fst snd]. split; [exact Ab|]. split; [lia|]. split; [exact HRb| exact Pb].
Qed.

(** gz_fetch's loop (1.4), no serious error, nothing pending, [how] LOOK or GZIP. *)
Lemma ok_fetch_loop : forall n (g : G), RS g -> RC (alpha g) -> c_err_ok (alpha g) = true ->
  zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_fetch_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_fetch (alpha g)) /\ snd r = snd (u_fetch (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hok Hp. pose proof HC as (Hw & Hh & He & Hv & Hs & Hpl).
  assert (Eu : u_fetch (alpha g)
               = (if c_how (alpha g) =? LOOK then
                    let '(a1, r1) := u_look (alpha g) in
                    if r1 =? -1 then (a1, -1)
                    else if c_how a1 =? LOOK then (a1, 0)
                    else if negb (c_have a1 =? 0) || negb (c_eof a1 =? 0) then (a1, 0)
                    else u_decomp a1
                  else u_decomp (alpha g))).
  { unfold u_fetch. rewrite Hok. cbn [negb].
    destruct Hh as [E|[E _]]; rewrite E; reflexivity. }
  rewrite Eu. change (c_how (alpha g)) with (g_how g) in *.
  destruct Hh as [Hl|[Hg Hsz]].
  2:{ (* GZIP *)
      replace (g_how g =? LOOK) with false by (rewrite Hg; reflexivity). cbv iota.
      exact (ok_fetch_loop_gzip n g HR HC Hg Hp). }
  (* LOOK *)
  rewrite Hl, Z.eqb_refl. cbv iota.
  destruct n as [|n]; cbn [gz_fetch_loop]; gzr; [apply pspec_unr|].
  rewrite Hl, Z.eqb_refl. cbv iota.
  eapply pspec_bind with
    (F1 := fun x => RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g /\ alpha (fst (fst x)) = fst (u_look (alpha g))
                    /\ snd (fst x) = snd (u_look (alpha g))
                    /\ (snd x = true <-> (snd (u_look (alpha g)) = -1 \/ c_how (fst (u_look (alpha g))) = LOOK))).
  - eapply pspec_bind; [exact (ok_look g HR Hw)|]. intros [ga ra] (Aa & Ra & HRa & Pa). cbn [fst snd] in *.
    destruct (Z.eqb_spec ra (-1)) as [Er|Er].
    + apply pspec_ret. cbn [fst snd]. split; [exact HRa|]. split; [exact Pa|]. split; [exact Aa|]. split; [congruence|].
      split; [intros _; left; congruence| intros _; reflexivity].
    + change (g_how ga) with (c_how (alpha ga)). rewrite Aa.
      pose proof (u_look_r (alpha g)) as Hr.
      destruct (Z.eqb_spec (c_how (fst (u_look (alpha g)))) LOOK) as [Eh|Eh]; apply pspec_ret; cbn [fst snd].
      * split; [exact HRa|]. split; [exact Pa|]. split; [exact Aa|]. split; [lia|].
        split; [intros _; right; exact Eh| intros _; reflexivity].
      * split; [exact HRa|]. split; [exact Pa|]. split; [exact Aa|]. split; [lia|].
        split; [intros H; discriminate H| intros [H|H]; [congruence| contradiction]].
  - intros [[g1 r1] done] (HR1 & P1 & A1 & R1 & Hd). cbn [fst snd] in *.
    pose proof (u_look_how (alpha g) Hl) as Hlh.
    pose proof (u_look_rc (alpha g) HC) as HC1.
    pose proof (u_look_r (alpha g)) as Hr.
    destruct (u_look (alpha g)) as [a1 ra] eqn:Elk. cbn [fst snd] in *. subst r1.
    destruct (Z.eqb_spec ra (-1)) as [Er|Er].
    + assert (done = true) by (apply Hd; left; exact Er). subst done. apply pspec_ret. cbn [fst snd].
      split; [exact A1|]. split; [exact Er|]. split; [exact HR1| exact P1].
    + destruct (Z.eqb_spec (c_how a1) LOOK) as [Eh|Eh].
      * assert (done = true) by (apply Hd; right; exact Eh). subst done. apply pspec_ret. cbn [fst snd].
        split; [exact A1|]. split; [lia|]. split; [exact HR1| exact P1].
      * assert (done = false) by (destruct done; [exfalso; destruct (proj1 Hd eq_refl) as [H|H]; contradiction
                                                 | reflexivity]).
        subst done. cbv iota.
        destruct Hlh as [Hlh|(Hgz & _ & Heof)]; [contradiction|].
        pose proof HR1 as (Ha1 & _).
        change (x_have (g_x g1)) with (c_have (alpha g1)). change (g_eof g1) with (c_eof (alpha g1)).
        rewrite A1, Ha1. cbn [Z.eqb negb orb].
        destruct (Z.eqb_spec (c_have a1) 0) as [Ev|Ev]; cbn [negb andb orb].
        2:{ apply pspec_ret. cbn [fst snd]. split; [exact A1|]. split; [lia|]. split; [exact HR1| exact P1]. }
        destruct (Z.eqb_spec (c_eof a1) 0) as [Ee|Ee]; cbn [negb andb orb].
        2:{ apply pspec_ret. cbn [fst snd]. split; [exact A1|]. split; [lia|]. split; [exact HR1| exact P1]. }
        (* the next round decompresses *)
        assert (Hg1 : g_how g1 = GZIP) by (change (g_how g1) with (c_how (alpha g1)); rewrite A1; exact Hgz).
        eapply pspec_mono; [apply (ok_fetch_loop_gzip n g1 HR1); [rewrite A1; exact HC1| exact Hg1| rewrite P1; exact Hpl]|].
        intros r (Ar & Rr & HRr & Pr). rewrite A1 in Ar, Rr. split; [exact Ar|]. split; [exact Rr|].
        split; [exact HRr| congruence].
Qed.

(** gz_fetch (1.4, [again] 0): refused after a serious error, else its loop. *)
Lemma ok_fetch : forall (g : G), RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_fetch gops gfuel g)
    (fun r => alpha (fst r) = fst (u_fetch (alpha g)) /\ snd r = snd (u_fetch (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros g HR HC Hp. pose proof HR as (Ha & Hag & _). unfold gz_fetch. gzr. rewrite Hag. cbn [Z.eqb].
  rewrite andb_true_r.
  change ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) with (c_err_ok (alpha g)).
  destruct (c_err_ok (alpha g)) eqn:Eok; cbn [negb].
  - exact (ok_fetch_loop gfuel g HR HC Eok Hp).
  - apply pspec_ret. cbn [fst snd]. unfold u_fetch. rewrite Eok. cbn [negb fst snd].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HR| reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_skip                                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma u_skip_have_end : forall a, 0 <= c_have a -> 0 <= c_skip a ->
  c_skip (u_skip_have a) <> 0 -> c_have (u_skip_have a) = 0.
Proof. intros a Hv Hs. unfold u_skip_have. usplit; intuition (try lia). Qed.

Lemma rs_skip_have : forall g : G, RS g -> 0 <= x_have (g_x g) -> 0 <= g_skip g -> RS (gz_skip_have g).
Proof.
  intros g (Ha & Hag & Hz & Hb) Hv Hs. unfold gz_skip_have, set_skip14.
  split; [exact Ha|]. split; [exact Hag|]. split; [exact Hz|].
  unfold BI in *. cbn [g_x x_have x_next set_seek set_skip set_pos set_xnext set_have set_x g_out g_size].
  destruct (Z.gtb_spec (x_have (g_x g)) (g_skip g)) as [E|E]; intros H.
  - assert (H' : x_have (g_x g) <> 0) by lia. destruct (Hb H') as (B1 & B2 & B3). lia.
  - exfalso. apply H. lia.
Qed.

(** gz_skip's and gz_read's end check, then (skip) the skip dropped and past set. *)
Lemma ok_eofchk : forall g : G, RS g -> zlen (snd (g_path g)) < 32 ->
  pspec ns (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
            else gret gops g)
    (fun g' => alpha g' = u_eofchk (alpha g) /\ RS g' /\ g_path g' = g_path g).
Proof.
  intros g HR Hp. pose proof HR as (Ha & Hag & Hz & Hb). unfold u_eofchk. gzr.
  change (c_how (alpha g)) with (g_how g). change (c_err (alpha g)) with (g_err g).
  destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)).
  - eapply pspec_mono; [apply ok_error|].
    { intros m E. injection E as <-. unfold zlen in *. cbn. lia. }
    intros g' (A' & S' & G' & X' & O' & Z' & P'). split; [exact A'|]. split; [|exact P'].
    split; [rewrite S'; exact Ha|]. split; [rewrite G'; exact Hag|]. split; [rewrite Z', S'; exact Hz|].
    unfold BI in *. rewrite X', O', Z'. exact Hb.
  - apply pspec_ret. split; [reflexivity|]. split; [exact HR| reflexivity].
Qed.


(** gz_skip's round at the end (nothing in [out], end set): the end check, the skip dropped, past set. *)
Lemma ok_skip_at_end : forall n (g : G), RS g -> x_have (g_x g) = 0 -> g_eof g <> 0 -> zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_skip_loop gops gfuel n g)
    (fun r => alpha (fst r) = u_skip_eof (alpha g) /\ snd r = 0 /\ RS (fst r) /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR Hv Ee Hp. pose proof HR as (Ha & _).
  destruct n as [|n]; cbn [gz_skip_loop]; gzr; [apply pspec_unr|].
  rewrite Hv, Z.eqb_refl. cbn [negb]. replace (g_eof g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ee).
  rewrite Ha, Z.eqb_refl. cbn [negb andb].
  eapply pspec_bind with
    (F1 := fun x => alpha (fst (fst x)) = u_skip_eof (alpha g) /\ snd (fst x) = 0 /\ snd x = true
                    /\ RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g).
  - eapply pspec_bind; [apply (ok_eofchk g HR Hp)|]. intros g' (A' & HR' & P'). apply pspec_ret. cbn [fst snd].
    split; [unfold u_skip_eof; rewrite <- A'; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact HR'| exact P'].
  - intros [[g2 r2] st] (A2 & R2 & S2 & HR2 & P2). cbn [fst snd] in *. subst st r2. cbv iota. apply pspec_ret.
    cbn [fst snd]. split; [exact A2|]. split; [reflexivity|]. split; [exact HR2| exact P2].
Qed.

(** gz_skip with nothing in [out] and a skip pending: its end, at once or after one fetch. *)
Lemma ok_skip_end : forall n (g : G), RS g -> RC (alpha g) -> x_have (g_x g) = 0 -> g_skip g <> 0 ->
  zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_skip_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_skip_end (alpha g)) /\ snd r = snd (u_skip_end (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hv Hs Hp. pose proof HR as (Ha & Hag & Hz & Hb).
  unfold u_skip_end. change (c_eof (alpha g)) with (g_eof g).
  destruct (Z.eqb_spec (g_eof g) 0) as [Ee|Ee]; cbn [negb].
  2:{ eapply pspec_mono; [exact (ok_skip_at_end n g HR Hv Ee Hp)|]. intros r (A & R & H & P). cbn [fst snd].
      split; [exact A|]. split; [exact R|]. split; [exact H| exact P]. }
  destruct n as [|n]; cbn [gz_skip_loop]; gzr; [apply pspec_unr|].
  rewrite Hv, Z.eqb_refl. cbn [negb]. rewrite Ee. cbn [Z.eqb negb andb].
  eapply pspec_bind with
    (F1 := fun x => alpha (fst (fst x)) = fst (u_fetch (alpha g))
                    /\ snd (fst x) = (if (snd (u_fetch (alpha g)) =? -1) && (c_have (fst (u_fetch (alpha g))) =? 0)
                                      then -1 else 0)
                    /\ snd x = (snd (u_fetch (alpha g)) =? -1) && (c_have (fst (u_fetch (alpha g))) =? 0)
                    /\ RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g).
  + eapply pspec_bind; [exact (ok_fetch g HR HC Hp)|]. intros [ga ra] (Aa & Ra & HRa & Pa). cbn [fst snd] in *.
    change (x_have (g_x ga)) with (c_have (alpha ga)). rewrite Aa, <- Ra.
    destruct ((ra =? -1) && (c_have (fst (u_fetch (alpha g))) =? 0)); apply pspec_ret; cbn [fst snd];
      (split; [exact Aa|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [exact HRa| exact Pa]).
  + intros [[g1 r1] st] (A1 & R1 & S1 & HR1 & P1). cbn [fst snd] in *. subst r1 st.
    pose proof (u_fetch_end (alpha g) Hv) as (F1 & F2). pose proof (u_fetch_r (alpha g)) as Fr.
    pose proof (u_fetch_keep (alpha g)) as (_ & _ & K3 & K4 & _).
    destruct (u_fetch (alpha g)) as [a2 r2] eqn:Ef. cbn [fst snd] in *.
    rewrite F1. destruct (Z.eqb_spec r2 (-1)) as [Er|Er]; cbn [andb Z.eqb]; cbv iota.
    * apply pspec_ret. cbn [fst snd]. split; [exact A1|]. split; [reflexivity|]. split; [exact HR1| exact P1].
    * (* the next round is at the end *)
      assert (Hs1 : g_skip g1 <> 0) by (change (g_skip g1) with (c_skip (alpha g1)); rewrite A1, K3; exact Hs).
      replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs1). cbv iota.
      assert (Hv1 : x_have (g_x g1) = 0) by (change (x_have (g_x g1)) with (c_have (alpha g1)); rewrite A1; exact F1).
      assert (Ee1 : g_eof g1 <> 0) by (change (g_eof g1) with (c_eof (alpha g1)); rewrite A1; apply F2; lia).
      eapply pspec_mono; [apply (ok_skip_at_end n g1 HR1 Hv1 Ee1); rewrite P1; exact Hp|].
      intros r (A & R & H & P). cbn [fst snd]. rewrite A1 in A. split; [exact A|]. split; [exact R|].
      split; [exact H| congruence].
Qed.
(** gz_skip (skip > 0): what is in [out] first, then its end. *)
Lemma ok_skip_loop : forall n (g : G), RS g -> RC (alpha g) -> g_skip g <> 0 -> zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_skip_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_skip (alpha g)) /\ snd r = snd (u_skip (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hs Hp. pose proof HC as (Hw & Hh & He & Hv & Hsk & Hpl).
  unfold u_skip. change (c_have (alpha g)) with (x_have (g_x g)).
  destruct (Z.eqb_spec (x_have (g_x g)) 0) as [Ev|Ev].
  - exact (ok_skip_end n g HR HC Ev Hs Hp).
  - destruct n as [|n]; cbn [gz_skip_loop]; gzr; [apply pspec_unr|].
    replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ev). cbn [negb].
    eapply pspec_bind with (F1 := fun x => x = (gz_skip_have g, 0, false)); [apply pspec_ret; reflexivity|].
    intros x ->. cbv iota zeta.
    assert (A1 : alpha (gz_skip_have g) = u_skip_have (alpha g)) by reflexivity.
    assert (HR1 : RS (gz_skip_have g)) by (apply rs_skip_have; [exact HR| exact Hv| exact Hsk]).
    assert (HC1 : RC (alpha (gz_skip_have g))) by (rewrite A1; apply u_skip_have_rc; exact HC).
    change (g_skip (gz_skip_have g)) with (c_skip (alpha (gz_skip_have g))). rewrite A1.
    destruct (Z.eqb_spec (c_skip (u_skip_have (alpha g))) 0) as [Es|Es].
    + apply pspec_ret. cbn [fst snd]. split; [exact A1|]. split; [reflexivity|]. split; [exact HR1| reflexivity].
    + rewrite <- A1.
      assert (Hv1 : x_have (g_x (gz_skip_have g)) = 0).
      { change (x_have (g_x (gz_skip_have g))) with (c_have (alpha (gz_skip_have g))). rewrite A1.
        apply u_skip_have_end; [exact Hv| exact Hsk| exact Es]. }
      assert (Hs1 : g_skip (gz_skip_have g) <> 0).
      { change (g_skip (gz_skip_have g)) with (c_skip (alpha (gz_skip_have g))). rewrite A1. exact Es. }
      eapply pspec_mono; [apply (ok_skip_end n (gz_skip_have g) HR1 HC1 Hv1 Hs1 Hp)|].
      intros r (A & R & H & P). split; [exact A|]. split; [exact R|]. split; [exact H| exact P].
Qed.

Lemma ok_skip_pending : forall g : G, RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_skip_pending gops gfuel g)
    (fun r => alpha (fst r) = fst (u_skipp (alpha g)) /\ snd r = snd (u_skipp (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros g HR HC Hp. unfold gz_skip_pending, u_skipp. change (c_skip (alpha g)) with (g_skip g).
  destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; cbn [negb].
  - apply pspec_ret. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HR| reflexivity].
  - unfold gz_skip. exact (ok_skip_loop gfuel g HR HC E Hp).
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_read                                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma u_skip_end_rc : forall a, RC a -> RC (fst (u_skip_end a)).
Proof.
  intros a H. unfold u_skip_end. destruct (negb (c_eof a =? 0)); [apply u_skip_eof_rc; exact H|].
  pose proof (u_fetch_rc a H) as H1. destruct (u_fetch a) as [a2 r2]. cbn [fst] in H1.
  destruct ((r2 =? -1) && (c_have a2 =? 0)); [exact H1| apply u_skip_eof_rc; exact H1].
Qed.

Lemma u_skipp_rc : forall a, RC a -> RC (fst (u_skipp a)).
Proof.
  intros a H. unfold u_skipp. destruct (c_skip a =? 0); [exact H|]. unfold u_skip.
  destruct (c_have a =? 0); [apply u_skip_end_rc; exact H|].
  pose proof (u_skip_have_rc a H) as H1. destruct (c_skip (u_skip_have a) =? 0); [exact H1|].
  apply u_skip_end_rc; exact H1.
Qed.

Lemma u_eofchk_keep : forall a, RC a -> RC (u_eofchk a) /\ c_have (u_eofchk a) = c_have a
  /\ c_eof (u_eofchk a) = c_eof a /\ c_plen (u_eofchk a) = c_plen a.
Proof. intros a H. unfold u_eofchk. rc_tac. Qed.

Lemma zlen_lsub_eq : forall (l : list Z) off n, 0 <= off -> 0 <= n -> off + n <= zlen l -> zlen (lsub l off n) = n.
Proof. intros l off n Ho Hn Hl. unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia. Qed.

Lemma zlen_app_l : forall (l1 l2 : list Z), zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros l1 l2. unfold zlen. rewrite length_app. lia. Qed.

(** gz_read's loop at the end (nothing in [out], end set): its end check. *)
Lemma ok_read_at_end : forall n (g : G) len acc, RS g -> x_have (g_x g) = 0 -> g_eof g <> 0 ->
  zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_read_loop gops gfuel n g len acc)
    (fun r => alpha (fst (fst r)) = u_eofchk (alpha g) /\ snd (fst r) = acc /\ snd r = len /\ RS (fst (fst r))
              /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros n g len acc HR Hv Ee Hp. pose proof HR as (Ha & _).
  destruct n as [|n]; cbn [gz_read_loop]; gzr; [apply pspec_unr|]. cbv zeta.
  rewrite Hv, Z.eqb_refl. cbn [negb]. replace (g_eof g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ee).
  rewrite Ha, Z.eqb_refl. cbn [negb andb].
  eapply pspec_bind; [apply (ok_eofchk g HR Hp)|]. intros g' (A' & HR' & P'). apply pspec_ret. cbn [fst snd].
  split; [exact A'|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HR'| exact P'].
Qed.

(** gz_read's loop with nothing in [out]: its end, at once or after one fill. *)
Lemma ok_rend : forall n (g : G) len acc, RS g -> RC (alpha g) -> x_have (g_x g) = 0 -> 0 < len < 2 ^ 31 ->
  zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_read_loop gops gfuel n g len acc)
    (fun r => alpha (fst (fst r)) = u_rend (alpha g) len /\ snd (fst r) = acc /\ snd r = len /\ RS (fst (fst r))
              /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros n g len acc HR HC Hv Hl Hp. pose proof HR as (Ha & Hag & Hz & Hb). pose proof HC as (Hw & Hh & He & _).
  unfold u_rend. change (c_eof (alpha g)) with (g_eof g).
  destruct (Z.eqb_spec (g_eof g) 0) as [Ee|Ee]; cbn [negb].
  2:{ exact (ok_read_at_end n g len acc HR Hv Ee Hp). }
  destruct n as [|n]; cbn [gz_read_loop]; gzr; [apply pspec_unr|]. cbv zeta.
  rewrite Hv, Z.eqb_refl. cbn [negb]. rewrite Ee. cbn [Z.eqb negb andb].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  unfold u_rfill. change (c_how (alpha g)) with (g_how g). change (c_size (alpha g)) with (g_size g).
  destruct ((g_how g =? LOOK) || (len <? g_size g * 2)) eqn:Ec.
  - (* a fetch *)
    eapply pspec_bind; [exact (ok_fetch g HR HC Hp)|]. intros [g1 r1] (A1 & R1 & HR1 & P1). cbn [fst snd] in *.
    pose proof (u_fetch_end (alpha g) Hv) as (F1 & F2). pose proof (u_fetch_r (alpha g)) as Fr.
    destruct (u_fetch (alpha g)) as [a2 r2] eqn:Ef. cbn [fst snd] in *. subst r1.
    assert (Hv1 : x_have (g_x g1) = 0) by (change (x_have (g_x g1)) with (c_have (alpha g1)); rewrite A1; exact F1).
    rewrite Hv1, Z.eqb_refl, andb_true_r.
    destruct (Z.eqb_spec r2 (-1)) as [Er|Er].
    + apply pspec_ret. cbn [fst snd]. split; [exact A1|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HR1| exact P1].
    + assert (Ee1 : g_eof g1 <> 0) by (change (g_eof g1) with (c_eof (alpha g1)); rewrite A1; apply F2; lia).
      eapply pspec_mono; [apply (ok_read_at_end n g1 len acc HR1 Hv1 Ee1); rewrite P1; exact Hp|].
      intros r (A & R & L & H & P). rewrite A1 in A. split; [exact A|]. split; [exact R|]. split; [exact L|].
      split; [exact H| congruence].
  - (* a large read at GZIP: decompress into the caller's buffer, which ends like a fetch *)
    assert (Hgz : g_how g = GZIP).
    { destruct Hh as [E|[E _]]; [|exact E]. exfalso. change (c_how (alpha g)) with (g_how g) in E.
      rewrite E, Z.eqb_refl in Ec. discriminate Ec. }
    rewrite Hgz. replace (GZIP =? COPY) with false by reflexivity. cbv iota.
    assert (HRd : RS (set_aout len g)) by exact HR.
    eapply pspec_bind; [apply (ok_decomp (set_aout len g) true HRd Hp He)|].
    intros [[g1 got] r1] (A1 & R1 & HR1 & Eg & P1). cbn [fst snd] in *. subst got.
    change (alpha (set_aout len g)) with (alpha g) in A1, R1.
    pose proof (u_decomp_end (alpha g)) as (D1 & D2 & D3).
    destruct (u_decomp (alpha g)) as [a2 r2] eqn:Ed. cbn [fst snd] in A1, R1, D1, D2, D3. subst r1. cbv zeta.
    assert (Hv1 : x_have (g_x g1) = 0) by (change (x_have (g_x g1)) with (c_have (alpha g1)); rewrite A1; exact D1).
    assert (Hp1 : zlen (snd (g_path g1)) < 32) by (rewrite P1; exact Hp).
    rewrite Hv1, Z.add_0_r, Z.sub_0_r, app_nil_r.
    replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [orb].
    assert (Ag2 : alpha (set_pos (x_pos (g_x g1)) (set_have 0 g1)) = alpha g1) by ctl_eq.
    assert (HR2 : RS (set_pos (x_pos (g_x g1)) (set_have 0 g1))).
    { destruct HR1 as (B1 & B2 & B3 & B4). split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
      intros H. exfalso. apply H. reflexivity. }
    destruct (Z.eqb_spec r2 (-1)) as [Er|Er]; cbv iota.
    + apply pspec_ret. cbn [fst snd]. rewrite Ag2, A1.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HR2| exact P1].
    + assert (Ee2 : g_eof (set_pos (x_pos (g_x g1)) (set_have 0 g1)) <> 0).
      { change (g_eof (set_pos (x_pos (g_x g1)) (set_have 0 g1))) with (c_eof (alpha g1)). rewrite A1. apply D2.
        lia. }
      eapply pspec_mono; [apply (ok_read_at_end n _ len acc HR2 eq_refl Ee2 Hp1)|].
      intros r (A & R & L & H & P). rewrite Ag2, A1 in A. split; [exact A|]. split; [exact R|]. split; [exact L|].
      split; [exact H| rewrite P; exact P1].
Qed.

(** gz_read's loop (1.4, [len] > 0): what is in [out], then the end; the bytes copied counted. *)
Lemma ok_rloop : forall n (g : G) len acc, RS g -> RC (alpha g) -> 0 < len < 2 ^ 31 -> zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_read_loop gops gfuel n g len acc)
    (fun r => alpha (fst (fst r)) = fst (u_rloop (alpha g) len)
              /\ zlen (snd (fst r)) = zlen acc + snd (u_rloop (alpha g) len)
              /\ snd r = len - snd (u_rloop (alpha g) len) /\ RS (fst (fst r)) /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros n g len acc HR HC Hl Hp. pose proof HR as (Ha & Hag & Hz & Hb). pose proof HC as (Hw & Hh & He & Hv0 & Hs0 & Hpl).
  unfold u_rloop. change (c_have (alpha g)) with (x_have (g_x g)).
  destruct (Z.eqb_spec (x_have (g_x g)) 0) as [Ev|Ev].
  { eapply pspec_mono; [exact (ok_rend n g len acc HR HC Ev Hl Hp)|]. intros r (A & R & L & H & P). cbn [fst snd].
    split; [exact A|]. split; [rewrite R; lia|]. split; [rewrite L; lia|]. split; [exact H| exact P]. }
  change (c_have (alpha g)) with (x_have (g_x g)) in Hv0.
  destruct n as [|n]; cbn [gz_read_loop]; gzr; [apply pspec_unr|]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ev). cbn [negb].
  set (k := Z.min len (x_have (g_x g))).
  destruct (Hb Ev) as (B1 & B2 & B3).
  assert (Hk : 0 < k <= x_have (g_x g) /\ k <= len) by (unfold k; lia).
  assert (Hbs : zlen (lsub (b_data (g_out g)) (x_next (g_x g)) k) = k) by (apply zlen_lsub_eq; lia).
  set (g1 := set_pos (x_pos (g_x g) + k) (set_have (x_have (g_x g) - k) (set_xnext (x_next (g_x g) + k) g))).
  assert (A1 : alpha g1 = cs_have (c_have (alpha g) - k) (cs_pos (c_pos (alpha g) + k) (alpha g))) by reflexivity.
  assert (HR1 : RS g1).
  { split; [exact Ha|]. split; [exact Hag|]. split; [exact Hz|]. intros H. unfold g1 in H |- *. cbn in H |- *. lia. }
  assert (HC1 : RC (alpha g1)) by (rewrite A1; unfold RC in *; cbn in *; intuition (try lia)).
  change (g_err g1) with (c_err (alpha g1)). rewrite A1. cbn [c_err cs_have cs_pos].
  destruct ((len - k =? 0) || negb (c_err (alpha g) =? Z_OK)) eqn:Est.
  - apply pspec_ret. cbn [fst snd]. split; [exact A1|]. rewrite zlen_app_l. split; [lia|]. split; [reflexivity|].
    split; [exact HR1| reflexivity].
  - apply orb_false_iff in Est as [Ek _]. apply Z.eqb_neq in Ek.
    assert (Hv1 : x_have (g_x g1) = 0) by (unfold g1; cbn; unfold k in *; lia).
    eapply pspec_mono; [apply (ok_rend n g1 (len - k) (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k) HR1 HC1 Hv1);
                        [lia| exact Hp]|].
    intros r (A & R & L & H & P). rewrite A1 in A. cbn [fst snd]. split; [exact A|].
    split; [rewrite R, zlen_app_l; lia|]. split; [rewrite L; lia|]. split; [exact H| exact P].
Qed.

(** gz_read: the pending skip, then the loop; [past] set when bytes were still wanted at the end. *)
Lemma ok_gz_read : forall (g : G) len, RS g -> RC (alpha g) -> 0 <= len < 2 ^ 31 -> zlen (snd (g_path g)) < 32 ->
  pspec ns (gz_read gops gfuel g len)
    (fun r => alpha (fst r) = fst (u_gz_read (alpha g) len) /\ zlen (snd r) = snd (u_gz_read (alpha g) len)
              /\ RS (fst r) /\ g_path (fst r) = g_path g).
Proof.
  intros g len HR HC Hl Hp. unfold gz_read, u_gz_read. gzr.
  destruct (Z.eqb_spec len 0) as [El|El].
  { apply pspec_ret. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HR| reflexivity]. }
  eapply pspec_bind; [exact (ok_skip_pending g HR HC Hp)|]. intros [g1 r1] (A1 & R1 & HR1 & P1). cbn [fst snd] in *.
  pose proof (u_skipp_rc (alpha g) HC) as HC1'.
  destruct (u_skipp (alpha g)) as [a1 r1'] eqn:Eu. cbn [fst snd] in A1, R1, HC1'. subst r1'.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er]; cbv iota.
  { apply pspec_ret. cbn [fst snd]. split; [exact A1|]. split; [reflexivity|]. split; [exact HR1| exact P1]. }
  assert (HC1 : RC (alpha g1)) by (rewrite A1; exact HC1').
  assert (Hp1 : zlen (snd (g_path g1)) < 32) by (rewrite P1; exact Hp).
  eapply pspec_bind; [exact (ok_rloop gfuel g1 len [] HR1 HC1 ltac:(lia) Hp1)|].
  intros [[g2 got] lft] (A2 & L2 & F2 & HR2 & P2). cbn [fst snd] in *. rewrite A1 in A2, L2, F2.
  destruct (u_rloop a1 len) as [a2 k] eqn:Er2. cbn [fst snd] in A2, L2, F2. subst lft.
  change (zlen []) with 0 in L2.
  apply pspec_ret. cbn [fst snd].
  change (g_eof g2) with (c_eof (alpha g2)). rewrite A2.
  destruct (negb (len - k =? 0) && negb (c_eof a2 =? 0)).
  - split; [change (alpha (set_past 1 g2)) with (cs_past 1 (alpha g2)); rewrite A2; reflexivity|].
    split; [lia|]. split; [exact HR2| transitivity (g_path g1); [exact P2| exact P1]].
  - split; [exact A2|]. split; [lia|]. split; [exact HR2| transitivity (g_path g1); [exact P2| exact P1]].
Qed.

(* ------------------------------------------------------------------------- *)
(* The read API                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma rd_facts : forall g : G, er_api g -> gz_ok g -> g_mode g = GZ_READ -> g_again g = 0 -> RS g /\ RC (alpha g).
Proof.
  intros g Her Hgz Hm Hag.
  destruct (Her Hm) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14).
  destruct Hgz as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                   & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  split.
  - split; [exact R3|]. split; [exact Hag|]. split; [exact R11|].
    intros Hh. specialize (R5 Hh).
    assert (Hs : g_size g <> 0) by lia.
    assert (Hl : zlen (b_data (g_out g)) = 2 * g_size g).
    { rewrite (O23 (conj Hs (or_introl Hm))), Hm. reflexivity. }
    split; [lia|]. split; [lia| exact Hs].
  - unfold RC. cbn [alpha c_want c_how c_size c_err c_have c_skip c_plen].
    split; [lia|]. split; [destruct R1 as [E|(E1 & _ & E3)]; [left; exact E| right; split; [exact E1| exact E3]]|].
    split; [unfold Z_STREAM_END, Z_OK, Z_MEM_ERROR, Z_DATA_ERROR, Z_BUF_ERROR in *; lia|].
    split; [lia|]. split; [lia| exact O25].
Qed.

Lemma c_not_reading_false : forall a, c_not_reading a = false -> c_mode a = GZ_READ.
Proof.
  intros a H. unfold c_not_reading in H. apply orb_false_iff in H as [H _]. apply negb_false_iff, Z.eqb_eq in H.
  exact H.
Qed.

Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : G -> Z).
Variable wcost : Z -> Z.
Local Notation h_own := (h_own dblocks iblocks dsinv obound).

(** A read handle's facts from its D row precondition. *)
Lemma h_own_rd : forall Y C (g : G) s mo, h_own Y C (Some g) s mo -> g_mode g = GZ_READ -> g_again g = 0 ->
  RS g /\ RC (alpha g).
Proof.
  intros Y C g s mo [_ Hok] Hm Hag. destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & Her & _ & Hgz & _).
  exact (rd_facts g Her Hgz Hm Hag).
Qed.

(** The path's bound, from [gz_ok]. *)
Lemma h_own_path : forall Y C (g : G) s mo, h_own Y C (Some g) s mo -> zlen (snd (g_path g)) < 32.
Proof.
  intros Y C g s mo [_ Hok]. destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & _ & _ & Hgz & _).
  destruct Hgz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp).
  (* (GzContracts r-next: the 25th part is the path bound, with or without the again conjunct after it) *)
  first [exact Hp | exact (proj1 Hp)].
Qed.

Lemma msg_bound : forall (g : G) (m : list Z), zlen (snd (g_path g)) < 32 -> zlen m < 64 ->
  zlen (snd (g_path g)) + zlen m + 3 < 2 ^ 62.
Proof. intros g m H1 H2. lia. Qed.

Theorem ur_read_ok : ur_read dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                       d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros len Hl Y C g p s0 _ _ _ _ Hag. cbv beta. apply ospec_pointwise. intros s mo [-> Ho].
  apply pspec_ospec. unfold drop3, gzread. gzr. rewrite (not_reading_alpha g Hag).
  assert (Hi : (len >? INT_MAX) = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX; lia).
  unfold u_read. rewrite Hi. destruct (c_not_reading (alpha g)) eqn:Enr.
  - eapply pspec_bind with (F1 := fun x => x = (Some g, -1, @nil Z)); [apply pspec_ret; reflexivity|].
    intros x ->. apply pspec_ret. cbn [fst snd]. exists g. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hag].
  - pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
    destruct (h_own_rd Y C g s0 mo Ho Hm Hag) as (HR & HC). pose proof (h_own_path Y C g s0 mo Ho) as Hp.
    unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
    eapply pspec_bind with (F1 := fun x : option G * Z * list Z =>
                              exists g1, fst (fst x) = Some g1 /\ alpha g1 = fst (u_read (alpha g) len)
                                         /\ snd (fst x) = snd (u_read (alpha g) len) /\ g_again g1 = 0).
    + eapply pspec_bind with (F1 := fun g' => g' = g); [apply pspec_ret; reflexivity|]. intros g' ->.
      eapply pspec_bind; [exact (ok_gz_read g len HR HC ltac:(lia) Hp)|].
      intros [g1 got] (A1 & L1 & HR1 & _). cbn [fst snd] in A1, L1. pose proof HR1 as (_ & Hag1 & _).
      unfold u_read. rewrite Enr, Hi. cbv zeta.
      destruct (u_gz_read (alpha g) len) as [a1 k] eqn:Eg. cbn [fst snd] in A1, L1.
      change (g_err g1) with (c_err (alpha g1)). rewrite A1, L1. rewrite Hag1. cbn [Z.eqb negb andb].
      change ((c_err a1 =? Z_OK) || (c_err a1 =? Z_BUF_ERROR)) with (c_err_ok a1).
      destruct ((k =? 0) && negb (c_err_ok a1)); cbn [andb];
        (rewrite ?andb_false_r; apply pspec_ret; exists g1; cbn [fst snd]; split; [reflexivity|];
         split; [exact A1|]; split; [reflexivity| exact Hag1]).
    + intros x (g1 & E1 & A1 & R1 & G1). unfold u_read in A1, R1. rewrite ?Enr, ?Hi in A1, R1.
      apply pspec_ret. cbn [fst snd]. exists g1.
      split; [exact E1|]. split; [exact R1|]. split; [intros _; exact A1| exact G1].
Qed.

Theorem ur_fread_ok : ur_fread dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                        d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros sz n Hsz Hn Hsn Y C g p s0 _ _ _ _ Hag. cbv beta. apply ospec_pointwise. intros s mo [-> Ho].
  apply pspec_ospec. unfold drop3, gzfread. gzr. rewrite (not_reading_alpha g Hag). unfold u_fread.
  destruct (c_not_reading (alpha g)) eqn:Enr.
  - eapply pspec_bind with (F1 := fun x => x = (Some g, 0, @nil Z)); [apply pspec_ret; reflexivity|].
    intros x ->. apply pspec_ret. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag].
  - pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
    destruct (h_own_rd Y C g s0 mo Ho Hm Hag) as (HR & HC). pose proof (h_own_path Y C g s0 mo Ho) as Hp.
    unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
    eapply pspec_bind with (F1 := fun x : option G * Z * list Z =>
                              exists g1, fst (fst x) = Some g1 /\ alpha g1 = u_fread (alpha g) sz n /\ g_again g1 = 0).
    + eapply pspec_bind with (F1 := fun g' => g' = g); [apply pspec_ret; reflexivity|]. intros g' ->.
      unfold u_fread. rewrite Enr. cbv beta iota zeta.
      replace ((n * sz) mod 2 ^ 64) with (n * sz) by (symmetry; apply Z.mod_small; nia).
      destruct (negb (sz =? 0) && negb (n * sz / sz =? n)) eqn:Eov.
      * (* cannot happen below 2^31: still, the model's answer *)
        unfold c_err_ok. change (g_err g) with (c_err (alpha g)).
        destruct ((c_err (alpha g) =? Z_OK) || (c_err (alpha g) =? Z_BUF_ERROR)).
        -- eapply pspec_bind; [apply ok_error; intros m E; injection E as <-; apply msg_bound; [exact Hp| reflexivity]|].
           intros g' (A' & _ & G' & _). apply pspec_ret. exists g'. split; [reflexivity|]. split; [exact A'|].
           rewrite G'; exact Hag.
        -- eapply pspec_bind with (F1 := fun g' => g' = g); [apply pspec_ret; reflexivity|]. intros g' ->.
           apply pspec_ret. exists g. split; [reflexivity|]. split; [reflexivity| exact Hag].
      * destruct (Z.eqb_spec (n * sz) 0) as [E0|E0].
        -- apply pspec_ret. exists g. split; [reflexivity|]. split; [reflexivity| exact Hag].
        -- eapply pspec_bind; [exact (ok_gz_read g (n * sz) HR HC ltac:(nia) Hp)|]. intros [g1 got] (A1 & _ & HR1 & _).
           pose proof HR1 as (_ & Hag1 & _).
           apply pspec_ret. exists g1. split; [reflexivity|]. split; [exact A1| exact Hag1].
    + intros x (g1 & E1 & A1 & G1). unfold u_fread in A1. rewrite Enr in A1.
      apply pspec_ret. cbn [fst snd]. exists g1. split; [exact E1|].
      split; [exact I|]. split; [intros _; exact A1| exact G1].
Qed.

Theorem ur_getc_ok : ur_getc dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                       d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros Y C g p s0 _ _ _ _ Hag. cbv beta. apply ospec_pointwise. intros s mo [-> Ho].
  apply pspec_ospec. unfold gzgetc, u_getc. gzr. rewrite (not_reading_alpha g Hag).
  destruct (c_not_reading (alpha g)) eqn:Enr.
  - apply pspec_ret. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag].
  - pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
    destruct (h_own_rd Y C g s0 mo Ho Hm Hag) as (HR & HC). pose proof (h_own_path Y C g s0 mo Ho) as Hp.
    unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
    eapply pspec_bind with (F1 := fun g' => g' = g); [apply pspec_ret; reflexivity|]. intros g' ->.
    change (c_have (alpha g)) with (x_have (g_x g)).
    destruct (Z.eqb_spec (x_have (g_x g)) 0) as [Ev|Ev]; cbn [negb].
    + eapply pspec_bind; [exact (ok_gz_read g 1 HR HC ltac:(lia) Hp)|]. intros [g1 got] (A1 & _ & HR1 & _).
      pose proof HR1 as (_ & Hag1 & _).
      apply pspec_ret. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [exact I|].
      split; [intros _; exact A1| exact Hag1].
    + apply pspec_ret. cbn [fst snd]. eexists. split; [reflexivity|]. split; [exact I|].
      split; [intros _; reflexivity| exact Hag].
Qed.

(** gzungetc (1.4): a read handle only; the look on a fresh handle; refused after a serious error only when
    there is no buffer. *)
Theorem ur_ungetc_ok : ur_ungetc dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros c Y C g p s0 _ _ _ _ Hag. cbv beta. apply ospec_pointwise. intros s mo [-> Ho].
  apply pspec_ospec. unfold gzungetc, u_ungetc. gzr.
  change (c_mode (alpha g)) with (g_mode g).
  destruct (Z.eqb_spec (g_mode g) GZ_READ) as [Hm|Hm]; cbn [negb].
  2: { apply pspec_ret. cbn [fst snd]. exists g. split; [reflexivity|]. split; [reflexivity|].
       split; [intros _; reflexivity| exact Hag]. }
  destruct (h_own_rd Y C g s0 mo Ho Hm Hag) as (HR & HC). pose proof (h_own_path Y C g s0 mo Ho) as Hp.
  pose proof HC as (Hw & _).
  eapply pspec_bind with (F1 := fun gl => alpha gl = (if (c_how (alpha g) =? LOOK) && (c_have (alpha g) =? 0)
                                                    then fst (u_look (alpha g)) else alpha g)
                                         /\ RS gl /\ RC (alpha gl) /\ g_path gl = g_path g).
  { change (c_how (alpha g)) with (g_how g). change (c_have (alpha g)) with (x_have (g_x g)).
    destruct ((g_how g =? LOOK) && (x_have (g_x g) =? 0)).
    - eapply pspec_bind; [exact (ok_look g HR Hw)|]. intros [g' r'] (A' & _ & HR' & P'). cbn [fst snd] in *.
      apply pspec_ret. split; [exact A'|]. split; [exact HR'|].
      split; [rewrite A'; apply u_look_rc; exact HC| exact P'].
    - apply pspec_ret. split; [reflexivity|]. split; [exact HR|]. split; [exact HC| reflexivity]. }
  intros gl (Al & HRl & HCl & Pl). cbv zeta. rewrite <- Al.
  pose proof HRl as (_ & Hagl & _).
  assert (Hpl : zlen (snd (g_path gl)) < 32) by (rewrite Pl; exact Hp).
  change (g_err gl) with (c_err (alpha gl)). change (g_size gl) with (c_size (alpha gl)).
  rewrite Hagl. cbn [Z.eqb]. rewrite andb_true_r.
  change ((c_err (alpha gl) =? Z_OK) || (c_err (alpha gl) =? Z_BUF_ERROR)) with (c_err_ok (alpha gl)).
  destruct (negb (c_err_ok (alpha gl)) && (c_size (alpha gl) =? 0)).
  { apply pspec_ret. cbn [fst snd]. exists gl. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hagl]. }
  unfold read_unstall. rewrite Hagl. cbn [Z.eqb negb].
  eapply pspec_bind with (F1 := fun g' => g' = gl); [apply pspec_ret; reflexivity|]. intros g' ->.
  pose proof (u_skipp_rc (alpha gl) HCl) as HC1.
  eapply pspec_bind; [exact (ok_skip_pending gl HRl HCl Hpl)|]. intros [g1 r1] (A1 & R1 & HR1 & P1).
  cbn [fst snd] in *. pose proof HR1 as (_ & Hag1 & _).
  destruct (u_skipp (alpha gl)) as [a1 r1'] eqn:Eu. cbn [fst snd] in A1, R1, HC1. subst a1 r1'. cbv beta iota.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
  { apply pspec_ret. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hag1]. }
  destruct (Z.ltb_spec c 0) as [Ec|Ec].
  { apply pspec_ret. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hag1]. }
  cbv zeta.
  change (c_size (alpha g1)) with (g_size g1). change (c_have (alpha g1)) with (x_have (g_x g1)).
  destruct (Z.eqb_spec (x_have (g_x g1)) 0) as [Ev1|Ev1].
  { apply pspec_ret. cbn [fst snd]. eexists. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hag1]. }
  destruct (Z.eqb_spec (x_have (g_x g1)) (g_size g1 * 2)) as [Ec1|Ec1].
  + unfold c_err_ok. change (g_err g1) with (c_err (alpha g1)).
    destruct ((c_err (alpha g1) =? Z_OK) || (c_err (alpha g1) =? Z_BUF_ERROR)).
    * eapply pspec_bind; [apply ok_error|].
      { intros m E. injection E as <-. apply msg_bound; [rewrite P1; exact Hpl| reflexivity]. }
      intros g' (A' & _ & G' & _). apply pspec_ret. cbn [fst snd]. exists g'. split; [reflexivity|].
      split; [reflexivity|]. split; [intros _; exact A'| rewrite G'; exact Hag1].
    * eapply pspec_bind with (F1 := fun g' => g' = g1); [apply pspec_ret; reflexivity|]. intros g' ->.
      apply pspec_ret. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [reflexivity|].
      split; [intros _; reflexivity| exact Hag1].
  + destruct (x_next (g_x g1) =? 0);
      (apply pspec_ret; cbn [fst snd]; eexists; split; [reflexivity|]; split; [reflexivity|];
       split; [intros _; reflexivity| exact Hag1]).
Qed.

(** A pending skip on a handle with nothing in [out] leaves nothing in [out]. *)
Lemma u_skipp_have0 : forall a, c_have a = 0 -> c_have (fst (u_skipp a)) = 0.
Proof.
  intros a H. unfold u_skipp. destruct (c_skip a =? 0); [exact H|]. unfold u_skip. rewrite H, Z.eqb_refl.
  unfold u_skip_end. destruct (negb (c_eof a =? 0)).
  - unfold u_skip_eof, u_eofchk. cbn [fst]. destruct ((c_how a =? GZIP) && (c_err a =? Z_OK)); ucbn; exact H.
  - pose proof (proj1 (u_fetch_end a H)) as H1. destruct (u_fetch a) as [a2 r2]. cbn [fst] in H1.
    destruct ((r2 =? -1) && (c_have a2 =? 0)); cbn [fst]; [exact H1|].
    unfold u_skip_eof, u_eofchk. destruct ((c_how a2 =? GZIP) && (c_err a2 =? Z_OK)); ucbn; exact H1.
Qed.

(** gzgets' copy step: [k] bytes taken from [out]. *)
Lemma rs_adv : forall (g : G) k q, RS g -> 0 <= k <= x_have (g_x g) ->
  RS (set_pos q (set_xnext (x_next (g_x g) + k) (set_have (x_have (g_x g) - k) g))).
Proof.
  intros g k q (Ha & Hag & Hz & Hb) Hk.
  split; [exact Ha|]. split; [exact Hag|]. split; [exact Hz|].
  unfold BI in *. cbn [g_x x_have x_next set_pos set_xnext set_have set_x g_out g_size].
  intros H. assert (H' : x_have (g_x g) <> 0) by lia. destruct (Hb H') as (B1 & B2 & B3). lia.
Qed.

Lemma rc_adv : forall (g : G) k q, RC (alpha g) -> 0 <= k <= x_have (g_x g) ->
  RC (alpha (set_pos q (set_xnext (x_next (g_x g) + k) (set_have (x_have (g_x g) - k) g)))).
Proof.
  intros g k q (Hw & Hh & He & Hv & Hs & Hpl) Hk.
  change (alpha (set_pos q (set_xnext (x_next (g_x g) + k) (set_have (x_have (g_x g) - k) g))))
    with (cs_pos q (cs_have (x_have (g_x g) - k) (alpha g))).
  unfold RC. ucbn.
  split; [exact Hw|]. split; [exact Hh|]. split; [exact He|]. split; [lia|]. split; [exact Hs| exact Hpl].
Qed.

(** gzgets' copy loop keeps the read side's facts (so [again] stays 0). *)
Lemma ok_gets_loop_rs : forall n (g : G) left acc, RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 -> 0 < left ->
  pspec ns (gzgets_loop gops gfuel n g left acc) (fun r => RS (fst (fst r))).
Proof.
  induction n as [|n IH]; intros g left acc HR HC Hp Hlf; cbn [gzgets_loop]; gzr; [apply pspec_unr|].
  eapply pspec_bind with (F1 := fun q : G * Z => RS (fst q) /\ RC (alpha (fst q)) /\ zlen (snd (g_path (fst q))) < 32).
  { destruct (x_have (g_x g) =? 0).
    - eapply pspec_mono; [exact (ok_fetch g HR HC Hp)|]. intros [g1 r1] (A1 & _ & HR1 & P1). cbn [fst] in *.
      split; [exact HR1|]. split; [rewrite A1; apply u_fetch_rc; exact HC| rewrite P1; exact Hp].
    - apply pspec_ret. cbn [fst]. split; [exact HR|]. split; [exact HC| exact Hp]. }
  intros [g1 r1] (HR1 & HC1 & Hp1). cbn [fst] in HR1, HC1, Hp1. cbv beta iota.
  destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)).
  { apply pspec_ret. exact HR1. }
  destruct (Z.eqb_spec (x_have (g_x g1)) 0) as [E0|E0].
  { apply pspec_ret. exact HR1. }
  pose proof HC1 as (_ & _ & _ & Hv1 & _). change (c_have (alpha g1)) with (x_have (g_x g1)) in Hv1.
  cbv zeta.
  assert (Hk : forall k', 0 < k' <= Z.min (x_have (g_x g1)) left ->
    RS (set_pos (x_pos (g_x g1) + k') (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1)))
    /\ RC (alpha (set_pos (x_pos (g_x g1) + k') (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1))))
    /\ zlen (snd (g_path (set_pos (x_pos (g_x g1) + k')
                           (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1))))) < 32).
  { intros k' Hk'. split; [apply rs_adv; [exact HR1| lia]|]. split; [apply rc_adv; [exact HC1| lia]| exact Hp1]. }
  match goal with |- context [find ?f ?l] => destruct (find f l) as [[i b0]|] eqn:Ef end.
  - apply find_some in Ef as (Hin & _). apply in_combine_l, in_seq in Hin. unfold lsub in Hin.
    rewrite length_firstn in Hin.
    assert (Hk' : 0 < Z.of_nat i + 1 <= Z.min (x_have (g_x g1)) left) by lia.
    destruct (Hk _ Hk') as (HR2 & HC2 & Hp2). cbv beta iota. cbn [negb]. rewrite andb_false_r.
    apply pspec_ret. exact HR2.
  - assert (Hk' : 0 < Z.min (x_have (g_x g1)) left <= Z.min (x_have (g_x g1)) left) by lia.
    destruct (Hk _ Hk') as (HR2 & HC2 & Hp2). cbv beta iota.
    destruct (Z.eqb_spec (left - Z.min (x_have (g_x g1)) left) 0) as [El|El]; cbn [negb andb].
    + apply pspec_ret. exact HR2.
    + apply IH; [exact HR2| exact HC2| exact Hp2| lia].
Qed.

(** gzgets' copy loop with nothing in [out]: one fetch, then the end. *)
Lemma ok_gets_loop : forall n (g : G) left acc, RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 ->
  x_have (g_x g) = 0 ->
  pspec ns (gzgets_loop gops gfuel n g left acc)
    (fun r => alpha (fst (fst r)) = (if snd (u_fetch (alpha g)) =? -1 then fst (u_fetch (alpha g))
                                     else cs_past 1 (fst (u_fetch (alpha g))))).
Proof.
  intros n g left acc HR HC Hp Hv. destruct n as [|n]; cbn [gzgets_loop]; gzr; [apply pspec_unr|].
  rewrite Hv, Z.eqb_refl.
  eapply pspec_bind; [exact (ok_fetch g HR HC Hp)|]. intros [g1 r1] (A1 & R1 & _). cbn [fst snd] in *.
  assert (Hv1 : x_have (g_x g1) = 0).
  { change (x_have (g_x g1)) with (c_have (alpha g1)). rewrite A1. exact (proj1 (u_fetch_end (alpha g) Hv)). }
  destruct (u_fetch (alpha g)) as [a2 r2]. cbn [fst snd] in A1, R1 |- *. subst a2 r2. cbv beta iota.
  rewrite Hv1, Z.eqb_refl, andb_true_r.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er]; cbv beta iota.
  - apply pspec_ret. cbn [fst]. reflexivity.
  - apply pspec_ret. cbn [fst]. reflexivity.
Qed.

Theorem ur_gets_ok : ur_gets dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                       d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros len Hl Y C g p s0 _ _ _ _ Hag. cbv beta. apply ospec_pointwise. intros s mo [-> Ho].
  apply pspec_ospec. unfold gzgets, u_gets. gzr. rewrite (not_reading_alpha g Hag).
  destruct (Z.ltb_spec len 1) as [El|El].
  { apply pspec_ret. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag]. }
  destruct (c_not_reading (alpha g)) eqn:Enr.
  { apply pspec_ret. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag]. }
  pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
  destruct (h_own_rd Y C g s0 mo Ho Hm Hag) as (HR & HC). pose proof (h_own_path Y C g s0 mo Ho) as Hp.
  unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
  eapply pspec_bind with (F1 := fun g' => g' = g); [apply pspec_ret; reflexivity|]. intros g' ->.
  pose proof (u_skipp_rc (alpha g) HC) as HC1. pose proof (u_skipp_have0 (alpha g)) as H0.
  eapply pspec_bind; [exact (ok_skip_pending g HR HC Hp)|]. intros [g1 r1] (A1 & R1 & HR1 & P1).
  cbn [fst snd] in *. pose proof HR1 as (_ & Hag1 & _).
  destruct (u_skipp (alpha g)) as [a1 r1'] eqn:Eu. cbn [fst snd] in A1, R1, HC1, H0. subst a1 r1'. cbv beta iota.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
  { apply pspec_ret. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag1]. }
  destruct (Z.eqb_spec (len - 1) 0) as [E1|E1].
  { apply pspec_ret. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag1]. }
  assert (Hp1 : zlen (snd (g_path g1)) < 32) by (rewrite P1; exact Hp).
  eapply pspec_bind with
    (F1 := fun x : G * list Z * bool =>
             (c_have (alpha g) = 0 ->
              alpha (fst (fst x)) = (if snd (u_fetch (alpha g1)) =? -1 then fst (u_fetch (alpha g1))
                                     else cs_past 1 (fst (u_fetch (alpha g1)))))
             /\ RS (fst (fst x))).
  - apply pspec_conj.
    + destruct (Z.eqb_spec (c_have (alpha g)) 0) as [Hv0|Hv0].
      * assert (Hv1 : x_have (g_x g1) = 0) by exact (H0 Hv0).
        eapply pspec_mono; [exact (ok_gets_loop gfuel g1 (len - 1) [] HR1 HC1 Hp1 Hv1)|]. intros x H _. exact H.
      * eapply pspec_mono; [apply pspec_true|]. intros x _ H. exfalso. exact (Hv0 H).
    + apply ok_gets_loop_rs; [exact HR1| exact HC1| exact Hp1| lia].
  - intros [[g2 got] failed] (H2 & HR2). cbn [fst] in H2, HR2. pose proof HR2 as (_ & Hag2 & _).
    apply pspec_ret. cbn [fst snd]. exists g2. split; [reflexivity|]. split; [exact I|]. split; [|exact Hag2].
    intros X. rewrite (H2 X). destruct (u_fetch (alpha g1)); reflexivity.
Qed.

(** gzdirect (1.4): on a fresh read handle, the look, then gz_skip_have. *)
Theorem ur_direct_ok : ur_direct dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                         d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros Y C g p s0 _ _ _ _ Hag. cbv beta. apply ospec_pointwise. intros s mo [-> Ho].
  apply pspec_ospec. unfold gzdirect, u_direct. gzr.
  change (c_mode (alpha g)) with (g_mode g). change (c_how (alpha g)) with (g_how g).
  change (c_have (alpha g)) with (x_have (g_x g)).
  destruct ((g_mode g =? GZ_READ) && (g_how g =? LOOK) && (x_have (g_x g) =? 0)) eqn:Ec.
  - apply andb_true_iff in Ec as [Ec _]. apply andb_true_iff in Ec as [Ec _]. apply Z.eqb_eq in Ec.
    destruct (h_own_rd Y C g s0 mo Ho Ec Hag) as (HR & HC). pose proof HC as (Hw & _).
    eapply pspec_bind with (F1 := fun g0 => alpha g0 = u_skip_have (fst (u_look (alpha g))) /\ g_again g0 = 0).
    + eapply pspec_bind; [exact (ok_look g HR Hw)|]. intros [g' r'] (A' & _ & HR' & _). cbn [fst snd] in *.
      pose proof HR' as (_ & Hag' & _). apply pspec_ret. split; [|exact Hag'].
      change (alpha (gz_skip_have g')) with (u_skip_have (alpha g')). rewrite A'. reflexivity.
    + intros g0 (A0 & G0). apply pspec_ret. cbn [fst snd]. exists g0. split; [reflexivity|]. split; [exact I|].
      split; [intros _; exact A0| exact G0].
  - eapply pspec_bind with (F1 := fun g0 => g0 = g); [apply pspec_ret; reflexivity|]. intros g0 ->.
    apply pspec_ret. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag].
Qed.

(* ------------------------------------------------------------------------- *)
(* gzlib                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma dec_exact_some : forall v rsp a, dec_exact v rsp = Some a -> a = v.
Proof.
  intros v rsp a. unfold dec_exact. destruct (dec_ret rsp) as [v'|]; [|discriminate].
  destruct (Z.eqb_spec v' v) as [E|E]; [intros H; injection H as <-; exact E| discriminate].
Qed.

(** lseek(fd, 0, SEEK_SET) on the read fd of an empty file answers 0 (read off the ghost at the start state). *)
Lemma ok_lseek_set0 : forall s0 fd, fd_rangeb fd = true -> rd_emptyb s0 fd = true ->
  ospec ns (fun s _ => s = s0) (c_lseek gops fd 0 SEEK_SET) (fun r _ _ => r = inl 0).
Proof.
  intros s0 fd Hr He. unfold c_lseek. gzr.
  eapply ospec_bind with (Q1 := fun v _ _ => v = 0).
  - unfold g_sys_lseek. eapply ospec_bind; [apply ospec_get|]. intros s1. apply ospec_pointwise.
    intros s mo [E1 E2]. subst s. subst s1. rewrite Hr. cbn [negb].
    unfold rd_emptyb, gfd in He.
    destruct (fd_lookup (gs_fds s0) (Z_to_bv 64 fd)) as [e|] eqn:Hl; [|discriminate He].
    destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; try discriminate He.
    destruct (fs_lookup (gs_fs s0) p0) as [[|b d]|] eqn:Hfs; try discriminate He.
    rewrite (ml_seek_ghost s0 fd (FdFile p0 off0) p0 off0 [] SEEK_SET 0 Hl eq_refl Hfs).
    replace (lseek_base (Z_to_bv 64 SEEK_SET) off0 (len_word [])) with (Some (Z_to_bv 64 0)) by reflexivity.
    replace (lseek_dest (Z_to_bv 64 0) (Z_to_bv 64 0)) with (Some (Z_to_bv 64 0)) by reflexivity.
    cbv beta iota zeta.
    replace (is_wfd s0 fd) with false by (unfold is_wfd, gfd; rewrite Hl; reflexivity). cbn [negb orb].
    eapply ospec_bind with (Q1 := fun v _ _ => v = 0).
    + apply ospec_sys. intros s' mo' rsp mo'' evs a _ _ Ha. rewrite (dec_exact_some _ _ _ Ha). reflexivity.
    + intros v. eapply ospec_bind with (Q1 := fun _ _ _ => v = 0); [apply ospec_put; intros s' mo' H; exact H|].
      intros u. apply ospec_ret. intros s' mo' H. exact H.
  - intros v. apply ospec_ret. intros s mo ->. reflexivity.
Qed.

(** gz_reset (1.4): [again] 0 in both modes. *)
Lemma ok_reset : forall g : G,
  pspec ns (gz_reset gops g) (fun g' => alpha g' = u_reset (alpha g) /\ g_again g' = 0).
Proof.
  intros g. unfold gz_reset, u_reset. gzr. cbv zeta.
  change (g_mode (set_past 0 (set_have 0 g))) with (g_mode g).
  change (c_mode (cs_past 0 (cs_have 0 (alpha g)))) with (g_mode g).
  destruct (g_mode g =? GZ_READ);
    (eapply pspec_bind; [apply ok_error; intros m E; discriminate E|]; intros g4 (A4 & _ & G4 & _);
     apply pspec_ret; split;
     [change (alpha (set_ain 0 (set_pos 0 g4))) with (cs_pos 0 (alpha g4)); rewrite A4; reflexivity
     |change (g_again (set_ain 0 (set_pos 0 g4))) with (g_again g4); rewrite G4; reflexivity]).
Qed.

(** gzrewind's body keeps [again] at 0 (gz_reset clears it). *)
Lemma ok_rewind_ag : forall g : G, g_again g = 0 -> pspec ns (gzrewind_st gops g) (fun r => g_again (fst r) = 0).
Proof.
  intros g Hag. unfold gzrewind_st. gzr.
  destruct (negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))).
  - apply pspec_ret. exact Hag.
  - eapply pspec_bind; [apply pspec_true|]. intros r _. destruct r as [o|e]; cbv beta iota.
    + eapply pspec_bind; [apply ok_reset|]. intros g' (_ & G'). apply pspec_ret. exact G'.
    + apply pspec_ret. exact Hag.
Qed.

(** gzrewind's body, from the state it starts in, on a handle at [start] 0. *)
Lemma ok_rewind_st : forall (g : G) s0, g_start g = 0 ->
  (g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true /\ rd_emptyb s0 (g_fd g) = true) -> g_again g = 0 ->
  ospec ns (fun s _ => s = s0) (gzrewind_st gops g)
    (fun r _ _ => alpha (fst r) = fst (u_rewind_st (alpha g)) /\ snd r = snd (u_rewind_st (alpha g))
                  /\ g_again (fst r) = 0).
Proof.
  intros g s0 Hst Hrd Hag. unfold gzrewind_st, u_rewind_st. gzr. unfold c_err_ok.
  change (c_mode (alpha g)) with (g_mode g). change (c_err (alpha g)) with (g_err g).
  destruct (negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Ec.
  - apply ospec_ret. intros s mo _. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity| exact Hag].
  - apply orb_false_iff in Ec as [Ec _]. apply negb_false_iff, Z.eqb_eq in Ec.
    destruct (Hrd Ec) as [Hr He]. rewrite Hst.
    eapply ospec_bind; [exact (ok_lseek_set0 s0 (g_fd g) Hr He)|]. intros r. apply ospec_pointwise.
    intros s mo ->. apply pspec_ospec. eapply pspec_bind; [apply ok_reset|]. intros g' (A' & G').
    apply pspec_ret. cbn [fst snd]. split; [exact A'|]. split; [reflexivity| exact G'].
Qed.

(** A handle's file facts, from its D row precondition. *)
Lemma h_own_file : forall Y C (g : G) s mo, h_own Y C (Some g) s mo ->
  g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true /\ rd_emptyb s (g_fd g) = true.
Proof.
  intros Y C g s mo [_ Hok] Hm. destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & _ & _ & _ & _ & Hfd & _ & HfR).
  exact (conj Hfd (proj1 (HfR Hm))).
Qed.

Theorem ul_rewind_ok : ul_rewind dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  intros Y C g p s0 _ _ _ _ Hag. cbv beta. apply ospec_pointwise. intros s mo [-> Ho].
  unfold gzrewind. gzr.
  destruct (Z.eqb_spec (g_start g) 0) as [Est|Est].
  - eapply ospec_bind; [eapply ospec_pre; [exact (ok_rewind_st g s0 Est (h_own_file Y C g s0 mo Ho) Hag)|]|].
    { intros s' mo' [E _]. exact E. }
    intros [g' r]. apply ospec_ret. intros s' mo' (A' & _ & G'). cbn [fst snd] in *. exists g'. split; [reflexivity|].
    split; [exact I|]. split; [intros _; exact A'| exact G'].
  - apply pspec_ospec. eapply pspec_bind; [exact (ok_rewind_ag g Hag)|]. intros [g' r] G'. cbn [fst] in G'.
    apply pspec_ret. cbn [fst snd]. exists g'. split; [reflexivity|]. split; [exact I|].
    split; [intros E; exfalso; exact (Est E)| exact G'].
Qed.

(** Every Ok path of gzseek on a handle at [again] 0 keeps a handle at [again] 0. *)
Lemma ok_seek_some : forall (g : G) off w, g_again g = 0 ->
  pspec ns (gzseek64 gops (Some g) off w) (fun r => exists g', fst r = Some g' /\ g_again g' = 0).
Proof.
  intros g off w Hag. unfold gzseek64. gzr. cbv zeta.
  destruct (not_rw g); [apply pspec_ret; exists g; split; [reflexivity| exact Hag]|].
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)));
    [apply pspec_ret; exists g; split; [reflexivity| exact Hag]|].
  destruct (negb ((w =? SEEK_SET) || (w =? SEEK_CUR))); [apply pspec_ret; exists g; split; [reflexivity| exact Hag]|].
  set (pos0 := if w =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)).
  (* the overflow test only for pos0 > 0, then before-start, then the x.pos test *)
  destruct ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)); [apply pspec_ret; exists g; split; [reflexivity| exact Hag]|].
  destruct (off <? - pos0); [apply pspec_ret; exists g; split; [reflexivity| exact Hag]|].
  destruct ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off));
    [apply pspec_ret; exists g; split; [reflexivity| exact Hag]|].
  destruct ((g_mode g =? GZ_READ) && (g_how g =? COPY)).
  - eapply pspec_bind; [apply pspec_true|]. intros r _. destruct r as [o|e]; cbv beta iota.
    + eapply pspec_bind; [apply ok_error; intros m E; discriminate E|]. intros g2 (_ & _ & G2 & _).
      apply pspec_ret. eexists. split; [reflexivity|].
      transitivity (g_again g2); [reflexivity|]. rewrite G2. exact Hag.
    + apply pspec_ret. exists g. split; [reflexivity| exact Hag].
  - eapply pspec_bind with (F1 := fun q : G * bool => g_again (fst q) = 0).
    + destruct (pos0 + off <? x_pos (g_x g)).
      * destruct (negb (g_mode g =? GZ_READ)); [apply pspec_ret; exact Hag|].
        eapply pspec_bind; [exact (ok_rewind_ag g Hag)|]. intros [g' r] G'. apply pspec_ret. exact G'.
      * apply pspec_ret. exact Hag.
    + intros [g2 ok] G2. cbn [fst] in G2. cbv beta iota.
      destruct (negb ok); [apply pspec_ret; exists g2; split; [reflexivity| exact G2]|].
      cbv zeta. destruct (g_mode g2 =? GZ_READ); cbv beta iota; apply pspec_ret; eexists; (split; [reflexivity|]);
        exact G2.
Qed.

Theorem ul_seek_ok : ul_seek dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                       d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  intros off w Hoff Y C g p s0 _ _ _ _ Hag. cbv beta. apply ospec_pointwise. intros s mo [-> Ho].
  unfold gzseek.
  destruct (Z.eqb_spec (g_how g) COPY) as [Hc|Hc].
  { eapply ospec_post; [apply pspec_ospec; apply (ok_seek_some g off w Hag)|]. intros r s' mo' (g' & E & G').
    cbn beta. exists g'. split; [exact E|]. split; [intros [H _]; exfalso; exact (H Hc)|].
    split; [intros [H _]; exfalso; exact (H Hc)| exact G']. }
  destruct (Z.eqb_spec (g_start g) 0) as [Hs|Hs].
  2:{ eapply ospec_post; [apply pspec_ospec; apply (ok_seek_some g off w Hag)|]. intros r s' mo' (g' & E & G').
      cbn beta. exists g'. split; [exact E|]. split; [intros [_ H]; exfalso; exact (Hs H)|].
      split; [intros [_ H]; exfalso; exact (Hs H)| exact G']. }
  unfold gzseek64, u_seek. gzr. cbv zeta. unfold c_err_ok.
  change (not_rw g) with (c_not_rw (alpha g)). change (g_err g) with (c_err (alpha g)).
  destruct (c_not_rw (alpha g)).
  { apply ospec_ret. intros s' mo' _. exists g. split; [reflexivity|]. split; [intros _; reflexivity|].
    split; [intros _; reflexivity| exact Hag]. }
  destruct (negb ((c_err (alpha g) =? Z_OK) || (c_err (alpha g) =? Z_BUF_ERROR))).
  { apply ospec_ret. intros s' mo' _. exists g. split; [reflexivity|]. split; [intros _; reflexivity|].
    split; [intros _; reflexivity| exact Hag]. }
  destruct (negb ((w =? SEEK_SET) || (w =? SEEK_CUR))).
  { apply ospec_ret. intros s' mo' _. exists g. split; [reflexivity|]. split; [intros _; reflexivity|].
    split; [intros _; reflexivity| exact Hag]. }
  change (c_pos (alpha g)) with (x_pos (g_x g)). change (c_past (alpha g)) with (g_past g).
  change (c_skip (alpha g)) with (g_skip g).
  set (pos0 := if w =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)).
  (* the same three tests on both sides *)
  destruct ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)).
  { apply ospec_ret. intros s' mo' _. exists g. split; [reflexivity|]. split; [intros _; reflexivity|].
    split; [intros _; reflexivity| exact Hag]. }
  destruct (off <? - pos0).
  { apply ospec_ret. intros s' mo' _. exists g. split; [reflexivity|]. split; [intros _; reflexivity|].
    split; [intros _; reflexivity| exact Hag]. }
  destruct ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off)).
  { apply ospec_ret. intros s' mo' _. exists g. split; [reflexivity|]. split; [intros _; reflexivity|].
    split; [intros _; reflexivity| exact Hag]. }
  replace (g_how g =? COPY) with false by (symmetry; apply Z.eqb_neq; exact Hc).
  rewrite andb_false_r. cbv beta iota.
  change (c_mode (alpha g)) with (g_mode g).
  eapply ospec_bind with (Q1 := fun x _ _ =>
    (alpha (fst x), snd x) = (if pos0 + off <? x_pos (g_x g) then
                                if negb (g_mode g =? GZ_READ) then (alpha g, false)
                                else let '(a', r) := u_rewind_st (alpha g) in (a', negb (r =? -1))
                              else (alpha g, true)) /\ g_again (fst x) = 0).
  - destruct (Z.ltb_spec (pos0 + off) (x_pos (g_x g))) as [Hn|Hn].
    + destruct (Z.eqb_spec (g_mode g) GZ_READ) as [Hm|Hm]; cbn [negb].
      * assert (Hrd : g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true /\ rd_emptyb s0 (g_fd g) = true)
          by (intros _; exact (h_own_file Y C g s0 mo Ho Hm)).
        eapply ospec_bind; [eapply ospec_pre; [exact (ok_rewind_st g s0 Hs Hrd Hag)| intros s' mo' [E _]; exact E]|].
        intros [g' r]. apply ospec_ret. intros s' mo' (A' & R' & G'). cbn [fst snd] in *.
        destruct (u_rewind_st (alpha g)) as [a' r']. cbn [fst snd] in A', R'. subst a' r'.
        split; [reflexivity| exact G'].
      * apply ospec_ret. intros s' mo' _. split; [reflexivity| exact Hag].
    + apply ospec_ret. intros s' mo' _. split; [reflexivity| exact Hag].
  - intros [g2 ok]. apply ospec_pointwise. intros s' mo' (E & G2). cbn [fst snd] in E, G2. rewrite <- E.
    cbv beta iota zeta.
    destruct ok; cbn [negb].
    2:{ apply ospec_ret. intros. exists g2. split; [reflexivity|]. split; [intros _; reflexivity|].
        split; [intros _; reflexivity| exact G2]. }
    change (c_mode (alpha g2)) with (g_mode g2). change (c_have (alpha g2)) with (x_have (g_x g2)).
    change (c_pos (alpha g2)) with (x_pos (g_x g2)).
    destruct (g_mode g2 =? GZ_READ); cbv beta iota;
      (apply ospec_ret; intros; eexists; split; [reflexivity|]; split; [intros _; reflexivity|];
       split; [intros _; reflexivity| exact G2]).
Qed.

Theorem ul_buffer_ok : ul_buffer dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  intros sz Hsz Y C g p s0 _ _ _ _ Hag. cbv beta. apply ospec_pointwise. intros s mo [-> Ho].
  apply pspec_ospec. unfold gzbuffer, u_buffer. gzr.
  change (not_rw g) with (c_not_rw (alpha g)). change (g_size g) with (c_size (alpha g)).
  destruct (c_not_rw (alpha g));
    [apply pspec_ret; exists g; split; [reflexivity|]; split; [reflexivity|]; split; [intros _; reflexivity| exact Hag]|].
  destruct (negb (c_size (alpha g) =? 0));
    [apply pspec_ret; exists g; split; [reflexivity|]; split; [reflexivity|]; split; [intros _; reflexivity| exact Hag]|].
  destruct (sz >=? 2 ^ 31);
    [apply pspec_ret; exists g; split; [reflexivity|]; split; [reflexivity|]; split; [intros _; reflexivity| exact Hag]|].
  apply pspec_ret. eexists. split; [reflexivity|]. split; [reflexivity|]. split; [intros _; reflexivity| exact Hag].
Qed.

Theorem ul_offset_ok : ul_offset dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  intros Y C g p s0 _ _ _ _ Hag. cbv beta. apply ospec_pointwise. intros s mo [-> Ho].
  apply pspec_ospec. eapply pspec_bind; [apply pspec_true|]. intros r _. apply pspec_ret. cbn [fst snd].
  exists g. split; [reflexivity|]. split; [exact I|]. split; [intros _; reflexivity| exact Hag].
Qed.

Theorem ul_clearerr_ok : ul_clearerr dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                           d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  intros Y C g p s0 _ _ _ _ Hag. cbv beta. apply ospec_pointwise. intros s mo [-> Ho].
  apply pspec_ospec. unfold gzclearerr, u_clearerr. gzr.
  change (not_rw g) with (c_not_rw (alpha g)).
  destruct (c_not_rw (alpha g)).
  - eapply pspec_bind with (F1 := fun f' => f' = Some g); [apply pspec_ret; reflexivity|]. intros f' ->.
    apply pspec_ret. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag].
  - cbv zeta. change (c_mode (alpha g)) with (g_mode g).
    destruct (g_mode g =? GZ_READ).
    + eapply pspec_bind with (F1 := fun f' => exists g2, f' = Some g2
                                    /\ alpha g2 = u_error Z_OK (cs_past 0 (cs_eof 0 (alpha g))) /\ g_again g2 = 0).
      * eapply pspec_bind; [apply ok_error; intros m E; discriminate E|]. intros g2 (A2 & _ & G2 & _).
        apply pspec_ret. exists g2. split; [reflexivity|]. split; [exact A2| rewrite G2; exact Hag].
      * intros f' (g2 & -> & A2 & G2). apply pspec_ret. cbn [fst snd]. exists g2. split; [reflexivity|].
        split; [exact I|]. split; [intros _; exact A2| exact G2].
    + eapply pspec_bind with (F1 := fun f' => exists g2, f' = Some g2
                                    /\ alpha g2 = u_error Z_OK (alpha g) /\ g_again g2 = 0).
      * eapply pspec_bind; [apply ok_error; intros m E; discriminate E|]. intros g2 (A2 & _ & G2 & _).
        apply pspec_ret. exists g2. split; [reflexivity|]. split; [exact A2| rewrite G2; exact Hag].
      * intros f' (g2 & -> & A2 & G2). apply pspec_ret. cbn [fst snd]. exists g2. split; [reflexivity|].
        split; [exact I|]. split; [intros _; exact A2| exact G2].
Qed.

End Read.
