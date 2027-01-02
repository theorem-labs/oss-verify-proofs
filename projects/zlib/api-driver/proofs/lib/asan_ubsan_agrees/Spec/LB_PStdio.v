(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import NodesEvs.                   
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import DecodeR2.                   
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe Malloc Stdio Driver PState Prog StepB LB_Logic.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import CTree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import CMonad CLogic.   (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require DriverC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_LB_PStdio () := KReplay.lz_vm "##;3I99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4Spec6D!sH$8diag_msg00C!sv`8LB_Logic6mspecL!tlbPState!s,&00I47Corelib4Init9Datatypes4unit!u2c!v&&6s_diag!t:=list!tZ/7Numbers7BinNums1Z00C:!tX_9LB_PStdio6!s+$L@stderr_fprintf_L!u`a5!s|$<pieces_usageK!y]q1!togB!to&cannot_open!tur2!tugA!tu&read_error!ttr3!ydr?!yd'write_LC46Stdlib5Lists4List6concat!v>g:!v>&oom!v7r4!tmg>!tm&too_big!tqr5!tqg@!tq&short_hd!yws6!}dpfg_overru!}ds7".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section StdioL.
Variable B : Z.
Variable I : assn PState.
Hypothesis I_minv : forall s mo, I s mo -> minv mo /\ m_halted mo = None.
Hypothesis I_fds : forall s mo mo', I s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> I s mo'.
Hypothesis I_live : forall s mo, I s mo -> live mo <= B.
Hypothesis I_so : forall s mo v, I s mo -> I (set_so_ps v s) mo.

Lemma I_after_node : forall s mo n rsp mo' evs,
  I s mo -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> plain_node n -> I s mo' /\ live mo' <= B.
Proof.
  (*        sp1: #2049 minv_preserved needs nsafe; the plain io nodes do not *)
  intros s mo n rsp mo' evs Ho Hst Hvm Hpl. destruct (I_minv _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved_plain n mo rsp mo' evs Hpl Hmi Hh Hst) as [Hh' Hmi'].
  assert (Ho' : I s mo') by (eapply I_fds; eauto). split; [exact Ho'| exact (I_live _ _ Ho')].
Qed.

Local Notation mspecL := (mspecL B).
Local Ltac ret_I := apply mspecL_ret; intros ? ? HH; exact HH.

Lemma upd_so_L : forall f, mspecL I (upd_so ps_so set_so_ps f) (fun _ => I).
Proof. intros f. unfold upd_so. apply mspecL_upd'. intros s mo Ho. apply I_so. exact Ho. Qed.

Lemma rd_so_L : mspecL I (rd_so ps_so) (fun _ => I).
Proof. unfold rd_so. eapply mspecL_bind; [apply mspecL_get|]. intros s0. apply mspecL_ret. intros s mo [_ H]. exact H. Qed.

Lemma stdio_write_loop_L : forall fd fuel iov, mspecL I (stdio_write_loop fuel fd iov) (fun _ => I).
Proof.
  intros fd fuel. induction fuel as [|fuel IH]; intros iov; cbn [stdio_write_loop]; [apply mspecL_munr|].
  eapply mspecL_seq.
  - apply mspecL_sys; [intros; exact Logic.I|]. intros s mo Ho rsp mo' evs Hst.
    assert (Hvm : mo' = mo) by (destruct Hst as [-> _]; reflexivity). subst mo'.
    split; [exact (I_live _ _ Ho)| intros; exact Ho].
  - intros cnt. apply mspecL_if; intros _; [ret_I| apply IH].
Qed.

Lemma stdio_write_L : forall fd buf s, mspecL I (stdio_write fd buf s) (fun _ => I).
Proof. intros fd buf s. unfold stdio_write. apply mspecL_if; intros _; [apply mspecL_munr| apply stdio_write_loop_L]. Qed.

Lemma stdout_stdio_write_L : forall s, mspecL I (stdout_stdio_write ps_so set_so_ps s) (fun _ => I).
Proof.
  intros s. unfold stdout_stdio_write. eapply mspecL_seq; [apply rd_so_L|]. intros so.
  eapply mspecL_seq; [apply stdio_write_L|]. intros _. apply upd_so_L.
Qed.

Lemma stdout_writefn_L : forall s, mspecL I (stdout_writefn ps_so set_so_ps s) (fun _ => I).
Proof.
  intros s. unfold stdout_writefn. eapply mspecL_seq; [apply rd_so_L|]. intros so.
  eapply mspecL_seq; [| intros _; apply stdout_stdio_write_L].
  apply mspecL_if; intros _; [|ret_I].
  eapply mspecL_seq; [apply upd_so_L|]. intros _.
  eapply mspecL_seq with (R := I).
  - apply mspecL_sys; [intros; exact Logic.I|]. intros st mo Ho rsp mo' evs (-> & -> & ->). split; [exact (I_live _ _ Ho)| intros; exact Ho].
  - intros [e|v]; [apply upd_so_L| apply mspecL_munr].
Qed.

Lemma stdout_towrite_L : mspecL I (stdout_towrite ps_so set_so_ps) (fun _ => I).
Proof. unfold stdout_towrite. apply upd_so_L. Qed.

Lemma stdout_fwritex_L : forall s, mspecL I (stdout_fwritex ps_so set_so_ps s) (fun _ => I).
Proof.
  intros s. unfold stdout_fwritex. eapply mspecL_seq; [apply stdout_towrite_L|]. intros _.
  eapply mspecL_seq; [apply rd_so_L|]. intros so.
  apply mspecL_if; intros _; [apply stdout_writefn_L|].
  apply mspecL_if; intros _; [|apply upd_so_L].
  eapply mspecL_seq; [apply mspecL_if; intros _; [apply stdout_writefn_L| ret_I]|]. intros _. apply upd_so_L.
Qed.

Lemma out_pieces_L : forall ps, mspecL I (out_pieces ps_so set_so_ps ps) (fun _ => I).
Proof.
  induction ps as [|p ps IH]; cbn [out_pieces]; [ret_I|]. eapply mspecL_seq; [apply stdout_fwritex_L|]. intros _. apply IH.
Qed.

Lemma stdout_vprintf_L : forall ps, mspecL I (stdout_vprintf ps_so set_so_ps ps) (fun _ => I).
Proof. intros ps. unfold stdout_vprintf. eapply mspecL_seq; [apply stdout_towrite_L|]. intros _. apply out_pieces_L. Qed.

Lemma stdout_exit_flush_L : mspecL I (stdout_exit_flush ps_so set_so_ps) (fun _ => I).
Proof. unfold stdout_exit_flush. eapply mspecL_seq; [apply rd_so_L|]. intros so. apply mspecL_if; intros _; [apply stdout_writefn_L| ret_I]. Qed.

Lemma stderr_pieces_L : forall ps buf, mspecL I (stderr_pieces (St:=PState) buf ps) (fun _ => I).
Proof.
  induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [ret_I|].
  apply mspecL_if; intros _; [|apply IH]. eapply mspecL_seq; [apply stdio_write_L|]. intros _. apply IH.
Qed.

Lemma stderr_fprintf_L : forall ps, mspecL I (stderr_fprintf (St:=PState) ps) (fun _ => I).
Proof. intros ps. unfold stderr_fprintf. eapply mspecL_seq; [apply stderr_pieces_L|]. intros buf. apply stdio_write_L. Qed.

Lemma stderr_fwrite_L : forall s, mspecL I (stderr_fwrite (St:=PState) s) (fun _ => I).
Proof. intros s. unfold stderr_fwrite. apply mspecL_if; intros _; [apply stdio_write_L| ret_I]. Qed.

(* [comment removed for export] *)
Lemma s_diag_L : forall d, mspecL I (s_diag d) (fun _ => I).
Proof. ltac2:(KReplay.run1z (kr_t_LB_PStdio ()) [] "##-Up%1p'2g0000S10Q10g001@S11g002NS12p,1Bg003\S13p,1Ig004<S14Q12f0O2Q!s<%pB0000O6f0g005HS15g005hS16O1g006FS17g007ff0O1O1Q11Q!t%%!sf&Q!sw$g0097!sH$!s~3ei205argv0pB0120f0O1Q15Q16O1Q!t%$:G!t%C;^!t%;14path!t$$1!t$5<n!t$C>D!t$9!sx,g00?TS18g00A3S19Q16g00ANO2!s~?B]!sz5!tb%Cm!s^?E@!s^78Q!tF'FP!tFAGe!sfAI5!sfAJL!w+721dn0112200071012010121!s'$0!s#&!vP$2o").
Qed.

Lemma s_emit_L : forall v, mspecL I (s_emit ps_so set_so_ps v) (fun _ => I).
Proof. intros v. unfold s_emit. apply stdout_vprintf_L. Qed.

(* [comment removed for export] *)

Lemma startup_L : mspecL I startup (fun _ => I).
Proof.
  unfold startup. eapply mspecL_seq; [|intros _; ret_I].
  apply mspecL_sys; [intros; exact Logic.I|]. intros s mo Ho rsp mo' evs Hst.
  destruct (I_minv _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  assert (Hvm : m_vmmaps mo' = m_vmmaps mo). { destruct Hmo as [[_ ->]|[_ ->]]; [reflexivity| apply m_vmmaps_with_tid]. }
  destruct (I_after_node _ _ _ _ _ _ Ho Hst Hvm Logic.I) as [Ho' LB]. split; [exact LB|]. intros; exact Ho'.
Qed.

(* [comment removed for export] *)
End StdioL.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section DriverL.
Context {ptr : Type}.
Variable B : Z.
Variable io : IOStyle PState.
Variable drv_malloc : Z -> Monad.M PState (option ptr).
Variable drv_free : ptr -> Monad.M PState unit.
Variable read_stage : Z.   (* [comment removed for export] *)
Variable alloc_init : Z -> Monad.M PState unit.
Variable run : Z -> list Z -> Monad.M PState Z.
Variable alloc_count : Monad.M PState Z.
(* [comment removed for export] *)
Variable own : list (ptr * Z) -> assn PState.
Variable own' : list (ptr * Z) -> assn PState.
Hypothesis Hoo' : forall X s mo, own X s mo -> own' X s mo.
(* [comment removed for export] *)
Variable mal_ok : list (ptr * Z) -> Z -> Prop.
Local Notation mspecL := (mspecL B).

Hypothesis Hdm : forall X n, 0 <= n ->
  mspecL (fun s mo => own X s mo /\ mal_ok X n) (drv_malloc n)
         (fun r s mo => match r with Some p => own ((p, n) :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p n, mspecL (own ((p, n) :: X)) (drv_free p) (fun _ => own X).
Hypothesis Hdf' : forall X p n, mspecL (own' ((p, n) :: X)) (drv_free p) (fun _ => own' X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hdiag : forall X d, mspecL (own X) (io_diag io d) (fun _ => own X).
Hypothesis Hexit : forall X, mspecL (own' X) (io_exit io) (fun _ => own' X).
Hypothesis Hinit : forall X bm, mspecL (own X) (alloc_init bm) (fun _ => own X).
Hypothesis Hcount : forall X, mspecL (own' X) alloc_count (fun _ => own' X).
(* [comment removed for export] *)
Hypothesis Hrun : forall b cap cfg payload, 65536 <= cap <= MAX_INPUT -> zlength payload <= MAX_INPUT ->
  mspecL (own [(b, cap)]) (run cfg payload) (fun _ => own' [(b, cap)]).
Hypothesis Hown_minv : forall X s mo, own X s mo -> minv mo /\ m_halted mo = None.
Hypothesis Hown_fds : forall X s mo mo', own X s mo ->
  m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> own X s mo'.
Hypothesis Hown_live : forall X s mo, own X s mo -> live mo <= B.
(* [comment removed for export] *)
Hypothesis OK_first : mal_ok [] 65536.
Hypothesis OK_grow : forall b k, (k <= 9)%nat -> mal_ok [(b, 65536 * 2 ^ Z.of_nat k)] (65536 * 2 ^ Z.of_nat k * 2).

Lemma own_after_nodeL : forall X s mo n rsp mo' evs,
  own X s mo -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> plain_node n -> own X s mo' /\ live mo' <= B.
Proof.
  (*        sp1: as I_after_node *)
  intros X s mo n rsp mo' evs Ho Hst Hvm Hpl. destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved_plain n mo rsp mo' evs Hpl Hmi Hh Hst) as [Hh' Hmi'].
  assert (Ho' : own X s mo') by (eapply Hown_fds; eauto). split; [exact Ho'| exact (Hown_live _ _ _ Ho')].
Qed.

(*        or2: the #2049 read-only open (NOpenR) keeps the model invariant on every step (DecodeR2) *)
Lemma own_after_openrL : forall X s mo p rsp mo' evs,
  own X s mo -> nstep (NOpenR p) mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> own X s mo' /\ live mo' <= B.
Proof.
  intros X s mo p rsp mo' evs Ho Hst Hvm. destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved_openr p mo rsp mo' evs Hmi Hh Hst) as [Hh' Hmi'].
  assert (Ho' : own X s mo') by (eapply Hown_fds; eauto). split; [exact Ho'| exact (Hown_live _ _ _ Ho')].
Qed.

(* [comment removed for export] *)
Definition rd_invL (st : rd_st) : assn PState := fun s mo =>
  own [(rd_buf st, rd_cap st)] s mo
  /\ zlength (rd_content st) <= rd_cap st
  /\ (exists k, (k <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat k)).

Lemma zlength_app_rd {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_u8s_rd : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.
Lemma pow2_le_1024_rd : forall k, (k <= 10)%nat -> 2 ^ Z.of_nat k <= 1024.
Proof. intros k Hk. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia. Qed.

Lemma read_loop_body_L : forall fd path st, 0 <= fd ->
  mspecL (rd_invL st) (read_loop_body io drv_malloc drv_free read_stage fd path st)
        (fun r s mo => match r with
                       | inl st' => rd_invL st' s mo
                       | inr RdExit => exists X', own X' s mo
                       | inr (RdDone buf content) => (exists k, (k <= 10)%nat /\ own [(buf, 65536 * 2 ^ Z.of_nat k)] s mo /\ zlength content <= 65536 * 2 ^ Z.of_nat k)
                                                     /\ zlength content <= MAX_INPUT
                       end).
Proof.
  intros fd path st Hfd. unfold read_loop_body.
  eapply mspecL_bind with
    (Q1 := fun g s mo => match g with
                         | None => exists X', own X' s mo
                         | Some st1 => rd_invL st1 s mo /\ rd_content st1 = rd_content st /\ zlength (rd_content st) < rd_cap st1
                         end).
  { apply mspecL_if_pre.
    - apply mspecL_if_pre.
      + eapply mspecL_seq; [eapply mspecL_pre; [apply Hdiag|]|].
        { intros s mo [[[Ho _] _] _]. exact Ho. }
        intros _. apply mspecL_ret. intros s mo Ho. exists [(rd_buf st, rd_cap st)]. exact Ho.
      + apply mspecL_pointwise. intros s0 mo0 [[(Ho0 & Hlen & k & Hk & Hcap) Heq] Hlt].
        apply Z.eqb_eq in Heq. apply Z.leb_gt in Hlt.
        pose proof (pow2_le_1024_rd k Hk) as Hp.
        assert (Hk9 : (k <= 9)%nat) by (unfold MAX_INPUT in Hlt; assert (k <> 10)%nat by (intros ->; cbn in Hcap; lia); lia).
        eapply mspecL_bind. { eapply mspecL_pre; [apply Hdm; lia|]. intros s mo [-> ->]. split; [exact Ho0|]. rewrite Hcap. apply OK_grow. exact Hk9. }
        intros [nb|]; cbn beta iota.
        * apply mspecL_pure. intros _. eapply mspecL_seq.
          { eapply mspecL_pre; [apply (Hdf [(nb, rd_cap st * 2)] (rd_buf st) (rd_cap st))|].
            intros s mo Ho. eapply Hperm; [apply perm_swap| exact Ho]. }
          intros _. apply mspecL_ret. intros s mo Ho. cbn. unfold rd_invL. cbn. splits; auto; try lia.
          exists (S k). split; [lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
        * eapply mspecL_seq; [apply Hdiag|]. intros _. apply mspecL_ret. intros s mo Ho. exists [(rd_buf st, rd_cap st)]. exact Ho.
    - apply mspecL_ret. intros s mo [[Ho [Hlen Hk]] Hne]. apply Z.eqb_neq in Hne. split; [|split; [reflexivity|lia]]. split; [exact Ho|]. auto. }
  intros [st1|]; cbn beta iota.
  2:{ apply mspecL_ret. intros s mo H. exact H. }
  apply mspecL_pointwise. intros s1 mo1 ((Ho & Hlen & k & Hk & Hcap) & Hct & Hlt).
  pose proof (pow2_le_1024_rd k Hk) as Hp.
  set (want0 := rd_cap st1 - zlength (rd_content st)).
  set (want := if 65536 <? want0 then 65536 else want0).
  assert (Hwant : 0 < want <= want0 /\ want <= 65536).
  { subst want want0. destruct (Z.ltb_spec 65536 (rd_cap st1 - zlength (rd_content st))); lia. }
  apply mspecL_bind with (Q1 := fun a s mo => s = s1 /\ own [(rd_buf st1, rd_cap st1)] s mo /\
                       match a with RdErr _ => True | RdData bs => zlength bs <= want end).
  { apply mspecL_sys; [intros; exact Logic.I|]. intros s mo [-> ->].
    intros rsp mo' evs Hst.
    pose proof (nstep_dec_read fd _ want mo1 rsp mo' evs ltac:(unfold MAX_INPUT, zlength in *; lia) Hst) as (_ & a & Hdec & Ha).
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
    { destruct a as [e|bs]; [destruct Ha as [-> _]; reflexivity|].
      destruct Ha as (p & off & _ & _ & _ & ->). apply m_vmmaps_with_fds. }
    destruct (own_after_nodeL _ _ _ _ _ _ _ Ho Hst Hvm Logic.I) as [Ho' LB]. split; [exact LB|].
    intros a' Ha'. rewrite Hdec in Ha'. inversion Ha'. subst a'.
    cbn beta. split; [reflexivity|]. split; [exact Ho'|].
    destruct a as [e|bs]; [exact I|]. destruct Ha as (p & off & _ & _ & -> & _).
    unfold zlength. pose proof (length_file_read_le_count (Fs.fs_ino_data (m_fs mo1) p) off want ltac:(unfold zlength, MAX_INPUT in *; lia)). lia. }
  intros [e|bs]; cbn beta iota.
  - eapply mspecL_seq. { eapply mspecL_pre; [apply Hdiag|]. intros s mo (_ & Ho' & _). exact Ho'. }
    intros _. apply mspecL_ret. intros s mo Ho'. exists [(rd_buf st1, rd_cap st1)]. exact Ho'.
  - apply mspecL_if; intros C.
    + apply mspecL_ret. intros s mo (-> & Ho' & _). split; [| rewrite Hct; unfold MAX_INPUT in *; lia].
      exists k. split; [exact Hk|]. rewrite <- Hcap. split; [exact Ho'|]. rewrite Hct. lia.
    + apply mspecL_ret. intros s mo (-> & Ho' & Hbs). apply Nat.eqb_neq in C.
      assert (1 <= zlength bs) by (unfold zlength in *; destruct bs; cbn in *; [congruence|lia]).
      unfold rd_invL. cbn. split; [exact Ho'|]. rewrite zlength_app_rd, zlength_u8s_rd, Hct. split; [lia|]. exists k. auto.
Qed.

Lemma read_all_L : forall path,
  mspecL (own []) (read_all io drv_malloc drv_free read_stage path)
        (fun r s mo => match r with
                       | RdExit => exists X', own X' s mo
                       | RdDone buf content => (exists k, (k <= 10)%nat /\ own [(buf, 65536 * 2 ^ Z.of_nat k)] s mo /\ zlength content <= 65536 * 2 ^ Z.of_nat k)
                                               /\ zlength content <= MAX_INPUT
                       end).
Proof.
  intros path. unfold read_all.
  apply mspecL_bind with (Q1 := fun r s mo => own [] s mo /\ match r with SVal fd => 0 <= fd | SErr _ => True end).
  { apply mspecL_sys; [intros; exact Logic.I|]. intros s mo Ho. intros rsp mo' evs Hst.
    destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
    pose proof (nstep_dec_openr_any _ mo rsp mo' evs Hmi Hst) as (_ & a & Hdec & Ha).   (*        or2: NOpenR *)
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo).
    { destruct a as [e|fd]; [destruct Ha as [-> _]; reflexivity|]. destruct Ha as (_ & _ & _ & ent & unpin & ->). destruct unpin; reflexivity. }
    destruct (own_after_openrL _ _ _ _ _ _ _ Ho Hst Hvm) as [Ho' LB]. split; [exact LB|].
    intros a' Ha'. rewrite Hdec in Ha'. inversion Ha'. subst a'. cbn beta.
    split; [exact Ho'|]. destruct a as [e|fd]; [exact I|]. lia. }
  intros [e|fd]; cbn beta iota.
  - apply mspecL_pure. intros _. eapply mspecL_seq; [apply Hdiag|]. intros _. apply mspecL_ret. intros s mo Ho. exists []. exact Ho.
  - apply mspecL_pure. intros Hfd. eapply mspecL_bind; [eapply mspecL_pre; [apply Hdm; lia| intros s mo Ho; split; [exact Ho| exact OK_first]]|]. intros [buf|]; cbn beta iota.
    2:{ eapply mspecL_seq; [apply Hdiag|]. intros _. apply mspecL_ret. intros s mo Ho. exists []. exact Ho. }
    apply mspecL_pure. intros _.
    eapply mspecL_bind.
    + eapply mspecL_pre.
      * apply (mspecL_loop B (read_loop_body io drv_malloc drv_free read_stage fd path) rd_invL
                 (fun r s mo => match r with RdExit => exists X', own X' s mo
                                | RdDone buf content => (exists k, (k <= 10)%nat /\ own [(buf, 65536 * 2 ^ Z.of_nat k)] s mo /\ zlength content <= 65536 * 2 ^ Z.of_nat k)
                                                        /\ zlength content <= MAX_INPUT end)).
        intros st. eapply mspecL_post; [apply read_loop_body_L; exact Hfd|].
        intros [st'|[|b c]] s mo H; exact H.
      * intros s mo Ho. unfold rd_invL. cbn. split; [exact Ho|]. split; [unfold zlength; cbn; lia|]. exists 0%nat. split; [lia|reflexivity].
    + intros [|buf' content]; cbn beta iota; [apply mspecL_ret; intros s mo H; exact H|].
      apply mspecL_pointwise. intros s1 mo1 [(k & Hk & Ho1 & Hck) Hlen].
      eapply mspecL_bind with (Q1 := fun _ s mo => own [(buf', 65536 * 2 ^ Z.of_nat k)] s mo).
      * apply mspecL_sys; [intros; exact Logic.I|]. intros s mo [-> ->]. intros rsp mo' evs Hst.
        pose proof (nstep_dec_close fd mo1 rsp mo' evs Hst) as (_ & a & Hdec & Ha).
        assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
        { destruct a as [e|v]; [destruct Ha as (_ & -> & _); reflexivity|]. destruct Ha as (_ & _ & ->). apply m_vmmaps_with_fds. }
        destruct (own_after_nodeL _ _ _ _ _ _ _ Ho1 Hst Hvm Logic.I) as [Ho' LB]. split; [exact LB|]. intros; exact Ho'.
      * intros _. apply mspecL_ret. intros s mo Ho. split; [| exact Hlen]. exists k. auto.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
Variable runc : Z -> list Z -> MC PState Z.
Hypothesis Hrunc : forall b cap cfg payload, 65536 <= cap <= MAX_INPUT -> (cap = 65536 \/ MMAP_THRESHOLD <= cap) -> zlength payload <= MAX_INPUT ->
  cspecL B (own [(b, cap)]) (runc cfg payload) (fun _ s mo => exists LK, own' ((b, cap) :: LK) s mo).   (* [comment removed for export] *)

Lemma main_modelC_L : forall argv,
  cspecL B (own []) (DriverC.main_model io drv_malloc drv_free read_stage alloc_init runc alloc_count argv)
         (fun _ s mo => exists X', own' X' s mo).
Proof.
  intros argv. unfold DriverC.main_model.
  apply cspecL_if; intros _.
  { apply cspecL_lift. eapply mspecL_seq; [apply Hdiag|]. intros _. apply mspecL_ret. intros s mo Ho. exists []; apply Hoo'; exact Ho. }
  eapply cspecL_bind; [apply cspecL_lift; apply read_all_L|].
  intros [|buf content]; cbn beta iota; [apply cspecL_ret; intros s mo [X' H]; exists X'; apply Hoo'; exact H|].
  apply cspecL_pure. intros Hlen. apply cspecL_exI. intros k. apply cspecL_pure_l. intros Hk.
  apply (cspecL_pre B _ (fun s mo => own [(buf, 65536 * 2 ^ Z.of_nat k)] s mo /\ zlength content <= 65536 * 2 ^ Z.of_nat k)); [| intros s mo H; exact H].
  apply cspecL_pointwise. intros s0 mo0 [Ho0 Hck]. apply (cspecL_pre B _ (own [(buf, 65536 * 2 ^ Z.of_nat k)])); [| intros s mo [-> ->]; exact Ho0].
  pose proof (pow2_le_1024_rd k Hk) as Hp.
  apply cspecL_if; intros _.
  { apply cspecL_lift. eapply mspecL_seq; [apply Hdiag|]. intros _. eapply mspecL_seq; [apply Hdf|]. intros _. apply mspecL_ret. intros s mo Ho; exists []; apply Hoo'; exact Ho. }
  apply cspecL_if; intros _.
  { apply cspecL_lift. eapply mspecL_seq; [apply Hdiag|]. intros _. eapply mspecL_seq; [apply Hdf|]. intros _. apply mspecL_ret. intros s mo Ho; exists []; apply Hoo'; exact Ho. }
  eapply cspecL_seq; [apply cspecL_lift; apply Hinit|]. intros _.
  assert (Hcap : 65536 <= 65536 * 2 ^ Z.of_nat k <= MAX_INPUT) by (pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)); unfold MAX_INPUT; lia).
  assert (Hshape : 65536 * 2 ^ Z.of_nat k = 65536 \/ MMAP_THRESHOLD <= 65536 * 2 ^ Z.of_nat k).
  { destruct k as [|k']; [left; reflexivity| right]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k') ltac:(lia) ltac:(lia)). unfold MMAP_THRESHOLD. lia. }
  eapply cspecL_bind; [apply Hrunc; [exact Hcap| exact Hshape| etransitivity; [| exact Hlen]; unfold zlength; rewrite length_skipn; lia]|]. intros status.
  apply cspecL_exI. intros LK.
  eapply cspecL_seq with (R := own' ((buf, 65536 * 2 ^ Z.of_nat k) :: LK)).
  { apply cspecL_lift. destruct (Z.testbit _ 15); [|apply mspecL_ret; intros s mo H; exact H].
    eapply mspecL_seq; [apply Hcount|]. intros n. apply mspecL_ret. intros s mo H; exact H. }
  intros status'. eapply cspecL_seq; [apply cspecL_lift; apply Hdf'|]. intros _. apply cspecL_ret. intros s mo Ho. exists LK. exact Ho.
Qed.

Lemma exit_model_L' : forall code,
  mspecL (fun s mo => exists X, own' X s mo) (exit_model io code) (fun _ _ _ => False).
Proof.
  intros code. unfold exit_model. eapply mspecL_seq with (R := fun s mo => exists X, own' X s mo).
  - apply mspecL_exI. intros X. eapply mspecL_post; [apply Hexit|]. intros a s mo Ho. exists X. exact Ho.
  - intros _. apply mspecL_sys; [intros; exact Logic.I|]. intros s mo _ rsp mo' evs Hst. destruct (nstep_exit_none _ _ _ _ _ Hst).
Qed.
End DriverL.
