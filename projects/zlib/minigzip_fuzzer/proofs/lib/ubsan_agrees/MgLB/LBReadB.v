(** * GzLB.LBReadB — the driver's read_all at the live budget, with the input's bytes (NOENOMEM_TREE_A step 3,
    item 5; port-small, 2026-10-21)

    Submission 5's Spec/LB_PDriver [read_loop_body_L] / [read_all_L], with one more fact carried: the content read so
    far is bytes ([Forall byte8]; each read appends [u8s_of_bytes bs]).  gzio's harness needs it: case 16's gzbuffer
    size is an input byte or'ed with 1, so at most 255 ([GzLB/LBHarness]).  Same hypotheses as LB_PDriver's section. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Driver Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_PDriver LBLogicS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition byte8 (b : Z) : Prop := 0 <= b < 256.

Lemma u8s_bytes : forall bs, Forall byte8 (u8s_of_bytes bs).
Proof.
  intros bs. unfold u8s_of_bytes. apply Forall_forall. intros b Hb. apply in_map_iff in Hb as (x & <- & _).
  pose proof (bv_unsigned_in_range 8 x) as H. unfold bv_modulus in H. cbn in H. unfold byte8. lia.
Qed.

Lemma byte8_skipn : forall n l, Forall byte8 l -> Forall byte8 (skipn n l).
Proof.
  induction n as [|n IH]; intros l H; [exact H|]. destruct l as [|a l]; [constructor|].
  inversion H as [|? ? _ Hl]; subst. cbn [skipn]. exact (IH l Hl).
Qed.

Section DriverLB.
Context {St ptr : Type}.
Variable B : Z.
Variable io : IOStyle St.
Variable drv_malloc : Z -> Monad.M St (option ptr).
Variable drv_free : ptr -> Monad.M St unit.
Variable rstage : Z.
Variable own : list (ptr * Z) -> assn St.
Variable mal_ok : list (ptr * Z) -> Z -> Prop.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspecL B (fun s mo => own X s mo /\ mal_ok X n) (drv_malloc n)
         (fun r s mo => match r with Some p => own ((p, n) :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p n, mspecL B (own ((p, n) :: X)) (drv_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hdiag : forall X d, mspecL B (own X) (io_diag io d) (fun _ => own X).
Hypothesis Hown_minv : forall X s mo, own X s mo -> minv mo /\ m_halted mo = None.
Hypothesis Hown_fds : forall X s mo mo', own X s mo ->
  m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> m_kernel mo' = m_kernel mo -> own X s mo'. (* mgz-w r14: + kernel (c0dd; MgLB/LB_PDriver's Hown_fds, package 48 rc30) *)
Hypothesis Hown_live : forall X s mo, own X s mo -> live mo <= B.
Hypothesis OK_first : mal_ok [] 65536.
Hypothesis OK_grow : forall b k, (k <= 9)%nat -> mal_ok [(b, 65536 * 2 ^ Z.of_nat k)] (65536 * 2 ^ Z.of_nat k * 2).

Local Notation own_after := (own_after_nodeL B own Hown_minv Hown_fds Hown_live).

Definition rd_invLB (st : rd_st) : assn St := fun s mo =>
  own [(rd_buf st, rd_cap st)] s mo
  /\ zlength (rd_content st) <= rd_cap st
  /\ (exists k, (k <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat k))
  /\ Forall byte8 (rd_content st).

Lemma read_loop_body_LB : forall fd path st,
  zlength path < 2^32 -> 0 <= fd ->
  mspecL B (rd_invLB st) (read_loop_body io drv_malloc drv_free rstage fd path st)
        (fun r s mo => match r with
                       | inl st' => rd_invLB st' s mo
                       | inr RdExit => exists X', own X' s mo
                       | inr (RdDone buf content) => (exists k, (k <= 10)%nat /\ own [(buf, 65536 * 2 ^ Z.of_nat k)] s mo
                                                                /\ zlength content <= 65536 * 2 ^ Z.of_nat k)
                                                     /\ zlength content <= MAX_INPUT /\ Forall byte8 content
                       end).
Proof.
  intros fd path st Hpath Hfd. unfold read_loop_body.
  eapply mspecL_bind with
    (Q1 := fun g s mo => match g with
                         | None => exists X', own X' s mo
                         | Some st1 => rd_invLB st1 s mo /\ rd_content st1 = rd_content st
                                       /\ zlength (rd_content st) < rd_cap st1
                         end).
  { apply mspecL_if_pre.
    - apply mspecL_if_pre.
      + eapply mspecL_seq; [eapply mspecL_pre; [apply Hdiag|]|].
        { intros s mo [[[Ho _] _] _]. exact Ho. }
        intros _. apply mspecL_ret. intros s mo Ho. exists [(rd_buf st, rd_cap st)]. exact Ho.
      + apply mspecL_pointwise. intros s0 mo0 [[(Ho0 & Hlen & (k & Hk & Hcap) & Hby) Heq] Hlt].
        apply Z.eqb_eq in Heq. apply Z.leb_gt in Hlt.
        pose proof (pow2_le_1024 k Hk) as Hp.
        assert (Hk9 : (k <= 9)%nat) by (unfold MAX_INPUT in Hlt; assert (k <> 10)%nat by (intros ->; cbn in Hcap; lia); lia).
        eapply mspecL_bind.
        { eapply mspecL_pre; [apply Hdm; lia|]. intros s mo [-> ->]. split; [exact Ho0|]. rewrite Hcap.
          apply OK_grow. exact Hk9. }
        intros [nb|]; cbn beta iota.
        * apply mspecL_pure. intros _. eapply mspecL_seq.
          { eapply mspecL_pre; [apply (Hdf [(nb, rd_cap st * 2)] (rd_buf st) (rd_cap st))|].
            intros s mo Ho. eapply Hperm; [apply perm_swap| exact Ho]. }
          intros _. apply mspecL_ret. intros s mo Ho. cbn. unfold rd_invLB. cbn. splits; auto; try lia.
          exists (S k). split; [lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
        * eapply mspecL_seq; [apply Hdiag|]. intros _. apply mspecL_ret. intros s mo Ho.
          exists [(rd_buf st, rd_cap st)]. exact Ho.
    - apply mspecL_ret. intros s mo [[Ho [Hlen [Hk Hby]]] Hne]. apply Z.eqb_neq in Hne.
      split; [|split; [reflexivity|lia]]. split; [exact Ho|]. auto. }
  intros [st1|]; cbn beta iota.
  2:{ apply mspecL_ret. intros s mo H. exact H. }
  eapply mspecL_bind; [apply mspecL_get|]. intros sg. cbn beta iota.
  apply mspecL_pointwise. intros s1 mo1 [Hsg ((Ho & Hlen & (k & Hk & Hcap) & Hby) & Hct & Hlt)]. subst sg.
  pose proof (pow2_le_1024 k Hk) as Hp.
  apply mspecL_bind with (Q1 := fun a s mo => s = s1 /\ own [(rd_buf st1, rd_cap st1)] s mo /\
                       match a with RdErr _ => True | RdData bs => zlength bs <= rd_cap st1 - zlength (rd_content st) end).
  { apply mspecL_sys; [intros; exact Logic.I|]. intros s mo [-> ->].
    intros rsp mo' evs Hst.
    (* #2049 devices: the fd may be a file, /dev/null or /dev/urandom ([Decode.nstep_dec_read_dev]) *)
    pose proof (nstep_dec_read_dev fd _ (Z.min (rd_cap st1 - zlength (rd_content st)) 65536) mo1 rsp mo' evs
                  (proj1 (Hown_minv _ _ _ Ho)) ltac:(unfold MAX_INPUT, zlength in *; lia) Hst) as (_ & a & Hdec & Ha).
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
    { destruct a as [e|bs]; [rewrite Ha; reflexivity|].
      destruct Ha as (_ & [(p & off & _ & _ & ->) | [(wr & _ & _ & ->) | (wr & kk & _ & _ & ->)]]); reflexivity. }
    destruct (own_after _ _ _ _ _ _ _ Ho Hst I Hvm) as [Ho' LB]. split; [exact LB|].
    intros a' Ha'. rewrite Hdec in Ha'. inversion Ha'. subst a'.
    cbn beta. split; [reflexivity|]. split; [exact Ho'|].
    destruct a as [e|bs]; [exact I|]. destruct Ha as (Hl & _).
    unfold zlength in *. lia. }
  intros [e|bs]; cbn beta iota.
  - eapply mspecL_seq. { eapply mspecL_pre; [apply Hdiag|]. intros s mo (_ & Ho' & _). exact Ho'. }
    intros _. apply mspecL_ret. intros s mo Ho'. exists [(rd_buf st1, rd_cap st1)]. exact Ho'.
  - apply mspecL_if; intros C.
    + apply mspecL_ret. intros s mo (-> & Ho' & _). split; [| rewrite Hct; unfold MAX_INPUT in *; split; [lia| rewrite <- Hct; exact Hby]].
      exists k. split; [exact Hk|]. rewrite <- Hcap. split; [exact Ho'|]. rewrite Hct. lia.
    + apply mspecL_ret. intros s mo (-> & Ho' & Hbs). apply Nat.eqb_neq in C.
      assert (1 <= zlength bs) by (unfold zlength in *; destruct bs; cbn in *; [congruence|lia]).
      unfold rd_invLB. cbn. split; [exact Ho'|]. rewrite zlength_app, zlength_u8s, Hct. split; [lia|].
      split; [exists k; auto|]. apply Forall_app. split; [rewrite <- Hct; exact Hby| apply u8s_bytes].
Qed.

Lemma read_all_LB : forall path, zlength path < 2^32 -> path_okZ path ->
  (*          h1: an [mspecLS] spec: the open's [nsafe] is the program's own ([LBLogicS.mspecLS_sys]), so
     no premise names it; the launch clauses are used where the program's safety is proved *)
  mspecLS B (own []) (read_all io drv_malloc drv_free rstage path)
        (fun r s mo => match r with
                       | RdExit => exists X', own X' s mo
                       | RdDone buf content => (exists k, (k <= 10)%nat /\ own [(buf, 65536 * 2 ^ Z.of_nat k)] s mo
                                                          /\ zlength content <= 65536 * 2 ^ Z.of_nat k)
                                               /\ zlength content <= MAX_INPUT /\ Forall byte8 content
                       end).
Proof.
  intros path Hpath Hpok. unfold read_all.
  apply mspecLS_bind with (Q1 := fun r s mo => own [] s mo /\ match r with SVal fd => 0 <= fd | SErr _ => True end).
  { apply mspecLS_sys; [intros; exact Logic.I|]. intros s mo Ho Hsafe. intros rsp mo' evs Hst.
    destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
    pose proof (nstep_dec_open_dev _ mo rsp mo' evs Hmi (nsafe_open_modeled _ _ Hsafe) Hst) as (_ & a & Hdec & Ha).
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo).
    { destruct a as [e|fd]; [destruct Ha as [-> _]; reflexivity|]. destruct Ha as (_ & _ & _ & ent & _ & ->).
      destruct (dev_ent ent); reflexivity. }
    destruct (own_after _ _ _ _ _ _ _ Ho Hst Hsafe Hvm) as [Ho' LB]. split; [exact LB|].
    intros a' Ha'. rewrite Hdec in Ha'. inversion Ha'. subst a'. cbn beta.
    split; [exact Ho'|]. destruct a as [e|fd]; [exact I|]. lia. }
  intros [e|fd]; cbn beta iota; apply mspecL_LS.
  - apply mspecL_pure. intros _. eapply mspecL_seq; [apply Hdiag|]. intros _. apply mspecL_ret. intros s mo Ho.
    exists []. exact Ho.
  - apply mspecL_pure. intros Hfd.
    eapply mspecL_bind; [eapply mspecL_pre; [apply Hdm; lia| intros s mo Ho; split; [exact Ho| exact OK_first]]|].
    intros [buf|]; cbn beta iota.
    2:{ eapply mspecL_seq; [apply Hdiag|]. intros _. apply mspecL_ret. intros s mo Ho. exists []. exact Ho. }
    apply mspecL_pure. intros _.
    eapply mspecL_bind.
    + eapply mspecL_pre.
      * apply (mspecL_loop B (read_loop_body io drv_malloc drv_free rstage fd path) rd_invLB
                 (fun r s mo => match r with RdExit => exists X', own X' s mo
                                | RdDone buf content => (exists k, (k <= 10)%nat /\ own [(buf, 65536 * 2 ^ Z.of_nat k)] s mo
                                                                   /\ zlength content <= 65536 * 2 ^ Z.of_nat k)
                                                        /\ zlength content <= MAX_INPUT /\ Forall byte8 content end)).
        intros st. eapply mspecL_post; [apply read_loop_body_LB; [exact Hpath| exact Hfd]|].
        intros [st'|[|b c]] s mo H; exact H.
      * intros s mo Ho. unfold rd_invLB. cbn. split; [exact Ho|]. split; [unfold zlength; cbn; lia|].
        split; [exists 0%nat; split; [lia|reflexivity]| constructor].
    + intros [|buf' content]; cbn beta iota; [apply mspecL_ret; intros s mo H; exact H|].
      apply mspecL_pointwise. intros s1 mo1 [(k & Hk & Ho1 & Hck) [Hlen Hby]].
      eapply mspecL_bind with (Q1 := fun _ s mo => own [(buf', 65536 * 2 ^ Z.of_nat k)] s mo).
      * apply mspecL_sys; [intros; exact Logic.I|]. intros s mo [-> ->]. intros rsp mo' evs Hst.
        pose proof (nstep_dec_close fd mo1 rsp mo' evs Hst) as (_ & a & Hdec & Ha).
        assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
        { destruct a as [e|v]; [destruct Ha as (_ & -> & _); reflexivity|]. destruct Ha as (_ & _ & ->). reflexivity. }
        destruct (own_after _ _ _ _ _ _ _ Ho1 Hst I Hvm) as [Ho' LB]. split; [exact LB|]. intros; exact Ho'.
      * intros _. apply mspecL_ret. intros s mo Ho. split; [| split; [exact Hlen| exact Hby]]. exists k. auto.
Qed.

End DriverLB.
