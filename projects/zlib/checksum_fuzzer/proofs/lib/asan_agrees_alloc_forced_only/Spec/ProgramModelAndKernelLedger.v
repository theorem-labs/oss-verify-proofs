(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); a duplicate tactic deleted (one copy is kept in asan_agrees_alloc_forced_only/Spec/KStep.v). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 5 section lemmas; a duplicate tactic
   deleted (one copy is kept in asan_agrees_alloc_forced_only/Spec/KStep.v); it now imports
   asan_agrees_alloc_forced_only/Spec/KStep.v, which holds the kept copy; removed 35 unused lemmas, the unused
   definition rd_inv, and the section variables and hypotheses that only they used; Spec/TargetSafe left out of the
   Require lines (Spec/TargetSafe.v is deleted). *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; 1 comment is reworded in the module ModelInv; a new comment says what the modules hold; the proofs
   are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/KEvP.v,
   sha256 86953e7c54b40e5c0203c6b692b83f2312f587031a25e295562dc11fa4e89afd;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelInv.v,
   sha256 77670f4a3ea4dbf76a2a9f8605596a21e305e8830dc76856afdff1427f3a681a. *)
(* 2 modules, each named after the file that it was; other files name them ProgramModelAndKernelLedger.<module>. What
   they hold:
   - what stays true in the program model's runs: ModelInv;
   - the kernel's memory answers and the ledger that the proofs keep of them: KEvP. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad MSafe MSafeP
  MPaths STree Malloc KInv KStep PState KLink KEv StepB MI_NN Stdio ProgramModel Driver Prog.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module KEvP.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe MSafeP MPaths
  STree Malloc KInv KStep PState KLink KEv StepB MI_NN.
Import ProgDeps.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma tpath_msys_mret {A B} : forall n (dec : resp -> option A) (g : A -> B) (s s' : PState) mo tr (b : B) mo',
  tpath nstepP (mbind (msys n dec) (fun a => mret (g a)) s) mo tr (Ok (b, s')) mo' ->
  exists rsp a, nstepP n mo rsp mo' tr /\ dec rsp = Some a /\ b = g a /\ s' = s.
Proof.
  intros n dec g s s' mo tr b mo' Hp.
  apply tpath_mbind_ok in Hp as (tr1 & a & s1 & mo1 & tr2 & H1 & H2 & ->).
  apply tpath_msys_ok in H1 as (rsp & Hst & Hd & ->).
  apply (tpath_mret (st:=nstepP)) in H2 as (E & -> & ->). injection E as -> ->.
  exists rsp, a. rewrite app_nil_r. auto.
Qed.

Lemma is_err_false_of_ceiling : forall x len atop, 0 < len -> atop < 2^63 -> x + mmap_len len <= atop -> is_err x = false.
Proof.
  intros x len atop Hlen Hat Hc. pose proof (mmap_len_ge len Hlen).
  unfold is_err, TWO64. apply Z.ltb_ge. lia.
Qed.

Lemma ev_step_okz : forall L e s mo tr z s' mo' atop, atop < 2^63 ->
  event_pre L e -> tpath nstepP (ev_step atop e s) mo tr (Ok (z, s')) mo' -> okz e z.
Proof.
  intros L e s mo tr z s' mo' atop Hat Hpre Hp. destruct e as [req|addr len prot flags|addr len|addr len prot|? ? ?|?]; cbn [okz]; try exact I.
  -
    unfold ev_step in Hp. change MAP_FIXED_Z with MAP_FIXED in Hp.
    destruct (Z.land flags MAP_FIXED =? 0) eqn:EF; [| left; reflexivity]. right. cbn [negb] in Hp.
    cbn [event_pre] in Hpre. destruct Hpre as [(Hq & -> & -> & Hprot & Hlen)|(cur & _ & _ & _ & _ & ->)].
    2:{ exfalso. revert EF. cbv. discriminate. }
    destruct (prot =? 0).
    + apply tpath_msys_mret in Hp as (rsp & a & [Hst HnP] & Hd & -> & ->).
      specialize (HnP I). apply dec_mmap_none_Some in Hd as (ci & Hd).
      destruct a as [e|x].
      * destruct Hd as [-> He]. exfalso. cbn [eff_ret efferr_ci eff0_ci] in HnP. rewrite errno_of_errno_ret in HnP by lia. discriminate.
      * destruct Hd as [_ Hok]. apply mmap_addr_ok_true in Hok as [(_ & _ & Hc) _]. eapply is_err_false_of_ceiling; [| exact Hat| exact Hc]. lia.
    + apply tpath_msys_mret in Hp as (rsp & a & [Hst HnP] & Hd & -> & ->).
      specialize (HnP I). apply dec_mmap_Some in Hd as (ci & Hd).
      destruct a as [e|x].
      * destruct Hd as [-> He]. exfalso. cbn [eff_ret efferr_ci eff0_ci] in HnP. rewrite errno_of_errno_ret in HnP by lia. discriminate.
      * destruct Hd as [_ Hok]. apply mmap_addr_ok_true in Hok as [(_ & _ & Hc) _]. eapply is_err_false_of_ceiling; [| exact Hat| exact Hc]. lia.
  -
    unfold ev_step in Hp. apply tpath_msys_mret in Hp as (rsp & a & [Hst HnP] & Hd & -> & ->).
    specialize (HnP I). unfold dec_mprotect_rw in Hd.
    destruct (dec_mprotect addr len rsp) as [[e|[|]]|] eqn:Hd0; try discriminate.
    + exfalso. apply dec_mprotect_Some in Hd0 as (ci & -> & He). cbn [eff_ret efferr_ci eff0_ci] in HnP.
      rewrite errno_of_errno_ret in HnP by lia. discriminate.
    + injection Hd as <-. reflexivity.
  -
    unfold ev_step in Hp. apply (tpath_munr (st:=nstepP)) in Hp as (E & _). discriminate.
Qed.

Lemma ev_step_specP : forall L e (G : PState -> Model -> Prop) s0,
  frame_ok G -> event_pre L e ->
  mspecP (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo) (ev_step (ld_atop L) e)
         (fun z s mo => ev_step_post L e G s0 z s mo /\ okz e z).
Proof.
  intros L e G s0 HG Hpre.
  eapply mspecP_post.
  - eapply (mspecP_paths _ _ _ (fun z _ => okz e z)).
    + apply mspec_mspecP. apply ev_step_spec; assumption.
    + intros s mo tr z s' mo' (_ & HK & _) Hp. eapply ev_step_okz; [exact (proj2 (KL_atop_lt _ _ _ HK))| exact Hpre| exact Hp].
  - intros z s mo [H1 H2]. split; assumption.
Qed.


Lemma membed_specP {R} : forall (t : stree ev Z R) (Post : mled -> R -> Prop) (P : R -> Prop) (G : PState -> Model -> Prop) L s0,
  frame_ok G -> ctree_ok L t Post -> nn P t ->
  mspecP (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo) (membed (ld_atop L) t)
         (fun r s mo => (exists L', cpath L t L' r /\ Post L' r /\ KL L' (ps_brk s) mo /\ G s mo
                        /\ ps_m s = ps_m s0 /\ ps_fa s = ps_fa s0 /\ ps_so s = ps_so s0) /\ P r).
Proof.
  intros t. induction t as [r|e k IH]; intros Post P G L s0 HG Hok Hnn.
  - cbn [membed]. apply mspecP_ret. intros s mo (-> & HK & HGs). split; [| exact Hnn]. exists L.
    split; [constructor|]. cbn in Hok. splits; auto.
  - cbn [membed]. cbn in Hok. destruct Hok as [Hpre Hk]. cbn [nn] in Hnn.
    eapply mspecP_bind; [apply (ev_step_specP L e G s0 HG Hpre)|].
    intros z. unfold ev_step_post. apply mspecP_pointwise. intros s1 mo1 ((Hans & HK1 & HG1 & Hm & Hfa & Hso) & Hz).
    rewrite <- (event_post_atop L e z).
    eapply mspecP_conseq; [apply (IH z Post P G (event_post L e z) s1 HG (Hk z Hans) (Hnn z Hz))| |].
    + intros s mo [-> ->]. auto.
    + intros r s mo [(L' & Hp & HP & HK & HG' & Hm' & Hfa' & Hso') HPr]. split; [| exact HPr]. exists L'. split; [econstructor; eauto|].
      splits; auto; congruence.
Qed.


Theorem raw_malloc_specP : forall X G n, frame_ok G -> 0 <= n -> size_overflows n = false ->
  mspecP (OWN X G) (raw_malloc n)
         (fun r s mo => match r with
                        | Some p => OWN (p :: X) G s mo /\ n < 2^63
                        | None => False
                        end).
Proof.
  intros X G n HG Hn Hov. unfold raw_malloc.
  eapply mspecP_bind; [apply mspecP_get|]. intros s0.
  apply mspecP_pointwise. intros s1 mo1 [-> [(L & Hc & HK & Hi) [Hnd HGs]]].
  eapply mspecP_bind.
  { rewrite (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.creach_atop _ _ Hc).
    eapply mspecP_pre; [apply (membed_specP (cmalloc (ps_m s1) n) _ _ G L s1 HG
      (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.cmalloc_contract_proof _ _ _ Hc Hn) (cmalloc_nn (ps_m s1) n
      Hov))|].
    intros s mo [-> ->]. auto. }
  intros [st' p]. cbn beta iota.
  apply mspecP_pointwise. intros s2 mo2 [(L' & Hp & HPost & HK' & HG' & Hm & Hfa & Hso) HNN]. cbn [snd] in HPost, HNN.
  eapply mspecP_seq with (R := fun s mo => s = set_m st' s2 /\ mo = mo2).
  { apply mspecP_upd'. intros s mo [-> ->]. auto. }
  intros _. apply mspecP_ret. intros s mo [-> ->].
  destruct p as [c|]; [| exfalso; apply HNN; reflexivity].
  pose proof (cpath_live _ _ _ _ Hp) as Hlive.
  assert (Hcr : creach st' (set_live (c :: ld_live L') L')).
  { exact (creach_malloc _ _ _ _ _ (Some c) Hc Hn Hp). }
  assert (HG2 : G (set_m st' s2) mo2). { apply (HG s2 _ mo2 _); [reflexivity|reflexivity|apply vm_only_refl| exact HG']. }
  split.
  - split; [|split; [|exact HG2]].
    + exists (set_live (c :: ld_live L') L'). split; [exact Hcr|]. split; [apply KL_set_live; exact HK'|].
      cbn. intros x [<-|Hx]; [left; reflexivity| right]. rewrite Hlive. apply Hi. exact Hx.
    + cbn. constructor; [|exact Hnd]. intros Hin. apply HPost. rewrite Hlive. apply Hi. exact Hin.
  - unfold size_overflows in Hov. apply Z.leb_gt in Hov. lia.
Qed.

Theorem raw_free_specP : forall X G p, frame_ok G ->
  mspecP (OWN (p :: X) G) (raw_free p) (fun _ => OWN X G).
Proof. intros X G p HG. apply mspec_mspecP. apply raw_free_spec. exact HG. Qed.

Theorem raw_malloc_specP_weak : forall X G n, frame_ok G -> 0 <= n ->
  mspecP (OWN X G) (raw_malloc n)
         (fun r s mo => match r with
                        | Some p => OWN (p :: X) G s mo /\ n < 2^63
                        | None => OWN X G s mo
                        end).
Proof. intros X G n HG Hn. apply mspec_mspecP. apply raw_malloc_spec; assumption. Qed.
End KEvP.

Module ModelInv.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation Stdlib.Strings.String.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import KStep.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Image.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe MSafeP STree
  Malloc Stdio PState ProgramModel.Harness ProgramModel.Adapter Driver Prog KInv KLink KEv KEvP.
Import ProgDeps.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section DriverSpec.
Context {St ptr : Type}.

Definition ARG_MAX_LEN : Z := 131071.
Definition diag_ok (d : diag_msg) : Prop :=
  match d with
  | DUsage a | DCannotOpen a | DReadError a => zlength a <= ARG_MAX_LEN
  | _ => True
  end.

Definition rd_meas (st : @rd_st ptr) : nat := Z.to_nat (MAX_INPUT + 1 - zlength (rd_content st)).

Lemma zlength_app {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof using . ltac2:(PinC.pin_clear []). unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_u8s : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.

Lemma pow2_le_1024 : forall k, (k <= 10)%nat -> 2 ^ Z.of_nat k <= 1024.
Proof using . ltac2:(PinC.pin_clear []).
  intros k Hk. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia.
Qed.

Lemma m_vmmaps_with_fds : forall f mo, m_vmmaps (with_fds f mo) = m_vmmaps mo.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma zlength_skipn_le : forall {A} n (l : list A), zlength (skipn n l) <= zlength l.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold zlength. rewrite length_skipn. lia. Qed.

End DriverSpec.


Definition so_ok (so : stdout_st) : Prop := zlength (so_buf so) <= STDOUT_BUFSIZ.
Definition Gso : PState -> Model -> Prop := fun s _ => so_ok (ps_so s).

Lemma frame_ok_Gso : frame_ok Gso.
Proof. intros s s' mo mo' _ Hso _ H. unfold Gso in *. rewrite Hso. exact H. Qed.

Definition GI (X : list bptr) : assn PState := OWN X Gso.

Lemma KL_fds : forall L pbrk mo mo',
  KL L pbrk mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> KL L pbrk mo'.
Proof.
  intros L pbrk mo mo' K Hvm Hmi Hh. destruct K. constructor; try (rewrite Hvm); auto.
Qed.

Lemma GI_minv : forall X s mo, GI X s mo -> minv mo /\ m_halted mo = None.
Proof. intros X s mo [(L & _ & K & _) _]. split; [exact (kl_minv _ _ _ K)| exact (kl_halt _ _ _ K)]. Qed.

Lemma GI_fds : forall X s mo mo', GI X s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> GI X s mo'.
Proof.
  intros X s mo mo' [(L & Hc & K & Hi) [Hnd HG]] Hvm Hmi Hh. split; [|split; [exact Hnd| exact HG]].
  exists L. split; [exact Hc|]. split; [eapply KL_fds; eauto| exact Hi].
Qed.

Lemma GI_perm : forall X Y s mo, Permutation X Y -> GI X s mo -> GI Y s mo.
Proof. intros. eapply OWN_perm; eauto. Qed.

Lemma GI_set_so : forall X s mo v, GI X s mo -> so_ok v -> GI X (set_so_ps v s) mo.
Proof. intros X s mo v H Hv. eapply OWN_other; [exact H|reflexivity|reflexivity| exact Hv]. Qed.


Lemma length_to_bytes : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Lemma length_concat_to_bytes : forall iov, length (concat (map to_bytes iov)) = length (concat iov).
Proof. induction iov as [|a iov IH]; cbn; [reflexivity|]. rewrite !length_app, length_to_bytes, IH. reflexivity. Qed.

Lemma iov_total_eq : forall iov, iov_total iov = Z.of_nat (length (concat iov)).
Proof. intros. reflexivity. Qed.

Lemma iov_advance_shrinks : forall iov cnt, 1 <= cnt -> (0 < length (concat iov))%nat ->
  (length (concat (iov_advance iov cnt)) < length (concat iov))%nat.
Proof.
  intros iov cnt Hc Hpos. assert (1 <= Z.to_nat cnt)%nat by lia.
  destruct iov as [|a [|b rest]]; cbn in *.
  - lia.
  - rewrite !app_nil_r in *. rewrite length_skipn. lia.
  - rewrite !length_app in Hpos. destruct (Z.ltb_spec (zlength a) cnt); cbn; rewrite ?app_nil_r, ?length_app, ?length_skipn; unfold zlength in *.
    + assert (1 <= Z.to_nat (cnt - Z.of_nat (length a)))%nat by lia. lia.
    + lia.
Qed.

Lemma GI_so_ok : forall X s mo, GI X s mo -> so_ok (ps_so s).
Proof. intros X s mo H. exact (OWN_G _ _ _ _ H). Qed.

Definition PIECE_MAX : Z := 1048576.

Lemma zlength_firstn_le' : forall {A} n (l : list A), zlength (firstn n l) <= zlength l.
Proof. intros. unfold zlength. rewrite firstn_length. lia. Qed.

Lemma fmt_u_length : forall fuel n acc, (length (digits_aux fuel n acc) <= fuel + length acc)%nat.
Proof.
  induction fuel as [|fuel IH]; intros n acc; cbn [digits_aux]; [lia|].
  destruct (n =? 0); [cbn; lia|]. etransitivity; [apply IH|]. cbn. lia.
Qed.

Lemma pieces_pct_d_short : forall v, Forall (fun p => zlength p <= PIECE_MAX) (pieces_pct_d v).
Proof.
  intros v. unfold pieces_pct_d, fmt_u.
  pose proof (fmt_u_length 20 v []) as L1. pose proof (fmt_u_length 20 (- v) []) as L2. cbn [length] in L1, L2.
  destruct (v =? 0); [|destruct (v <? 0)]; repeat constructor; unfold zlength, PIECE_MAX; cbn [length]; lia.
Qed.



(* The start model is with_vdso of init_model (TopLevel's mo0), for any vDSO run v. The image bound, mmap_base_min <=
   mbase and the channel reader are premises that KLink's KL_init takes, as in LB_Init QI_init. The KL launch proof is
   KLink's KL_init. *)
Lemma GI_init : forall segs brk0 mbase sp lim inp atop v,
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  sp_window_lo <= bv_unsigned sp <= sp_window_hi ->
  atop = bv_unsigned sp - stack_max_size ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  mmap_base_min <= bv_unsigned mbase ->
  in_channel_reader inp = true ->
  GI [] (ps_init (reservedZ segs) atop) (with_vdso v (init_model (segments_reserved segs) brk0 mbase sp lim inp)).
Proof.
  intros segs brk0 mbase sp lim inp atop v Hvb Hpos Hsp Eatop Hceil Hlow Hmb Hrdr. unfold GI, OWN.
  pose proof alloc_ceiling_lo_val as Hclo.
  assert (Hat : 0 < atop <= atop_hi) by (unfold atop_hi, sp_window_lo, sp_window_hi, stack_max_size in *; lia).
  split; [|split; [apply List.NoDup_nil| unfold Gso, so_ok; cbn [ps_so ps_init so_buf stdout_init]; unfold zlength, STDOUT_BUFSIZ; cbn; lia]].
  exists (led_init (reservedZ segs) atop). split; [apply creach_init; exact Hat|]. split; [|intros c []].
  apply KL_with_vdso.
  exact (KL_init segs brk0 mbase sp lim inp (reservedZ segs) atop _ eq_refl Hvb Hpos Hsp Eatop Hceil Hlow Hmb Hrdr).
Qed.


Lemma argv_Z_short : forall argv, valid_argv argv -> Forall (fun a => zlength a <= ARG_MAX_LEN) (argv_Z argv).
Proof.
  intros argv (_ & _ & HF & _). unfold argv_Z. apply Forall_map. eapply Forall_impl; [|exact HF].
  intros a Ha. unfold zlength, ARG_MAX_LEN in *. rewrite length_map. lia.
Qed.
End ModelInv.
