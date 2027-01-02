(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtMSpecALaws — A4's premise 2 (                 table;           s2): the ASan allocator's laws in A4's
      no-budget form, [asan_laws : alloc_laws PhiA HA alA] for RtMSpecAPair's [alA], and premise 3 ([HA_init]).
                    ,              r1 (A4 r4: D2 madvise a memory request, F1 refusal-only stops).

    r1 against r0 (c0dfeec2, at A4 r3): (1) Requires          's ZL2/RtPairMem (the heap-free half of RtPairPlain)
    in place of r0's verbatim copy of its Section Node; (2) [asan_laws] has no premise (r0 took
    [forall a l v, mem_node (NMadvise a l v)], which r4 makes true); (3) STOT's third clause at the refusal form:
    the silent pieces prove clauses 1-2 ([STOT12]), and each entry point's third clause comes from its live branch
    (section 5b, the zero picks; F1 check 3) or, for a secondary malloc whose grant has no granted answer, a
    refusal stop at the grant (lps answers it: [nsafe_grant], RtPairMem.mem_nstep_exists).  Statements of r0's
    lemmas are otherwise unchanged.
    - [PhiA] = True ([tglob_PhiA]); [HA X s mo] = [alloc_top (m_vmmaps mo) <= alloc_ceiling] (D3: the grant decoder
      takes answers only below the ceiling).
    Parts: 1 decoders; 2 top kept, maps kept at observable nodes; 3 silent pieces ([KEEP], [STOT12]); 4 bounds;
    5 the entry points' silent trees; 5b live branches; 6 the laws. *)
From Stdlib Require Import ZArith List Lia Bool Permutation Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Mmap Mprotect.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA Asan.ZL2.RtMSpecA AsanUbsan.ZL2.RtMSpecAPair Asan.ZL2.RtPairMem Asan.ZL2.RtMSpecALeaf.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

Section Laws.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Local Notation St := Prog.PState.
Local Notation MP := (@Monad.M St).

(** RtPairPlain's crush_check2 (section-local in the copy above), again *)
Ltac crush_chk H :=
  repeat (cbv zeta beta iota in H;
          lazymatch type of H with
          | CheckReject = _ => discriminate H
          | CheckUnmodeled = _ => discriminate H
          | CheckOk _ _ = CheckOk _ _ => fail
          | check_ret_only _ _ _ _ = CheckOk _ _ => apply check_ret_only_ok_iff in H as (? & ? & ?); subst
          | (match ?x with _ => _ end) = _ => destruct x eqn:?
          end);
  try (lazymatch goal with G : CheckOk _ _ = CheckOk _ _ |- _ => injection G as <- <- end).

(** RtPairPlain's dif (outside its Section Node, so not in the copy) *)
Ltac dif H := match type of H with context [if ?b then _ else _] => destruct b end.

Lemma eff_ret_U : forall r w z u c ci, eff_ret (mkEffectU r w z u c ci) = r.
Proof. reflexivity. Qed.

Ltac split_bools :=
  repeat match goal with E : (_ && _) = true |- _ => apply andb_prop in E as [? ?] end;
  repeat match goal with E : bv_eqb _ _ = true |- _ => apply bv_eqb_eq in E; subst end;
  repeat match goal with E : listNN_eqb _ _ = true |- _ => apply listNN_eqb_eq in E; subst end;
  repeat match goal with E : LinuxProcessSemantics.LinuxProcessSem.Sys.Syscall.w_is0 _ = true |- _ =>
           unfold LinuxProcessSemantics.LinuxProcessSem.Sys.Syscall.w_is0 in E; apply bv_eqb_eq in E; subst end.

(** ** 1. The decoders take every granted answer of the nodes the model issues *)

(** an errno from mmap's injectable set is an errno *)
Lemma errno_ret_in_mmap_errno : forall r, errno_ret_in Mmap.mmap_errnos r = true -> errno_of r <> None.
Proof.
  intros r H. apply errno_ret_in_true in H. destruct H as (e & HIn & ->). cbn in HIn. destruct HIn as [<-|[]].
  rewrite errno_of_errno_ret by (unfold ENOMEM; lia). discriminate.
Qed.

(*         (7706 / #2049): munmap's injectable set (Mmap.munmap_errnos, the ENOMEM refusal) is an errno too *)
Lemma errno_ret_in_munmap_errno : forall r, errno_ret_in Mmap.munmap_errnos r = true -> errno_of r <> None.
Proof.
  intros r H. apply errno_ret_in_true in H. destruct H as (e & HIn & ->). cbn in HIn. destruct HIn as [<-|[]].
  rewrite errno_of_errno_ret by (unfold ENOMEM; lia). discriminate.
Qed.

(** a granted (no errno) answer of the read-write MAP_FIXED map at a page address decodes to FxDone
    (r2: [0 <= a]; at a = 0 lps leaves the map unmodeled, so there is no answer at all) *)
Lemma fixed_rw_granted : forall a l mo rsp mo' evs,
  0 < l < 2^47 -> 0 <= a -> a < 2^47 -> a mod 4096 = 0 ->
  nstep (NMmap a l A_PROT A_FIXED) mo rsp mo' evs -> errno_of (eff_ret rsp) = None ->
  a_dec_fixed a l rsp = Some Prog.FxDone.
Proof.
  intros a l mo rsp mo' evs Hl Ha Ha2 Ham H Hg.
  apply nstep_mmap_check in H. unfold check_mmap in H.
  change (Mmap.mmap_off_aligned_b (Z_to_bv 64 0)) with true in H.
  change (Mmap.mmap_anon_b (Z_to_bv 64 A_FIXED)) with true in H. cbn [negb] in H.
  rewrite w_is0_lit in H by lia. replace (l =? 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
  change (Mmap.mmap_modeled_b (Z_to_bv 64 A_PROT) (Z_to_bv 64 A_FIXED) (Z_to_bv 64 0)) with false in H.
  change (Mmap.mmap_noaccess_b (Z_to_bv 64 A_PROT) (Z_to_bv 64 A_FIXED) (Z_to_bv 64 0)) with false in H.
  change (Mmap.mmap_fixed_noaccess_b (Z_to_bv 64 A_PROT) (Z_to_bv 64 A_FIXED) (Z_to_bv 64 0)) with false in H.
  change (Mmap.mmap_fixed_rw_b (Z_to_bv 64 A_PROT) (Z_to_bv 64 A_FIXED) (Z_to_bv 64 0)) with true in H.
  cbv iota beta zeta in H.
  rewrite !(unsigned_lit a) in H by lia. rewrite !(unsigned_lit l) in H by lia.
  crush_chk H.
  all: rewrite ?eff_ret_U in Hg.
  all: try (exfalso; eapply errno_ret_in_mmap_errno; [eassumption| exact Hg]).
  all: try (exfalso; rewrite errno_of_errno_ret in Hg by (unfold ENOMEM, EINVAL; lia); discriminate).
  all: split_bools.
  all: unfold a_dec_fixed, mmap_len; rewrite ?bv_eqb_refl; try reflexivity.
  (*         (7706): check_mmap's MAP_FIXED overflow arm (a plus the rounded length reaches 2^64) is out of reach
     here (a, l < 2^47) *)
  all: try (match goal with E : (two_pow_64 <=? _) = true |- _ =>
              exfalso; apply Z.leb_le in E; unfold two_pow_64, page_round_up_Z, page_size in E;
              pose proof (Z.mul_div_le (l + 4096 - 1) 4096 ltac:(lia)); lia end).
  all: cbn [andb]; match goal with E : ?b = true |- context [if ?b then _ else _] => rewrite E; reflexivity end.
Qed.

(** a granted answer of the secondary grant (anonymous read-write map, the kernel picks) decodes to MmOk, below
    the ceiling: lps grants up to [alloc_top], and Lib/Decode's [dec_mmap] takes up to [alloc_ceiling] (D3) *)
Lemma grant_granted : forall l mo rsp mo' evs,
  0 < l < 2^47 -> alloc_top (m_vmmaps mo) <= alloc_ceiling ->
  nstep (NMmap 0 l A_PROT A_ANON) mo rsp mo' evs -> errno_of (eff_ret rsp) = None ->
  exists p, dec_mmap l [] rsp = Some (MmOk p).
Proof.
  intros l mo rsp mo' evs Hl Hc H Hg.
  apply nstep_mmap_check in H. unfold check_mmap in H.
  change (Mmap.mmap_off_aligned_b (Z_to_bv 64 0)) with true in H.
  change (Mmap.mmap_anon_b (Z_to_bv 64 A_ANON)) with true in H. cbn [negb] in H.
  rewrite w_is0_lit in H by lia. replace (l =? 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
  change (Mmap.mmap_modeled_b (Z_to_bv 64 A_PROT) (Z_to_bv 64 A_ANON) (Z_to_bv 64 0)) with true in H.
  cbv iota beta zeta in H.
  rewrite !(unsigned_lit l) in H by lia.
  crush_chk H.
  all: rewrite ?eff_ret_U in Hg.
  all: try (exfalso; eapply errno_ret_in_mmap_errno; [eassumption| exact Hg]).
  all: split_bools.
  all: repeat match goal with
         | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E
         | E : (_ <? _) = true |- _ => apply Z.ltb_lt in E
         | E : (_ <=? _) = true |- _ => apply Z.leb_le in E
         end.
  (*         (7706): the kernel's answer is the Linux placement (Checks/Placement.linux_place_is): page aligned,
     above 0, and its end at or below alloc_top *)
  all: try (match goal with
            | E : LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is _ _ _ ?n _ = true |- _ =>
                assert (Pn : 0 < n) by (pose proof (page_round_up_Z_pos l ltac:(lia)); unfold page_size in *; lia);
                assert (Pa : n mod page_size = 0)
                  by apply LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.page_round_up_Z_aligned;
                destruct (LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is_admissible
                            _ _ _ _ _ Pn Pa E) as (Q1 & Q2 & Q3 & _)
            end).
  all: eexists; unfold dec_mmap, mmap_addr_ok, mmap_len; rewrite ?bv_eqb_refl; cbn [andb].
  all: match goal with |- (if ?b then _ else _) = _ => replace b with true; [reflexivity|] end.
  all: symmetry; repeat (apply andb_true_intro; split); [apply Z.eqb_eq; lia| apply Z.ltb_lt; lia| apply Z.leb_le; lia| reflexivity].
Qed.

(** a granted answer of the unmap decodes to RgDone *)
Lemma unmap_granted : forall a l mo rsp mo' evs,
  0 <= a < 2^64 -> 0 <= l < 2^64 ->
  nstep (NMunmap a l) mo rsp mo' evs -> errno_of (eff_ret rsp) = None ->
  exists v, dec_munmap a l rsp = Some (RgDone v).
Proof.
  intros a l mo rsp mo' evs Ha Hl H Hg.
  (*         (7706 / #2049): nstep_munmap_iff also states that the answer is not a spurious refusal *)
  apply (proj1 (nstep_munmap_iff a l mo rsp mo' evs)) in H. destruct H as [H _]. unfold check_munmap in H.
  rewrite !(unsigned_lit a) in H by lia. rewrite !(unsigned_lit l) in H by lia.
  crush_chk H.
  all: rewrite ?eff_ret_U in Hg.
  all: try (exfalso; rewrite errno_of_errno_ret in Hg by (unfold EINVAL; lia); discriminate).
  all: try (exfalso; eapply errno_ret_in_munmap_errno; [eassumption| exact Hg]).
  all: split_bools.
  all: unfold dec_munmap, mmap_len; rewrite ?bv_eqb_refl; eexists; reflexivity.
Qed.

(** every lps answer of the shadow flush (MADV_DONTNEED) decodes; madvise is unrestricted under mem_granted *)
Lemma madv_granted : forall a l mo rsp mo' evs,
  0 <= a < 2^64 -> 0 <= l < 2^64 ->
  nstep (NMadvise a l A_DONTNEED) mo rsp mo' evs -> exists v, a_dec_madvise a l rsp = Some v.
Proof.
  intros a l mo rsp mo' evs Ha Hl H.
  apply (proj1 (nstep_madvise_iff a l A_DONTNEED mo rsp mo' evs)) in H. destruct H as [H _]. unfold check_madvise in H.
  match type of H with context [negb (?f (?g (Z_to_bv 64 A_DONTNEED)))] =>
    change (negb (f (g (Z_to_bv 64 A_DONTNEED)))) with false in H end.
  rewrite !(unsigned_lit a) in H by lia. rewrite !(unsigned_lit l) in H by lia.
  crush_chk H.
  all: split_bools.
  all: unfold a_dec_madvise, mmap_len; rewrite ?bv_eqb_refl; eexists; reflexivity.
Qed.

(** ** 2. A memory request keeps the address-space top, and an observable node keeps the maps *)

Definition atop (mo : Model) : Z := alloc_top (m_vmmaps mo).

Lemma flags_fixed_nr : Mmap.mmap_noreserve_b (Z_to_bv 64 A_FIXED) = false.
Proof. reflexivity. Qed.
Lemma flags_anon_nr : Mmap.mmap_noreserve_b (Z_to_bv 64 A_ANON) = false.
Proof. reflexivity. Qed.

Lemma atop_mmap : forall a l p f mo rsp mo' evs, Mmap.mmap_noreserve_b (Z_to_bv 64 f) = false ->
  nstep (NMmap a l p f) mo rsp mo' evs -> atop mo' = atop mo.
Proof.
  intros a l p f mo rsp mo' evs Hf H.
  destruct (nstep_mm_vm_only (NMmap a l p f) mo rsp mo' evs Hf H) as (HV & _).
  destruct HV as (_ & _ & _ & _ & _ & _ & _ & E & _). exact E. (*         (7706): vm_only has more fields after alloc_top *)
Qed.

Lemma atop_munmap : forall a l mo rsp mo' evs, nstep (NMunmap a l) mo rsp mo' evs -> atop mo' = atop mo.
Proof.
  intros a l mo rsp mo' evs H.
  destruct (nstep_mm_vm_only (NMunmap a l) mo rsp mo' evs I H) as (HV & _).
  destruct HV as (_ & _ & _ & _ & _ & _ & _ & E & _). exact E. (*         (7706): vm_only has more fields after alloc_top *)
Qed.

Lemma atop_madvise : forall a l v mo rsp mo' evs, nstep (NMadvise a l v) mo rsp mo' evs -> atop mo' = atop mo.
Proof.
  intros a l v mo rsp mo' evs H.
  (*         (7706): the moved Lib/Nodes has no madvise vm_only lemma (        put madvise's iff in RtPairMem);
     every accepted madvise answer keeps the address-space top *)
  apply (proj1 (nstep_madvise_iff a l v mo rsp mo' evs)) in H. destruct H as [H _]. unfold check_madvise in H.
  crush_chk H.
  all: unfold atop; reflexivity.
Qed.

(** an open / read / write / close / ioctl keeps the address space (RtPairPlain's obs_rt_kl, its m_vmmaps half,
    without lps's invariant) *)
(*         (7706): the #2049 open relation keeps the address space (the proof of        's RtPairADrv.open_rel_vm,
   at m_vmmaps) *)
Lemma open_rel_vmmaps : forall path mo rsp mo', open_rel path mo rsp mo' -> m_vmmaps mo' = m_vmmaps mo.
Proof.
  intros path mo rsp mo' [(e & Hin & -> & ->) | Hr]; [reflexivity|].
  unfold resolved_rel in Hr.
  destruct (open_res_of mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    try contradiction; try (destruct Hr as [-> ->]; reflexivity).
  all: unfold open_ok_rel in Hr; destruct Hr as [(e & Hin & -> & ->) | (Hf & -> & ->)]; reflexivity.
Qed.

Lemma obs_vmmaps : forall n mo eff mo' evs, obs_node n -> nstep_rt n mo eff mo' evs -> m_vmmaps mo' = m_vmmaps mo.
Proof.
  (*         (               (c)): read from RtPairMem's obs_vm_eq (every obs_node keeps the address space, the
     three v6 / 7706 file nodes NFstat, NGetcwd, NOpenR too) *)
  intros n mo eff mo' evs Hn H. unfold m_vmmaps. rewrite (obs_vm_eq n mo eff mo' evs Hn H). reflexivity.
Qed.

(** ** 3. Silent pieces: [KEEP] = the state unchanged, obs_eq, the top unchanged *)

Lemma obs_eq_reflA : forall mo, obs_eq mo mo.
Proof. intros mo. unfold obs_eq. repeat split. Qed.

Lemma obs_eq_transA : forall a b c, obs_eq a b -> obs_eq b c -> obs_eq a c.
Proof.
  intros a b c (E1 & E2 & E3 & E4 & E5 & E6) (F1 & F2 & F3 & F4 & F5 & F6). unfold obs_eq.
  repeat split; etransitivity; eassumption.
Qed.

Definition KEEP (s : St) (mo : Model) (s' : St) (mo' : Model) : Prop :=
  s' = s /\ obs_eq mo mo' /\ atop mo' = atop mo.

Lemma KEEP_refl : forall s mo, KEEP s mo s mo.
Proof. intros s mo. split; [reflexivity| split; [apply obs_eq_reflA| reflexivity]]. Qed.

Lemma KEEP_trans : forall s mo s1 mo1 s2 mo2, KEEP s mo s1 mo1 -> KEEP s1 mo1 s2 mo2 -> KEEP s mo s2 mo2.
Proof.
  intros s mo s1 mo1 s2 mo2 (-> & O1 & T1) (-> & O2 & T2).
  split; [reflexivity| split; [exact (obs_eq_transA _ _ _ O1 O2)| congruence]].
Qed.

(** r1 (A4 r4, F1): STOT's first two clauses, every granted path ends Ok in the post and no exit.  Under F1 a node
    lps does not answer at all is not a stop, so a sub-tree at a dead pick (a fixed map at 0) meets no third clause;
    the third clause is shown once per entry point (section 6), from the live branches (section 5b) *)
Definition STOT12 {A} (t : itree node (exc (A * St))) (mo : Model) (Post : A -> St -> Model -> Prop) : Prop :=
  (forall tr r mo', tpath nstep_ok t mo tr r mo' -> tr = [] /\ exists a s', r = Ok (a, s') /\ Post a s' mo')
  /\ (forall tr, ~ texit nstep_ok nexit t mo tr).

Lemma STOT12_mono {A} (t : itree node (exc (A * St))) mo (P P' : A -> St -> Model -> Prop) :
  STOT12 t mo P -> (forall a s mo1, P a s mo1 -> P' a s mo1) -> STOT12 t mo P'.
Proof.
  intros (S1 & S2) HP. split; [| exact S2].
  intros tr r mo' Hp. destruct (S1 _ _ _ Hp) as (-> & a & s' & -> & H). split; [reflexivity|]. exists a, s'. auto.
Qed.

Lemma STOT_of_12 {A} (t : itree node (exc (A * St))) mo (P : A -> St -> Model -> Prop) :
  STOT12 t mo P -> ((exists r mo', tpath nstep_ok t mo [] r mo') \/ tstuck nstep_ok t mo []) ->
  STOT nstep_ok nexit t mo P.
Proof. intros (S1 & S2) S3. exact (conj S1 (conj S2 S3)). Qed.

Local Notation SK m s mo P := (STOT12 (m s) mo (fun a__ s__ mo__ => KEEP s mo s__ mo__ /\ P a__)).

Lemma SK_sys {A} (n : node) (dec : resp -> option A) (s : St) mo (P : A -> Prop) :
  mem_node n -> (forall rsp mo' evs, nstep n mo rsp mo' evs -> atop mo' = atop mo) ->
  (forall rsp mo' evs, nstep_ok n mo rsp mo' evs -> exists a, dec rsp = Some a /\ P a) ->
  SK (msys n dec) s mo P.
Proof.
  intros Hn Ht Hd. split.
  - intros tr r mo' Hp. unfold msys in Hp. apply tpath_enode in Hp. destruct Hp as (rsp & Hs & ->).
    destruct (mem_nstep_ok_obs n mo rsp mo' tr Hn Hs) as [-> HO].
    destruct (Hd rsp mo' [] Hs) as (a & Ha & HP). rewrite Ha. split; [reflexivity|]. exists a, s.
    split; [reflexivity|]. split; [| exact HP]. split; [reflexivity| split; [exact HO|]].
    exact (Ht rsp mo' [] (mem_nstep_of_ok n mo rsp mo' [] Hn Hs)).
  - intros tr Hx. unfold msys in Hx. apply texit_enode in Hx. destruct Hx as (code & mo' & Hx & _).
    exact (mem_nexit n mo code mo' Hn Hx).
Qed.

Lemma SK_ret {A} (a : A) (s : St) mo : SK (Monad.mret a) s mo (fun a' => a' = a).
Proof.
  destruct (STOT_ret nstep_ok nexit a s mo) as (S1 & S2 & _). eapply STOT12_mono; [exact (conj S1 S2)|].
  intros a' s' mo' (-> & -> & ->). split; [apply KEEP_refl| reflexivity].
Qed.

Lemma SK_retT {A} (a : A) (s : St) mo : SK (Monad.mret a) s mo (fun _ => True).
Proof. eapply STOT12_mono; [apply SK_ret|]. intros a' s' mo' [HK _]. split; [exact HK| exact I]. Qed.

Lemma SK_pick (k : Z) (s : St) mo : SK (Monad.mpick k) s mo (fun _ => True).
Proof.
  destruct (STOT_pick nstep_ok nexit k s mo) as (S1 & S2 & _). eapply STOT12_mono; [exact (conj S1 S2)|].
  intros a' s' mo' (-> & ->). split; [apply KEEP_refl| exact I].
Qed.

Lemma SK_bind {A B} (m : MP A) (k : A -> MP B) (s : St) mo (P1 : A -> Prop) (P : B -> Prop) :
  SK m s mo P1 ->
  (forall a s1 mo1, KEEP s mo s1 mo1 -> P1 a -> SK (k a) s1 mo1 P) ->
  SK (Monad.mbind m k) s mo P.
Proof.
  intros (S1 & S2) Hk. split.
  - intros tr r mo' Hp. unfold Monad.mbind in Hp. apply tpath_ebind in Hp.
    destruct Hp as [[Hp ->]|(tr1 & [a s1] & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + destruct (S1 _ _ _ Hp) as (_ & a & s' & E & _). discriminate.
    + destruct (S1 _ _ _ Hp1) as (-> & a' & s'' & E & HK & HP1). injection E as <- <-. cbn [fst snd] in Hp2.
      destruct (Hk _ _ _ HK HP1) as (K1 & _). destruct (K1 _ _ _ Hp2) as (-> & b & s2 & -> & HK2 & HP).
      split; [reflexivity|]. exists b, s2. split; [reflexivity|]. split; [exact (KEEP_trans _ _ _ _ _ _ HK HK2)| exact HP].
  - intros tr Hx. unfold Monad.mbind in Hx. apply texit_ebind in Hx.
    destruct Hx as [Hx|(tr1 & [a s1] & mo1 & tr2 & Hp1 & Hx2 & ->)].
    + exact (S2 _ Hx).
    + destruct (S1 _ _ _ Hp1) as (-> & a' & s'' & E & HK & HP1). injection E as <- <-. cbn [fst snd] in Hx2.
      destruct (Hk _ _ _ HK HP1) as (_ & K2). exact (K2 _ Hx2).
Qed.

Lemma SK_weak {A} (m : MP A) (s : St) mo (P P' : A -> Prop) :
  SK m s mo P -> (forall a, P a -> P' a) -> SK m s mo P'.
Proof. intros H HP. eapply STOT12_mono; [exact H|]. intros a s' mo' [HK Ha]. exact (conj HK (HP a Ha)). Qed.

(** ** 4. The size and fitting bounds *)

Lemma pg_up_b : forall x, 0 <= x -> x <= a_pg_up x <= x + 4095.
Proof.
  intros x Hx. unfold a_pg_up. pose proof (Z.div_mod (x + 4095) 4096 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x + 4095) 4096 ltac:(lia)). lia.
Qed.

Lemma pg_dn_b : forall x, 0 <= x -> 0 <= a_pg_dn x <= x.
Proof.
  intros x Hx. unfold a_pg_dn. pose proof (Z.div_mod x 4096 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 4096 ltac:(lia)). pose proof (Z.div_pos x 4096 Hx ltac:(lia)). lia.
Qed.

Lemma shad_b : forall x, 0 <= x -> 0 <= a_shad x <= x + 0x7fff8000.
Proof.
  intros x Hx. unfold a_shad. pose proof (Z.div_mod x 8 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 8 ltac:(lia)). pose proof (Z.div_pos x 8 Hx ltac:(lia)). lia.
Qed.

Lemma rz_b : forall n, 16 <= a_rz_size n <= 2048.
Proof.
  intros n. unfold a_rz_size, a_rz_log.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn; lia.
Qed.

Lemma rounded_b : forall n, 0 <= n -> 8 <= a_rounded n <= n + 15.
Proof.
  intros n Hn. unfold a_rounded. set (m := Z.max (Z.max n 1) 8).
  assert (Hm : 8 <= m <= n + 8) by (subst m; lia).
  pose proof (Z.div_mod (m + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (m + 7) 8 ltac:(lia)). lia.
Qed.

Lemma smsz_b : forall n, 0 <= n -> 4096 < a_smsz n <= n + 12400.
Proof.
  intros n Hn. unfold a_smsz, a_needed. pose proof (rz_b n). pose proof (rounded_b n Hn).
  pose proof (pg_up_b (a_rounded n + a_rz_size n + a_rz_size n) ltac:(lia)). lia.
Qed.

(** r2 (          ): the fitted maps lie inside their reservations *)
Lemma fit_in_b : forall base size unit x, 0 <= unit <= size -> base mod 4096 = 0 ->
  base <= a_fit_in base size unit x /\ a_fit_in base size unit x + unit <= base + size
  /\ a_fit_in base size unit x mod 4096 = 0.
Proof.
  intros base size unit x Hu Hb. unfold a_fit_in.
  set (k := (size - unit) / 4096 + 1).
  assert (Hk : 0 < k) by (subst k; pose proof (Z.div_pos (size - unit) 4096 ltac:(lia) ltac:(lia)); lia).
  pose proof (Z.mod_pos_bound x k Hk) as Hx.
  assert (Hd : 4096 * ((size - unit) / 4096) <= size - unit) by (apply Z.mul_div_le; lia).
  split; [lia|]. split; [subst k; nia|].
  rewrite Z.add_mod by lia. rewrite Hb. rewrite (Z.mul_comm 4096), Z_mod_mult. reflexivity.
Qed.

Lemma fit_page_b : forall x, a_rb <= a_fit_page x /\ a_fit_page x + A_UNIT <= a_rb + A_RSZ
  /\ a_fit_page x mod 4096 = 0.
Proof. intros x. unfold a_fit_page. apply fit_in_b; [unfold A_UNIT, A_RSZ; lia| exact a_rb_al]. Qed.

Lemma fit_len_in : forall a x, a_rb <= a -> a + A_UNIT <= a_rb + A_RSZ ->
  A_UNIT <= a_fit_len a x /\ a + a_fit_len a x <= a_rb + A_RSZ.
Proof.
  intros a x H1 H2. unfold a_fit_len. set (k := (a_rb + A_RSZ - a) / A_UNIT).
  assert (Hk : 1 <= k) by (subst k; apply Z.div_le_lower_bound; unfold A_UNIT in *; lia).
  pose proof (Z.mod_pos_bound x k ltac:(lia)) as Hx.
  assert (Hd : A_UNIT * k <= a_rb + A_RSZ - a) by (subst k; apply Z.mul_div_le; unfold A_UNIT; lia).
  clearbody k. unfold A_UNIT in *. split; nia.
Qed.

Lemma fit_rmap_b : forall x y, 0 < a_fit_len (a_fit_page x) y < 2^47 /\ 0 <= a_fit_page x < 2^47
  /\ a_fit_page x mod 4096 = 0.
Proof.
  intros x y. destruct (fit_page_b x) as (P1 & P2 & P3). destruct (fit_len_in (a_fit_page x) y P1 P2) as [L1 L2].
  pose proof a_rb_rng as R. unfold A_UNIT, A_RSZ in *. lia.
Qed.

Lemma fit_pab_b : forall x, 0 <= a_fit_pab x < 2^47 /\ a_fit_pab x mod 4096 = 0.
Proof.
  intros x. unfold a_fit_pab. destruct (fit_in_b a_pab A_PABSZ A_PAB_LEN x ltac:(unfold A_PAB_LEN, A_PABSZ; lia)
    a_pab_al) as (P1 & P2 & P3).
  pose proof a_pab_rng as R. unfold A_PAB_LEN, A_PABSZ in *. split; [lia| exact P3].
Qed.

Lemma fit_any_b : forall x, 0 <= a_fit_any x < 2^47 /\ a_fit_any x mod 4096 = 0.
Proof.
  intros x. unfold a_fit_any. pose proof (Z.mod_pos_bound x (2^35) ltac:(lia)). split; [lia|].
  rewrite Z.mul_comm. apply Z_mod_mult.
Qed.

Lemma fit_secn_b : forall x, 0 <= a_fit_secn x < 2^41.
Proof. intros x. unfold a_fit_secn. pose proof (Z.mod_pos_bound x (2^40) ltac:(lia)). lia. Qed.

(** ** 5. Each entry point of the model is silent: every granted path ends Ok, keeping the state *)

Lemma SK_fixed : forall a l s mo, 0 < l < 2^47 -> 0 <= a < 2^47 -> a mod 4096 = 0 ->
  SK (a_fixed a l) s mo (fun _ => True).
Proof.
  intros a l s mo Hl Ha Ham. unfold a_fixed.
  eapply SK_bind with (P1 := fun x => x = Prog.FxDone).
  - apply SK_sys; [exact I| intros rsp mo' evs Hs; exact (atop_mmap _ _ _ _ _ _ _ _ flags_fixed_nr Hs)|].
    intros rsp mo' evs [Hs Hg]. exists Prog.FxDone. split; [| reflexivity].
    exact (fixed_rw_granted a l mo rsp mo' evs Hl (proj1 Ha) (proj2 Ha) Ham Hs Hg).
  - intros x s1 mo1 _ ->. apply SK_retT.
Qed.

Lemma SK_fixed_fit : forall x y s mo, SK (a_rmap x y) s mo (fun _ => True).
Proof.
  intros x y s mo. unfold a_rmap. destruct (fit_rmap_b x y) as (Hl & Hp & Hm). apply SK_fixed; assumption.
Qed.

Lemma SK_refill : forall s mo, SK a_refill s mo (fun _ => True).
Proof.
  intros s mo. unfold a_refill.
  eapply SK_bind; [apply SK_pick|]. intros bs s1 mo1 _ _.
  eapply SK_bind with (P1 := fun _ => True).
  - destruct (Z.odd (nth 0 bs 0)); [apply SK_fixed_fit| apply SK_retT].
  - intros u s2 mo2 _ _. destruct (Z.odd (nth 0 bs 0 / 2)); [apply SK_fixed_fit| apply SK_retT].
Qed.

Lemma SK_chunk : forall s mo, SK a_chunk_table s mo (fun _ => True).
Proof.
  intros s mo. unfold a_chunk_table.
  eapply SK_bind; [apply SK_pick|]. intros bs s1 mo1 _ _.
  destruct (Z.odd (nth 0 bs 0)); [| apply SK_retT].
  destruct (fit_pab_b (nth 1 bs 0)) as [Hp Hm]. apply SK_fixed; [unfold A_PAB_LEN; lia| exact Hp| exact Hm].
Qed.

Lemma SK_grant : forall n s mo, 1 <= n <= PAIR_NMAX -> atop mo <= alloc_ceiling ->
  SK (a_grant n) s mo (fun _ => True).
Proof.
  intros n s mo Hn Hc. unfold a_grant. unfold PAIR_NMAX in Hn. pose proof (smsz_b n ltac:(lia)) as Hs.
  eapply SK_bind with (P1 := fun x => exists p, x = MmOk p).
  - apply SK_sys; [exact I| intros rsp mo' evs H; exact (atop_mmap _ _ _ _ _ _ _ _ flags_anon_nr H)|].
    intros rsp mo' evs [H Hg].
    destruct (grant_granted (a_smsz n) mo rsp mo' evs ltac:(lia) Hc H Hg) as [p Hp].
    exists (MmOk p). split; [exact Hp| exists p; reflexivity].
  - intros x s1 mo1 _ [p ->]. apply SK_retT.
Qed.

Lemma SK_malloc_k : forall n s mo, 1 <= n <= PAIR_NMAX -> atop mo <= alloc_ceiling ->
  SK (a_malloc_k n) s mo (fun _ => True).
Proof.
  intros n s mo Hn Hc. unfold a_malloc_k. destruct (a_from_primary n).
  - eapply SK_bind; [apply SK_refill|]. intros u s1 mo1 _ _.
    eapply SK_bind; [apply SK_pick|]. intros bs s2 mo2 _ _. apply SK_retT.
  - eapply SK_bind; [apply SK_grant; assumption|]. intros p s1 mo1 _ _.
    eapply SK_bind; [apply SK_chunk|]. intros u s2 mo2 _ _. apply SK_retT.
Qed.

(** the free path: its madvise is a memory request at A4 r4 (NMadvise in mem_node; D2,           s1) *)
Section Free.
Let madv_mem : forall a l v, mem_node (NMadvise a l v) := fun _ _ _ => I.

Lemma SK_flush : forall mb len s mo, 0 <= mb < 2^47 -> 0 <= len < 2^42 -> SK (a_flush mb len) s mo (fun _ => True).
Proof.
  intros mb len s mo Hmb Hlen. unfold a_flush. cbv zeta.
  pose proof (shad_b mb ltac:(lia)). pose proof (shad_b (mb + len) ltac:(lia)).
  pose proof (pg_up_b (a_shad mb) ltac:(lia)). pose proof (pg_dn_b (a_shad (mb + len)) ltac:(lia)).
  destruct (a_pg_up (a_shad mb) <? a_pg_dn (a_shad (mb + len))) eqn:Elt; [| apply SK_retT].
  apply Z.ltb_lt in Elt.
  eapply SK_bind with (P1 := fun _ => True).
  - apply SK_sys; [apply madv_mem| intros rsp mo' evs H'; exact (atop_madvise _ _ _ _ _ _ _ H')|].
    intros rsp mo' evs [H' _].
    destruct (madv_granted (a_pg_up (a_shad mb)) (a_pg_dn (a_shad (mb + len)) - a_pg_up (a_shad mb)) mo rsp mo' evs
                ltac:(lia) ltac:(lia) H') as [v Hv].
    exists v. split; [exact Hv| exact I].
  - intros u s1 mo1 _ _. apply SK_retT.
Qed.

Lemma SK_unmap : forall mb len s mo, 0 <= mb < 2^47 -> 0 <= len < 2^42 -> SK (a_unmap mb len) s mo (fun _ => True).
Proof.
  intros mb len s mo Hmb Hlen. unfold a_unmap.
  eapply SK_bind with (P1 := fun x => exists v, x = RgDone v).
  - apply SK_sys; [exact I| intros rsp mo' evs H; exact (atop_munmap _ _ _ _ _ _ H)|].
    intros rsp mo' evs [H Hg]. destruct (unmap_granted mb len mo rsp mo' evs ltac:(lia) ltac:(lia) H Hg) as [v Hv].
    exists (RgDone v). split; [exact Hv| exists v; reflexivity].
  - intros x s1 mo1 _ [v ->]. apply SK_retT.
Qed.

Lemma SK_item : forall s mo, SK a_item s mo (fun _ => True).
Proof.
  intros s mo. unfold a_item.
  eapply SK_bind; [apply SK_pick|]. intros bs s1 mo1 _ _.
  destruct (Z.odd (nth 0 bs 0)); [| apply SK_fixed_fit]. cbv zeta.
  destruct (a_rel_ok (a_fit_any (nth 1 bs 0)) (a_smsz (a_fit_secn (nth 2 bs 0)))); [| apply SK_retT].
  destruct (fit_any_b (nth 1 bs 0)) as [Hp _]. pose proof (fit_secn_b (nth 2 bs 0)) as Hn.
  pose proof (smsz_b (a_fit_secn (nth 2 bs 0)) ltac:(lia)) as Hz.
  unfold a_release. eapply SK_bind with (P1 := fun _ => True).
  - apply SK_flush; lia.
  - intros u s2 mo2 _ _. apply SK_unmap; lia.
Qed.

Lemma SK_items : forall k s mo, SK (a_items k) s mo (fun _ => True).
Proof.
  induction k as [|k IH]; intros s mo; cbn [a_items]; [apply SK_retT|].
  eapply SK_bind; [apply SK_item|]. intros u s1 mo1 _ _. apply IH.
Qed.

Lemma SK_free_k : forall p s mo, SK (a_free_k p) s mo (fun _ => True).
Proof.
  intros p s mo. unfold a_free_k. eapply SK_bind; [apply SK_pick|]. intros bs s1 mo1 _ _. apply SK_items.
Qed.
End Free.

(** ** 5b. Live branches (F1 check 3,           s3.3; was ZL2/RtMSpecALive r0): from ANY state, each entry point has a
    granted path with no event to an Ok leaf (the all-zero picks), or (a secondary malloc) a refusal at its grant *)

Ltac zero_pick k s mo :=
  apply tpath_mbind_intro with (a := repeat 0 k) (s1 := s) (mo1 := mo);
    [apply tpath_pick_intro; reflexivity|]; cbv beta; cbn [nth repeat hd].

Lemma refill_live : forall (s : St) mo, tpath nstep_ok (a_refill s) mo [] (Ok (tt, s)) mo.
Proof.
  intros s mo. unfold a_refill. zero_pick 5%nat s mo.
  change (Z.odd 0) with false. change (Z.odd (0 / 2)) with false. cbv beta iota.
  apply tpath_mbind_intro with (a := tt) (s1 := s) (mo1 := mo); [apply tpath_ret_intro|]. cbv beta.
  apply tpath_ret_intro.
Qed.

Lemma chunk_live : forall (s : St) mo, tpath nstep_ok (a_chunk_table s) mo [] (Ok (tt, s)) mo.
Proof.
  intros s mo. unfold a_chunk_table. zero_pick 2%nat s mo. change (Z.odd 0) with false. cbv beta iota.
  apply tpath_ret_intro.
Qed.

Lemma free_live : forall p (s : St) mo, tpath nstep_ok (a_free_k p s) mo [] (Ok (tt, s)) mo.
Proof.
  intros p s mo. unfold a_free_k. zero_pick 1%nat s mo. change (Z.to_nat (0 mod 2 ^ 32)) with 0%nat.
  cbn [a_items]. apply tpath_ret_intro.
Qed.

Lemma malloc_primary_live : forall n (s : St) mo, a_from_primary n = true ->
  exists p, tpath nstep_ok (a_malloc_k n s) mo [] (Ok (p, s)) mo.
Proof.
  intros n s mo Hp. exists (a_fit_user 0). unfold a_malloc_k. rewrite Hp. cbv beta iota.
  apply tpath_mbind_intro with (a := tt) (s1 := s) (mo1 := mo); [apply refill_live|]. cbv beta.
  zero_pick 1%nat s mo. apply tpath_ret_intro.
Qed.

Lemma malloc_secondary_live : forall n (s : St) mo rsp mo1 evs,
  a_from_primary n = false -> 1 <= n <= PAIR_NMAX -> alloc_top (m_vmmaps mo) <= alloc_ceiling ->
  nstep_ok (NMmap 0 (a_smsz n) A_PROT A_ANON) mo rsp mo1 evs ->
  evs = [] /\ exists p, tpath nstep_ok (a_malloc_k n s) mo [] (Ok (p, s)) mo1.
Proof.
  intros n s mo rsp mo1 evs Hp Hn Hc Hs.
  destruct (mem_nstep_ok_obs (NMmap 0 (a_smsz n) A_PROT A_ANON) mo rsp mo1 evs I Hs) as [-> _].
  split; [reflexivity|].
  unfold PAIR_NMAX in Hn. pose proof (smsz_b n ltac:(lia)) as Hz.
  destruct Hs as [Hs Hg].
  destruct (grant_granted (a_smsz n) mo rsp mo1 [] ltac:(lia) Hc Hs Hg) as [q Hq].
  exists (q + A_UOFF). unfold a_malloc_k. rewrite Hp. cbv beta iota.
  apply tpath_mbind_intro with (a := q) (s1 := s) (mo1 := mo1).
  - unfold a_grant. apply tpath_mbind_intro with (a := MmOk q) (s1 := s) (mo1 := mo1).
    + unfold Monad.msys. apply tpath_enode. exists rsp. split; [exact (conj Hs Hg)|]. rewrite Hq. reflexivity.
    + cbv beta iota. apply tpath_ret_intro.
  - cbv beta. apply tpath_mbind_intro with (a := tt) (s1 := s) (mo1 := mo1); [apply chunk_live|]. cbv beta.
    apply tpath_ret_intro.
Qed.

(** the grant is a request lps always answers (Lib/Nodes nsafe), so with no granted answer it is a refusal stop *)
Lemma nsafe_grant : forall l mo, 0 < l < 2^64 -> nsafe (NMmap 0 l A_PROT A_ANON) mo.
Proof.
  intros l mo Hl. cbn [nsafe]. unfold mmap_safe_b.
  change (Mmap.mmap_noreserve_b (Z_to_bv 64 A_ANON)) with false.
  change (Mmap.mmap_off_aligned_b (Z_to_bv 64 0)) with true.
  change (Mmap.mmap_anon_b (Z_to_bv 64 A_ANON)) with true. cbn [negb andb].
  rewrite w_is0_lit by lia. replace (l =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  change (Mmap.mmap_modeled_b (Z_to_bv 64 A_PROT) (Z_to_bv 64 A_ANON) (Z_to_bv 64 0)) with true.
  (*         (7706): nsafe's second conjunct, the hint is not declined: the kernel-picks hint 0 never is *)
  split; [reflexivity|]. intros _. unfold Mmap.place_declined_b.
  replace (Mmap.hint_address (Z_to_bv 64 0)) with 0 by (vm_compute; reflexivity). reflexivity.
Qed.

Definition LIVE {A} (m : MP A) (s : St) (mo : Model) : Prop :=
  (exists r mo', tpath nstep_ok (m s) mo [] r mo') \/ tstuck nstep_ok (m s) mo [].

Lemma malloc_live : forall n (s : St) mo, 1 <= n <= PAIR_NMAX -> alloc_top (m_vmmaps mo) <= alloc_ceiling ->
  (exists p mo', tpath nstep_ok (a_malloc_k n s) mo [] (Ok (p, s)) mo') \/ tstuck nstep_ok (a_malloc_k n s) mo [].
Proof.
  intros n s mo Hn Hc. destruct (a_from_primary n) eqn:Hp.
  - left. destruct (malloc_primary_live n s mo Hp) as [p Hpath]. exists p, mo. exact Hpath.
  - destruct (classic (exists rsp mo1 evs, nstep_ok (NMmap 0 (a_smsz n) A_PROT A_ANON) mo rsp mo1 evs))
      as [(rsp & mo1 & evs & Hs)|Hno].
    + left. destruct (malloc_secondary_live n s mo rsp mo1 evs Hp Hn Hc Hs) as [_ [p Hpath]]. exists p, mo1.
      exact Hpath.
    + right. unfold a_malloc_k. rewrite Hp. cbv beta iota. unfold Monad.mbind. apply tstuck_ebind_l.
      unfold a_grant, Monad.mbind. apply tstuck_ebind_l. unfold Monad.msys. apply tstuck_enode.
      split; [reflexivity|]. unfold sdead. split; [exact I|]. split.
      * apply mem_nstep_exists; [exact I|]. apply nsafe_grant. unfold PAIR_NMAX in Hn.
        pose proof (smsz_b n ltac:(lia)). lia.
      * intros rsp mo1 evs Hs. apply Hno. exists rsp, mo1, evs. exact Hs.
Qed.

Lemma raw_malloc_live : forall n (s : St) mo, 1 <= n <= PAIR_NMAX -> alloc_top (m_vmmaps mo) <= alloc_ceiling ->
  LIVE (raw_mallocA n) s mo.
Proof.
  intros n s mo Hn Hc. unfold LIVE, raw_mallocA. destruct (malloc_live n s mo Hn Hc) as [(p & mo' & Hpath)|Hst].
  - left. exists (Ok (Some (bA p), s)), mo'. apply tpath_mbind_intro with (a := p) (s1 := s) (mo1 := mo');
      [exact Hpath|]. cbv beta. apply tpath_ret_intro.
  - right. unfold Monad.mbind. apply tstuck_ebind_l. exact Hst.
Qed.

Lemma g_malloc_live : forall n (s : St) mo, 1 <= n <= PAIR_NMAX -> alloc_top (m_vmmaps mo) <= alloc_ceiling ->
  LIVE (g_malloc_sA n) s mo.
Proof.
  intros n s mo Hn Hc. unfold LIVE, g_malloc_sA. destruct (malloc_live n s mo Hn Hc) as [(p & mo' & Hpath)|Hst].
  - left. exists (Ok (Some (bA p, p), s)), mo'. apply tpath_mbind_intro with (a := p) (s1 := s) (mo1 := mo');
      [exact Hpath|]. cbv beta. apply tpath_ret_intro.
  - right. unfold Monad.mbind. apply tstuck_ebind_l. exact Hst.
Qed.

(** ** 6. A4's premise 2: [alloc_laws PhiA HA alA] *)

(** no node condition; the heap invariant is the top bound alone (                  A4 reads H only through the
    laws; the plain side carries the same bound as KL's kl_top).  The bound, not True: the grant's decoder
    [dec_mmap] takes an answer only below [alloc_ceiling], and lps grants up to [alloc_top] (D3). *)
Definition PhiA : node -> Model -> Prop := fun _ _ => True.
Definition HA (X : list (Prog.bptr * Z)) : St -> Model -> Prop := fun _ mo => atop mo <= alloc_ceiling.

Lemma sspec_of_SK {A} (P : St -> Model -> Prop) (m : MP A) (Q : A -> St -> Model -> Prop) (R : A -> Prop) :
  (forall s mo, P s mo -> SK m s mo R) ->
  (forall s mo, P s mo -> LIVE m s mo) ->
  (forall a s mo s' mo', P s mo -> KEEP s mo s' mo' -> R a -> Q a s' mo') ->
  sspec PhiA P m Q.
Proof.
  intros HS HL HQ s mo HP _. apply STOT_of_12; [| exact (HL s mo HP)].
  eapply STOT12_mono; [exact (HS s mo HP)|].
  intros a s' mo' [HK HR]. pose proof HK as (Es & HO & _).
  split; [exact (HQ a s mo s' mo' HP HK HR)| split; [rewrite Es; reflexivity| exact HO]].
Qed.

Lemma HA_keep : forall X Y s mo s' mo', HA X s mo -> KEEP s mo s' mo' -> HA Y s' mo'.
Proof. intros X Y s mo s' mo' H (_ & _ & E). unfold HA in *. rewrite E. exact H. Qed.

Lemma asan_dm : forall X n, 1 <= n <= PAIR_NMAX ->
  sspec PhiA (HA X) (al_dm alA n) (fun r s mo => exists b, r = Some b /\ HA ((b, n) :: X) s mo).
Proof.
  intros X n Hn. change (al_dm alA n) with (raw_mallocA n). unfold raw_mallocA.
  apply (sspec_of_SK _ _ _ (fun r => exists b, r = Some b)).
  - intros s mo HH. eapply SK_bind; [apply SK_malloc_k; [exact Hn| exact HH]|]. intros p s1 mo1 _ _.
    eapply SK_weak; [apply SK_ret|]. intros r ->. exists (bA p). reflexivity.
  - intros s mo HH. exact (raw_malloc_live n s mo Hn HH).
  - intros r s mo s' mo' HH HK (b & ->). exists b. split; [reflexivity| exact (HA_keep _ _ _ _ _ _ HH HK)].
Qed.

Lemma asan_gm : forall X n, 1 <= n <= PAIR_NMAX ->
  sspec PhiA (HA X) (al_gm alA n) (fun r s mo => exists p, r = Some p /\ HA ((fst p, n) :: X) s mo).
Proof.
  intros X n Hn. change (al_gm alA n) with (g_malloc_sA n). unfold g_malloc_sA.
  apply (sspec_of_SK _ _ _ (fun r => exists p, r = Some p)).
  - intros s mo HH. eapply SK_bind; [apply SK_malloc_k; [exact Hn| exact HH]|]. intros p s1 mo1 _ _.
    eapply SK_weak; [apply SK_ret|]. intros r ->. exists (bA p, p). reflexivity.
  - intros s mo HH. exact (g_malloc_live n s mo Hn HH).
  - intros r s mo s' mo' HH HK (p & ->). exists p. split; [reflexivity| exact (HA_keep _ _ _ _ _ _ HH HK)].
Qed.

Lemma asan_df : forall X b n, sspec PhiA (HA ((b, n) :: X)) (al_df alA b) (fun _ => HA X).
Proof.
  intros X b n. change (al_df alA b) with (raw_freeA b). unfold raw_freeA.
  apply (sspec_of_SK _ _ _ (fun _ => True)).
  - intros s mo _. apply SK_free_k.
  - intros s mo _. left. eexists _, _. apply free_live.
  - intros u s mo s' mo' HH HK _. exact (HA_keep _ _ _ _ _ _ HH HK).
Qed.

Lemma asan_gf : forall X p n, sspec PhiA (HA ((fst p, n) :: X)) (al_gf alA p) (fun _ => HA X).
Proof.
  intros X p n. change (al_gf alA p) with (g_free_sA p). unfold g_free_sA.
  apply (sspec_of_SK _ _ _ (fun _ => True)).
  - intros s mo _. apply SK_free_k.
  - intros s mo _. left. eexists _, _. apply free_live.
  - intros u s mo s' mo' HH HK _. exact (HA_keep _ _ _ _ _ _ HH HK).
Qed.

Lemma asan_perm : forall X Y s mo, Permutation X Y -> HA X s mo -> HA Y s mo.
Proof. intros X Y s mo _ H. exact H. Qed.

Lemma asan_so : forall X s mo so, HA X s mo -> HA X (Prog.set_so_ps so s) mo.
Proof. intros X s mo so H. exact H. Qed.

Lemma asan_obs : forall X s mo n rsp mo' evs, HA X s mo -> obs_node n -> PhiA n mo -> nstep_ok n mo rsp mo' evs ->
  HA X s mo'.
Proof.
  intros X s mo n rsp mo' evs H Hn _ [Hs _]. unfold HA, atop in *.
  rewrite (obs_vmmaps n mo rsp mo' evs Hn Hs). exact H.
Qed.

(** THE PREMISE: the ASan allocator satisfies A4's laws (r1: at A4 r4, no premise) *)
Theorem asan_laws : alloc_laws PhiA HA alA.
Proof.
  constructor;
    [exact asan_dm| exact asan_df| exact asan_gm| exact asan_gf| exact asan_perm| exact asan_so| exact asan_obs].
Qed.

(** [PhiA] restricts nothing, so A4's node-condition premise on the ASan side holds of every tree *)
Lemma tglob_PhiA : forall {R} (t : itree node R) mo, tglob nstep_ok PhiA t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo; cbn [tglob].
  - exact I.
  - split; [exact I|]. intros rsp mo' evs _. apply IH.
  - intros bs. apply IH.
Qed.

(** premise 3: the heap at the ASan start is the top bound, which unit-d's heap_entry gives as an equation
    (sp - stack_max_size = alloc_ceiling; RtPairPlain's kl_top) *)
Lemma HA_init : forall s mo, alloc_top (m_vmmaps mo) <= alloc_ceiling -> HA [] s mo.
Proof. intros s mo H. exact H. Qed.

End Laws.
