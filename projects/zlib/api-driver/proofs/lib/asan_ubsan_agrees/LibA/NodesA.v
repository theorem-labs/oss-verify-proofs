(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 ModelX MmXfer.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
(*            na5: the IO nodes' facts come from the interface file Iface/NodesIO (no Lib/Nodes or Fs unfolding here);
   [rstrip] is the shared Lib/Nodes [strip] of an answer ([ModelX.strip] of a model shadows the short name). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Iface Require Import NodesIO.
(*            m1: the memory nodes' facts (the model's brk / mmap / munmap / mprotect / madvise checks) come from the
   interface file Iface/NodesMem; its names stay visible to NodesA's users (Export). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Iface Require Export NodesMem.
Local Notation rstrip := Nodes.strip.
Local Notation nret_rstrip := Nodes.nret_strip.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Defs.
Variable NMAX : nat.

(* [comment removed for export] *)
Definition minvA (mo : Model) : Prop := minv (strip mo) /\ m_vm_materialized mo = [].

Lemma minvA_minv : forall mo, minvA mo -> minv (strip mo).
Proof. intros mo [H _]; exact H. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Definition mmap_fixed_repl (flags addr n : word) (mo : Model) : Model :=
  with_mmap_replacement flags addr n (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) addr n) mo).
Definition mmap_fixed_span_repl (flags addr n : word) (mo : Model) : Model :=
  with_mmap_replacement flags addr n (with_vmmaps (mmap_fixed_rw_span_next (m_vmmaps mo) addr n) mo).

Definition nslack (n : node) (mo : Model) : Prop :=
  match n with
  | NBrk req =>
      (*            na5: the #2049 brk budget reads the page-level growth ([brk_grow_bytes]), as MmXfer.check_brk_X *)
      robust NMAX (nonlazy_bytes mo + brk_grow_bytes (m_vmmaps mo) (Z_to_bv 64 req)) (vm_limit (m_vmmaps mo))
  | NMmap addr len prot flags =>
      let nZ := page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) in
      (mmap_noreserve_b (Z_to_bv 64 flags) = true \/ robust NMAX (nonlazy_bytes mo + nZ) (vm_limit (m_vmmaps mo)))
      /\ robust NMAX (nonlazy_bytes (mmap_fixed_repl (Z_to_bv 64 flags) (Z_to_bv 64 addr) (Z_to_bv 64 nZ) mo))
                (vm_limit (m_vmmaps mo))
      /\ robust NMAX (nonlazy_bytes (mmap_fixed_span_repl (Z_to_bv 64 flags) (Z_to_bv 64 addr) (Z_to_bv 64 nZ) mo))
                (vm_limit (m_vmmaps mo))   (* [comment removed for export] *)
  | NMprotect addr len prot =>
      robust NMAX (nonlazy_bytes (mprotect_model_next mo (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))))))
             (vm_limit (m_vmmaps mo))
  | _ => True
  end.


Definition nsafeA0 (n : node) (mo : Model) : Prop :=
  match n with
  | NMadvise addr len advice =>
      madvise_safe_bA (Z_to_bv 64 addr) (Z_to_bv 64 len) (int32 (Z_to_bv 64 advice)) (m_vmmaps mo) = true
  | NMmap addr len prot flags =>
      mmap_safeA_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                   (Z_to_bv 64 (-1)) (Z_to_bv 64 0) (m_vmmaps mo) = true
      (*            na1: as Lib/Nodes' nsafe NMmap: the e8396b0b check answers Unmodeled where the placement
         declines the hint (modeled and noaccess arms only). *)
      /\ (mmap_modeled_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true \/
          mmap_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
          place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
            (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false)
  | _ => nsafe n mo
  end.

Definition nsafeA (n : node) (mo : Model) : Prop := nsafeA0 n mo /\ nslack n mo.


Lemma nsafeA0_mmap_fixed_rw : forall addr len flags mo,
  mmap_fixed_rw_b (Z_to_bv 64 (PROT_READ + PROT_WRITE)) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  w_is0 (Z_to_bv 64 len) = false ->
  let nZ := page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) in
  0 < addr -> addr mod page_size = 0 -> addr + nZ <= alloc_top (m_vmmaps mo) ->
  (region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 nZ) = true /\
   map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 nZ) = true)
  \/ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 nZ) = true ->
  nsafeA0 (NMmap addr len (PROT_READ + PROT_WRITE) flags) mo.
Proof.
  intros addr len flags mo FRW NZ nZ A0 AL ACE RG. cbn [nsafeA0]. split; cycle 1.
  { (*            na1: a MAP_FIXED rw request is neither the modeled nor the noaccess arm *)
    intros HM. exfalso. unfold mmap_fixed_rw_b in FRW. apply andb_prop in FRW as [F _].
    apply andb_prop in F as [_ F]. apply Z.eqb_eq in F.
    destruct HM as [HM|HM]; [unfold mmap_modeled_b in HM | unfold mmap_noaccess_b in HM];
      apply andb_prop in HM as [HM _]; apply andb_prop in HM as [_ HM]; apply Z.eqb_eq in HM;
      rewrite F in HM; vm_compute in HM; lia. }
  pose proof (alloc_top_lt (m_vmmaps mo)) as TOP. unfold two_pow_64 in TOP.
  assert (AN : mmap_anon_b (Z_to_bv 64 flags) = true).
  { unfold mmap_fixed_rw_b in FRW. apply andb_prop in FRW as [F _]. apply andb_prop in F as [_ F]. apply Z.eqb_eq in F.
    unfold mmap_anon_b, mmap_flags_core in *. apply negb_true_iff, Z.eqb_neq. intros Z0.
    assert (T : Z.testbit (Z.ldiff (bv_unsigned (Z_to_bv 64 flags)) MAP_NORESERVE) 5 = true) by (rewrite F; reflexivity).
    rewrite Z.ldiff_spec in T. apply andb_prop in T as [T _].
    assert (T' : Z.testbit (Z.land (bv_unsigned (Z_to_bv 64 flags)) MAP_ANONYMOUS) 5 = true) by (rewrite Z.land_spec, T; reflexivity).
    rewrite Z0 in T'. discriminate. }
  (*            na2: [mmap_safeA_b] is an arm chain now; a MAP_FIXED rw request reaches its fixed rw arm *)
  assert (EM : mmap_modeled_b (Z_to_bv 64 (PROT_READ + PROT_WRITE)) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false).
  { unfold mmap_fixed_rw_b in FRW. apply andb_prop in FRW as [F _]. apply andb_prop in F as [_ F]. apply Z.eqb_eq in F.
    unfold mmap_modeled_b. rewrite F. vm_compute. reflexivity. }
  assert (EN : mmap_noaccess_b (Z_to_bv 64 (PROT_READ + PROT_WRITE)) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false)
    by (unfold mmap_noaccess_b; vm_compute; reflexivity).
  assert (EFN : mmap_fixed_noaccess_b (Z_to_bv 64 (PROT_READ + PROT_WRITE)) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false)
    by (unfold mmap_fixed_noaccess_b; vm_compute; reflexivity).
  unfold mmap_safeA_b. rewrite AN, NZ, EM, EN, EFN, FRW. change (mmap_off_aligned_b (Z_to_bv 64 0)) with true.
  cbn [negb]. unfold mmap_fixed_gateA_b. cbv zeta.
  assert (AU : bv_unsigned (Z_to_bv 64 addr) = addr)
    by (apply unsigned_lit; pose proof (page_round_up_Z_nonneg _ (proj1 (bv_unsigned_in_range 64 (Z_to_bv 64 len)))); lia).
  rewrite AU. fold nZ.
  destruct (Z.leb_spec two_pow_64 (addr + nZ)); [reflexivity|].
  rewrite (proj2 (Z.leb_le _ _) ACE). cbn [negb]. rewrite (proj2 (Z.eqb_eq _ _) AL). cbn [negb].
  rewrite (proj2 (Z.ltb_lt _ _) A0). cbn [negb].
  destruct RG as [[E1 E2]| E3]; [rewrite E1, E2; reflexivity| rewrite E3, orb_true_r; reflexivity].
Qed.

End Defs.

(* [comment removed for export] *)
Definition nstepA (n : node) (mo : Model) (eff : resp) (mo' : Model) (evs : list event) : Prop :=
  match n with
  | NMmap _ _ _ _ =>
      evs = [] /\
      match node_input n with
      | Some i => syscall_spec i mo (Ok eff mo' evs) /\ ~ spurious_refusal_cfg alloc_forced_cfg i mo eff
      | None => False
      end
  | _ => nstep n mo eff mo' evs
  end.

Definition nexitA : node -> Model -> word -> Model -> Prop := nexit.

(* [comment removed for export] *)
Definition fstepA (n : node) (rsp : resp) (R R' : footprint) : Prop :=
  match n with
  | NMmap addr len prot flags =>
      fp_le R R' /\
      (prot = PROT_READ + PROT_WRITE ->
       bv_unsigned (eff_ret rsp) mod page_size = 0 ->
       rng R' (bv_unsigned (eff_ret rsp)) (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))))
  | NMunmap addr len =>
      forall b (j : nat), R b j ->
        (b + Z.of_nat j <= bv_unsigned (Z_to_bv 64 addr) \/
         bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) <= b) -> R' b j
  (*            (                     item 1): madvise(MADV_DONTNEED) gives the range's pages back, so the footprint
     may drop the advised range, as at NMunmap. The model answers only MADV_DONTNEED (Lib/Nodes LN1), so the clause
     does not test the advice *)
  | NMadvise addr len _ =>
      forall b (j : nat), R b j ->
        (b + Z.of_nat j <= bv_unsigned (Z_to_bv 64 addr) \/
         bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) <= b) -> R' b j
  | NBrk _ | NMprotect _ _ _ => fp_le R R'
  | _ => R' = R
  end.

Lemma fstepA_id : forall n rsp R,
  match n with NMmap _ _ _ _ | NMunmap _ _ | NMadvise _ _ _ | NBrk _ | NMprotect _ _ _ => False | _ => True end ->
  fstepA n rsp R R.
Proof. intros n rsp R H; destruct n; try destruct H; reflexivity. Qed.

(* [comment removed for export] *)
Lemma fstepA_rng : forall n rsp R R' lo len,
  match n with NMunmap _ _ | NMadvise _ _ _ => False | _ => True end ->
  fstepA n rsp R R' -> rng R lo len -> rng R' lo len.
Proof.
  intros n rsp R R' lo len Hn HF HR. destruct n; try destruct Hn; cbn in HF;
    try (subst R'; exact HR); try (eapply rng_fp_le; [| exact HR]); try exact HF. exact (proj1 HF).
Qed.

Lemma fstepA_munmap_rng : forall addr len rsp R R' lo l,
  fstepA (NMunmap addr len) rsp R R' -> rng R lo l ->
  (lo + l <= bv_unsigned (Z_to_bv 64 addr) \/
   bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) <= lo) ->
  rng R' lo l.
Proof.
  intros addr len rsp R R' lo l HF (A & B & HR) HD. split; [exact A|]. split; [exact B|].
  intros b j Hb Hj. apply HF; [apply HR; assumption| lia].
Qed.

(** a footprint range apart from a madvise(MADV_DONTNEED) range survives it (fstepA_munmap_rng's twin) *)
Lemma fstepA_madvise_rng : forall addr len adv rsp R R' lo l,
  fstepA (NMadvise addr len adv) rsp R R' -> rng R lo l ->
  (lo + l <= bv_unsigned (Z_to_bv 64 addr) \/
   bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) <= lo) ->
  rng R' lo l.
Proof.
  intros addr len adv rsp R R' lo l HF (A & B & HR) HD. split; [exact A|]. split; [exact B|].
  intros b j Hb Hj. apply HF; [apply HR; assumption| lia].
Qed.

Lemma fstepA_mmap_grant : forall addr len flags rsp R R',
  fstepA (NMmap addr len (PROT_READ + PROT_WRITE) flags) rsp R R' ->
  bv_unsigned (eff_ret rsp) mod page_size = 0 ->
  rng R' (bv_unsigned (eff_ret rsp)) (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))).
Proof. intros addr len flags rsp R R' [_ H] Hal. apply H; [reflexivity| exact Hal]. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*            na4: the old Lib/Nodes [cstr_len] (not in the shared port         ), verbatim *)
Definition cstr_len (path : list byte) : nat := Nat.min (S (length path)) path_max.

Section AtNodeA.
Variable segs : list Segment.

(* [comment removed for export] *)
Definition ncov (n : node) (RNG : footprint) (ms : machine_state) : Prop :=
  match n with
  | NWrite fd bs => rng RNG (bv_unsigned (areg ms 11)) (Z.of_nat (length bs))
  (*            na5: the driver's open is NOpenR on the shared port; its copy-ins lie in the name and its NUL *)
  | NOpenR path => rng RNG (bv_unsigned (areg ms 11)) (Z.of_nat (S (length path)))
  | NRead fd buf count => rng RNG buf count
  | _ => True
  end.

(* route 2 (         ,           , note rngprice): an empty iovec needs no footprint (lps reads none of its bytes;
   iov_prefix_cov skips it), so musl's f->write(f, 0, 0) writev asks nothing at address 0 *)
Definition at_nodeA (n : node) (RNG : footprint) (ms : machine_state) : Prop :=
  match n with
  | NWritev fd bufs =>
      ms_svc_pending ms = Some (Z_to_bv 64 66) /\
      (fd = 1 \/ fd = 2) /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 12 = Z_to_bv 64 (Z.of_nat (length bufs)) /\
      (1 <= length bufs <= 1024)%nat /\
      Z.of_nat (length (concat bufs)) <= max_write /\
      bv_unsigned (areg ms 11) + 16 * Z.of_nat (length bufs) <= TASK_SIZE /\   (* [comment removed for export] *)
      ms_rom ms = seg_rom segs /\
      rng RNG (bv_unsigned (areg ms 11)) (16 * Z.of_nat (length bufs)) /\
      exists iovs : list (word * word),
        bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (iovec_bytes iovs) /\
        Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                               bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE /\   (* [comment removed for export] *)
                               bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs /\
                               (bs = [] \/ rng RNG (bv_unsigned (fst iov)) (Z.of_nat (length bs)))) iovs bufs
  | NMmap addr len prot flags =>
      ms_svc_pending ms = Some (Z_to_bv 64 222) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len /\
      areg ms 12 = Z_to_bv 64 prot /\ areg ms 13 = Z_to_bv 64 flags /\
      areg ms 14 = Z_to_bv 64 (-1) /\ areg ms 15 = Z_to_bv 64 0
  (* LN1: the write-create opens and unlinkat are not in the ASan programs' kit *)
  | NOpenF _ _ | NUnlinkat _ _ => False
  (*            na5: the v5 harness's no-follow open and the shared port's gzio / fstat / getcwd nodes are not in
     the api driver's ASan kit (its open is NOpenR) *)
  | NOpen _ | NWriteF _ _ | NLseek _ _ _ | NFcntl _ | NCloseNeg | NWriteR _ _ | NFstat _ _ | NGetcwd _ _ => False
  (*            (W8's ReleaseMemoryPagesToOS,          's asys1 shape): madvise reads no memory; its one effectful
     answer zero-fills [addr, addr + page_round_up len), which the caller has in its footprint *)
  | NMadvise addr len _ => at_node segs n ms /\ rng RNG addr len
  | _ => at_node segs n ms /\ ncov n RNG ms
  end.

(* [comment removed for export] *)
Lemma at_nodeA_at_node : forall n RNG ms,
  match n with NMmap _ _ _ _ => False | _ => True end ->
  at_nodeA n RNG ms -> at_node segs n ms.
Proof.
  intros n RNG ms Hn H. destruct n; try destruct Hn; try exact (proj1 H); try contradiction.
  (*            na5: writev through NodesIO.at_node_writev_intro (the shared at_node's order and bounds) *)
  cbn [at_nodeA] in H. destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _ & iovs & Hi & HF).
  pose proof max_write_lt as (W1 & W2 & W3 & W4). rewrite TASK_SIZE_val in H7.
  apply (at_node_writev_intro segs ms fd bufs iovs H1 H2 H3 H4 H5 ltac:(lia) H8 H7 Hi).
  eapply Forall2_impl; [| exact HF]. cbn. intros a b (X & X2 & Y & _). rewrite TASK_SIZE_val in X2. auto.
Qed.

Lemma at_nodeA_pending : forall n RNG ms, at_nodeA n RNG ms -> ms_svc_pending ms <> None.
Proof.
  intros n RNG ms H.
  assert (Hx : exists x8, ms_svc_pending ms = Some x8).
  { destruct n; cbn [at_nodeA at_node] in H;
      first [ contradiction
            | destruct H as [[[X|X] _] _]; eexists; exact X
            | destruct H as [[X _] _]; eexists; exact X
            | destruct H as [X _]; eexists; exact X ]. }
  destruct Hx as [x8 ->]. discriminate.
Qed.

End AtNodeA.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma materialize_nil : forall m, materialize_model_accesses m [] = Some m.
Proof.
  intros m. unfold materialize_model_accesses, materialize_accesses, newly_materialized_pages. cbn.
  f_equal. apply MX_mat.
Qed.

Section Kit.
Variable segs : list Segment.
Variable NMAX : nat.

(* [comment removed for export] *)
Definition succ_ok (A : alw) (n : node) (mo mo_ : Model) (eff : resp) (moX : Model) (evs : list event) : Prop :=
  exists mo' moY,
    nstepA n mo (rstrip eff) mo' evs /\
    materialize_model_accesses moX (syscall_effect_accesses eff) = Some moY /\
    mrel A mo' moY.

Lemma kit_complete : forall A n ms mo mo_ x8,
  ms_svc_pending ms = Some x8 -> m_halted mo_ = None ->
  (forall eff moX evs, check_syscall (sys_input segs ms x8) eff mo_ = CheckOk moX evs -> succ_ok A n mo mo_ eff moX evs) ->
  (forall eff, check_syscall (sys_input segs ms x8) eff mo_ <> CheckUnmodeled) ->
  (forall eff mo' evs, nstepA n mo eff mo' evs -> m_halted mo' = None) ->
  forall evs X, sstep segs (mkCfg ms mo_) evs X ->
    exists rsp mo' mo_', X = SNext (mkCfg (nret ms rsp) mo_') /\ nstepA n mo rsp mo' evs /\ mrel A mo' mo_'.
Proof.
  intros A n ms mo mo_ x8 Hsvc Hh Hok Hnu Hhalt evs X Hss.
  destruct (sstep_svc_inv segs _ _ _ _ _ Hsvc Hss)
    as [(eff & moX & mo_'' & Hs & Hh' & Hmat & ->) | [(eff & moX & evs1 & Hs & Hh' & Hmat & -> & ->)
       | [(eff & moX & evs0 & code & Hs & Hh' & -> & ->) | [(eff & moX & evs0 & sig & Hs & Hk' & -> & ->) | (Hs & -> & ->)]]]].
  - apply check_syscall_ok_iff in Hs. destruct (Hok _ _ _ Hs) as (mo' & moY & Hn & HmatY & MR).
    rewrite HmatY in Hmat. injection Hmat as <-.
    exists (rstrip eff), mo', moY. rewrite nret_rstrip. auto.
  - exfalso. apply check_syscall_ok_iff in Hs. destruct (Hok _ _ _ Hs) as (mo' & moY & Hn & HmatY & MR). congruence.
  - exfalso. apply check_syscall_ok_iff in Hs. destruct (Hok _ _ _ Hs) as (mo' & moY & Hn & HmatY & (SB & _)).
    pose proof (Hhalt _ _ _ Hn) as Hh0.
    pose proof (materialize_model_accesses_frame _ _ _ HmatY) as (_ & _ & _ & _ & _ & PR & _).
    pose proof (same_but_mat_halted _ _ SB) as E. unfold m_halted in *. rewrite PR in E. congruence.
  - (* [comment removed for export] *)
    exfalso. apply check_syscall_ok_iff in Hs. destruct (Hok _ _ _ Hs) as (mo' & moY & Hn & HmatY & (SB & _)).
    pose proof (Hhalt _ _ _ Hn) as Hh0.
    pose proof (materialize_model_accesses_frame _ _ _ HmatY) as (_ & _ & _ & _ & _ & PR & _).
    pose proof (same_but_mat_halted _ _ SB) as E. apply (killed_not_running _ _ Hk').
    unfold m_halted in *. rewrite PR in E. congruence.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hs. exact (Hnu _ Hs).
Qed.

Lemma kit_sound : forall A n ms mo mo_ x8,
  ms_svc_pending ms = Some x8 -> m_halted mo_ = None ->
  (forall eff moX evs, check_syscall (sys_input segs ms x8) eff mo_ = CheckOk moX evs -> succ_ok A n mo mo_ eff moX evs) ->
  (forall eff mo' evs, nstepA n mo eff mo' evs ->
     exists effk moX, check_syscall (sys_input segs ms x8) effk mo_ = CheckOk moX evs /\ rstrip effk = eff) ->
  (forall eff mo' evs, nstepA n mo eff mo' evs -> m_halted mo' = None) ->
  (* [comment removed for export] *)
  (forall eff mo1 mo2 evs1 evs2, nstepA n mo eff mo1 evs1 -> nstepA n mo eff mo2 evs2 -> mo1 = mo2) ->
  forall eff mo' evs, nstepA n mo eff mo' evs ->
    exists mo_', sstep segs (mkCfg ms mo_) evs (SNext (mkCfg (nret ms eff) mo_')) /\ mrel A mo' mo_'.
Proof.
  intros A n ms mo mo_ x8 Hsvc Hh Hok Hcpl Hhalt Hdet eff mo' evs Hn.
  destruct (Hcpl _ _ _ Hn) as (effk & moX & Hck & Hst).
  destruct (Hok _ _ _ Hck) as (mo1 & moY & Hn1 & HmatY & MR). rewrite Hst in Hn1.
  pose proof (Hdet _ _ _ _ _ Hn Hn1) as <-.
  exists moY. split; [|exact MR].
  rewrite <- Hst, nret_rstrip. unfold nret.
  assert (HhX : m_halted moX = None).
  { destruct MR as (SB & _). pose proof (Hhalt _ _ _ Hn).
    pose proof (materialize_model_accesses_frame _ _ _ HmatY) as (_ & _ & _ & _ & _ & PR & _).
    pose proof (same_but_mat_halted _ _ SB) as E. unfold m_halted in *. rewrite PR in E. congruence. }
  eapply sstep_syscall; [exact Hh| exact Hsvc| apply check_syscall_ok_iff; exact Hck| exact HhX| exact HmatY].
Qed.

Lemma kit_progress : forall A n ms mo mo_ x8,
  ms_svc_pending ms = Some x8 ->
  (forall eff moX evs, check_syscall (sys_input segs ms x8) eff mo_ = CheckOk moX evs -> succ_ok A n mo mo_ eff moX evs) ->
  (forall eff, check_syscall (sys_input segs ms x8) eff mo_ <> CheckUnmodeled) ->
  exists rsp mo' evs, nstepA n mo rsp mo' evs.
Proof.
  intros A n ms mo mo_ x8 Hsvc Hok Hnu.
  pose proof (receptive (sys_input segs ms x8) mo_) as Hr.
  destruct (syscall_spec_witness (sys_input segs ms x8) mo_) as [eff moX evs|] eqn:E.
  - apply check_syscall_ok_iff in Hr. destruct (Hok _ _ _ Hr) as (mo' & moY & Hn & _). eauto.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr. exact (Hnu _ Hr).
Qed.

(* [comment removed for export] *)
Lemma succ_ok_nil : forall A n mo mo_ eff moX mo' evs,
  nstepA n mo (rstrip eff) mo' evs ->
  syscall_effect_accesses eff = [] ->
  mrel A mo' moX ->
  succ_ok A n mo mo_ eff moX evs.
Proof.
  intros A n mo mo_ eff moX mo' evs Hn Hacc MR. exists mo', moX. split; [exact Hn|]. split; [|exact MR].
  rewrite Hacc. apply materialize_nil.
Qed.

Lemma succ_ok_acct : forall A RNG n mo mo_ eff moX mo' evs,
  nstepA n mo (rstrip eff) mo' evs ->
  m_vm_materialized mo' = [] -> same_but_mat mo' moX ->
  (* [comment removed for export] *)
  m_vmmaps moX = m_vmmaps mo_ -> m_vm_lazy moX = m_vm_lazy mo_ -> m_vm_materialized moX = m_vm_materialized mo_ ->
  ainv (m_vm_lazy mo_) A NMAX mo_ ->
  footprint_ok (m_vm_lazy mo_) A RNG -> Forall (acc_in RNG) (syscall_effect_accesses eff) ->
  succ_ok A n mo mo_ eff moX evs.
Proof.
  intros A RNG n mo mo_ eff moX mo' evs Hn CAN SB VM LZ MT INV FOK FA.
  assert (INVX : ainv (m_vm_lazy mo_) A NMAX moX).
  { destruct INV as [L1 L2 L3 L4 L5]. constructor; rewrite ?LZ, ?MT, ?VM; auto.
    unfold nonlazy_bytes in *. rewrite VM, LZ. exact L5. }
  destruct (account_ok (m_vm_lazy mo_) A NMAX moX (syscall_effect_accesses eff) INVX
              (accesses_ok_of_footprint _ _ _ _ FOK FA)) as (moY & HmatY & INVY & SBY).
  exists mo', moY. split; [exact Hn|]. split; [exact HmatY|].
  split; [eapply same_but_mat_trans; eauto|]. split; [exact CAN|].
  destruct INVY as [_ ND AL _ _]. auto.
Qed.

(* forced-only port: the kit over the filtered step. *)
Lemma succ_ok_halted : forall A n mo mo_ eff moX evs,
  succ_ok A n mo mo_ eff moX evs ->
  (forall eff' mo' evs', nstepA n mo eff' mo' evs' -> m_halted mo' = None) -> m_halted moX = None.
Proof.
  intros A n mo mo_ eff moX evs (mo' & moY & Hn & HmatY & MR) Hh.
  destruct MR as (SB & _). pose proof (Hh _ _ _ Hn) as Hh'.
  pose proof (materialize_model_accesses_frame _ _ _ HmatY) as (_ & _ & _ & _ & _ & PR & _).
  pose proof (same_but_mat_halted _ _ SB) as E. unfold m_halted in *. rewrite PR in E. congruence.
Qed.

Lemma kit_complete_cfg : forall A n ms mo mo_ x8,
  ms_svc_pending ms = Some x8 -> m_halted mo_ = None ->
  (forall eff moX evs, check_syscall (sys_input segs ms x8) eff mo_ = CheckOk moX evs ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo_ eff -> succ_ok A n mo mo_ eff moX evs) ->
  (forall eff, check_syscall (sys_input segs ms x8) eff mo_ <> CheckUnmodeled) ->
  (forall eff moX evs, check_syscall (sys_input segs ms x8) eff mo_ = CheckOk moX evs -> m_halted moX = None) ->
  forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo_) evs X ->
    exists rsp mo' mo_', X = SNext (mkCfg (nret ms rsp) mo_') /\ nstepA n mo rsp mo' evs /\ mrel A mo' mo_'.
Proof.
  intros A n ms mo mo_ x8 Hsvc Hh Hok Hnu Hhalt0 evs X Hss.
  destruct (sstep_cfg_svc_inv segs alloc_forced_cfg ms mo_ x8 evs X Hsvc Hss)
    as [(eff & moX & mo_'' & Hs & Hns & Hh' & Hmat & ->) | [(eff & moX & evs1 & Hs & Hns & Hh' & Hmat & -> & ->)
       | [(eff & moX & evs0 & code & Hs & Hh' & _ & -> & ->) | [(eff & moX & evs0 & sig & Hs & Hk' & -> & ->) | (Hs & -> & ->)]]]].
  - apply check_syscall_ok_iff in Hs. destruct (Hok _ _ _ Hs Hns) as (mo' & moY & Hn & HmatY & MR).
    rewrite HmatY in Hmat. injection Hmat as <-.
    exists (rstrip eff), mo', moY. rewrite nret_rstrip. auto.
  - exfalso. apply check_syscall_ok_iff in Hs. destruct (Hok _ _ _ Hs Hns) as (mo' & moY & Hn & HmatY & MR). congruence.
  - exfalso. apply check_syscall_ok_iff in Hs. apply Hhalt0 in Hs. congruence.
  - exfalso. apply check_syscall_ok_iff in Hs. apply Hhalt0 in Hs. exact (killed_not_running _ _ Hk' Hs).
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hs. exact (Hnu _ Hs).
Qed.

Lemma kit_sound_cfg : forall A n ms mo mo_ x8,
  ms_svc_pending ms = Some x8 -> m_halted mo_ = None ->
  (forall eff moX evs, check_syscall (sys_input segs ms x8) eff mo_ = CheckOk moX evs ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo_ eff -> succ_ok A n mo mo_ eff moX evs) ->
  (forall eff mo' evs, nstepA n mo eff mo' evs ->
     exists effk moX, check_syscall (sys_input segs ms x8) effk mo_ = CheckOk moX evs /\ rstrip effk = eff
                      /\ ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo_ effk) ->
  (forall eff mo' evs, nstepA n mo eff mo' evs -> m_halted mo' = None) ->
  (forall eff mo1 mo2 evs1 evs2, nstepA n mo eff mo1 evs1 -> nstepA n mo eff mo2 evs2 -> mo1 = mo2) ->
  forall eff mo' evs, nstepA n mo eff mo' evs ->
    exists mo_', sstep_cfg segs alloc_forced_cfg (mkCfg ms mo_) evs (SNext (mkCfg (nret ms eff) mo_')) /\ mrel A mo' mo_'.
Proof.
  intros A n ms mo mo_ x8 Hsvc Hh Hok Hcpl Hhalt Hdet eff mo' evs Hn.
  destruct (Hcpl _ _ _ Hn) as (effk & moX & Hck & Hst & Hns).
  destruct (Hok _ _ _ Hck Hns) as (mo1 & moY & Hn1 & HmatY & MR). rewrite Hst in Hn1.
  pose proof (Hdet _ _ _ _ _ Hn Hn1) as <-.
  exists moY. split; [|exact MR].
  rewrite <- Hst, nret_rstrip. unfold nret.
  assert (HhX : m_halted moX = None).
  { destruct MR as (SB & _). pose proof (Hhalt _ _ _ Hn).
    pose proof (materialize_model_accesses_frame _ _ _ HmatY) as (_ & _ & _ & _ & _ & PR & _).
    pose proof (same_but_mat_halted _ _ SB) as E. unfold m_halted in *. rewrite PR in E. congruence. }
  eapply sstep_cfg_syscall; [exact Hh| exact Hsvc| apply check_syscall_ok_iff; exact Hck| exact Hns| exact HhX| exact HmatY].
Qed.

Lemma kit_progress_cfg : forall A n ms mo mo_ x8,
  ms_svc_pending ms = Some x8 ->
  (forall eff moX evs, check_syscall (sys_input segs ms x8) eff mo_ = CheckOk moX evs ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo_ eff -> succ_ok A n mo mo_ eff moX evs) ->
  (forall eff, check_syscall (sys_input segs ms x8) eff mo_ <> CheckUnmodeled) ->
  exists rsp mo' evs, nstepA n mo rsp mo' evs.
Proof.
  intros A n ms mo mo_ x8 Hsvc Hok Hnu.
  pose proof (receptive (sys_input segs ms x8) mo_) as Hr.
  destruct (syscall_spec_witness (sys_input segs ms x8) mo_) as [eff moX evs|] eqn:E.
  - destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hs2 & Hns2).
    apply check_syscall_ok_iff in Hs2. destruct (Hok _ _ _ Hs2 Hns2) as (mo' & moY & Hn & _). eauto.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr. exact (Hnu _ Hr).
Qed.

End Kit.

(** The filter reads an input through its number, its first argument (brk's request), the model's VM ledger
    (brk's old break) and which effects the spec admits: two inputs at two models that agree on those
    filter alike (forced-only port). *)
Lemma spurious_iff_X : forall cfg i1 i2 m1 m2 eff,
  in_sysno i1 = in_sysno i2 -> in_arg i1 0 = in_arg i2 0 -> m_vmmaps m1 = m_vmmaps m2 ->
  (forall e, (exists m' evs, check_syscall i1 e m1 = CheckOk m' evs) <->
             (exists m' evs, check_syscall i2 e m2 = CheckOk m' evs)) ->
  spurious_refusal_cfg cfg i1 m1 eff <-> spurious_refusal_cfg cfg i2 m2 eff.
Proof.
  intros cfg i1 i2 m1 m2 eff Hno Ha0 Hvm Hc.
  assert (Hr : forall r, refusal_b i1 m1 r = refusal_b i2 m2 r).
  { intros r. unfold refusal_b, brk_refusal_b. rewrite Hno, Ha0, Hvm. reflexivity. }
  unfold spurious_refusal_cfg, injected_family_off. rewrite Hno. split.
  - intros (H1 & H2 & (eff' & m' & evs' & Hs & Hnr)). split; [exact H1|]. split; [rewrite <- Hr; exact H2|].
    apply check_syscall_ok_iff in Hs. destruct (proj1 (Hc eff') (ex_intro _ m' (ex_intro _ evs' Hs))) as (m2' & evs2 & Hs2).
    exists eff', m2', evs2. split; [apply check_syscall_ok_iff; exact Hs2| rewrite <- Hr; exact Hnr].
  - intros (H1 & H2 & (eff' & m' & evs' & Hs & Hnr)). split; [exact H1|]. split; [rewrite Hr; exact H2|].
    apply check_syscall_ok_iff in Hs. destruct (proj2 (Hc eff') (ex_intro _ m' (ex_intro _ evs' Hs))) as (m1' & evs1 & Hs1).
    exists eff', m1', evs1. split; [apply check_syscall_ok_iff; exact Hs1| rewrite Hr; exact Hnr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma cov_one : forall RNG (a : word) (k : nat) len,
  rng RNG (bv_unsigned a) len -> Z.of_nat k <= len -> Forall (acc_in RNG) [(a, k)].
Proof.
  intros RNG a k len HR Hk. constructor; [|constructor].
  eapply rng_acc_var; [exact HR|]. lia.
Qed.

(* [comment removed for export] *)
Ltac dispatch K :=
  lazymatch K with
  | 64 => rewrite check_syscall_write by (apply sysno_lit; lia)
  | 66 => rewrite check_syscall_writev by (apply sysno_lit; lia)
  | 56 => rewrite check_syscall_openat by (apply sysno_lit; lia)
  | 63 => rewrite check_syscall_read by (apply sysno_lit; lia)
  | 57 => rewrite check_syscall_close by (apply sysno_lit; lia)
  | 29 => rewrite check_syscall_ioctl by (apply sysno_lit; lia)
  | 96 => rewrite check_syscall_set_tid_address by (apply sysno_lit; lia)
  | 93 => rewrite check_syscall_exit by (apply sysno_lit; lia)
  | 94 => rewrite check_syscall_exit_group by (apply sysno_lit; lia)
  | 214 => rewrite check_syscall_brk by (apply sysno_lit; lia)
  | 222 => rewrite check_syscall_mmap by (apply sysno_lit; lia)
  | 215 => rewrite check_syscall_munmap by (apply sysno_lit; lia)
  | 226 => rewrite check_syscall_mprotect by (apply sysno_lit; lia)
  | 233 => rewrite check_syscall_madvise by (apply sysno_lit; lia)
  end;
  rewrite ?in_a0_si, ?in_a1_si, ?in_a2_si, ?in_a3_si, ?in_a4_si, ?in_a5_si.

Ltac dispatch_pure K :=
  lazymatch K with
  | 214 => rewrite check_syscall_brk by reflexivity
  | 222 => rewrite check_syscall_mmap by reflexivity
  | 215 => rewrite check_syscall_munmap by reflexivity
  | 226 => rewrite check_syscall_mprotect by reflexivity
  | 233 => rewrite check_syscall_madvise by reflexivity
  end; cbn [in_arg in_args nth pure_input].

Lemma cov_one_lit : forall RNG (a : Z) (k : nat) len,
  rng RNG a len -> 0 <= a < 2^64 -> Z.of_nat k <= len -> Forall (acc_in RNG) [(Z_to_bv 64 a, k)].
Proof.
  intros RNG a k len HR Ha Hk. constructor; [|constructor].
  unfold acc_in. cbn [fst snd]. rewrite unsigned_lit by lia. destruct HR as (_ & _ & H'). apply H'; lia.
Qed.


Section PerNodeA.
Variable segs : list Segment.
Variable NMAX : nat.

(* [comment removed for export] *)
Definition node_factsA (A : alw) (RNG : footprint) (ms : machine_state) (mo mo_ : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff moX evs, check_syscall (sys_input segs ms x8) eff mo_ = CheckOk moX evs -> succ_ok A n mo mo_ eff moX evs) /\
  (forall eff mo' evs, nstepA n mo eff mo' evs ->
     exists effk moX, check_syscall (sys_input segs ms x8) effk mo_ = CheckOk moX evs /\ rstrip effk = eff) /\
  (forall eff, check_syscall (sys_input segs ms x8) eff mo_ <> CheckUnmodeled) /\
  (forall eff mo' evs, nstepA n mo eff mo' evs -> m_halted mo' = None /\ minvA mo') /\
  (forall eff mo1 mo2 evs1 evs2, nstepA n mo eff mo1 evs1 -> nstepA n mo eff mo2 evs2 -> mo1 = mo2).

(** [node_factsA] over the filtered relation (forced-only port). *)
Definition node_factsA_fo (A : alw) (RNG : footprint) (ms : machine_state) (mo mo_ : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff moX evs, check_syscall (sys_input segs ms x8) eff mo_ = CheckOk moX evs ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo_ eff -> succ_ok A n mo mo_ eff moX evs) /\
  (forall eff mo' evs, nstepA n mo eff mo' evs ->
     exists effk moX, check_syscall (sys_input segs ms x8) effk mo_ = CheckOk moX evs /\ rstrip effk = eff
                      /\ ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo_ effk) /\
  (forall eff, check_syscall (sys_input segs ms x8) eff mo_ <> CheckUnmodeled) /\
  (forall eff moX evs, check_syscall (sys_input segs ms x8) eff mo_ = CheckOk moX evs -> m_halted moX = None) /\
  (forall eff mo' evs, nstepA n mo eff mo' evs -> m_halted mo' = None /\ minvA mo') /\
  (forall eff mo1 mo2 evs1 evs2, nstepA n mo eff mo1 evs1 -> nstepA n mo eff mo2 evs2 -> mo1 = mo2).

Lemma node_factsA_fo_of_node_factsA : forall A RNG ms mo mo_ n,
  (forall x8, ms_svc_pending ms = Some x8 -> injected_family_off alloc_forced_cfg (sys_input segs ms x8) = false) ->
  node_factsA A RNG ms mo mo_ n -> node_factsA_fo A RNG ms mo mo_ n.
Proof.
  intros A RNG ms mo mo_ n Hon (x8 & Hsvc & Hok & Hcpl & Hnu & Hpres & Hdet).
  pose proof (Hon x8 Hsvc) as Hoff.
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split; [|split]]]].
  - intros eff moX evs Hc _. exact (Hok _ _ _ Hc).
  - intros eff mo' evs Hn. destruct (Hcpl _ _ _ Hn) as (effk & moX & Hc & Hs).
    exists effk, moX. split; [exact Hc|]. split; [exact Hs|]. apply spurious_refusal_family_on. exact Hoff.
  - exact Hnu.
  - intros eff moX evs Hc. apply (succ_ok_halted A n mo mo_ eff moX evs (Hok _ _ _ Hc)).
    intros eff' mo' evs' Hn. exact (proj1 (Hpres _ _ _ Hn)).
  - exact Hpres.
  - exact Hdet.
Qed.

(* [comment removed for export] *)
Section Common.
  Variables (A : alw) (RNG : footprint) (ms : machine_state) (mo mo_ : Model).
  Hypothesis Hh : m_halted mo = None.
  Hypothesis Hminv : minvA mo.
  Hypothesis MR : mrel A mo mo_.
  Hypothesis INV : ainv (m_vm_lazy mo) A NMAX mo_.
  Hypothesis FOK : footprint_ok (m_vm_lazy mo) A RNG.

  Let matl := m_vm_materialized mo_.
  Lemma mo__MX : mo_ = MX mo matl.
  Proof. exact (proj1 MR). Qed.
  Lemma CAN : m_vm_materialized mo = [].
  Proof. exact (proj1 (proj2 MR)). Qed.
  Lemma MINV_ : minv (strip mo_).
  Proof. rewrite mo__MX, strip_MX. exact (proj1 Hminv). Qed.
  Lemma MINV : minv (strip mo).
  Proof. exact (proj1 Hminv). Qed.
  Lemma Hh_ : m_halted mo_ = None.
  Proof. rewrite mo__MX, m_halted_MX. exact Hh. Qed.

  (* [comment removed for export] *)
  Lemma succ_ok_neutral : forall n eff mo' evs,
    nstepA n mo (rstrip eff) mo' evs ->
    m_vm_materialized mo' = [] -> m_vmmaps mo' = m_vmmaps mo -> m_vm_lazy mo' = m_vm_lazy mo ->
    Forall (acc_in RNG) (syscall_effect_accesses eff) ->
    succ_ok A n mo mo_ eff (MX mo' matl) evs.
  Proof.
    intros n eff mo' evs Hn CAN' VM LZ FA.
    eapply (succ_ok_acct NMAX A RNG); [exact Hn| exact CAN'| apply same_but_mat_MX| | | | | |].
    - rewrite m_vmmaps_MX, VM, mo__MX, m_vmmaps_MX. reflexivity.
    - rewrite m_vm_lazy_MX, LZ, mo__MX, m_vm_lazy_MX. reflexivity.
    - rewrite m_vm_materialized_MX. reflexivity.
    - rewrite mo__MX, m_vm_lazy_MX. rewrite <- mo__MX. exact INV.
    - rewrite mo__MX, m_vm_lazy_MX. exact FOK.
    - exact FA.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (*            na5: the IO nodes (write, writev, read, the driver's open NOpenR, close, ioctl, set_tid_address)
     through the interface Iface/NodesIO: its [node_factsS] at the abstract model [mo] (steps, frame, invariant,
     one model per answer) and at the materialized model [mo_] (the kernel's answers), moved across the
     materialization list by [io_nstep_MX].  No Lib/Nodes, RelSpec or Fs definition is unfolded here. *)
  Lemma nstepA_io : forall n eff mo1 mo2 evs, io_node n -> nstepA n mo1 eff mo2 evs <-> nstep n mo1 eff mo2 evs.
  Proof. intros n eff mo1 mo2 evs Hn. destruct n; try contradiction; reflexivity. Qed.

  Lemma io_factsA : forall n (AC : word * nat -> Prop),
    io_node n -> (forall ac, AC ac -> acc_in RNG ac) ->
    node_factsS segs AC ms mo n -> node_factsS segs AC ms mo_ n ->
    node_factsA A RNG ms mo mo_ n.
  Proof.
    intros n AC Hio HAC (x8 & Hsvc & _ & _ & _ & Hpres & Hdet) (x8' & Hsvc' & Hok_ & Hcpl_ & Hnu_ & _ & _).
    rewrite Hsvc in Hsvc'. injection Hsvc' as <-.
    exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
    - intros eff moX evs HC. apply check_syscall_ok_iff in HC. destruct (Hok_ _ _ _ HC) as [Hn HA].
      rewrite mo__MX in Hn. apply (io_nstep_MX _ _ _ _ _ _ Hio) in Hn as (mo' & Hn & ->).
      destruct (Hpres _ _ _ Hn) as [_ (VM & LZ & MT & _)].
      apply succ_ok_neutral.
      + apply nstepA_io; [exact Hio| exact Hn].
      + rewrite MT. exact CAN.
      + exact VM.
      + exact LZ.
      + eapply Forall_impl; [exact HAC| exact HA].
    - intros eff mo' evs Hn. apply (nstepA_io _ _ _ _ _ Hio) in Hn.
      assert (Hn_ : nstep n mo_ eff (MX mo' matl) evs).
      { rewrite mo__MX. apply (io_nstep_MX _ _ _ _ _ _ Hio). exists mo'. split; [exact Hn| reflexivity]. }
      destruct (Hcpl_ _ _ _ Hn_) as (effk & Hst & Hs). exists effk, (MX mo' matl).
      split; [apply check_syscall_ok_iff; exact Hs| exact Hst].
    - intros eff HC. apply Hnu_. exact (proj1 (check_syscall_err_iff _ _ _) HC).
    - intros eff mo' evs Hn. apply (nstepA_io _ _ _ _ _ Hio) in Hn.
      destruct (Hpres _ _ _ Hn) as [Hm' (_ & _ & MT & HH)].
      split; [rewrite HH; exact Hh|]. split; [exact Hm'| rewrite MT; exact CAN].
    - intros eff mo1 mo2 evs1 evs2 H1 H2. apply (nstepA_io _ _ _ _ _ Hio) in H1. apply (nstepA_io _ _ _ _ _ Hio) in H2.
      exact (Hdet _ _ _ _ _ H1 H2).
  Qed.

  Lemma write_factsA : forall fd bs,
    at_nodeA segs (NWrite fd bs) RNG ms -> node_factsA A RNG ms mo mo_ (NWrite fd bs).
  Proof.
    intros fd bs [Hat Hcov]. cbn [ncov] in Hcov.
    apply (io_factsA (NWrite fd bs) (io_acc (NWrite fd bs) ms) I).
    - intros [a k] (H1 & H2). cbn [fst snd] in H1, H2. eapply rng_acc_var; [exact Hcov| lia].
    - exact (write_factsS segs ms mo fd bs Hat MINV).
    - exact (write_factsS segs ms mo_ fd bs Hat MINV_).
  Qed.

  Lemma read_factsA : forall fd buf count,
    at_nodeA segs (NRead fd buf count) RNG ms -> nsafe (NRead fd buf count) mo ->
    node_factsA A RNG ms mo mo_ (NRead fd buf count).
  Proof.
    intros fd buf count [Hat Hcov] Hs. cbn [ncov] in Hcov.
    apply (io_factsA (NRead fd buf count) (io_acc (NRead fd buf count) ms) I).
    - intros [a k] (H1 & H2). cbn [fst snd] in H1, H2. eapply rng_acc_var; [exact Hcov| lia].
    - exact (read_factsS segs ms mo fd buf count Hat MINV Hs).
    - apply (read_factsS segs ms mo_ fd buf count Hat MINV_). rewrite mo__MX. exact Hs.
  Qed.

  Lemma open_factsA : forall path,
    at_nodeA segs (NOpenR path) RNG ms -> nsafe (NOpenR path) mo -> node_factsA A RNG ms mo mo_ (NOpenR path).
  Proof.
    intros path [Hat Hcov] Hs. cbn [ncov] in Hcov.
    apply (io_factsA (NOpenR path) (io_acc (NOpenR path) ms) I).
    - intros [a k] (H1 & H2). cbn [fst snd] in H1, H2. eapply rng_acc_var; [exact Hcov| lia].
    - exact (open_r_factsS segs ms mo path Hat MINV Hh Hs).
    - apply (open_r_factsS segs ms mo_ path Hat MINV_ Hh_). rewrite mo__MX. exact Hs.
  Qed.

  Lemma close_factsA : forall fd,
    at_nodeA segs (NClose fd) RNG ms -> node_factsA A RNG ms mo mo_ (NClose fd).
  Proof.
    intros fd [Hat _]. apply (io_factsA (NClose fd) (io_acc (NClose fd) ms) I).
    - intros ac [].
    - exact (close_factsS segs ms mo fd Hat MINV).
    - exact (close_factsS segs ms mo_ fd Hat MINV_).
  Qed.

  Lemma ioctl_factsA : forall fd req,
    at_nodeA segs (NIoctl fd req) RNG ms -> node_factsA A RNG ms mo mo_ (NIoctl fd req).
  Proof.
    intros fd req [Hat _]. apply (io_factsA (NIoctl fd req) (io_acc (NIoctl fd req) ms) I).
    - intros ac [].
    - exact (ioctl_factsS segs ms mo fd req Hat MINV).
    - exact (ioctl_factsS segs ms mo_ fd req Hat MINV_).
  Qed.

  Lemma set_tid_factsA :
    at_nodeA segs NSetTid RNG ms -> node_factsA A RNG ms mo mo_ NSetTid.
  Proof.
    intros [Hat _]. apply (io_factsA NSetTid (io_acc NSetTid ms) I).
    - intros ac [].
    - exact (set_tid_factsS segs ms mo Hat MINV).
    - exact (set_tid_factsS segs ms mo_ Hat MINV_).
  Qed.

  Lemma writev_factsA : forall fd bufs,
    at_nodeA segs (NWritev fd bufs) RNG ms -> node_factsA A RNG ms mo mo_ (NWritev fd bufs).
  Proof.
    intros fd bufs HatA.
    destruct HatA as (Hsvc & Hfd & Ha0 & Ha2 & Hcnt & Htot & Harr & Hrom & Hcov & iovs & Hiov & HF).
    pose proof max_write_lt as (W1 & W2 & W3 & W4). rewrite TASK_SIZE_val in Harr.
    assert (HFQ : Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                         bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs /\
                         (bs = [] \/ rng RNG (bv_unsigned (fst iov)) (Z.of_nat (length bs)))) iovs bufs).
    { eapply Forall2_impl; [| exact HF]. cbn. intros a b (X & X2 & Y & HZ). rewrite TASK_SIZE_val in X2. auto. }
    apply (io_factsA (NWritev fd bufs) (fun ac => exists lo len, rng RNG lo len /\ in_rng lo len ac) I).
    - intros [a k] (lo & len & HR & H1 & H2). cbn [fst snd] in H1, H2. eapply rng_acc_var; [exact HR| lia].
    - exact (writev_factsS segs (rng RNG) ms mo fd bufs iovs Hsvc Hfd Ha0 Ha2 Hcnt ltac:(lia) Hrom Harr Hiov HFQ
               Hcov MINV).
    - exact (writev_factsS segs (rng RNG) ms mo_ fd bufs iovs Hsvc Hfd Ha0 Ha2 Hcnt ltac:(lia) Hrom Harr Hiov HFQ
               Hcov MINV_).
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)


  (* [comment removed for export] *)
  Lemma mm_succ_ok : forall n eff m f evs,
    nstepA n mo (rstrip eff) m evs ->
    syscall_effect_accesses eff = [] ->
    m_vm_materialized m = List.filter f (m_vm_materialized mo) ->
    succ_ok A n mo mo_ eff (MX m (List.filter f matl)) evs.
  Proof.
    intros n eff m f evs Hn Hacc Hm. eapply succ_ok_nil; [exact Hn| exact Hacc|].
    split; [apply same_but_mat_MX|]. split; [rewrite Hm, CAN; reflexivity|].
    rewrite m_vm_materialized_MX. destruct INV as [_ ND AL _ _]. split; [apply NoDup_filter; exact ND|].
    intros p Hp. apply AL. apply (incl_filter f matl p Hp).
  Qed.

  Lemma minvA_mm_post : forall m f,
    strip m = with_vmmaps (m_vmmaps m) (strip mo) ->
    m_vm_materialized m = List.filter f (m_vm_materialized mo) ->
    vm_keep mo m ->
    m_halted m = None /\ minvA m.
  Proof.
    intros m f S Hm (Hsp & Hmb). split; [| split].
    - rewrite <- (m_halted_strip m), S. cbn. exact Hh.
    - rewrite S. eapply minv_vm_only; [apply vm_only_with_vmmaps; [exact Hsp| exact Hmb]| exact MINV].
    - rewrite Hm, CAN. reflexivity.
  Qed.

  Lemma LEN : (length matl <= NMAX)%nat.
  Proof. pose proof (ainv_len _ _ _ _ INV) as L. exact L. Qed.

  (* [comment removed for export] *)
  Lemma mm_factsA : forall n x8 (chk : resp -> Model -> check_result),
    ms_svc_pending ms = Some x8 ->
    (forall eff m, check_syscall (sys_input segs ms x8) eff m = chk eff m) ->
    (forall eff m' evs, nstepA n mo eff m' evs <-> chk eff mo = CheckOk m' evs) ->
    (forall eff, relX mo matl (chk eff (MX mo matl)) (chk eff mo)) ->
    (forall eff m m' evs, chk eff m = CheckOk m' evs -> eff_quiet eff evs) ->
    (forall eff m m' evs, chk eff m = CheckOk m' evs -> vm_keep m m') ->
    (forall eff, chk eff mo_ <> CheckUnmodeled) ->
    node_factsA A RNG ms mo mo_ n.
  Proof.
    intros n x8 chk Hsvc Hchk Hiff Hx Hq Hsp Hnu. exists x8. split; [exact Hsvc|].
    split; [|split; [|split; [|split]]].
    - intros eff moX evs HC. rewrite Hchk, mo__MX in HC.
      pose proof (Hx eff) as R. rewrite HC in R. apply relX_ok_l in R as (m & f & Hc & S & -> & Hm).
      pose proof (Hq _ _ _ _ Hc) as (Hacc & Hst & ->).
      apply mm_succ_ok; [| exact Hacc| exact Hm]. rewrite Hst. apply Hiff. exact Hc.
    - intros eff m' evs Hn. apply Hiff in Hn. pose proof (Hq _ _ _ _ Hn) as (Hacc & Hst & ->).
      pose proof (Hx eff) as R. rewrite Hn in R. apply relX_ok_r in R as (S & f & Hc & Hm).
      exists eff, (MX m' (List.filter f matl)). rewrite Hchk, mo__MX. auto.
    - intros eff. rewrite Hchk. apply Hnu.
    - intros eff m' evs Hn. apply Hiff in Hn.
      pose proof (Hx eff) as R. rewrite Hn in R. apply relX_ok_r in R as (S & f & Hc & Hm).
      eapply minvA_mm_post; [eassumption| eassumption| exact (Hsp _ _ _ _ Hn)].
    - intros eff mo1 mo2 evs1 evs2 H1 H2. apply Hiff in H1. apply Hiff in H2. rewrite H1 in H2. congruence.
  Qed.

  (* forced-only port: the allocation nodes over the filtered relation. *)
  Lemma spurious_mm_iff : forall x8 (chk : resp -> Model -> check_result) (i : SyscallInput),
    (forall eff m, check_syscall (sys_input segs ms x8) eff m = chk eff m) ->
    (forall eff m, check_syscall i eff m = chk eff m) ->
    in_sysno (sys_input segs ms x8) = in_sysno i -> in_arg (sys_input segs ms x8) 0 = in_arg i 0 ->
    (forall eff, relX mo matl (chk eff (MX mo matl)) (chk eff mo)) ->
    forall eff, spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo_ eff <->
                spurious_refusal_cfg alloc_forced_cfg i mo eff.
  Proof.
    intros x8 chk i Hchk Hchki Hno Ha0 Hx eff.
    apply spurious_iff_X; [exact Hno| exact Ha0| rewrite mo__MX, m_vmmaps_MX; reflexivity|].
    intros e. rewrite Hchk, Hchki, mo__MX. split; intros (m' & evs & H).
    - pose proof (Hx e) as R. rewrite H in R. apply relX_ok_l in R as (m & f & Hc & _ & _ & _).
      exists m, evs. exact Hc.
    - pose proof (Hx e) as R. rewrite H in R. apply relX_ok_r in R as (_ & f & Hc & _).
      exists (MX m' (List.filter f matl)), evs. exact Hc.
  Qed.

  Lemma mm_factsA_fo : forall n x8 (chk : resp -> Model -> check_result) (i : SyscallInput),
    ms_svc_pending ms = Some x8 ->
    (forall eff m, check_syscall (sys_input segs ms x8) eff m = chk eff m) ->
    (forall eff m' evs, nstepA n mo eff m' evs <->
       chk eff mo = CheckOk m' evs /\ ~ spurious_refusal_cfg alloc_forced_cfg i mo eff) ->
    (forall eff, spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo_ eff <->
                 spurious_refusal_cfg alloc_forced_cfg i mo eff) ->
    (forall eff, relX mo matl (chk eff (MX mo matl)) (chk eff mo)) ->
    (forall eff m m' evs, chk eff m = CheckOk m' evs -> eff_quiet eff evs) ->
    (forall eff m m' evs, chk eff m = CheckOk m' evs -> vm_keep m m') ->
    (forall eff, chk eff mo_ <> CheckUnmodeled) ->
    node_factsA_fo A RNG ms mo mo_ n.
  Proof.
    intros n x8 chk i Hsvc Hchk Hiff Hspi Hx Hq Hsp Hnu.
    assert (Hpres : forall eff m' evs, nstepA n mo eff m' evs -> m_halted m' = None /\ minvA m').
    { intros eff m' evs Hn. apply Hiff in Hn as [Hn _].
      pose proof (Hx eff) as R. rewrite Hn in R. apply relX_ok_r in R as (S & f & Hc & Hm).
      eapply minvA_mm_post; [eassumption| eassumption| exact (Hsp _ _ _ _ Hn)]. }
    exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split; [|split]]]].
    - intros eff moX evs HC Hns. rewrite Hchk, mo__MX in HC.
      pose proof (Hx eff) as R. rewrite HC in R. apply relX_ok_l in R as (m & f & Hc & S & -> & Hm).
      pose proof (Hq _ _ _ _ Hc) as (Hacc & Hst & ->).
      apply mm_succ_ok; [| exact Hacc| exact Hm]. rewrite Hst. apply Hiff. split; [exact Hc|].
      intros Hs. apply Hns. apply (proj2 (Hspi eff)). exact Hs.
    - intros eff m' evs Hn. apply Hiff in Hn as [Hn Hns]. pose proof (Hq _ _ _ _ Hn) as (Hacc & Hst & ->).
      pose proof (Hx eff) as R. rewrite Hn in R. apply relX_ok_r in R as (S & f & Hc & Hm).
      exists eff, (MX m' (List.filter f matl)). split; [rewrite Hchk, mo__MX; exact Hc|]. split; [exact Hst|].
      intros Hs. apply Hns. apply (proj1 (Hspi eff)). exact Hs.
    - intros eff. rewrite Hchk. apply Hnu.
    - intros eff moX evs HC. rewrite Hchk, mo__MX in HC.
      pose proof (Hx eff) as R. rewrite HC in R. apply relX_ok_l in R as (m & f & Hc & S & -> & Hm).
      rewrite m_halted_MX. exact (proj1 (minvA_mm_post m f S Hm (Hsp _ _ _ _ Hc))).
    - exact Hpres.
    - intros eff mo1 mo2 evs1 evs2 H1 H2. apply Hiff in H1 as [H1 _]. apply Hiff in H2 as [H2 _].
      rewrite H1 in H2. congruence.
  Qed.

  Lemma brk_factsA : forall req,
    at_nodeA segs (NBrk req) RNG ms -> nsafeA NMAX (NBrk req) mo -> node_factsA_fo A RNG ms mo mo_ (NBrk req).
  Proof.
    intros req [[Hsvc Ha0] _] [_ Hsl]. cbn [nslack] in Hsl.
    assert (Hchk : forall eff m, check_syscall (sys_input segs ms (Z_to_bv 64 214)) eff m = check_brk (Z_to_bv 64 req) eff m).
    { intros eff m. apply nm_brk_dispatch; exact Ha0. }
    assert (Hx : forall eff, relX mo matl (check_brk (Z_to_bv 64 req) eff (MX mo matl)) (check_brk (Z_to_bv 64 req) eff mo)).
    { intros eff. apply (check_brk_X NMAX); [exact CAN| apply LEN| exact Hsl]. }
    apply (mm_factsA_fo (NBrk req) (Z_to_bv 64 214) (fun eff m => check_brk (Z_to_bv 64 req) eff m)
             (pure_input 214 [Z_to_bv 64 req]) Hsvc Hchk).
    - intros eff m' evs. cbn [nstepA]. rewrite nstep_brk_iff. tauto.
    - apply (spurious_mm_iff (Z_to_bv 64 214) (fun eff m => check_brk (Z_to_bv 64 req) eff m)); [exact Hchk| | reflexivity| | exact Hx].
      + intros eff m. apply nm_brk_dispatch_pure.
      + rewrite in_a0_si, Ha0. reflexivity.
    - exact Hx.
    - intros eff m m' evs. apply check_brk_quiet.
    - intros eff m m' evs. apply check_brk_init_sp.
    - intros eff. apply nm_check_brk_not_unmodeled.
  Qed.

  Lemma nstepA_mmap_iff : forall addr len prot flags m eff m' evs,
    nstepA (NMmap addr len prot flags) m eff m' evs <->
    check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff m = CheckOk m' evs
    /\ ~ spurious_refusal_cfg alloc_forced_cfg
           (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags;
                            Z_to_bv 64 (-1); Z_to_bv 64 0]) m eff.
  Proof.
    intros. exact (nm_nstep_mmap_iff addr len prot flags m eff m' evs).   (*            m1: nstepA = nstep at NMmap *)
  Qed.

  Lemma mmap_factsA : forall addr len prot flags,
    at_nodeA segs (NMmap addr len prot flags) RNG ms -> nsafeA NMAX (NMmap addr len prot flags) mo ->
    node_factsA_fo A RNG ms mo mo_ (NMmap addr len prot flags).
  Proof.
    intros addr len prot flags (Hsvc & Ha0 & Ha1 & Ha2 & Ha3 & Ha4 & Ha5) [Hsafe Hsl]. cbn [nslack] in Hsl. cbv zeta in Hsl. cbn [nsafeA0] in Hsafe.
    destruct Hsl as (Hsl1 & Hsl2 & Hsl3).
    set (chk := fun eff m => check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                                         (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff m).
    assert (Hchk : forall eff m, check_syscall (sys_input segs ms (Z_to_bv 64 222)) eff m = chk eff m).
    { intros eff m. subst chk. apply nm_mmap_dispatch; assumption. }
    assert (Hx : forall eff, relX mo matl (chk eff (MX mo matl)) (chk eff mo)).
    { intros eff. subst chk. apply (check_mmap_X NMAX); [exact CAN| apply LEN| exact Hsl1| exact Hsl2| exact Hsl3]. }
    apply (mm_factsA_fo (NMmap addr len prot flags) (Z_to_bv 64 222) chk
             (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags;
                              Z_to_bv 64 (-1); Z_to_bv 64 0]) Hsvc Hchk).
    - intros eff m' evs. apply nstepA_mmap_iff.
    - apply (spurious_mm_iff (Z_to_bv 64 222) chk); [exact Hchk| | reflexivity| | exact Hx].
      + intros eff m. subst chk. apply nm_mmap_dispatch_pure.
      + rewrite in_a0_si, Ha0. reflexivity.
    - exact Hx.
    - intros eff m m' evs. apply check_mmap_quiet.
    - intros eff m m' evs. apply check_mmap_init_sp.
    - intros eff. destruct Hsafe as [Hsafe Hdecl]. apply mmap_safeA_no_unmodeled.
      + rewrite mo__MX, m_vmmaps_MX. replace (m_kernel (MX mo matl)) with (m_kernel mo) by reflexivity. exact Hdecl.
      + rewrite mo__MX, m_vmmaps_MX. exact Hsafe.
  Qed.

  Lemma munmap_factsA : forall addr len,
    at_nodeA segs (NMunmap addr len) RNG ms -> nsafeA NMAX (NMunmap addr len) mo ->
    node_factsA_fo A RNG ms mo mo_ (NMunmap addr len).
  Proof.
    intros addr len [(Hsvc & Ha0 & Ha1) _] [Hsafe _].
    assert (Hchk : forall eff m, check_syscall (sys_input segs ms (Z_to_bv 64 215)) eff m
                                 = check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff m).
    { intros eff m. apply nm_munmap_dispatch; assumption. }
    assert (Hx : forall eff, relX mo matl (check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff (MX mo matl))
                                          (check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo)).
    { intros eff. apply check_munmap_X. }
    apply (mm_factsA_fo (NMunmap addr len) (Z_to_bv 64 215) (fun eff m => check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff m)
             (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len]) Hsvc Hchk).
    - intros eff m' evs. cbn [nstepA]. apply nstep_munmap_iff.
    - apply (spurious_mm_iff (Z_to_bv 64 215) (fun eff m => check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff m));
        [exact Hchk| | reflexivity| | exact Hx].
      + intros eff m. apply nm_munmap_dispatch_pure.
      + rewrite in_a0_si, Ha0. reflexivity.
    - exact Hx.
    - intros eff m m' evs. apply check_munmap_quiet.
    - intros eff m m' evs. apply check_munmap_init_sp.
    - intros eff. apply munmap_safe_no_unmodeled. rewrite mo__MX, m_vmmaps_MX. exact Hsafe.
  Qed.

  Lemma mprotect_factsA : forall addr len prot,
    at_nodeA segs (NMprotect addr len prot) RNG ms -> nsafeA NMAX (NMprotect addr len prot) mo ->
    node_factsA_fo A RNG ms mo mo_ (NMprotect addr len prot).
  Proof.
    intros addr len prot [(Hsvc & Ha0 & Ha1 & Ha2) _] [Hsafe Hsl]. cbn [nslack] in Hsl.
    assert (Hchk : forall eff m, check_syscall (sys_input segs ms (Z_to_bv 64 226)) eff m
                                 = check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff m).
    { intros eff m. apply nm_mprotect_dispatch; assumption. }
    assert (Hx : forall eff, relX mo matl (check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff (MX mo matl))
                                          (check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo)).
    { intros eff. apply (check_mprotect_X NMAX); [exact CAN| apply LEN| exact Hsl]. }
    apply (mm_factsA_fo (NMprotect addr len prot) (Z_to_bv 64 226)
             (fun eff m => check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff m)
             (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot]) Hsvc Hchk).
    - intros eff m' evs. cbn [nstepA]. apply nstep_mprotect_iff.
    - apply (spurious_mm_iff (Z_to_bv 64 226)
               (fun eff m => check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff m));
        [exact Hchk| | reflexivity| | exact Hx].
      + intros eff m. apply nm_mprotect_dispatch_pure.
      + rewrite in_a0_si, Ha0. reflexivity.
    - exact Hx.
    - intros eff m m' evs. apply check_mprotect_quiet.
    - intros eff m m' evs. apply check_mprotect_init_sp.
    - intros eff. rewrite mo__MX. apply mprotect_safe_no_unmodeled; [exact (proj1 Hsafe)| exact (proj2 Hsafe)].
  Qed.


  (*            (W8): munmap_factsA's twin; the footprint conjunct of at_nodeA is the caller's, unused here *)
  Lemma madvise_factsA : forall addr len advice,
    at_nodeA segs (NMadvise addr len advice) RNG ms -> nsafeA NMAX (NMadvise addr len advice) mo ->
    node_factsA_fo A RNG ms mo mo_ (NMadvise addr len advice).
  Proof.
    intros addr len advice [(Hsvc & Ha0 & Ha1 & Ha2) _] [Hsafe _].
    set (chk := fun eff m => check_madvise (Z_to_bv 64 addr) (Z_to_bv 64 len) (int32 (Z_to_bv 64 advice)) eff m).
    assert (Hchk : forall eff m, check_syscall (sys_input segs ms (Z_to_bv 64 233)) eff m = chk eff m).
    { intros eff m. subst chk. apply nm_madvise_dispatch; assumption. }
    assert (Hx : forall eff, relX mo matl (chk eff (MX mo matl)) (chk eff mo)).
    { intros eff. subst chk. apply check_madvise_X. }
    apply (mm_factsA_fo (NMadvise addr len advice) (Z_to_bv 64 233) chk
             (pure_input 233 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 advice]) Hsvc Hchk).
    - intros eff m' evs. cbn [nstepA]. subst chk. apply nstep_madvise_iffA.
    - apply (spurious_mm_iff (Z_to_bv 64 233) chk); [exact Hchk| | reflexivity| | exact Hx].
      + intros eff m. subst chk. apply nm_madvise_dispatch_pure.
      + rewrite in_a0_si, Ha0. reflexivity.
    - exact Hx.
    - intros eff m m' evs. subst chk. apply check_madvise_quiet.
    - intros eff m m' evs. subst chk. apply check_madvise_init_sp.
    - intros eff. subst chk. apply madvise_safe_no_unmodeledA. rewrite mo__MX, m_vmmaps_MX. exact Hsafe.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma nonalloc_factsA_fo : forall n,
    match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ | NMadvise _ _ _ | NExit _ => False | _ => True end ->
    at_nodeA segs n RNG ms -> node_factsA A RNG ms mo mo_ n -> node_factsA_fo A RNG ms mo mo_ n.
  Proof.
    intros n Hn Hat Hf. apply node_factsA_fo_of_node_factsA; [| exact Hf].
    intros x8 Hsvc. apply (nonalloc_family_on segs n ms x8 Hn); [| exact Hsvc].
    apply (at_nodeA_at_node segs n RNG ms); [destruct n; first [exact I | destruct Hn] | exact Hat].
  Qed.

  Lemma all_factsA : forall n,
    match n with NExit _ => False | _ => True end ->
    at_nodeA segs n RNG ms -> nsafeA NMAX n mo -> node_factsA_fo A RNG ms mo mo_ n.
  Proof.
    intros n Hne Hat Hsafe. destruct n; try contradiction.
    (*            na5: the shared port's node order; read and the driver's open take their nsafe conjunct *)
    - refine (nonalloc_factsA_fo _ _ Hat _); [exact I | apply writev_factsA; exact Hat].
    - refine (nonalloc_factsA_fo _ _ Hat _); [exact I | apply read_factsA; [exact Hat| exact (proj1 Hsafe)]].
    - refine (nonalloc_factsA_fo _ _ Hat _); [exact I | apply close_factsA; exact Hat].
    - refine (nonalloc_factsA_fo _ _ Hat _); [exact I | apply ioctl_factsA; exact Hat].
    - refine (nonalloc_factsA_fo _ _ Hat _); [exact I | apply set_tid_factsA; exact Hat].
    - apply brk_factsA; assumption.
    - apply mmap_factsA; assumption.
    - apply munmap_factsA; assumption.
    - apply mprotect_factsA; assumption.
    - apply madvise_factsA; assumption.
    - refine (nonalloc_factsA_fo _ _ Hat _); [exact I | apply open_factsA; [exact Hat| exact (proj1 Hsafe)]].
    - refine (nonalloc_factsA_fo _ _ Hat _); [exact I | apply write_factsA; exact Hat].
  Qed.
End Common.
End PerNodeA.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem nodesA_sound : forall segs NMAX,
  node_soundA node segs (at_nodeA segs) nstepA nexitA minvA (nsafeA NMAX) NMAX.
Proof.
  intros segs NMAX. constructor.
  - intros n RNG ms Hat. eapply at_nodeA_pending. exact Hat.
  - intros n RNG A ms mo mo_ evs X Hat Hh Hminv Hsafe FOK MR INV Hss.
    assert (Hh_ : m_halted mo_ = None) by (rewrite (mrel_halted _ _ _ MR); exact Hh).
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + destruct (exit_node_facts_fo segs ms mo_ c (proj1 Hat) Hh_) as [Hc _]. destruct (Hc _ _ Hss) as [-> ->].
      right. exists (exit_code c), (with_halted (exit_code c) mo), (with_halted (exit_code c) mo_).
      split; [reflexivity|]. split; [split; reflexivity|]. split; [| reflexivity].
      rewrite (mrel_fs _ _ _ MR). reflexivity.
    + destruct (all_factsA segs NMAX A RNG ms mo mo_ Hh Hminv MR INV FOK n Hne Hat Hsafe)
        as (x8 & Hsvc & Hok & Hcpl & Hnu & Hh0 & Hpres & Hdet).
      left. eapply kit_complete_cfg; eauto.
  - intros n RNG A ms mo mo_ rsp mo' evs Hat Hh Hminv Hsafe FOK MR INV Hn.
    assert (Hh_ : m_halted mo_ = None) by (rewrite (mrel_halted _ _ _ MR); exact Hh).
    assert (Hne : match n with NExit _ => False | _ => True end) by (destruct n; first [exact I | destruct Hn]).
    destruct (all_factsA segs NMAX A RNG ms mo mo_ Hh Hminv MR INV FOK n Hne Hat Hsafe)
      as (x8 & Hsvc & Hok & Hcpl & Hnu & Hh0 & Hpres & Hdet).
    destruct (Hpres _ _ _ Hn) as [Hh' Hm']. split; [exact Hh'|]. split; [exact Hm'|].
    eapply kit_sound_cfg; eauto. intros eff mo1 evs0 Hn1. exact (proj1 (Hpres _ _ _ Hn1)).
  - intros n RNG A ms mo mo_ code mo' Hat Hh Hminv Hsafe MR HX.
    assert (Hh_ : m_halted mo_ = None) by (rewrite (mrel_halted _ _ _ MR); exact Hh).
    destruct n as [| | | | | |c| | | | | | | | | | | | | | | |]; try contradiction. cbn [nexitA nexit] in HX. destruct HX as [-> ->].
    split; [reflexivity|]. exists (with_halted (exit_code c) mo_). split; [| reflexivity].
    pose proof (proj2 (exit_node_facts_fo segs ms mo_ c (proj1 Hat) Hh_)) as Hss.
    rewrite (mrel_fs _ _ _ MR) in Hss. exact Hss.
  - intros n RNG A ms mo mo_ Hat Hh Hminv Hsafe FOK MR INV.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + right. eexists _, _. split; reflexivity.
    + destruct (all_factsA segs NMAX A RNG ms mo mo_ Hh Hminv MR INV FOK n Hne Hat Hsafe)
        as (x8 & Hsvc & Hok & Hcpl & Hnu & Hh0 & Hpres & Hdet).
      left. eapply kit_progress_cfg; eauto.
Qed.



(* [comment removed for export] *)
(*            na5: the three standard channels are the only descriptors of the table below *)
Lemma std3_lookup : forall k e,
  fd_lookup [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1)); (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))] k = Some e ->
  exists j, 0 <= j < 3 /\ k = Z_to_bv 64 j /\ e = FdChannel (Z_to_bv 64 j).
Proof.
  intros k e H. cbn [fd_lookup] in H.
  destruct (bv_eqb (Z_to_bv 64 0) k) eqn:E0. { apply bv_eqb_eq in E0. injection H as <-. exists 0. auto with zarith. }
  destruct (bv_eqb (Z_to_bv 64 1) k) eqn:E1. { apply bv_eqb_eq in E1. injection H as <-. exists 1. auto with zarith. }
  destruct (bv_eqb (Z_to_bv 64 2) k) eqn:E2. { apply bv_eqb_eq in E2. injection H as <-. exists 2. auto with zarith. }
  discriminate.
Qed.

(*            na5: the shared Lib/Nodes [minv] adds the working directory, the file cap and the channel reader
   (premises appended); the stack window is no longer a [minv] conjunct (premise kept for the callers' shape). *)
Lemma minvA_std_fds : forall mo,
  m_fds mo = [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1)); (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))] ->
  m_vm_materialized mo = [] ->
  sp_window_lo <= bv_unsigned (vm_init_sp (m_vmmaps mo)) <= sp_window_hi ->   (* [comment removed for export] *)
  fs_lookup (m_fs mo) (m_cwd mo) = Some EDir -> files_cappedb (m_fs mo) = true -> m_channel_reader mo = true ->
  minvA mo.
Proof.
  intros mo Hfds Hmat _ Hcwd Hcap Hrd. split; [| exact Hmat]. unfold minv.
  rewrite m_fds_strip, m_tid_strip, Hfds.
  change (m_vm_lazy (strip mo)) with (@nil (word * word)).
  change (m_vm_materialized (strip mo)) with (@nil word).
  change (m_fs (strip mo)) with (m_fs mo). change (m_cwd (strip mo)) with (m_cwd mo).
  change (m_channel_reader (strip mo)) with (m_channel_reader mo).
  repeat split; try reflexivity; try assumption.
  all: intros; try (let Hn := fresh "Hn" in intro Hn).
  all: try (match goal with H : Some _ = Some _ |- _ => injection H as <- end; vm_compute; split; reflexivity).
  all: try (match goal with H : fd_lookup _ _ = Some _ |- _ => apply std3_lookup in H as (j & Hj & Hk & E) end;
            first [ discriminate E | subst; rewrite unsigned_lit by lia; lia ]).
Qed.

(* [comment removed for export] *)
Definition canon (mo : Model) : Model := MX mo [].

Lemma mrel_canon : forall (A : alw) mo,
  List.NoDup (m_vm_materialized mo) -> (forall p, List.In p (m_vm_materialized mo) -> A p) ->
  mrel A (canon mo) mo.
Proof.
  intros A mo ND AL. split; [| split; [reflexivity| auto]].
  unfold same_but_mat, canon. rewrite m_vm_lazy_MX.
  change (with_vm_backing (m_vm_lazy mo) (m_vm_materialized mo) (MX mo [])) with (MX (MX mo []) (m_vm_materialized mo)).
  rewrite MX_MX, MX_mat. reflexivity.
Qed.
