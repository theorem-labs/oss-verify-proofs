(*            m1 (          , lps         ): Iface/NodesMem, the facts of the memory nodes (brk, mmap, munmap,
   mprotect, madvise) read from the model's checks, proved once here so that LibA/NodesA unfolds no check of the model.
   Moved verbatim from LibA/NodesA (        ,            na5): the ASan mmap / madvise gates and their no-unmodeled
   lemmas (           na2 / na3,            na5), madvise across a materialization list (           W8), the answers'
   shape [eff_quiet] and the VM-ledger keep [vm_keep] of the five checks.  New: the dispatcher's five memory syscalls
   at a machine state and at a pure input, brk never unmodeled, and the mmap node relation on the shared nstep. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 ModelX MmXfer.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
Local Notation rstrip := Nodes.strip.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

(** * The ASan gates of mmap and madvise (moved from LibA/NodesA) *)
(* [comment removed for export] *)
(*            na2: the ASan runtime's own safety check.  The shared Lib/Nodes [mmap_safe_b] refuses MAP_NORESERVE
   (its node steps do not carry the lazy backing) and has no MAP_FIXED rw arm; the ASan shadow and allocator use
   both, and [nstepA] reads the syscall spec itself, so the backing is the spec's.  The fixed arms take the
   #2049 checker's gate: inside the allocation ceiling, and a range free in the reserved ledger (one of the three
   ledger cases of [check_mmap]). *)
Definition mmap_fixed_gateA_b (addr len : word) (h : VmMaps) : bool :=
  let nZ := page_round_up_Z (bv_unsigned len) in
  let n := Z_to_bv 64 nZ in
  if (two_pow_64 <=? bv_unsigned addr + nZ) then true
  else if negb (bv_unsigned addr + nZ <=? alloc_top h) then false
  else if negb (Z.eqb (bv_unsigned addr mod page_size) 0) then true
  else if negb (0 <? bv_unsigned addr) then false
  else (region_free (vm_reserved h) addr n && map_contains (vm_maps h) addr n)
       || region_free (vm_reserved h ++ vm_maps h) addr n
       || region_free (vm_reserved h) addr n.

Definition mmap_safeA_b (addr len prot flags fd off : word) (h : VmMaps) : bool :=
  if negb (mmap_off_aligned_b off) then true
  else if negb (mmap_anon_b flags) then false
  else if w_is0 len then mmap_plain_anon_b flags
  else if mmap_modeled_b prot flags off then true
  else if mmap_noaccess_b prot flags off then true
  else if mmap_fixed_noaccess_b prot flags off then mmap_fixed_gateA_b addr len h
  else if mmap_fixed_rw_b prot flags off then mmap_fixed_gateA_b addr len h
  else false.

(*            na5: the ASan runtime's madvise(MADV_DONTNEED) check (the old Lib/Nodes [madvise_safe_b], verbatim);
   the shared Lib/Nodes' [nsafe] is False at NMadvise (the round trip never issues it) *)
Definition madvise_safe_bA (addr len advice : word) (h : VmMaps) : bool :=
  if negb (Z.eqb (bv_unsigned addr mod page_size) 0) then true
  else if negb (madvise_dontneed_b advice) then false
  else if w_is0 len then true
  else if (two_pow_64 <=? bv_unsigned addr + page_round_up_Z (bv_unsigned len)) then true
  else madvise_dontneed_ok h addr (Z_to_bv 64 (page_round_up_Z (bv_unsigned len))).

(*            na3: Lib/Nodes' [no_unm], which its Section keeps local *)
Local Ltac no_unm :=
  repeat first [ apply check_ret_only_no_unmodeled
               | discriminate
               | match goal with |- (match ?x with _ => _ end) <> _ => destruct x end
               | progress cbv zeta beta iota ].

Lemma mmap_safeA_no_unmodeled : forall addr len prot flags fd off eff m,
  (mmap_modeled_b prot flags off = true \/ mmap_noaccess_b prot flags off = true ->
   place_declined_b (m_kernel m) (m_vmmaps m) addr (page_round_up_Z (bv_unsigned len)) = false) ->
  mmap_safeA_b addr len prot flags fd off (m_vmmaps m) = true ->
  check_mmap addr len prot flags fd off eff m <> CheckUnmodeled.
Proof.
  (*            na2: direct, in the shape of Lib/Nodes' [mmap_safe_no_unmodeled], with the MAP_FIXED rw arm and
     without the MAP_NORESERVE refusal *)
  intros addr len prot flags fd off eff m Hdecl. unfold mmap_safeA_b, check_mmap.
  destruct (mmap_off_aligned_b off); cbn [negb].
  2:{ intros _. apply check_ret_only_no_unmodeled. }
  destruct (mmap_anon_b flags); cbn [negb]; [|discriminate].
  destruct (w_is0 len).
  { intros ->. apply check_ret_only_no_unmodeled. }
  destruct (mmap_modeled_b prot flags off) eqn:Emod;
    [rewrite (Hdecl (or_introl eq_refl)); cbv iota beta; intros _; no_unm|].
  destruct (mmap_noaccess_b prot flags off) eqn:Enoa;
    [rewrite (Hdecl (or_intror eq_refl)); cbv iota beta; intros _; no_unm|].
  assert (Hfixed : forall X Y Z : check_result,
    X <> CheckUnmodeled -> Y <> CheckUnmodeled -> Z <> CheckUnmodeled ->
    mmap_fixed_gateA_b addr len (m_vmmaps m) = true ->
    (let nZ := page_round_up_Z (bv_unsigned len) in
     if two_pow_64 <=? bv_unsigned addr + nZ then check_mmap_fixed_overflow addr nZ eff m
     else if negb (bv_unsigned addr + nZ <=? alloc_top (m_vmmaps m)) then CheckUnmodeled
     else if negb (bv_unsigned addr mod page_size =? 0) then check_ret_only eff (errno_ret EINVAL) m []
     else if negb (0 <? bv_unsigned addr) then CheckUnmodeled
     else let n := Z_to_bv 64 nZ in
          if region_free (vm_reserved (m_vmmaps m)) addr n && map_contains (vm_maps (m_vmmaps m)) addr n then X
          else if region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) addr n then Y
          else if region_free (vm_reserved (m_vmmaps m)) addr n then Z
          else CheckUnmodeled) <> CheckUnmodeled).
  { intros X Y Z HX HY HZ. unfold mmap_fixed_gateA_b. cbv zeta.
    destruct (two_pow_64 <=? _); [intros _; apply check_mmap_fixed_overflow_no_unmodeled|].
    destruct (negb (_ <=? alloc_top _)); [discriminate|].
    destruct (negb (bv_unsigned addr mod page_size =? 0)); [intros _; apply check_ret_only_no_unmodeled|].
    destruct (negb (0 <? bv_unsigned addr)); [discriminate|].
    destruct (region_free (vm_reserved (m_vmmaps m)) addr _ && map_contains _ _ _); [intros _; exact HX|].
    destruct (region_free (vm_reserved (m_vmmaps m) ++ _) addr _); [intros _; exact HY|].
    cbn [orb]. intros ->. exact HZ. }
  destruct (mmap_fixed_noaccess_b prot flags off); [apply Hfixed; no_unm|].
  destruct (mmap_fixed_rw_b prot flags off); [apply Hfixed; no_unm | discriminate].
Qed.

(* [comment removed for export] *)
(*            na5: the old Lib/Nodes [madvise_safe_no_unmodeled], over [madvise_safe_bA] *)
Lemma madvise_safe_no_unmodeledA : forall addr len advice eff m,
  madvise_safe_bA addr len advice (m_vmmaps m) = true -> check_madvise addr len advice eff m <> CheckUnmodeled.
Proof.
  intros addr len advice eff m. unfold madvise_safe_bA, check_madvise.
  destruct (negb (bv_unsigned addr mod page_size =? 0)); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (negb (madvise_dontneed_b advice)); [discriminate|].
  destruct (w_is0 len); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (two_pow_64 <=? _); [intros _; apply check_ret_only_no_unmodeled|]. cbv zeta.
  intros ->. no_unm.
Qed.

(** * madvise across a materialization list (moved from LibA/NodesA) *)
(*            (W8): madvise(MADV_DONTNEED) drops the range's materialized pages and moves nothing else, so its check
   carries over the materialization as munmap's does (MmXfer's check_munmap_X) *)
Lemma madvise_dontneed_next_MX : forall m mat a n,
  madvise_dontneed_next (MX m mat) a n =
  MX (madvise_dontneed_next m a n) (List.filter (page_outside_range (bv_unsigned a) (bv_unsigned a + bv_unsigned n)) mat).
Proof. intros. reflexivity. Qed.

Lemma check_madvise_X : forall addr len advice eff mo mat,
  relX mo mat (check_madvise addr len advice eff (MX mo mat)) (check_madvise addr len advice eff mo).
Proof.
  intros addr len advice eff mo mat. unfold check_madvise. cbv zeta.
  rewrite !m_vmmaps_MX, !madvise_dontneed_next_MX.
  xfer.
Qed.

(** * The answers of the five checks (moved from LibA/NodesA, Section Common) *)
(* [comment removed for export] *)
Local Ltac crush_ok H :=
  repeat (cbv zeta beta iota in H;
          lazymatch type of H with
          | CheckReject = CheckOk _ _ => discriminate H
          | CheckUnmodeled = CheckOk _ _ => discriminate H
          | check_ret_only _ _ _ _ = CheckOk _ _ => apply check_ret_only_ok_iff in H as (H & ? & ?)
          | (match ?x with _ => _ end) = _ => destruct x
          end);
  repeat match goal with
         | E : mkEffectU _ _ _ _ _ _ = mkEffectU _ _ _ _ _ _ |- _ => injection E; clear E; intros; subst
         | E : CheckOk _ _ = CheckOk _ _ |- _ => injection E; clear E; intros; subst
         end.

Definition eff_quiet (eff : resp) (evs : list event) : Prop :=
  syscall_effect_accesses eff = [] /\ rstrip eff = eff /\ evs = [].

Lemma check_brk_quiet : forall req eff m m' evs, check_brk req eff m = CheckOk m' evs -> eff_quiet eff evs.
Proof. intros req [r ws zs us cs ci] m m' evs H. unfold check_brk in H. crush_ok H; repeat split; reflexivity. Qed.

Lemma check_munmap_quiet : forall a l eff m m' evs, check_munmap a l eff m = CheckOk m' evs -> eff_quiet eff evs.
Proof. intros a l [r ws zs us cs ci] m m' evs H. unfold check_munmap in H. crush_ok H; repeat split; reflexivity. Qed.

Lemma check_mprotect_quiet : forall a l pr eff m m' evs, check_mprotect a l pr eff m = CheckOk m' evs -> eff_quiet eff evs.
Proof. intros a l pr [r ws zs us cs ci] m m' evs H. unfold check_mprotect in H. crush_ok H; repeat split; reflexivity. Qed.

Lemma check_mmap_quiet : forall a l pr fl fd off eff m m' evs,
  check_mmap a l pr fl fd off eff m = CheckOk m' evs -> eff_quiet eff evs.
Proof. intros a l pr fl fd off [r ws zs us cs ci] m m' evs H. unfold check_mmap, check_mmap_fixed_overflow in H. crush_ok H; repeat split; reflexivity. Qed.

(* the zero-fill is no access: syscall_effect_accesses reads only copyins and writes *)
Lemma check_madvise_quiet : forall a l adv eff m m' evs, check_madvise a l adv eff m = CheckOk m' evs -> eff_quiet eff evs.
Proof. intros a l adv [r ws zs us cs ci] m m' evs H. unfold check_madvise in H. crush_ok H; repeat split; reflexivity. Qed.

(* [comment removed for export] *)
Lemma m_vmmaps_with_mmap_destroyedA : forall a n h m, m_vmmaps (with_mmap_destroyed a n h m) = h.
Proof. reflexivity. Qed.
(*            na5: on the shared port, [vm_only] no longer carries the stack top; a memory step keeps the stack
   top and the mmap base of the VM ledger ([vm_keep]), which Lib/Nodes' [vm_only_with_vmmaps] reads. *)
Definition vm_keep (m m' : Model) : Prop :=
  vm_init_sp (m_vmmaps m') = vm_init_sp (m_vmmaps m) /\ vm_mmap_base (m_vmmaps m') = vm_mmap_base (m_vmmaps m).
Lemma vmmaps_forget_vm_ranges : forall rs m, m_vmmaps (forget_vm_ranges rs m) = m_vmmaps m.
Proof. induction rs as [|[a n] rs IH]; intros m; cbn [forget_vm_ranges]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Local Ltac init_sp_solve :=
  unfold vm_keep; try unfold with_brk_next;
  rewrite ?vmmaps_forget_vm_ranges, ?vmmaps_with_mmap_replacement, ?vmmaps_with_mmap_backing,
          ?m_vmmaps_with_mmap_destroyedA, ?m_vmmaps_with_vmmaps; split; try reflexivity.
Lemma check_brk_init_sp : forall req eff m m' evs,
  check_brk req eff m = CheckOk m' evs -> vm_keep m m'.
Proof. intros req [r ws zs us cs ci] m m' evs H. unfold check_brk in H. crush_ok H; init_sp_solve. Qed.
Lemma check_munmap_init_sp : forall a l eff m m' evs,
  check_munmap a l eff m = CheckOk m' evs -> vm_keep m m'.
Proof. intros a l [r ws zs us cs ci] m m' evs H. unfold check_munmap in H. crush_ok H; init_sp_solve. Qed.
Lemma check_mprotect_init_sp : forall a l pr eff m m' evs,
  check_mprotect a l pr eff m = CheckOk m' evs -> vm_keep m m'.
Proof. intros a l pr [r ws zs us cs ci] m m' evs H. unfold check_mprotect in H. crush_ok H; init_sp_solve. Qed.
Lemma check_mmap_init_sp : forall a l pr fl fd off eff m m' evs,
  check_mmap a l pr fl fd off eff m = CheckOk m' evs -> vm_keep m m'.
Proof.
  intros a l pr fl fd off [r ws zs us cs ci] m m' evs H. unfold check_mmap, check_mmap_fixed_overflow in H. crush_ok H; init_sp_solve.
Qed.
Lemma check_madvise_init_sp : forall a l adv eff m m' evs,
  check_madvise a l adv eff m = CheckOk m' evs -> vm_keep m m'.
Proof. intros a l adv [r ws zs us cs ci] m m' evs H. unfold check_madvise in H. crush_ok H; init_sp_solve. Qed.

(** * The dispatcher at the five memory syscalls (NEW,            m1; the steps of LibA/NodesA's [dispatch]) *)
Local Ltac nm_dispatch K :=
  lazymatch K with
  | 214 => rewrite check_syscall_brk by (apply sysno_lit; lia)
  | 222 => rewrite check_syscall_mmap by (apply sysno_lit; lia)
  | 215 => rewrite check_syscall_munmap by (apply sysno_lit; lia)
  | 226 => rewrite check_syscall_mprotect by (apply sysno_lit; lia)
  | 233 => rewrite check_syscall_madvise by (apply sysno_lit; lia)
  end;
  rewrite ?in_a0_si, ?in_a1_si, ?in_a2_si, ?in_a3_si, ?in_a4_si, ?in_a5_si.

Local Ltac nm_dispatch_pure K :=
  lazymatch K with
  | 214 => rewrite check_syscall_brk by reflexivity
  | 222 => rewrite check_syscall_mmap by reflexivity
  | 215 => rewrite check_syscall_munmap by reflexivity
  | 226 => rewrite check_syscall_mprotect by reflexivity
  | 233 => rewrite check_syscall_madvise by reflexivity
  end; cbn [in_arg in_args nth pure_input].

Lemma nm_brk_dispatch : forall segs ms (req : word) eff m,
  areg ms 10 = req -> check_syscall (sys_input segs ms (Z_to_bv 64 214)) eff m = check_brk req eff m.
Proof. intros segs ms req eff m H0. nm_dispatch 214. rewrite H0. reflexivity. Qed.

Lemma nm_brk_dispatch_pure : forall (req : word) eff m,
  check_syscall (pure_input 214 [req]) eff m = check_brk req eff m.
Proof. intros. nm_dispatch_pure 214. reflexivity. Qed.

Lemma nm_mmap_dispatch : forall segs ms (addr len prot flags fd off : word) eff m,
  areg ms 10 = addr -> areg ms 11 = len -> areg ms 12 = prot -> areg ms 13 = flags -> areg ms 14 = fd -> areg ms 15 = off ->
  check_syscall (sys_input segs ms (Z_to_bv 64 222)) eff m = check_mmap addr len prot flags fd off eff m.
Proof. intros segs ms addr len prot flags fd off eff m H0 H1 H2 H3 H4 H5. nm_dispatch 222. rewrite H0, H1, H2, H3, H4, H5. reflexivity. Qed.

Lemma nm_mmap_dispatch_pure : forall (addr len prot flags fd off : word) eff m,
  check_syscall (pure_input 222 [addr; len; prot; flags; fd; off]) eff m = check_mmap addr len prot flags fd off eff m.
Proof. intros. nm_dispatch_pure 222. reflexivity. Qed.

Lemma nm_munmap_dispatch : forall segs ms (addr len : word) eff m,
  areg ms 10 = addr -> areg ms 11 = len ->
  check_syscall (sys_input segs ms (Z_to_bv 64 215)) eff m = check_munmap addr len eff m.
Proof. intros segs ms addr len eff m H0 H1. nm_dispatch 215. rewrite H0, H1. reflexivity. Qed.

Lemma nm_munmap_dispatch_pure : forall (addr len : word) eff m,
  check_syscall (pure_input 215 [addr; len]) eff m = check_munmap addr len eff m.
Proof. intros. nm_dispatch_pure 215. reflexivity. Qed.

Lemma nm_mprotect_dispatch : forall segs ms (addr len prot : word) eff m,
  areg ms 10 = addr -> areg ms 11 = len -> areg ms 12 = prot ->
  check_syscall (sys_input segs ms (Z_to_bv 64 226)) eff m = check_mprotect addr len prot eff m.
Proof. intros segs ms addr len prot eff m H0 H1 H2. nm_dispatch 226. rewrite H0, H1, H2. reflexivity. Qed.

Lemma nm_mprotect_dispatch_pure : forall (addr len prot : word) eff m,
  check_syscall (pure_input 226 [addr; len; prot]) eff m = check_mprotect addr len prot eff m.
Proof. intros. nm_dispatch_pure 226. reflexivity. Qed.

Lemma nm_madvise_dispatch : forall segs ms (addr len advice : word) eff m,
  areg ms 10 = addr -> areg ms 11 = len -> areg ms 12 = advice ->
  check_syscall (sys_input segs ms (Z_to_bv 64 233)) eff m = check_madvise addr len (int32 advice) eff m.
Proof. intros segs ms addr len advice eff m H0 H1 H2. nm_dispatch 233. rewrite H0, H1, H2. reflexivity. Qed.

Lemma nm_madvise_dispatch_pure : forall (addr len advice : word) eff m,
  check_syscall (pure_input 233 [addr; len; advice]) eff m = check_madvise addr len (int32 advice) eff m.
Proof. intros. nm_dispatch_pure 233. reflexivity. Qed.

(** brk never answers unmodeled (LibA/NodesA brk_factsA's last step,           ) *)
Lemma nm_check_brk_not_unmodeled : forall req eff m, check_brk req eff m <> CheckUnmodeled.
Proof.
  intros req [r ws zs us cs ci] m. unfold check_brk. destruct ws; [|discriminate]. destruct cs; [|discriminate].
  destruct ci; [|discriminate]. destruct (_ && _); discriminate.
Qed.

(** * The node relation of the memory nodes *)
(** mmap on the shared nstep (LibA/NodesA nstepA_mmap_iff's proof; on lps          nstep has no NORESERVE clause) *)
Lemma nm_nstep_mmap_iff : forall addr len prot flags m eff m' evs,
  nstep (NMmap addr len prot flags) m eff m' evs <->
  check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff m = CheckOk m' evs
  /\ ~ spurious_refusal_cfg alloc_forced_cfg
         (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags;
                          Z_to_bv 64 (-1); Z_to_bv 64 0]) m eff.
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. nm_dispatch_pure 222.
  split; [tauto|]. intros [H Hns]. split; [| split; [exact H| exact Hns]].
  destruct (check_mmap_quiet _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & ->). reflexivity.
Qed.

(*            na5: the old Lib/Nodes [nstep_madvise_iff] on the shared node relation (evs = [] from the check) *)
Lemma nstep_madvise_iffA : forall addr len advice m eff m' evs,
  nstep (NMadvise addr len advice) m eff m' evs <->
  (check_madvise (Z_to_bv 64 addr) (Z_to_bv 64 len) (int32 (Z_to_bv 64 advice)) eff m = CheckOk m' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 233 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 advice]) m eff).
Proof.
  intros addr len advice m eff m' evs. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff.
  rewrite check_syscall_madvise by reflexivity. cbn [in_arg in_args nth pure_input].
  split; [intros (_ & H & Hns); split; assumption|].
  intros [H Hns]. split; [exact (proj2 (proj2 (check_madvise_quiet _ _ _ _ _ _ _ H)))| split; assumption].
Qed.
