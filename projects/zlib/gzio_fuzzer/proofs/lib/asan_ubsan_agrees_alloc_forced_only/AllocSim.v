(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AllocSim.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence OmniEquivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run OmniRun.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Mm.Mmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import SimInv ExitSim PropExec CatSim CatExec WallSim.

Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AllocSim () := KReplay.lz_vm "##TbI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s`<7div_mod!sG<3add!t&@2!sD=8positive01!sKG3!sKG!t=-4Init9Datatypes4list01I4!u@&9micromega:ZM!s1';!uU%Proof00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!yO/!uO81!v6<8B!t\&C!y#@CZ!sT$Checker_sound!tB25Logic2eq01!w,=bool00K!sFA!sf3!t$,0!ttA=!tt0C!z7<4f!xz5!t3%5False!#3J=3mul!sC=div!sC<6modulo!sF<=mod_pos_b!v{%!xfG5!#5B=t!uW83and!uU?sub!vV69SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW3!th7not!v;Aneg!v;%!sM+5!t;$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#6#A2K!z0@!#6#/2!w{D5Psatz06!sOK!#7m<3nat!sEC1!t5K4!#47=3Pol!#:7>1Z03!vBN1!#8{?3!sD@2!#6}E8!v1<6option!slH5!}5I3!#7gD2!sIE!slF5!u&F!smF4!y#K5!sOK7!xiN3C4ELinuxProcessSemantics?!s<25State?page_round_up_Z!sdQ9!sd$size!#3s76eq_ind!sB88!sB%_rC99OSSVerify6!u:$s4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only8AllocSim7WithFP1D!uP$8_le_!u_,!#5V;<eq_decidable!#;e8or!#@N7!}~02!sGC3!z#F6!#GM@ad!#BE=prod00I45stdpp9bitvector;definitions2bv!#>a-!#3w3N02C!sg@;bv_unsigned!sPA6b!t~$!sKA7Z_to_b!#=p<3pow!z\Q;region_freeC8!y|nPropExec9u64_range!{'~P1F!}Z2!#=5$s!|e85proj!#DI<:comparison!#DO=!sL/!xtB7bv_wrap!w}<9mod_smal!#CW<4of_NK!#A~;1!tPA@!yO&!zK,!t6;>pow_pos!#AV%!~?84Tru!#Ep>:pow!sf&!#8XD7!y,~P1B!{E-_prefix".
Open Scope bv_scope.

Section WithFP1.
Context {fx : FPState}.

(* ========================================================================= *)
(* Local word-algebra helpers (candidates to lift into BvBase/PropExec if a  *)
(* second Common file needs them).                                           *)
(* ========================================================================= *)

(** Unsigned value of a non-wrapping [bv] sum. *)
Lemma u_add_small : forall a b : word,
  (bv_unsigned a + bv_unsigned b < 2 ^ 64)%Z ->
  bv_unsigned (a + b) = (bv_unsigned a + bv_unsigned b)%Z.
Proof.
  intros a b H. rewrite bv_add_unsigned, bv_wrap64_mod. apply Z.mod_small.
  pose proof (u64_range a). pose proof (u64_range b). lia.
Qed.

Lemma word_add_0_r : forall a : word, a + Z_to_bv 64 0 = a.
Proof.
  intro a. apply bv_eq.
  rewrite bv_add_unsigned.
  change (bv_unsigned (Z_to_bv 64 0)) with 0%Z.
  rewrite Z.add_0_r, bv_wrap64_mod. apply Z.mod_small. apply u64_range.
Qed.

(** [r + t - r = t] in the additive group of [bv 64] (no side conditions). *)
Lemma word_add_sub_cancel : forall r t : word, r + t - r = t.
Proof.
  intros r t. apply bv_eq.
  rewrite bv_sub_unsigned, bv_add_unsigned, !bv_wrap64_mod.
  rewrite Zminus_mod_idemp_l.
  replace (bv_unsigned r + bv_unsigned t - bv_unsigned r)%Z
    with (bv_unsigned t) by lia.
  apply Z.mod_small. apply u64_range.
Qed.

Lemma word_neq0_unsigned : forall r : word,
  r <> Z_to_bv 64 0 -> (bv_unsigned r <> 0)%Z.
Proof.
  intros r Hne Hu. apply Hne. apply bv_eq. rewrite Hu. reflexivity.
Qed.

(** Address-walk step for [wbytes_app] ([nat_to_word] offset form). *)
Lemma word_add_nat_S : forall (a : word) k,
  (a + 1) + nat_to_word k = a + nat_to_word (S k).
Proof.
  intros a k. apply bv_eq. unfold nat_to_word.
  rewrite !bv_add_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod.
  change (bv_unsigned (1 : word)) with 1%Z.
  rewrite Zplus_mod_idemp_l, !Zplus_mod_idemp_r.
  f_equal. lia.
Qed.

(* ========================================================================= *)
(* apply_zeros / zmem: the zero-backed grant as a functional overlay.        *)
(* ========================================================================= *)

(** The zero-fill of a single granted range [b, b+l).  Coverage is checked
    in [Z] over unsigned values, mirroring [Run.zeros_cover] (grant ranges
    never wrap). *)
Definition zmem (mem : word -> option byte) (b l : word) : word -> option byte :=
  fun a => if Z.leb (bv_unsigned b) (bv_unsigned a)
              && Z.ltb (bv_unsigned a) (bv_unsigned b + bv_unsigned l)
           then Some (Z_to_bv 8 0) else mem a.

Lemma apply_zeros_nil : forall mem, apply_zeros mem [] = mem.
Proof. reflexivity. Qed.

Lemma apply_zeros_one : forall mem b l,
  apply_zeros mem [(b, l)] = zmem mem b l.
Proof.
  intros mem b l. apply functional_extensionality. intro a.
  unfold apply_zeros, zeros_cover, zmem. cbn [existsb fst snd].
  rewrite orb_false_r. reflexivity.
Qed.

Lemma zmem_out : forall mem b l a,
  (bv_unsigned a < bv_unsigned b \/ bv_unsigned b + bv_unsigned l <= bv_unsigned a)%Z ->
  zmem mem b l a = mem a.
Proof.
  intros mem b l a Hd. unfold zmem.
  destruct Hd as [Hd | Hd].
  - assert (E : (bv_unsigned b <=? bv_unsigned a)%Z = false) by (apply Z.leb_gt; lia).
    rewrite E. reflexivity.
  - assert (E : (bv_unsigned a <? bv_unsigned b + bv_unsigned l)%Z = false)
      by (apply Z.ltb_ge; lia).
    rewrite E, andb_false_r. reflexivity.
Qed.

(** No-overflow hypothesis (inherited from [rdn_ext]); trivial at
    call sites — the read window sits far below 2^64. *)
Lemma rdn_zmem_out : forall segs mem b l (a : word) n,
  (bv_unsigned a + Z.of_nat n <= 2 ^ 64)%Z ->
  (bv_unsigned a + Z.of_nat n <= bv_unsigned b
   \/ bv_unsigned b + bv_unsigned l <= bv_unsigned a)%Z ->
  rdn segs (zmem mem b l) a n = rdn segs mem a n.
Proof.
  intros segs mem b l a n Hnw Hd. apply rdn_ext; [exact Hnw|].
  intros x Hx. apply zmem_out. lia.
Qed.

Lemma rdn_zmem_in1 : forall segs mem b l (a : word),
  (bv_unsigned b <= bv_unsigned a < bv_unsigned b + bv_unsigned l)%Z ->
  rdn segs (zmem mem b l) a 1 = Some [Z_to_bv 8 0].
Proof.
  intros segs mem b l a [Hlo Hhi]. cbn [rdn]. unfold zmem.
  rewrite (proj2 (Z.leb_le _ _) Hlo), (proj2 (Z.ltb_lt _ _) Hhi).
  reflexivity.
Qed.

(** wbytes over a split list — lets a store loop accumulate one flat
    [wbytes] over the granted region. *)
Lemma wbytes_app : forall {bs1 bs2 : list byte} m (a : word),
  wbytes m a (bs1 ++ bs2) = wbytes (wbytes m a bs1) (a + nat_to_word (length bs1)) bs2.
Proof.
  induction bs1 as [|b bs1 IH]; intros bs2 m a.
  - cbn [app wbytes length].
    replace (a + nat_to_word 0) with a; [reflexivity|].
    symmetry. exact (word_add_0_r a).
  - cbn [app wbytes length].
    rewrite IH, word_add_nat_S. reflexivity.
Qed.

(* ========================================================================= *)
(* Model plumbing for a brk transition.                                      *)
(* ========================================================================= *)

Lemma with_vmmaps_fds : forall h m, m_fds (with_vmmaps h m) = m_fds m.
Proof. reflexivity. Qed.
Lemma with_vmmaps_fs : forall h m, m_fs (with_vmmaps h m) = m_fs m.
Proof. reflexivity. Qed.
Lemma with_vmmaps_halted : forall h m, m_halted (with_vmmaps h m) = m_halted m.
Proof. reflexivity. Qed.
Lemma with_vmmaps_vm : forall h m, m_vmmaps (with_vmmaps h m) = h.
Proof. reflexivity. Qed.
Lemma with_vmmaps_lazy : forall h m,
  m_vm_lazy (with_vmmaps h m) = m_vm_lazy m.
Proof. reflexivity. Qed.

Lemma fd1chan_with_vmmaps : forall h m, fd1chan m -> fd1chan (with_vmmaps h m).
Proof. intros h m H. unfold fd1chan in *. exact H. Qed.

(** VM lifecycle cleanup rewrites only the sparse-backing ledgers, so it
    carries the fd table across unchanged. *)
Lemma fd1chan_forget_vm_ranges : forall ranges m,
  fd1chan m -> fd1chan (forget_vm_ranges ranges m).
Proof.
  induction ranges as [|[a n] ranges IH]; intros m H; cbn [forget_vm_ranges].
  - exact H.
  - apply IH. unfold fd1chan, vm_forget_range, with_vm_backing in *.
    cbn [m_fds m_fd] in *. exact H.
Qed.

(** advance-past-svc of a brk effect applied at the raw ecall record. *)
Lemma adv_brk : forall regs pc x8 mem rom r zs,
  advance_past_svc (apply_effect
    {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := Some x8;
       ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |} (mkEffect r [] zs))
  = mkst (regupd regs 10 r) (v_addi pc 4) (apply_zeros mem zs) rom.
Proof.
  intros regs pc x8 mem rom r zs.
  unfold apply_effect, advance_past_svc, RiscvSemantics.set_reg, ms_pc.
  rewrite bv_eqb_neq by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
  cbv beta iota zeta.
  cbn [ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom
       eff_ret eff_writes eff_zeros apply_writes].
  unfold mkst, regupd.
  rewrite b_npc4. reflexivity.
Qed.

(* ========================================================================= *)
(* brk syscall-spec decoding, through the verified checker.                  *)
(* ========================================================================= *)

Lemma in_sysno_sys_input214 : forall segs ms x8,
  in_sysno (sys_input segs ms x8) = x8.
Proof. reflexivity. Qed.

Lemma in_arg0_sys_input214 : forall segs ms x8,
  in_arg (sys_input segs ms x8) 0 = ms_gpr ms 0.
Proof. reflexivity. Qed.

(** Which arm answers this number, on the SPEC side.  [syscall_spec] is
    [dispatch spec_table], so fixing the number settles the table lookup by
    conversion and the dispatcher disappears -- the same one-line argument
    [Checks.Sys.DispatchCompute] makes for [check_syscall], made here
    instead so that this file needs only the brk checker rather than the
    module that re-exports every arm's. *)
Lemma syscall_spec_brk : forall segs ms x8 model o,
  bv_unsigned x8 = 214%Z ->
  (syscall_spec (sys_input segs ms x8) model o
   <-> brk_spec (ms_gpr ms 0) (sys_input segs ms x8) model o).
Proof.
  intros segs ms x8 model o Hno. unfold syscall_spec, dispatch.
  rewrite in_sysno_sys_input214, Hno. reflexivity.
Qed.

(** The allocator examples have no lazy mappings or materialized sparse
    pages.  Package a VM ledger with that empty backing state for the pure
    outcome algebra below. *)
Definition vm_model (h : VmMaps) : Model :=
  mkModel [] h IEof [] None None None.

Definition brk_grow_ok (h : VmMaps) (req r : word) : bool :=
  Mmap.brk_grow_ok (vm_model h) req r.

(** The admissibility condition used by the pure allocator outcome algebra. *)
Definition brk_r_ok (h : VmMaps) (req r : word) : Prop :=
  Mmap.brk_r_ok (vm_model h) req r = true.

(** The corresponding condition at a live syscall state, whose backing
    ledger is part of the decision. *)
Definition brk_resolution_ok (m : Model) (req r : word) : Prop :=
  Mmap.brk_r_ok m req r = true.

(** The model after adopting resolution [r]. *)
Definition brk_model (req r : word) (m : Model) : Model :=
  with_brk_next m req r.

(** ... and so [brk] as a whole does: it retags the break, rewrites the
    VM ledger and forgets the backing of what it unmapped.  Stated at
    [brk_model] rather than at its [with_vmmaps] core so that a proof
    stepping over a brk node does not have to know how [with_brk_next] is
    layered. *)
Lemma fd1chan_brk_model : forall req r m,
  fd1chan m -> fd1chan (brk_model req r m).
Proof.
  intros req r m H. unfold brk_model, with_brk_next. cbv zeta.
  apply fd1chan_forget_vm_ranges, fd1chan_with_vmmaps, H.
Qed.

Lemma check_brk_ok_inv : forall req eff m m' evs,
  check_brk req eff m = CheckOk m' evs ->
  eff = mkEffectU (eff_ret eff) []
          (brk_zeros req (eff_ret eff) (vm_brk (m_vmmaps m)))
          (brk_unmaps (eff_ret eff) (vm_brk (m_vmmaps m))) [] []
  /\ evs = []
  /\ brk_resolution_ok m req (eff_ret eff)
  /\ m' = brk_model req (eff_ret eff) m.
Proof.
  intros req [r ws zs us cs copyins] m m' evs H.
  unfold check_brk in H.
  destruct ws as [|? ?]; [|discriminate].
  destruct cs as [|? ?]; [|discriminate].
  destruct copyins as [|? ?]; [|discriminate].
  destruct (Mmap.brk_r_ok m req r) eqn:HR; [|cbn [andb] in H; discriminate].
  destruct (listNN_eqb zs (brk_zeros req r (vm_brk (m_vmmaps m)))) eqn:HZ;
    [|cbn [andb] in H; discriminate].
  destruct (listNN_eqb us (brk_unmaps r (vm_brk (m_vmmaps m)))) eqn:HU;
    [|cbn [andb] in H; discriminate].
  cbn [andb] in H.
  apply listNN_eqb_eq in HZ. subst zs.
  apply listNN_eqb_eq in HU. subst us.
  inversion H; clear H; subst.
  cbn [eff_ret]. unfold brk_resolution_ok, brk_model.
  repeat split; try reflexivity. exact HR.
Qed.

Lemma check_brk_ok_intro : forall req r m,
  brk_resolution_ok m req r ->
  check_brk req (mkEffectU r [] (brk_zeros req r (vm_brk (m_vmmaps m)))
                              (brk_unmaps r (vm_brk (m_vmmaps m))) [] []) m
  = CheckOk (brk_model req r m) [].
Proof.
  intros req r m HR. unfold brk_resolution_ok in HR.
  unfold check_brk. rewrite HR.
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl).
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl).
  unfold brk_model. reflexivity.
Qed.

(** Admissible outcomes of a brk syscall, in terms of the resolved [r]. *)
Lemma brk_ok_iff : forall segs ms x8 model eff model' evs,
  bv_unsigned x8 = 214%Z ->
  (syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) <->
   (eff = mkEffectU (eff_ret eff) []
            (brk_zeros (ms_gpr ms 0) (eff_ret eff) (vm_brk (m_vmmaps model)))
            (brk_unmaps (eff_ret eff) (vm_brk (m_vmmaps model))) [] []
    /\ evs = []
    /\ brk_resolution_ok model (ms_gpr ms 0) (eff_ret eff)
    /\ model' = brk_model (ms_gpr ms 0) (eff_ret eff) model)).
Proof.
  intros segs ms x8 model eff model' evs Hno. split.
  - intro H. apply (proj1 (syscall_spec_brk _ _ _ _ _ Hno)) in H.
    apply check_brk_complete_ok in H.
    apply check_brk_ok_inv in H. exact H.
  - intros (Heff & -> & Hok & ->).
    apply (proj2 (syscall_spec_brk _ _ _ _ _ Hno)). apply check_brk_sound_ok.
    rewrite Heff at 1. cbn [eff_ret].
    apply check_brk_ok_intro. exact Hok.
Qed.

Lemma brk_ok_intro : forall segs ms x8 model r,
  bv_unsigned x8 = 214%Z ->
  brk_resolution_ok model (ms_gpr ms 0) r ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffectU r [] (brk_zeros (ms_gpr ms 0) r (vm_brk (m_vmmaps model)))
                        (brk_unmaps r (vm_brk (m_vmmaps model))) [] [])
        (brk_model (ms_gpr ms 0) r model) []).
Proof.
  intros segs ms x8 model r Hno Hok.
  apply (brk_ok_iff segs ms x8 model _ _ _ Hno). cbn [eff_ret]. auto.
Qed.

(** brk never takes the error transition. *)
Lemma brk_no_unmodeled : forall segs ms x8 model,
  bv_unsigned x8 = 214%Z ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled.
Proof.
  intros segs ms x8 model Hno H.
  apply (proj1 (syscall_spec_brk _ _ _ _ _ Hno)) in H.
  apply (check_brk_complete_unmodeled _ _ _ (mkEffect (Z_to_bv 64 0) [] [])) in H.
  unfold check_brk in H.
  destruct (Mmap.brk_r_ok model (ms_gpr ms 0) (Z_to_bv 64 0)
            && listNN_eqb []
                 (brk_zeros (ms_gpr ms 0) (Z_to_bv 64 0) (vm_brk (m_vmmaps model)))
            && listNN_eqb []
                 (brk_unmaps (Z_to_bv 64 0) (vm_brk (m_vmmaps model))));
    discriminate.
Qed.

(** brk is receptive: some resolution is always admissible.
    KEEPING the current break ([r = vm_brk h]) is admitted by every path
    (query/invalid returns it; shrink and grow both have the failure
    branch that keeps it). *)
Lemma brk_receptive : forall segs ms x8 model,
  bv_unsigned x8 = 214%Z ->
  exists eff model',
    syscall_spec (sys_input segs ms x8) model (Ok eff model' []).
Proof.
  intros segs ms x8 model Hno.
  pose (r := vm_brk (m_vmmaps model)).
  exists (mkEffectU r [] (brk_zeros (ms_gpr ms 0) r (vm_brk (m_vmmaps model)))
                        (brk_unmaps r (vm_brk (m_vmmaps model))) [] []),
         (brk_model (ms_gpr ms 0) r model).
  apply brk_ok_intro; [exact Hno|].
  unfold brk_resolution_ok, Mmap.brk_r_ok, r. cbv zeta.
  destruct (w_is0 (ms_gpr ms 0)
            || Z.ltb (bv_unsigned (ms_gpr ms 0))
                     (bv_unsigned (min_brk (m_vmmaps model)))).
  - apply bv_eqb_refl.
  - destruct (Z.ltb (bv_unsigned (ms_gpr ms 0))
                    (bv_unsigned (vm_brk (m_vmmaps model)))).
    + rewrite bv_eqb_refl, orb_true_r. reflexivity.
    + rewrite bv_eqb_refl, orb_true_r, andb_true_l.
      unfold brk_grow_ok, Mmap.brk_grow_ok.
      now rewrite Z.ltb_irrefl, andb_false_r.
Qed.

(** brk grow of req<>0 from an established nonzero break to r > old:
    the visible zero-fill is exactly the shared page-rounded range helper. *)
Lemma brk_zeros_grow : forall req r old,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned old)%Z -> (bv_unsigned old < bv_unsigned r)%Z ->
  brk_zeros req r old =
    brk_page_range (page_round_up_Z (bv_unsigned old))
                   (page_round_up_Z (bv_unsigned r)).
Proof.
  intros req r old Hreq Hold Hlt. unfold brk_zeros, brk_is_grow.
  assert (E1 : w_is0 req = false)
    by (unfold w_is0; apply bv_eqb_neq; exact Hreq).
  assert (E2 : (0 <? bv_unsigned old)%Z = true) by (apply Z.ltb_lt; lia).
  assert (E3 : (bv_unsigned old <? bv_unsigned r)%Z = true) by (apply Z.ltb_lt; lia).
  rewrite E1, E2, E3. reflexivity.
Qed.

(** The ledger records the SAME page-rounded range the zero-fill names:
    [Mmap.brk_grants] and [Mmap.brk_zeros] are one term, so a grow adds
    exactly the pages it installs and a grow inside one page adds
    nothing. *)
Lemma brk_grants_grow : forall req r old,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned old)%Z -> (bv_unsigned old < bv_unsigned r)%Z ->
  brk_grants req r old =
    brk_page_range (page_round_up_Z (bv_unsigned old))
                   (page_round_up_Z (bv_unsigned r)).
Proof.
  intros req r old Hreq Hold Hlt. unfold brk_grants, brk_is_grow.
  assert (E1 : w_is0 req = false)
    by (unfold w_is0; apply bv_eqb_neq; exact Hreq).
  assert (E2 : (0 <? bv_unsigned old)%Z = true) by (apply Z.ltb_lt; lia).
  assert (E3 : (bv_unsigned old <? bv_unsigned r)%Z = true) by (apply Z.ltb_lt; lia).
  rewrite E1, E2, E3. reflexivity.
Qed.

(** …and that is the same term as the zero-fill, with no hypotheses. *)
Lemma brk_grants_is_brk_zeros : forall req r old,
  brk_grants req r old = brk_zeros req r old.
Proof. reflexivity. Qed.

Lemma brk_zeros_query : forall r old, brk_zeros (Z_to_bv 64 0) r old = [].
Proof.
  intros r old. unfold brk_zeros, brk_is_grow, w_is0.
  rewrite bv_eqb_refl. reflexivity.
Qed.

Lemma brk_grants_query : forall r old, brk_grants (Z_to_bv 64 0) r old = [].
Proof.
  intros r old. unfold brk_grants, brk_is_grow, w_is0.
  rewrite bv_eqb_refl. reflexivity.
Qed.

Lemma brk_zeros_keep : forall req old, brk_zeros req old old = [].
Proof.
  intros req old. unfold brk_zeros, brk_is_grow.
  rewrite Z.ltb_irrefl, !andb_false_r. reflexivity.
Qed.

Lemma brk_grants_keep : forall req old, brk_grants req old old = [].
Proof.
  intros req old. unfold brk_grants, brk_is_grow.
  rewrite Z.ltb_irrefl, !andb_false_r. reflexivity.
Qed.

(** brk KEEPS the break: nothing is freed. *)
Lemma brk_unmaps_keep : forall old, brk_unmaps old old = [].
Proof.
  intros old. unfold brk_unmaps. cbv zeta.
  destruct (0 <? bv_unsigned old)%Z eqn:E; [|reflexivity].
  unfold brk_page_range. rewrite Z.ltb_irrefl. reflexivity.
Qed.

(** The QUERY resolution frees nothing — the same [r = vm_brk h] premise
    [brk_model_query] takes, so a query node discharges both from it. *)
Lemma brk_unmaps_query : forall h r,
  r = vm_brk h -> brk_unmaps r (vm_brk h) = [].
Proof. intros h r ->. apply brk_unmaps_keep. Qed.

(** Any resolution that does not LOWER the break frees nothing: page
    rounding is monotone, so the freed interval is empty.  This covers
    the query/invalid path ([r = old]) and both grow resolutions. *)
Lemma brk_unmaps_grow : forall r old,
  (bv_unsigned old <= bv_unsigned r)%Z -> brk_unmaps r old = [].
Proof.
  intros r old H. unfold brk_unmaps. cbv zeta.
  destruct (0 <? bv_unsigned old)%Z eqn:E0; [|reflexivity].
  assert (E : (page_round_up_Z (bv_unsigned r)
               <? page_round_up_Z (bv_unsigned old))%Z = false)
    by (apply Z.ltb_ge, page_round_up_Z_mono, H).
  unfold brk_page_range. rewrite E. reflexivity.
Qed.

(** Unfolding [brk_grow_ok] on an actual grow. *)
Lemma brk_grow_ok_grow : forall h req r,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned (vm_brk h))%Z -> (bv_unsigned (vm_brk h) < bv_unsigned r)%Z ->
  brk_grow_ok h req r
  = ((if (page_round_up_Z (bv_unsigned (vm_brk h))
          <? page_round_up_Z (bv_unsigned r))%Z
      then (page_round_up_Z (bv_unsigned r) <=? alloc_top h)%Z
           && region_free (vm_reserved h ++ vm_maps h)
                (Z_to_bv 64 (page_round_up_Z (bv_unsigned (vm_brk h))))
                (Z_to_bv 64 (page_round_up_Z (bv_unsigned r) + page_size
                             - page_round_up_Z (bv_unsigned (vm_brk h))))
      else true)
     && (vm_backed_bytes h + brk_grow_bytes h r <=? vm_limit h)%Z)%bool.
Proof.
  intros h req r Hreq H0 Hlt.
  assert (Hmaps : m_vmmaps (vm_model h) = h) by reflexivity.
  assert (Hbacked : vm_backing_used (vm_model h) = vm_backed_bytes h).
  { unfold vm_backing_used, vm_model.
    cbv [mkModel m_vmmaps m_vm m_vm_lazy m_vm_materialized
         vmst_lazy vmst_materialized].
    change ((live_bytes (vm_backed_maps h) + 0)%Z =
            live_bytes (vm_backed_maps h)).
    apply Z.add_0_r. }
  unfold brk_grow_ok, Mmap.brk_grow_ok, Mmap.brk_budget_ok.
  rewrite Hmaps, Hbacked.
  assert (E2 : (0 <? bv_unsigned (vm_brk h))%Z = true) by (apply Z.ltb_lt; lia).
  assert (E3 : (bv_unsigned (vm_brk h) <? bv_unsigned r)%Z = true)
    by (apply Z.ltb_lt; lia).
  rewrite E2, E3. reflexivity.
Qed.

Lemma brk_grow_ok_keep : forall h req,
  brk_grow_ok h req (vm_brk h) = true.
Proof.
  intros h req. unfold brk_grow_ok, Mmap.brk_grow_ok.
  cbv [vm_model mkModel m_vmmaps m_vm vm_backing_used m_vm_lazy
       m_vm_materialized vmst_lazy vmst_materialized].
  cbn [vmst_maps vm_backed_bytes maps_subtract_all].
  rewrite Z.ltb_irrefl, andb_false_r. reflexivity.
Qed.

(** Elementary page-rounding facts used by the allocator examples. *)
Lemma page_round_up_Z_aligned : forall z,
  (0 <= z)%Z -> (z mod page_size = 0)%Z -> page_round_up_Z z = z.
Proof.
  intros z Hz Hmod. unfold page_round_up_Z, page_size in *.
  pose proof (Z.div_mod z 4096 ltac:(lia)) as Hdiv.
  replace (z + 4096 - 1)%Z with
    (4095 + (z / 4096) * 4096)%Z by lia.
  rewrite Z.div_add by lia.
  rewrite Z.div_small by lia. lia.
Qed.

Lemma page_round_up_Z_bounds : forall z,
  (0 <= z)%Z ->
  (z <= page_round_up_Z z <= z + page_size - 1)%Z.
Proof.
  intros z Hz. unfold page_round_up_Z, page_size.
  pose proof (Z.div_mod (z + 4096 - 1) 4096 ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound (z + 4096 - 1) 4096 ltac:(lia)) as Hmod.
  lia.
Qed.

(** Eight-byte chunk rounding is contained in page rounding. *)
Lemma round8_le_page_round : forall z,
  (0 <= z)%Z ->
  ((((z + 7) / 8) * 8) <= page_round_up_Z z)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_AllocSim ()) [] "#$G=p%1p%2p%3p%4p'2g0000S10g000NS11g000jS12f0O2S13g001HS14g001iS15f1g002FS16g002dS17Q17g003IS18O1O1O1S19O2S1:Q!sJ$3nS1;Q!s%&!sH$S1<O1S1=O1S1>g004SS1?g0053S1@O1g005_S1AQ!s3&6?S1BQ10!s3%]S1C!s3'7;S1Dg007_S1E!s;'8JS1Fg008iS1GQ1Gg009IS1Hg009iS1IQ!sQ&Q1FQ!sG$Q!sB$:MS1JQ!u}$;8S1KQ10Q1>O2S1Lg00;[S1MQ!s<&2O2S1NO4g00<BS1OO7O6S1Pg00<b!t+,HO2S1Qg00=Df0f2g00>6S1Rg00>PS1Sg00?0S1TO2g00?PS1UQ!s;%jf0f2O2Q1TO3dg00@V!tC%f1O3O4S1Vi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q1U!uB%Q12O3S1Wg00A5S1XpB1!xh$Yf0i237__arith!s[$3O3!s]':Q15g00ARS1ZQ!wu$AoS1[!s?$!v=$\!u8$BLS1]!s;'O2O3g00BlS1^Q15f2Q!y$%_!tT$?!xG$Q!xO&Q!xJ&Q!xE&Q!wh9Q!wc$Q1Ng00CSS1`Q1LO4Q1OO7S1aQ1QQ1V!v/%!u{%!ur%g00D:S1bQ12!t|&cf0!uX'g00DVS1dQ11!sF$]Q!to$O2S1eO2Q1bQ1e!uE&Q!{f$E1S1fQ15f3Q16Q!{;,!s%5=!{o%!{u'g!s1,hO2!sc$8O1O2S1iQ1h!v0ED!v09!vG@!zi%hO2S1jQ1MQ1N!vM&O6S1k!vO;!xd'h!yC&lQ!y>,m!vY,!sM'iQ15Q1Z!sV$[!s5$h!vM%]!s3,O3Q1^Q!vW%4Q!uw3n!uwH!y%AQ1`Q1j!x|+o!uS=!xw%!v3$p!uD/!xr/n!sG&q!xr&q!u>&g00ENS1rQ15f5!{7&s!y6$!sc's!s1,!y\$t!s|-5f7!sZ&u!yj&!vu%!s+%g00F?S1vQ15f6!sN&w!t&0wO2S1xQ!sz,[Q15f8!sR&y!sz6Q1r!w<&7!w<4z!s8&!sq%z!s1,!up${!u--!sg$9!sg4|!v3&!t?1v!sV&8!sV4}!t?0}O2S1~Q!t7,[!s_&:!s_32!{&&21!t:34!tg&9O2S2!w8%g00G0S23Q1WO1S24!zd'!s~$!sN$5!zn'>Q1[Q25!wo%26!zq%!s6&O2O3!t4'^!s;'Q1c!y=15f;!s{&7!sl&8!yG%28!wS0g00GIS29Q!sN&!yj$>!#9;$2:!sz$!s7%!sz$<!sz&;!sz&<!vS%2<!sW$!sz-H0S2=Q!sN&Q1W!ub'!y,$=!sl&>!sD&!uG+g00HVS2?Q!sA+!s_+!tM$>!s_&@!tM&AQ2@!v',[Q!s?+B!sZ,?!sZ&C!sx&!wb%!x=$@!x=4D!x=&EQ23Q1lO1S2F!tP'!sY$A!sY4G!#3j/2G!sh&H!wz&!s6'I!w},S2J!x$$!sA'KQ1p!x'1!t9$B!t94L!sW&M!x8&M!{L0S2NQ29Q!sL+O!x$$h!x9&P!x9'h!t0,C!t04Q!sb&R!xF&R!xF0S2SQ2=Q!sL+TQ1l!xG-!sz$D!sz4U!sT&V!xW-S2WQ2?Q!sB+X!sp-!tl'E!sp4Y!sT&ZQ2Y!sp,[!w>$!sB'\!sj0F!sj2!sK&]!sK$dQ13Q1bf!}z%!wH%fHQ1Zf9!y]&^!u}&^Q15fH!y_&_O2O2fB!wu%f!v{$`Q1bf3!t'&a!x:+f;!wo$f!{l'!t/$LQ1Zf=!t/&b!t/&bQ15fL!t/&c!t/$H!sj&=!sj%>!z},0!#D5$I<S2dQ1@g00I\S2eg00JHS2f!sD%K1S2g!s1&ZS2hQ!s%'g00L9S2iO1O1S2jO1S2kO1S2lO2S2mQ!sf'LXS2n!s1%MA!s-&b!wP+oQ!t'$Q2jO2S2pO3S2q!s9'iO2S2rO!#@P$N@S2sO2Q!tx$Q2e!t-%!sQ'kO2S2t!s:'pQ!s]%Q!sX$!#<c%O3S2uO3Q!#H>+NlS2v!t`%OJS2wQ10!wL%xf1Q!s5%3O2S2yO4Q!#HZ+OhS2z!#==7!s=:1ag00PLS2{Q1G!si$PnS2|!#@yUNg00QRS2}g00R9S2~!s<$7!vk'30!#>Y&3!#?1A30Q!#E/-O7O8Q!tm&Q!uSRP!s_+!t@?g00R\S3!z5$!u,&8O2S33!#CF&9O2S34O3S35Q1MQ!sP$g00S?S36!sG$L!s^';!ue+7O3Q30O3!u<'!u:D!#B=B2}Q3!st'S3!su-!wsV33!su$!u3$37Q1LO3S39!t'&!saB9!sa$5!wd-O8O8!#Ct:i244__x1pB0124i254__x2!s4$5i264__x3!s4$!vg%!s%%!#={+f3!~v%3!#=d/Q1Y!#6E&_!#?2'!{u$3:f4!#>x,2`!#4=%3Q1Zf4!#4=$3;!#4=$3;Q!#Jd$9O2!#A|2!s++124!s+$5!s+$6f0f@fAfPfEfFfOO6!#F;$i273H1!u>%7i283H1!uY%8f1f0O2n20010!s#$12!s/&i293H1!v6%9i2:3H10!s3$:!sZ?;2r!v}%;i2<2q!s2%<i2=2H9!s2$=i2>2H7!s2$>i2?2H!tr%?i2@2H5!s2$@i2A2H4!s2$Ai2B1r!s1$Bi2C1q!s1$Ci2D2H3!s2$Di2E2H2!s2$Ei2F2H!xI%Fi2G2H!tP%Gi2H1H!s1$Hi2I6__sat!t_%Ii2J7!s6$1!sR%Ji2K!s7&!so%Ki2L!s7&!t4%L!w{&!xG%[Q!#IW'!x+$!#Bk%3<Q1s!#LU$rQ!#Hu'!#Hj-]Q!#H`9vQ!#Iu%!sP'uO2!#IJ/!#FH%!#I@5!#Gh&!#G]-]Q!#GF%!t66!#Hp$!sP'|O2!#H=5;!#>@23=!#<R$3>!#H=4!t9&Q!#C7'3=!#Bx+3!uJ$]Q!sg&!#Gi0!s;&!#Bd8<!tR4?!tR&@!}7$Q3@!uY0Q29Q!sI&Q!#BS7=!sw4!#E&$S3B!x-&B!#BS/Q2=Q!sI&!#BM5>!st4!#C[&!~J-?Q!s<+!#BD3?!sg4!#G&%3EQ3D!#H'-!s?&!sd&!#GQ&3F!s7$4!#GC%9O!y8%Q!#LM-B!#8w%G!#LM/3G!yb&!w_$!s3'!w_0!s;%!#LJ5C!sx&H!{a&I!wR&I!#5d029Q!sI&Q!#L:4D!sj&J!sj&K!wE&K!wE5!sI%!#L52E!sg&L!sD&!w81L!sZ3]!#Eg%!sZ$M!sD%3M!w$0!s<&!sT+G!sT&N!tq&O!sA$!#8P&7O2S3PQ1b!#SH%S3QQ11fI!#F@%!zS$fC!sS&!sn$RQ1b!#Q{%S3S!sp,4O2S3TQ1b!#8X'UQ11fM!#F%%!sp%I!sS&6O2S3V!tE&!sS$Wp-!#:@'0Q2u!#Xw'2v!s7$xf!s1+yf3!#Y5&O4!#C#+!#@MRo!#={Ag00SbS3X!sB7f5O6!#=`@!#C$+!#g9&O2S3Y!#Zf03Z!#B^^k!#B^JTFS3[Q10!#B:$Q33Q1jO!#B^'!}l,\O3!#B`'!#@N%1jQ!#BK$YO3S3]!#BNK!#Ay,!#AbOjO3S3^!t5+!#A3>!#A'$!#@{$!#@s$i2M4__p!#>5$M!yg01pQ1df4Q2a!#@u+m!#TD/2!#4s1!#8G'!#A1$_!#A13!#A-+h!#@oJ!s+$Mf0!{l&@O2S3`f@fAfQfEfFfPO!#?B$!#@{%!#@tB!#@m$!#@fB!sx$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#?s$I!s+$J!s+$K!s+$LQ11f6!#??&!vu$6!vu4h!s'&O!#=<$u!#4^+[!#>A+0Q1R!s:'!#=}$S3aO!#f:%f0Q3aO3S3beQ3b!sP&!#]x$!sE$2Q26O3S3ceQ3cQ1r!#]-+1Q12Q27O!#?x-]!#[p&!#?H4!#\j'!s^%;O2S3d!sa,2B!#@S4!#<U'!sH$3AO!#?{,3E!t15!#<D'!sH%CO2S3e!#@V/!#;l'f!#@?4!#<>&!#@?'2D!#@?,fO2Q3F!#`z1!#<p&!#@7,2!#;A%2I!{20Q29!#\O&!#?m/!#\&$1Q2M!#;+3!#\#%!#?K/!#[1%!#:z1!s<+!#?4,!#Zi%Q2U!sP,V!uL$Z!sH$4!#:|'!#>X'3N!#>N0!#;+$O2Q3O!#>F1!s@%!#>F22!#ou%3g!uy%3g!xy0!uy$!sI%!#><5I!#<I%h!sj&i!v6%3i!#><4!sI%!#><2J!sg&j!sD&!#><0j!sZ3!tC$K!sZ&k!sD%3k!#></!s<%S3l!vq'c!s7&m!s7$dQ3PQ!#=y$F!vT$6Q1gO1S3nfEO!#[x$3RQ!#=m$3TQ!#=Y$JQ1ZQ3nfI!sH$NQ3VQ3Wp-0!#6_0!#=N$!#ZA7hQ2lO1S3oO2S3p!sB'!#[n%Q!#Z[+qg00Ti!#:R$U!~]%!w?$rO3S3qO3!s$%!#Zy1!#>g2!s+%wQ10f4O2f2!#>i+!#?$+!sD$5O2!#?/0S3r!#?2Za!#V/_!#V~$!#>p%<O2S3s!#V+&!#?e97O6O7O8S3t!#>{Z!#A4B!tH;8O6Q!#@E$S3u!#Yl_!#?y/0!#?y$!#?i'!#?P&S3v!t3a!t,'34!#@k5LQ33O3Q3s!#\8'S3w!#@iC1!#@iT!#BI$3nO2Q37!#]M,!s$'!#@rNN4__x!s:%Ni2O4__x!sB%O!#A-$i2P4__p!sb%P!}^9!#5\$3Tf6!#4T&S3x!#A[%8Q1b!#=M%!sC,y!#42&nQ15Q3_f6O2O3S3z!s>'s!s>$:!s>'{Q3V!#Vd'3n!s=$!#AY8!#AeBN!s+$O!#Aq$!s+$Pf0Q3`Q1b!#k&&3|f@f9fVfMfNf>fEfRfTfUO!#@|$!#B&~!#B&~Li2Q6heq_q8!s6$Qi2R!s6%!$/&$RQ11f1!v}&0!#B,$!#A?$1O!#A?&1Q21O3S3}eQ3}!#B0+!#wu&3~!sP+3Q3~O3S40eQ40Q1r!#A1'!#@~/A!#AY5!#mk&!sH%!s1$!#[3-C!#<>/!s^'r!#A-'!#@{-3F!#AV5D!#AV/DO!#B-,2H!sV22EQ2JQ2KQ2NQ2OQ2SQ2TQ2WQ2XQ2[Q!#r6$!#qo%4!#>P'!#?2'2_!#|%0!#>6$O2Q3g!#Az1!#>P%!#?2-!#>;$bQ3i!ug0Q29!#>;'!#?#1!#=v%S4!wv$1Q41!#>u4!#>A23l!#>c2k!sH3mQ2c!#>Q-!#>@%!uk$]Q15fM!#YX,1!#>R/Q1Zf!#X}&Z!#uN%O2fI!#>R4Q1ZfK!sP+J!sP'O!#>ZCg00V;Q2r!#>b+3q!#>k23oO1O2!sE'!#>n-n!s/$oQ2t!#>K&!#>M%O!#>O6!#=eD!#<,D!#;&D!#:?D!#9Im!#S-$3Q1LO!#9T$^!#9A]!#99$!#91-!#9%>3xQ3yQ3zQ!#8&&Q1Zf!$+g&Z!#9#1!s+>!#82O!#8$%WfNfOf>fEfSfUfV!#8$~!#8$~!#8$&!s+$Q!s+$Ri2S2H!#m-$Si2T2!#8+%Ti2U2!#8H%Ui2V6Hpceil!s6$Vi2W6H8!s6+Wi2X5Hpmod!s5$Xi2Y2H!sm%Yi2Z5H8!sA'Zi2[2H!s|%[!x1%Q1\!x2$g00Vgf1O1O2ei2\2Hz!vP$\i2]1!s1%]o").
Qed.

Lemma round8_le_page_grant : forall old n,
  (0 <= old)%Z -> (0 <= n)%Z ->
  (old mod page_size = 0)%Z ->
  ((((n + 7) / 8) * 8) <= page_round_up_Z (old + n) - old)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_AllocSim ()) [] "#$N3p%1p%2p%3p'2g0000S10Q10g000NS11g000jS12f1O2S13Q13g00?PS14!sK%BLS15f3g00WeS16O2Q12O3g001HS17f4g002FS18g003nS19Q!s%Cg003IS1:O1O1S1;O1S1<O1!s$5S1=g004SS1>g0053S1?O1g005_S1@Q!s3&6?S1AQ10!s3%]S1B!s3'7;S1Cg007_S1D!s;'8JS1Eg008iS1FQ1Fg009IS1Gg009iS1HQ!sQ&Q1EQ!sG$Q!sB$:MS1I!v,%;8S1JQ10Q1=O2S1Kg00;[S1LQ!s<&2O2S1MO4g00<BS1NO7O6S1Og00<b!t+,GO2S1Pg00=Df0f2g00>6g00>PS1Qg00?0S1RO2Q14Q!s6%jf0f2O2Q1RO3dg00@V!t;%f1O3O4S1Si204__ffpB2120i218__varmap!s8$1i225__wit!s5$!t$%0Q1=!x;$S1Tg00A5S1UpB1!y8$Vf0i237__arith!s[$3S1WO3!s`%!xe$1iS1Xg00ARS1YQ!wt$AoS1Zf4!v;$O2Q15!s2+!yI$ENS1[f5Q1=f3O3Q11Q12!vg&\!s4'5f6!sY&!tZ%g00F?S1]!s=$f4O3Q!sR,Zf7!se&^!sU'Q17!s;&g00G0S1_Q1TO1S1`!u0&8Q1XQ!t~$Q1Zf8!ty-!s2'O3!tH+BlS1a!s?&g00D:S1b!u&,cg00DVS1d!u2,9!sA&eO2Q1bQ1e!uB3GIS1f!sM&!sH$=!yJ&gQ1d!s7'5f:!sn&hO2!t'$h!sL$!sn-H0S1i!sM&Q1T!x?'Zf;!s`&j!xI$!sV,VS1k!sC&!sV-5f<!s9$f<!sR'Q1Z!s:&!sG&=!s3,!s%,g00I<S1lQ1?g00I\S1mg00JHS1n!sD%K1S1o!s1&ZS1pQ1pg00L9S1q!~;%rO2S1sQ!sV$Q!sQ$Q1pQ!sD$2S1t!s9'qO2S1uO3!yV$N@S1vO2Q!tF$Q1mQ!t<'LXS1w!s1%MAS1x!s1&bQ1:!sv%yQ1sO3!t<'w!s+$yQ1tO3Q!t+%Q!t#%>Q1?O1!s7%!#3k'NlS1z!sY$z!t#%OJS1{!{m$O2f2Q!#40%O4f1Q!s>%3O2O4Q!#4;+OhS1|!#3c6Q!s=;Og00PLS1}Q1FO1Q!#4I8Q!#4D&R9S1~!s1%2dS20!un'21Q1Lg00R\S22!sF%S?S23!uC$KQ!sZ$Q19!sU+4O3S25!s>';O2S26O3O4Q1NO7O8Q!t]+!u+:!tt>Q26Q1LQ1M!st&Q!uQGQ!u+'TFS27!s7+!to':O2S28Q1KO3!#6~&8!uB+9O3Q!u`%24!sI$O3Q1LQ!sm/!s+&1Q28O3!sm%29!uf-O8Q1PQ1S!#6T$!#6H$!#6?$i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$!tJ$!s%,V!#4B%3!#4B'f2O2f4!#42+!#6m&!~'$!}k'Xg00E1S2:Q1Xf!#4;$!uo,Q1Yf3!#5+&!sI$Q1Xf4!#95$!sP0!t2'!s++124!s+$5!s+$6!s+$7f0f1f?f2f>f7f;O6!#8Z$i281r!s1$8i291q!s1$9i2:2H3!s2$:i2;2H2!s2$;i2<2H!vX%<i2=2H!vj%=i2>1H!s1$>i2?6__sat!sA%?i2@!s6%!s]%@!ur+!uJ%!#9N%!um0Q1Zf5!s=&!uu25f4!uu6g00X]!s|05!sJ2S2;!t#&!#:3$S2!#5q$O2S2=!s`$1!sF%Q1Xf6Q18Q20Q!}5'1S2>O1S2?!sx&<O1S2@O2Q2@O2S2A!tB$!t'$0!u+,f7O2O2i2A1z!yH$Ag00Y9!ts&1ZQ2!#7i%2<!#7:%1Q!sp'!sm&!sh%!sc,Wf5f3O2!ty05Q!td$!t\+g00VgS2Bf5!vj%]!v-&6Q!#Cx$!v-,C!s8&1Q12Q2C!s1+!s<-1Z!sd&8!sd2!s5$!#:b&!{F']Q1Xf7!t^$S2D!ta%!t+&D!s1,@!t+/1Xf9!u7,!sw3[f9Q1=f7!#>h/h!#>^+]f:Q1=f8!sF0j!sF-!u4&:!xz4E!s8&!ta%EO2!#?q-!s\&<!zV4=!tq57Q1Xf;!wJ-1_!{F&2@!#Bp$2FO1!{Y+f<!v=&G!#3-%2@!t?$G!uv&Q15!s3,!#3@+a!s;'Q!#@C$!z5%HQ!#@>,Q1Xf=!t'&I!sG&J!sW%2J!v|0Q1fQ!sI&!sD$!tv$2!#@B%2@!sr&>!sr&K!sr&L!vM%2L!#@M/Q1iQ!sI&Q2F!#@I'Q1Xf?!sg&M!t8&!uE-kQ!s<'!sZ,!tC$@!sZ&N!sD&N!#@Y,Q!s<'!sT+A!w=/!wR$!x#%B!x#7Q!#De&!sK&C!y&4O!#D}-Q2O!#4%&15!s3,!wY0!s;%Q1c!wN0!t,%D!t,4P!s8$S2Q!w=&Q!yf0!w[$!sI%Q!#Do0!sw&E!sw4R!sw&S!w`&S!w`5!sI%!#E'-!st&F!st4T!s8&!wm1T!sg3!t]'G!sg4U!s8%2U!wz0!s<&!sa/H!sa2!sH,7fJ!s3&!#IY&K!#IY/K!vQ&Q15!s2+!wX-!s:&!wW2fL!vF&V!w?&V!s`&!w?+!sH&!w>2fM!s^&W!v~&W!v~3!sH&!#I&/N!ve6!s;+!#Hz,!yR%fO!#Hz-O!vJ-fP!v5-!vW&P!#7'6!#3w+16!#3w%X!#3w'!s^%Q!#8I3Y!vu'6!wk$Y!#7u%!wj$!s3'!{Q0!s;%!#4+%!s1%!{Y4R!t54Z!s8$S2[!w@&[!#9,/!{Y$Z!t#,6!#46-16!t#,S!t#4\!t#&]O!wa%]!{a5!sI%Q2X!{a3T!st4^!s8&!{a1^!sg3!t]'U!sg4_!sQ&_!{a0!s<&!sa/V!sa2!sH'g00[If?f1O2g00[oS2!{g'?f1O3S2aQ1_Q2a!t=%beQ2bp-!#O+/!s%:!#O<%V;S2c!#N_3!s%8rO1S2dO1S2eO1S2fO1S2g!#A9$hO1S2iO1S2jO2S2k!sw's!#N7%S2l!#O0-Ti!s-%URQ10!#7L%uO3S2m!#N{-g00\IS2!s7%9!#BP-og00\j!s>$x!s+$!vT,:!s9'2O2O4S2pO3!uN02jO1S2qO1S2rO2!#P<'!u%,!sR$2iO2S2!#Qo02eO2S2tQ1sO3!uJ%!#Pb+O2S2v!#Qh%!s/5!up'!tW1!vm$wO1S2xO2!#Qk3!tA%q!tq-!s9&gO2S2y!s:1fO2!s1'dO2!tm%!th&S2z!t]'!s/P!uD=2cQ!x<-Q!wz+!va+!vV3hO2!uO,2y!tm'!vY-{!vG@xO1S2|!{G%}!t%1wO2Q2t!uc-~!u6F!ul>!uQ:!u4%!zH%2>Q2pO3S3!tS+|!wk$!x|131!sy&!s/+!t`?v!tNH30Q2}!t85!#Xx&!s/+!xEZ{!s/3!t$5!t:6!s\4!w@Y!t$6!vNF!w+6!urY!yM+!u<a!tLY!vt~!vt~!vt~!vtc!#`n+!s$~!s$~!s$M!#cF&Q!#cA,!s+'{Q10f8O2f4!#cB,2!sD0:O2f6!sD,!#cb$!sj49O2f5!sj-3!sD0;O2f7!sj/!#dB+!#ax9g00]K!#b9U4Q1L!#aK%2>O2S3!#`R&S34Q1C!sa834O6!#be-!#evP!t]?!#b|%<O2S35!#c{/S36!#c~H!uB&!#\;$!#ev%1S37O1O2S38!#cO2!sU%37O2S39Q35!#cO%S3:!#f:L!s=9!u#K33!u_0!t>\!t3A5g00CSS3;!#gn4g00PnS3<!s|WQ3;Q38!sw+!sS@8g00QRS3=!uc-!uez1M!tg$5!#jP2!u[W1MQ3=!u[M!tG0!uV_!}2:6O!ynK:!{R$!#ko$3!wu'3O3Q38!#nXN!#pu:!#nEI6!tT31KQ21O3!}_'oO2S3>!t_f!x~E1K!x~Ig00Sb!s?7f=O6!#4oG9Q!#3w&?!tG0!w7~!w7+!#53,39!#qQ+!wM-5Q3?!w7~!w7-J!t>$@O2S3@!}Bm!#81'1;!w'%A!}RIA!}R$@!}R|!tLA@!#850!}|J!x7,!vj%?!#Qs$!~72@!#w-$3A!xE~!xE'=Q!#;b'!t1D!srF!#7J3!s[G!#y_0!tS^!#{,%8Q3@O3S3BQ3=!vr'3Q35!vm+!t3`3>!#}V9!vT]9!vTP!uN&7!uh-!yT%4!#71%KO3Q!$$>/!s$?!#}p:!#}h$!#}`$!#}X$!#}P$i2B4__x!s:%Bi2C4__x!sB%Ci2D4__x7!s4$Di2E4__x8!s4$Ei2F4__x9!s4$Fi2G5__x10!s5$Gi2H!s5$!$#-$Hi2I4__p!s4%I!#`;G!#a&'1f6O3S3CQ3CQ!$7-&O!$7O%f8!#~~,f<!#b6%6f9!#b5-!$#Y19!#g>$3DQ3D!s?'bf:!#eE,f;f>O2Q11f>!#dx1bQ12f;O!#fn+f?O2Q1bf?f<!sN/!t]&!tj%U!s</!tq&:f!#lc1XQ1Yf=f<O2f@!u%/!$&$&:!$&$+9O2!t<$!sJ+cQ1dfCQ1bfA!#l;1V!tC0!$4_&!tD1Q1=f:O2fB!sy-!#vK,fBO2S3EQ1bfB!#v702F!uR4M!#wn'f;O2fC!tt/!#yS$!tW$?fB!wg0!#yq%fCO2S3FQ3F!sZ%!s`-Yf<!#db%YfB!s~$!xp'B!w+%3E!sN&?!#v'%!$#i$Xf@fAO!$#h%BO!#zO1!s+t!$,?7!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If!vK&f@O2f2f@fGQ16f3f9fYfZf:fAfHf1f4f5f6f7f8f?fEfFfLfMfRfSfVfWOK!$-J&J3H!~c&Ji2K2r!$-5$Ki2L2q!s2%Li2M3H19!s3$Mi2N3H18!s3$Ni2O3H17!s3$Oi2P3H1!$/K$Pi2Q3H15!s3$Qi2R2r!#3j$Ri2S2q!s2%Si2T3H14!s3$Ti2U3H1!$/h$Ui2V3H1!tN%Vi2W3H1!sZ%Wi2X3H1!u$%Xi2Y2r!s2%Yi2Z2q!s2%Zi2[2H!u#%[i2\2H!t~%\i2]2H!t}%]i2^2H!t|%^i2_2H!t{%_!s+$!sV%9i2`2H!tn%`!s+$:!s+$;!s+$<!s+$=!s+$?!s+$@i2a!$10$!u0%ai2b!s6%!uM%bi2c!s6%!sz%cQ!$-A,!$-c&!#4N$!}>4!s5$^O!$/P-e!sk$>!s\$!}o%g00]oQ2;Q2<Q1=Q1WO4O6!sy%!#5L$5O!$2%2f0!$4F%>i2d7Holddiv!s7$!~<%!$/]&3!$/]1Q2:Q2BQ1Xf4f3O2O1f4!tb$i2e4HmodpB012ei2f2Hn!s2$fi2g4Hol!s@%gi2h1!s?%hi2i3!s>'io").
Qed.

(** A prefix of a free interval with the same base is free. *)
Lemma region_free_prefix : forall maps b small big,
  (bv_unsigned small <= bv_unsigned big)%Z ->
  region_free maps b big = true -> region_free maps b small = true.
Proof.
  induction maps as [|[a sz] maps IH]; intros b small big Hle Hfree;
    [reflexivity|].
  cbn [region_free] in Hfree |- *.
  apply andb_true_iff in Hfree as [Hhead Htail].
  apply andb_true_iff. split; [|eapply IH; eassumption].
  apply negb_true_iff in Hhead. apply negb_true_iff.
  unfold iv_overlap in Hhead |- *.
  apply andb_false_iff in Hhead. apply andb_false_iff.
  destruct Hhead as [Hhead|Hhead]; [left|right];
    apply Z.ltb_ge in Hhead; apply Z.ltb_ge; lia.
Qed.

(** On a page-aligned established break, every genuine grow crosses into a
    nonempty physical page interval.  This is the convenient proof-facing
    spelling of [brk_grow_ok]: physical ceiling/disjointness, logical budget. *)
Lemma brk_grow_ok_aligned_grow : forall h req r,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned (vm_brk h))%Z ->
  (bv_unsigned (vm_brk h) < bv_unsigned r)%Z ->
  (bv_unsigned (vm_brk h) mod page_size = 0)%Z ->
  brk_grow_ok h req r
  = (((page_round_up_Z (bv_unsigned r) <=? alloc_top h)%Z
      && region_free (vm_reserved h ++ vm_maps h) (vm_brk h)
           (Z_to_bv 64 (page_round_up_Z (bv_unsigned r) + page_size
                        - bv_unsigned (vm_brk h))))
     && (vm_backed_bytes h + brk_grow_bytes h r <=? vm_limit h)%Z)%bool.
Proof.
  intros h req r Hreq Hpos Hlt Halign.
  rewrite brk_grow_ok_grow by assumption.
  rewrite (page_round_up_Z_aligned (bv_unsigned (vm_brk h))) by lia.
  assert (Hround : (bv_unsigned (vm_brk h)
                    < page_round_up_Z (bv_unsigned r))%Z).
  { pose proof (page_round_up_Z_bounds (bv_unsigned r) ltac:(lia)). lia. }
  rewrite (proj2 (Z.ltb_lt _ _) Hround).
  replace (Z_to_bv 64 (bv_unsigned (vm_brk h))) with (vm_brk h).
  - reflexivity.
  - symmetry. apply Z_to_bv_bv_unsigned.
Qed.

Lemma brk_zeros_aligned_grow : forall req r old,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned old)%Z -> (bv_unsigned old < bv_unsigned r)%Z ->
  (bv_unsigned old mod page_size = 0)%Z ->
  brk_zeros req r old =
    [(old, Z_to_bv 64 (page_round_up_Z (bv_unsigned r) - bv_unsigned old))].
Proof.
  intros req r old Hreq Hpos Hlt Halign.
  rewrite brk_zeros_grow by assumption.
  rewrite (page_round_up_Z_aligned (bv_unsigned old)) by lia.
  unfold brk_page_range.
  assert (Hround : (bv_unsigned old < page_round_up_Z (bv_unsigned r))%Z).
  { pose proof (page_round_up_Z_bounds (bv_unsigned r) ltac:(lia)). lia. }
  rewrite (proj2 (Z.ltb_lt _ _) Hround).
  rewrite Z_to_bv_bv_unsigned. reflexivity.
Qed.

(** Everything a caller needs about the page-rounded grant a successful grow
    from [r] to [r + w] hands back, given only the two facts the brk spec
    leaves on the table: that the new break fits under the run's grant top,
    and that the granted pages and the one page above them are free (the
    range [Mmap.brk_grow_ok] tests).  [g] is the grant the caller has
    already named; the results say it holds the requested [w] bytes, that both
    the grant and the request stay under the ceiling, and that the requested
    prefix and the grant itself are free — the two prefixes of the gate's
    range a run lemma asks for.

    [top] exists because each caller spells the new break differently (a word
    sum, or a nat length plus one).  Passing the caller's own spelling through
    means the ceiling bound comes back already in the form the caller's
    success lemma asks for, with no rewrite in between.

    [ceil] is the run's [State.alloc_top], passed in with its own
    bound ([State.alloc_top_page_lt]: a page above it is still below
    2^64, which is what the gate's one-page lookahead needs) so this
    file need not know which ledger it came from. *)
Lemma brk_aligned_grant_ok :
  forall (res : list (word * word)) (r w g : word) (top ceil : Z),
  bv_unsigned (r + w) = (bv_unsigned r + bv_unsigned w)%Z ->
  bv_unsigned (r + w) = top ->
  g = Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) - bv_unsigned r) ->
  (ceil + page_size < 2 ^ 64)%Z ->
  (page_round_up_Z (bv_unsigned (r + w)) <= ceil)%Z ->
  region_free res r
    (Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) + page_size
                 - bv_unsigned r)) = true ->
     bv_unsigned g = (page_round_up_Z (bv_unsigned (r + w)) - bv_unsigned r)%Z
  /\ (bv_unsigned w <= bv_unsigned g)%Z
  /\ (bv_unsigned r + bv_unsigned g <= ceil)%Z
  /\ (top <= ceil)%Z
  /\ region_free res r w = true
  /\ region_free res r g = true.
Proof.
  ltac2:(KReplay.run1z (kr_t_AllocSim ()) [] "#$Iap%1p%2p%3p'2g005_S10g00^Pg00_0g00_Sg003nS11Q!s%1g003IS12O1O1S13O1!s$%S14O1S15O1S16Q16O2O1Q!s0$Q16g0000S17Q17g00?PS18!s1%`1S19Q15g00`[S1:Q15f4f3O3O2g001iS1;Q!sG$f4O2!s0&3O2O2O3Q!sj$!s:%Q!s`%5f4O3O2f!sD'6f4g00a@S1<!t2%E1S1=g00VgS1>!sa06f5O3!u&%!t3$6!t3$2O3g00D:S1?Q1;f3g00WeS1@!tl$afS1Ag002FS1B!v:$!v2&CQ1BQ!v,%DO2S1E!sU$0NS1FQ!tE28f7!tE%!uV%8g00>PS1Gg00bCS1Hf:f9Q!u4$Q1=Q1;!sf39f8!u,'@!v?+9!u2-?0S1I!s0$c=S1Jf:O1g00DVS1KQ1Fg000jS1L!s_&:O2S1MO2Q1?Q1MQ1EO2O2S1NQ!s_%Q1Ng00d\!tP0<f;O3S1OO2S1Pg00fPQ1FQ1LQ1P!so&P!so$Q1JQ1OO1O3O2Q!tK$!s@$>Q1PO1S1QO2!s9$Q!u^'P!uH&B!vu%!uH$g00>6S1Rg00fkg00gQ!t1&L!sS$S1SdQ1S!y+$FQ1Lf0O2S1TQ1?f1!tR$S1Ug00Y9S1V!z=%h7Q15f!u[$W!s]$8Q17f0f3O3i201zpB0120g00h]f2Q1AQ1Cg00i@Q15O1O2S1Xg00i^S1Y!t@&!sq$ZQ1?f2Q1XO2f1f0O4!zk,Wf2O3e!v_'<!tL&O2S1[g00j9!s7'6i213Hhi!tO$1i223Hlo!s3$2!tb%!st$TQ1U!t$'[f2O3pB1000!s++!sN$V!}9$!yY+!yV1?f>!{]0?O2S1\O2S1]O2!s_$!|s,f0O2!si6@f?!si%S1^!sO&!wR$_O2S1`O3i231g!u'$3f0Q1]g00jhQ1CQ!|'%a!x/'C!xp&L!s?$!s<'EO2!uE%S1b!s/'c!sN'CO2S1dg00kPS1eg00kl!t#%f1O3pB0000i242Ha!tM$4S1fQ1dQ1e!sf'!t'+!vJ$4S1g!zX'LQ!u6%h!tV$_!yT&i!sB'!u{4BfA!vf0BO2S1jO2S1kO2f5!s^'!s8$l!sz$!sM$!u7$m!t+&n!tK-!sD$!s<$oO2S1p!sY$o!sO&q!tU<FfE!tU0FO2S1rO2S1sO2f:!t+0GO2S1tO2S1u!t_,HO2S1v!t6&wf9f;O1Q1bp-!z/%!s%&g00I<S1xg0053S1yg00I\S1zg00JHS1{!sI%K1S1|!s1&ZS1}Q!s%$g00L9S1~O1O1S20O1S21O2S22Q!s^$Q!sY$Q20O2S23Q!sr'LX!s-%MA!s-&b!~u&!sV&1}Q!sy$2S2!||$!s;%~O2S25O3O3S26O3S27g00N@S28O2g004SS29Q1yO1O3S2:Q10!s3$g00NlS2;!tV$;!t>%OJS2<Q17f4O2S2=f2g006?S2>Q17O1O4S2?f1Q!sI%3O2S2@O4S2Ag006]S2B!sL$g00OhS2Cg007_S2D!s;'8JS2Eg008iS2FQ2Fg009IS2Gg00PnS2HQ!sQ&Q2EQ!sG$Q!sB$9iS2I!sB::MS2J!u0%R9S2K!s1%2dS2L!vV&S2Mg00QRS2NQ!sF$Q12O2S2OO4g00<BS2PO7g00SbS2Q!t47f6O6S2R!sK$PLS2SQ2FO1Q2C!sS7Q!tx9Q!ts';8S2T!tS$LO2S2UQ!td,!vl$VO4Q2PO7Q!t5^Q!uh$;[S2Wg00R\S2X!s<$!t5%1!v6+YQ2VO3!t?&S2Z!tB,!t'@UQ2Ng00TFS2[!s7$OQ2YO3S2\!sq&O8O8O8g00<b!sn,GO2S2]g00=Df0f2Q1RQ1GQ1IO2Q18Q1Gg00?jf0f2O2Q1IO3dg00@V!vH%f1O3O4S2^i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#9M$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__p!s^%<!~q2!#4j$f2f0O2!#@Z$FQ1L!#@d%!|G$Q1;f3f5!#CA$!#4n%f3!|_%_!#7/,!#:_08!s+$9!s+$:!s+$;!s+$<f0!sl$!#5V0KfJO!yG$`O1S2a!#?2%2`!#?23!#5E%JO2S2b!sG$!s6$KO2S2cQ2af>f7fFO8i2=7__arith!v[$=i2>6__sat3!s6$>i2?2H!vM%?i2@1H!s1$@f1f0O2n20010!s#$12!s/&i2A2H!w4%Ai2B2H0!s2$B!sX?C!tA%2!tA$C!tG%Q1aQ1cQ1fQ!#:T%hQ1iQ1?Q1kQ1E!#9k$lQ!#9K%pQ1q!sB$s!sB%:Q1uQ!#8-<!s%'xQ1yQ1z!#7@/!#7n&Q21O1S2dO1S2e!#70$!#7f-e!s73dO2S2f!s:&!#8<'!#81&Q24g00TiS2g!~p%UR!sb$CO2S2hQ!#7k$!s$,Q28O2Q!#7c'!#7`&Q!#7[,Q2=f2!#78%5O2S2iO4f!sH+!#7^$f3!sG&6O2O4O4Q!#7P%!#3e;!#727Q!#5w98O6!#3:AOQ2NQ!#35%!#4;$M!#4>%2LQ!#7Q&1O2S2jO3Q!#5x%!{''S2k!#4U'!#5pbVg00CSS2lg00lP!s9$T!wF'Q15O3S2m!#7%g!#8$$Y!srhO!#8t,1!vM1n!t/h!wY%nQ!wD%lQ!uzM!#9'J\!s}0!#8p$!s$%Q2]Q2^!#7x$!#7l$!#7c$!#7[$!#7S$!#7K$!#7C&D4__x5!s4$Di2E4__x6!s4$E!#7W9!#7]%f6Q1Ff0!#6&$f2f5!#N42Q1?f4!#O&%FQ1Lf3!s0$f3f7!#Hv%;f8f9O2!sJ&8Q17f7Q1;f6f8!#8=$?Q1=f6!sV%E!#8:9!#8LND!s+$E!#8X-2`Q2aO2Q1@fGQ!#7z$!#7p&6f3fBfCfFO=!#7k$!#6@$!#7[$!#7V71!#6|+!#7P$!#7J7!sL0!#7@+O3f=!~[$!#MR-=O2Q1]O3Q1Y!s>0>O2S2oQ1`O3!#Iu&\Q2oO2S2p!s7';Q1_!s:$f<O2S2q!#<Z%=!s5%r!s5$8Q1GQ1HfA!#NN$Q1IO3S2s!s?1>!s?+tO2S2uO2S2vO2S2wO2Q1!#?=$`!s+$!#Rf$!#K$5Af@!#OT%2x!u9&AO2S2yO2S2zO!#;P$0!#:;3FQ1LQ!sK%{Q1?Q2y!#K&$2|!v+'!t84CfB!t8'}Q1mO2S2~Q2~O3!zo$Q1L!s;%30!#L++D!yv&S31!#Mb,rO2S3!zg%r!sE&3!tD<GfF!tD&34Q1tO2S35Q35O3f;!sv'vO2S36!tD,I!tD+7f9f<O1Q1b!|l&!#:@%!#:>2<Q17f2O2S38f1!#:'&!#9u-!#3;BWQ!#E,'!#3/F!~J'!uj&f0f1O2S39Q39O3!|w/f0!uJ&LO2S3:!v;3LfKO3O2S3;O1S3<O2!|]~!|]+Q2of0O6Q1YQ2pQ2w!zg1FQ1_f0O!#Xd%S3=!z932{Q2|!sN$jQ2~O2f6Q30Q!y7%32Q3!#Ec$rQ35O2f;Q36Q!x5-!#623!#AH&26!#?i;A!#?+Z!#=8@!#<#1R!#>1c!y\$!#?\'O!#?2'!#:YI!#@J-YQ2M!#?r+!#:\U!s+$!#Jq93f1!#Jq&!#Jg-!{$$>O3Q1Ff2Q!#J`5!#JZC3<!#J>%3;!#J>3S3?Q3;Q3:Q3<Q2cf?fGO7!{T~!{T8qQ2v!{T4;Q2yf0O2f=!{['!{X=;Q1m!{[%?!{_;;Q1t!{b%C!{f6!wR,!#4x8!#4n$@O4S3@!{]D!ye@Y!ye$M!zBQX!zH'!zE+O!#J<$!sq-!zKO!z9-Ff1!#S{$FQ1;f1Q1=f2f!y1$f3!#al/!y{0f0fHQ3<Q3:fCO4!yF~!yF8rQ2u!x{;f@!xr;fD!xi8!}C3!#^^+!xj0!#Me2=O4O4S3!#5[xM!xH$j!#5[lj!#KUmMQ2WQ2O!#6DVY!#Iw/!#6;n!zl$!#Z-%f4!{8%!#6D$!#u{$F!#Yx$!#YsU3?!{O$;fHfIf?fCfFO8!{WJ0!{WH0!{W:1YQ2sQ2tg00m3S3B!#Fq$!#u{0^!#7w%_O2S3CO2S3D!#6G%3CQ!#>b@!#[y%}!sh&mO2S3E!#>u<!#98%4!sU&tO2S3F!#6H?!s%&!#YR02g!s+$hQ22O3Q26!#X1C?!}3,if3!#Dr+O4S3G!}3x!#W>&!#{/'O2S3H!|O2!#82E!#X=,3HQ2MO3Q!#Wpl3H!#@e,V!#@eaX!u+'!tr$V!#@pdDQ!xt3!}[$4f1!}W%1!#T3%!}_&!#T30!}m$5!sE%1!#dt%f!#w7$;!}|%f5O2S3I!#A@MDf0!#@u%1@!#@x~!#@x7!#Jx$3DO2S3Jf1Q3C!}N=LQ!};=LQ!}$afO3Q27!}$=!|^z!#IH$O!|II!zU5VQ2Y!|Ip!#`&$3H!#;Sg!#J|03H!}=SU!uf4!#p]$!}B$S3K!#;wd!}B:3f0!}B%0Q1=Q3>!}<3FQ1L!#^a$!}F/6!#o<,!}76!}=G2c!}@/f?f7fG!#<@K!}?b!}+8?Q3E!#mD$!}+5?Q3F!sB%!}+A!}%2!#ld5!#lI'!}4<A!#Jw`U!#Jw9!#h@\j!srh!{<%j!{<&!#h'7!#;/?K!#ga5!{oS!ws1Z!#Ld$4O!#fS&5!#fh$E!s7%3I!#f:<!{A8!#L{$!{7'3fCfD!#9P~!#9P+O3S3LO6f6O6Q!#DN%>Q!#D0'!#SQ&!#^&&!#Dh/2x!#CO$2y!$;J%!#Sj'!#Dl&!sb$Q2z!#\c+!#:T;2~!#:T<35!#:TB!#Sx2!#ShbU!yG$!#ShQ\!#7-6MO3!zu$!z:+!#ShW?!$;6%Q1FQ1=!#Su&=Q1;f1f!$Bd$2!#Sp>!yn$:Q3<f>!#Sq~!#Sq,3JQ3LO6!#Sy%f6O6O4!s$'i2F3HgU!sP$Fi2G2Hu!s2$Gi2H3Hps!s3$Hi2I2H1!s2$I!s+$B!s+$@i2J5Hfree!t^$Ji2K5Hceil!s5$Ki2L4Hacp!s4$Li2M2H!$;W$Mi2N4Hto!s@%Ni2O7Hnowra!s7%Oi2P4!sm+Pi2Q3!sR'Q!s+$3i2R1w!s1$Ri2S1r!s1$Si2T3res!s3$To").
Qed.

(* ========================================================================= *)
(* Two-node brk resolution-set algebra: a binary that queries the break      *)
(* (req = 0), then grows it by [t] bytes (req = brk + t), taking the         *)
(* failure exit ([([], 4)]) on either an unusable query resolution or a      *)
(* refused/wrapping grow, and the success buffers [bufs] otherwise.  This    *)
(* is the shared shape behind brk_rev_ns/alloc_join_ns/oob_read_bug_ns:      *)
(* only the growth amount [t] and success buffers [bufs] differ per binary   *)
(* (all three write [(list (list byte) * word)] outcomes, so no further      *)
(* type parameter is needed).  [t = 0] is handled explicitly                 *)
(* ([oob_read_bug_ns]'s n = 0 case: re-requesting the current break can      *)
(* never fail) so every binary can use this algebra whether or not its       *)
(* growth amount is provably positive.                                       *)
(*                                                                           *)
(* [t] is a [word]; the "wrap" arm of [T1] and the no-wrap bound of          *)
(* [growable] are stated in [Z] over [bv_unsigned r + bv_unsigned t].        *)
(* ========================================================================= *)

(** Can the break grow from [r] by [t] bytes, against reservation list
    [reserved], grant top [top] (the run's [State.alloc_top]) and
    allocation budget [lim] ([State.vm_limit] of a fresh ledger: no live
    grants yet, so the [t] added bytes must fit the whole budget)?  The
    free region is the installed pages plus the one above them, as in
    [Mmap.brk_grow_ok].  [t = 0] (re-requesting the current break) is
    trivially growable regardless of the top/free-region/budget check. *)
Definition growable (reserved : list (word * word)) (lim top : Z) (t r : word)
    : Prop :=
  r <> Z_to_bv 64 0 /\ (bv_unsigned r + bv_unsigned t < 2 ^ 64)%Z /\
  (t = Z_to_bv 64 0 \/
   (((if (page_round_up_Z (bv_unsigned r)
          <? page_round_up_Z (bv_unsigned r + bv_unsigned t))%Z
      then (page_round_up_Z (bv_unsigned r + bv_unsigned t)
            <=? top)%Z
           && region_free reserved
                (Z_to_bv 64 (page_round_up_Z (bv_unsigned r)))
                (Z_to_bv 64 (page_round_up_Z
                               (bv_unsigned r + bv_unsigned t)
                              + page_size - page_round_up_Z (bv_unsigned r)))
      else true)
     && (Z.max 0 (page_round_up_Z (bv_unsigned r + bv_unsigned t)
                  - page_round_up_Z (bv_unsigned r)) <=? lim)%Z)%bool = true)).

(** Branch outcome set after the FIRST brk resolved to [r].  The exit-4
    element is present iff a failing continuation exists: [r = 0],
    address wraparound, or ([t <> 0] and the kernel may keep the old
    break at the second brk). *)
Definition T1 (reserved : list (word * word)) (lim top : Z) (t : word)
    (bufs : list (list byte))
    (r : word) : (list (list byte) * word) -> Prop :=
  fun o => (o = ([], Z_to_bv 64 4)
            /\ (r = Z_to_bv 64 0
                \/ (2 ^ 64 <= bv_unsigned r + bv_unsigned t)%Z
                \/ t <> Z_to_bv 64 0))
        \/ (growable reserved lim top t r /\ o = (bufs, Z_to_bv 64 0)).

(** Branch outcome set after the SECOND brk resolved to [r2]. *)
Definition T2 (want : word) (bufs : list (list byte)) (r2 : word)
    : (list (list byte) * word) -> Prop :=
  fun o => (r2 = want /\ o = (bufs, Z_to_bv 64 0))
        \/ (r2 <> want /\ o = ([], Z_to_bv 64 4)).

(** [brk_r_ok] at the FIRST query (req = 0) on an UNESTABLISHED break
    with [brk(0)] (musl/glibc [sbrk(0)]) — which is DETERMINISTIC: the
    kernel reports the break, established at [execve] (the quantified
    ASLR base [Run.mi_init_brk]). *)
Lemma brk_r_ok_query_iff : forall h r,
  brk_r_ok h (Z_to_bv 64 0) r <-> r = vm_brk h.
Proof.
  intros h r. unfold brk_r_ok, Mmap.brk_r_ok.
  cbv [vm_model mkModel m_vmmaps m_vm]. cbv zeta.
  unfold w_is0. rewrite bv_eqb_refl. cbn [orb].
  apply bv_eqb_eq.
Qed.

(** [reserved_top] bounds every reservation from above — the shape the
    ASLR-base bound [Run.valid_brk] hands a [region_free_above]-style
    argument. *)
Lemma reserved_top_above : forall reserved (r : Z),
  (reserved_top reserved <= r)%Z ->
  Forall (fun p : word * word =>
            (bv_unsigned (fst p) + bv_unsigned (snd p) <= r)%Z) reserved.
Proof.
  induction reserved as [|[a sz] l IH]; intros r Hr; cbn [reserved_top] in *.
  - constructor.
  - constructor; [cbn [fst snd]; lia | apply IH; lia].
Qed.

(** A region at or above the image top is free of every reservation. *)
Lemma region_free_above_top : forall reserved (lo n : word),
  (reserved_top reserved <= bv_unsigned lo)%Z ->
  region_free reserved lo n = true.
Proof.
  induction reserved as [|[a sz] l IH]; intros lo n Hr;
    cbn [reserved_top] in *; [reflexivity|].
  cbn [region_free]. unfold iv_overlap.
  assert (E : (bv_unsigned lo <? bv_unsigned a + bv_unsigned sz)%Z = false)
    by (apply Z.ltb_ge; lia).
  rewrite E. cbn [andb negb]. apply IH. lia.
Qed.

(** A region entirely above every reservation is free. *)
Lemma region_free_above : forall (l : list (word * word)) (lo n : word),
  Forall (fun p => (bv_unsigned (fst p) + bv_unsigned (snd p)
                    <= bv_unsigned lo)%Z) l ->
  region_free l lo n = true.
Proof.
  induction l as [|[a sz] l IH]; intros lo n Hf; [reflexivity|].
  inversion Hf as [|? ? Ha Hl]; subst. cbn [fst snd] in Ha.
  cbn [region_free]. unfold iv_overlap.
  assert (E : (bv_unsigned lo <? bv_unsigned a + bv_unsigned sz)%Z = false)
    by (apply Z.ltb_ge; lia).
  rewrite E. cbn [andb negb]. apply IH. exact Hl.
Qed.

(** A region entirely below every reservation is free. *)
Lemma region_free_below : forall (l : list (word * word)) (lo n : word),
  Forall (fun p => (bv_unsigned lo + bv_unsigned n
                    <= bv_unsigned (fst p))%Z) l ->
  region_free l lo n = true.
Proof.
  induction l as [|[a sz] l IH]; intros lo n Hf; [reflexivity|].
  inversion Hf as [|? ? Ha Hl]; subst. cbn [fst snd] in Ha.
  cbn [region_free]. unfold iv_overlap.
  assert (E : (bv_unsigned a <? bv_unsigned lo + bv_unsigned n)%Z = false)
    by (apply Z.ltb_ge; lia).
  rewrite E, andb_false_r. cbn [negb andb]. apply IH. exact Hl.
Qed.

(** The ceiling and free-region test of [growable]'s second disjunct,
    beside a budget test on the RAW growth [t <= lim], for the shape every
    example grow site has: a page-aligned established break [r] sitting
    above every reservation, grown by a positive [t] that fits under both
    the physical ceiling and the budget.  The budget conjunct here is not
    [growable]'s: [growable] tests the page-rounded growth
    [Z.max 0 (page_round_up_Z (r + t) - page_round_up_Z r) <= lim], so
    this lemma does not discharge [growable]; [growable_aligned_grow_rounded]
    below does.  On a page-aligned [r] the rounded interval starts at [r]
    itself, so the whole free-region check reduces to
    [region_free_above_top].  All five hypotheses are what a grow site
    already holds — alignment and the reservation-top bound from its
    initial-state facts, the rest from its own arithmetic on [t].  The
    ceiling bound is stated on [r + t + page_size - 1], the largest value
    the rounding can reach, so a site never has to reason about
    [page_round_up_Z] itself. *)
Lemma growable_aligned_grow : forall reserved lim top (t r : word),
  (bv_unsigned r mod page_size = 0)%Z ->
  (reserved_top reserved <= bv_unsigned r)%Z ->
  (0 < bv_unsigned t)%Z ->
  (bv_unsigned r + bv_unsigned t + page_size - 1 <= top)%Z ->
  (bv_unsigned t <= lim)%Z ->
  ((if (page_round_up_Z (bv_unsigned r)
        <? page_round_up_Z (bv_unsigned r + bv_unsigned t))%Z
    then (page_round_up_Z (bv_unsigned r + bv_unsigned t)
          <=? top)%Z
         && region_free reserved
              (Z_to_bv 64 (page_round_up_Z (bv_unsigned r)))
              (Z_to_bv 64 (page_round_up_Z
                             (bv_unsigned r + bv_unsigned t)
                            + page_size - page_round_up_Z (bv_unsigned r)))
    else true)
   && (bv_unsigned t <=? lim)%Z)%bool = true.
Proof.
  intros reserved lim top t r Halign Htop Hpos Hceil Hlim.
  pose proof (proj1 (u64_range r)) as Hr0.
  rewrite (page_round_up_Z_aligned (bv_unsigned r)); [|lia|exact Halign].
  assert (Hru := page_round_up_Z_bounds
    (bv_unsigned r + bv_unsigned t) ltac:(lia)).
  assert (Hltpage :
    (bv_unsigned r < page_round_up_Z (bv_unsigned r + bv_unsigned t))%Z)
    by lia.
  rewrite (proj2 (Z.ltb_lt _ _) Hltpage).
  apply andb_true_iff. split; [apply andb_true_iff; split|].
  - apply Z.leb_le. lia.
  - rewrite Z_to_bv_bv_unsigned. apply region_free_above_top. exact Htop.
  - apply Z.leb_le. exact Hlim.
Qed.

(** The page-rounded disjunct of [growable], exactly as [growable] states
    it, for the same grow-site shape as [growable_aligned_grow]: the
    budget hypothesis is [growable]'s own page-rounded test. *)
Lemma growable_aligned_grow_rounded : forall reserved lim top (t r : word),
  (bv_unsigned r mod page_size = 0)%Z ->
  (reserved_top reserved <= bv_unsigned r)%Z ->
  (0 < bv_unsigned t)%Z ->
  (bv_unsigned r + bv_unsigned t + page_size - 1 <= top)%Z ->
  (Z.max 0 (page_round_up_Z (bv_unsigned r + bv_unsigned t)
            - page_round_up_Z (bv_unsigned r)) <= lim)%Z ->
  ((if (page_round_up_Z (bv_unsigned r)
        <? page_round_up_Z (bv_unsigned r + bv_unsigned t))%Z
    then (page_round_up_Z (bv_unsigned r + bv_unsigned t)
          <=? top)%Z
         && region_free reserved
              (Z_to_bv 64 (page_round_up_Z (bv_unsigned r)))
              (Z_to_bv 64 (page_round_up_Z
                             (bv_unsigned r + bv_unsigned t)
                            + page_size - page_round_up_Z (bv_unsigned r)))
    else true)
   && (Z.max 0 (page_round_up_Z (bv_unsigned r + bv_unsigned t)
                - page_round_up_Z (bv_unsigned r)) <=? lim)%Z)%bool = true.
Proof.
  intros reserved lim top t r Halign Htop Hpos Hceil Hlim.
  apply andb_true_iff. split.
  - pose proof (growable_aligned_grow reserved
                  (bv_unsigned t) top t r Halign Htop Hpos Hceil
                  (Z.le_refl _)) as Hg.
    apply andb_true_iff in Hg as [Hg _]. exact Hg.
  - apply Z.leb_le. exact Hlim.
Qed.

Lemma brk_aslr_max_val : brk_aslr_max = 1073741824%Z.
Proof. reflexivity. Qed.

(** The model after a brk(0) QUERY is unchanged modulo re-tagging the
    break: the resolution is the current break, nothing is granted or
    freed.  (Normalizes the stuck [brk_maps_next] guard once the
    resolution is known to BE the break.) *)
Lemma brk_model_next_query : forall h r,
  r = vm_brk h ->
  brk_model_next h (Z_to_bv 64 0) r
  = mkVmMapsFull (vm_reserved h) (vm_maps h) (vm_noaccess h)
      (vm_start_brk h) r (vm_limit h) (vm_mmap_base h) (vm_init_sp h).
Proof.
  intros h r ->. unfold brk_model_next, brk_maps_next.
  rewrite Z.ltb_irrefl, andb_false_r.
  rewrite brk_grants_query, brk_unmaps_keep. reflexivity.
Qed.

Lemma brk_model_query : forall r m,
  r = vm_brk (m_vmmaps m) ->
  brk_model (Z_to_bv 64 0) r m
  = with_vmmaps
      (mkVmMapsFull (vm_reserved (m_vmmaps m)) (vm_maps (m_vmmaps m))
        (vm_noaccess (m_vmmaps m)) (vm_start_brk (m_vmmaps m)) r
        (vm_limit (m_vmmaps m)) (vm_mmap_base (m_vmmaps m))
        (vm_init_sp (m_vmmaps m))) m.
Proof.
  intros r m ->. unfold brk_model, with_brk_next. cbv zeta.
  rewrite brk_unmaps_keep. cbn [forget_vm_ranges].
  rewrite brk_model_next_query by reflexivity. reflexivity.
Qed.

(** The GROW-node decode: on an established break [r] with heap base
    ([vm_start_brk]) [s], [brk(req)] with [req >= s] (not below Linux's
    [min_brk] = [start_brk]), [req >= r], and [req > 0] resolves to [req]
    (grow) or [r] (kept), gated by [brk_grow_ok] — the query/invalid and
    shrink guards are all excluded. *)
Lemma brk_r_ok_grow_iff : forall reserved lim s r maps noaccess mb sp req r2,
  (0 < bv_unsigned req)%Z ->
  (bv_unsigned s <= bv_unsigned req)%Z ->
  (bv_unsigned r <= bv_unsigned req)%Z ->
  (brk_r_ok (mkVmMapsFull reserved maps noaccess s r lim mb sp) req r2 <->
   (r2 = req \/ r2 = r)
   /\ brk_grow_ok (mkVmMapsFull reserved maps noaccess s r lim mb sp) req r2 = true).
Proof.
  intros reserved lim s r maps noaccess mb sp req r2 Hpos Hs Hreq.
  unfold brk_r_ok, Mmap.brk_r_ok.
  cbv [vm_model mkModel m_vmmaps m_vm]. cbv zeta.
  assert (E0 : w_is0 req = false).
  { unfold w_is0, bv_eqb.
    change (bv_unsigned (Z_to_bv 64 0)) with 0%Z.
    apply Z.eqb_neq. lia. }
  rewrite E0.
  assert (Hmin : (bv_unsigned req <?
                   bv_unsigned (min_brk (mkVmMapsFull reserved maps noaccess s r lim mb sp)))%Z
                 = false).
  { apply Z.ltb_ge. unfold min_brk. cbn [vm_start_brk]. lia. }
  cbn [vmst_maps]. rewrite Hmin. cbn [orb vm_brk].
  rewrite (proj2 (Z.ltb_ge (bv_unsigned req) (bv_unsigned r)) ltac:(lia)).
  rewrite andb_true_iff, orb_true_iff, !bv_eqb_eq. tauto.
Qed.

(** The ledger is spelled with a free [sp] (and a base nothing reads)
    because [brk_grow_ok] compares against [State.alloc_top] of the
    ledger it is handed: the [top] the set algebra was stated at has to
    be THAT ledger's, [bv_unsigned sp - stack_max_size]. *)
Lemma T1_iff_T2 : forall reserved lim s (mb sp : word) t bufs r,
  r <> Z_to_bv 64 0 -> (bv_unsigned s <= bv_unsigned r)%Z ->
  (bv_unsigned r + bv_unsigned t < 2 ^ 64)%Z ->
  forall o, T1 reserved lim (bv_unsigned sp - stack_max_size) t bufs r o <->
    (exists r2, brk_r_ok (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t) r2
                /\ T2 (r + t) bufs r2 o).
Proof.
  intros reserved lim s mb sp t bufs r Hr0 Hs Hnw o.
  pose proof (u64_range r) as Hur. pose proof (u64_range t) as Hut.
  pose proof (word_neq0_unsigned r Hr0) as Hur0.
  assert (Huadd : bv_unsigned (r + t) = (bv_unsigned r + bv_unsigned t)%Z)
    by (apply u_add_small; exact Hnw).
  assert (Hwant0 : r + t <> Z_to_bv 64 0).
  { intro He. apply (f_equal bv_unsigned) in He.
    rewrite Huadd in He.
    change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in He. lia. }
  assert (Bridge : forall r2,
             brk_r_ok (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t) r2 <->
             (r2 = r + t \/ r2 = r)
             /\ brk_grow_ok (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t) r2
                = true)
    by (intro r2; apply brk_r_ok_grow_iff with (maps := []) (noaccess := []); lia).
  split.
  - intros [[-> Hcase] | [Hg ->]].
    + (* exit 4: failure resolution r2 = r, which exists iff t <> 0 *)
      assert (Ht0 : t <> Z_to_bv 64 0)
        by (destruct Hcase as [Hc | [Hc | Hc]]; [congruence | lia | exact Hc]).
      pose proof (word_neq0_unsigned t Ht0) as Hut0.
      exists r. split.
      * apply Bridge. split; [right; reflexivity|].
        exact (brk_grow_ok_keep (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t)).
      * right. split; [| reflexivity].
        intro He. apply (f_equal bv_unsigned) in He.
        rewrite Huadd in He. lia.
    + (* success: r2 = want *)
      destruct Hg as (_ & _ & Hb).
      exists (r + t). split.
      * apply Bridge. split; [left; reflexivity|].
        destruct (Z.eq_dec (bv_unsigned t) 0) as [Hz | Hz].
        { assert (Ht0 : t = Z_to_bv 64 0)
            by (apply bv_eq; rewrite Hz; reflexivity).
          rewrite Ht0, word_add_0_r.
          exact (brk_grow_ok_keep (mkVmMapsFull reserved [] [] s r lim mb sp) r). }
        destruct Hb as [Hb | Hb];
          [exfalso; apply Hz; rewrite Hb; reflexivity |].
        rewrite brk_grow_ok_grow;
          cbn [vm_brk vm_reserved vm_maps vm_limit vm_live_bytes live_bytes];
          [| exact Hwant0 | lia | lia].
        unfold brk_grow_bytes. cbn [vm_brk].
        rewrite app_nil_r, Huadd, Z.add_0_l.
        exact Hb.
      * left. split; reflexivity.
  - intros (r2 & Hrok & Hb).
    apply Bridge in Hrok. destruct Hrok as (Hcase & Hgrow).
    destruct Hb as [[-> ->] | [Hne ->]].
    + (* success resolution *)
      right. split; [| reflexivity].
      split; [exact Hr0 | split; [exact Hnw |]].
      destruct (Z.eq_dec (bv_unsigned t) 0) as [Hz | Hz];
        [left; apply bv_eq; rewrite Hz; reflexivity | right].
      rewrite brk_grow_ok_grow in Hgrow;
        cbn [vm_brk vm_reserved vm_maps vm_limit vm_live_bytes live_bytes] in *;
        [| exact Hwant0 | lia | lia].
      unfold brk_grow_bytes in Hgrow. cbn [vm_brk] in Hgrow.
      rewrite app_nil_r, Huadd, Z.add_0_l in Hgrow.
      exact Hgrow.
    + (* failure resolution: r2 = r, and t <> 0 or r2 = want *)
      left. split; [reflexivity |].
      right. right.
      intro Ht0. subst t.
      rewrite word_add_0_r in Hne, Hcase.
      destruct Hcase as [Hc | Hc]; exact (Hne Hc).
Qed.

Lemma T2_fail_iff : forall want bufs r2,
  r2 <> want -> forall o, T2 want bufs r2 o <-> o = ([], Z_to_bv 64 4).
Proof.
  intros want bufs r2 Hne o. unfold T2. tauto.
Qed.

Lemma T2_succ_iff : forall want bufs o,
  T2 want bufs want o <-> o = (bufs, Z_to_bv 64 0).
Proof.
  intros want bufs o. unfold T2. tauto.
Qed.

(* ========================================================================= *)
(* to_outcomes: the exact outcome set of a brk-branching run.                *)
(* ========================================================================= *)

Section WithSegs.
Variable segs : list Segment.

Inductive to_outcomes : machine_state -> Model -> ((list (list byte) * word) -> Prop) -> Prop :=
| tou_wexit : forall ms model bufs code (U : (list (list byte) * word) -> Prop),
    fd1chan model ->
    to_wallexit segs (Z_to_bv 64 1) bufs code ms ->
    bufs_modeled bufs ->
    (forall o, U o <-> o = (bufs, code)) ->
    to_outcomes ms model U
| tou_step : forall ms ms' model U,
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_outcomes ms' model U ->
    to_outcomes ms model U
| tou_brk : forall ms model x8
    (T : SyscallEffect -> Model -> (list (list byte) * word) -> Prop)
    (U : (list (list byte) * word) -> Prop),
    ms_svc_pending ms = Some x8 ->
    bv_unsigned x8 = 214%Z ->
    (forall eff model' evs,
       syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
       to_outcomes (advance_past_svc (apply_effect ms eff)) model' (T eff model')) ->
    (forall o, U o <->
       (exists eff model' evs,
          syscall_spec (sys_input segs ms x8) model (Ok eff model' evs)
          /\ T eff model' o)) ->
    to_outcomes ms model U.

(** Prepend a deterministic instruction run. *)
Lemma tou_msteps : forall ms ms' model U,
  msteps segs ms ms' -> to_outcomes ms' model U -> to_outcomes ms model U.
Proof.
  intros ms ms' model U H; induction H; [auto|].
  intro Ht. eapply tou_step; eauto.
Qed.

(** Forgetting VM ranges preserves the non-VM state and cannot introduce
    sparse mappings. *)
Lemma forget_vm_ranges_frame : forall ranges model,
  m_halted (forget_vm_ranges ranges model) = m_halted model /\
  m_fs (forget_vm_ranges ranges model) = m_fs model /\
  m_fds (forget_vm_ranges ranges model) = m_fds model /\
  (m_vm_lazy model = [] -> m_vm_lazy (forget_vm_ranges ranges model) = []).
Proof.
  induction ranges as [|[a n] ranges IH]; intros model; cbn [forget_vm_ranges].
  - auto.
  - specialize (IH (vm_forget_range (bv_unsigned a)
      (bv_unsigned a + bv_unsigned n) model)).
    destruct IH as (Hhalt & Hfs & Hfds & Hlazy).
    unfold vm_forget_range, with_vm_backing in Hhalt, Hfs, Hfds, Hlazy.
    cbn [m_halted m_fs m_fds m_vm_lazy] in Hhalt, Hfs, Hfds, Hlazy.
    repeat split; try assumption.
    intro Hempty. apply Hlazy. rewrite Hempty. reflexivity.
Qed.

(** brk transitions keep the model running and the fs/fds untouched.  Starting
    from an eager-only model, lifecycle cleanup also leaves no lazy mappings. *)
Lemma brk_step_shape : forall ms x8 model eff model' evs,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  bv_unsigned x8 = 214%Z ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  evs = [] /\ m_halted model' = None /\ m_fs model' = m_fs model
  /\ m_fds model' = m_fds model
  /\ m_vm_lazy model' = m_vm_lazy model.
Proof.
  intros ms x8 model eff model' evs Hh Hlazy Hno Hs.
  apply (brk_ok_iff segs ms x8 model eff model' evs Hno) in Hs.
  destruct Hs as (_ & -> & _ & ->).
  unfold brk_model, with_brk_next. cbv zeta.
  destruct (forget_vm_ranges_frame
    (brk_unmaps (eff_ret eff) (vm_brk (m_vmmaps model)))
    (with_vmmaps
      (brk_model_next (m_vmmaps model) (ms_gpr ms 0) (eff_ret eff)) model))
    as (Hhalt & Hfs & Hfds & Hlazy').
  repeat split.
  - rewrite Hhalt. unfold with_vmmaps. cbn [m_halted]. exact Hh.
  - rewrite Hfs. unfold with_vmmaps. reflexivity.
  - rewrite Hfds. unfold with_vmmaps. reflexivity.
  - rewrite Hlazy. apply Hlazy'.
    unfold with_vmmaps. cbn [m_vm_lazy]. exact Hlazy.
Qed.

(** One-step inversion at a brk ecall. *)
Lemma sstep_brk_inv : forall ms model x8 evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 214%Z ->
  sstep segs (mkCfg ms model) evs st ->
  exists eff model',
    syscall_spec (sys_input segs ms x8) model (Ok eff model' []) /\
    evs = [] /\
    st = SNext (mkCfg (advance_past_svc (apply_effect ms eff)) model').
Proof.
  intros ms model x8 evs st Hh Hlazy Hsvc Hno Hss.
  inversion Hss; subst; try congruence.
  - (* sstep_syscall *)
    assert (Hx : x0 = x8) by congruence; subst x0.
    destruct (brk_step_shape ms x8 model eff model' evs Hh Hlazy Hno H3)
      as (He & _ & _ & _ & Hlazy').
    subst evs.
    rewrite (materialize_model_accesses_no_lazy _ _
      (eq_trans Hlazy' Hlazy)) in H7.
    inversion H7; subst model''.
    exists eff, model'; auto.
  - (* sstep_syscall_materialization_fault: no lazy range can fault *)
    exfalso.
    match goal with
    | Hspec : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (brk_step_shape ms x8 model eff model' evs0 Hh Hlazy Hno Hspec)
        as (He & _ & _ & _ & Hlazy'); subst evs0;
      rewrite (materialize_model_accesses_no_lazy _ _ (eq_trans Hlazy' Hlazy)) in Hmat;
      discriminate
    end.
  - (* sstep_exit: brk cannot halt the model *)
    exfalso.
    match goal with
    | Hsvc' : ms_svc_pending ms = Some ?x,
      Hspec : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hhalt : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (brk_step_shape ms x8 model eff model' evs0 Hh Hlazy Hno Hspec) as (_ & Hm & _ & _);
      congruence
    end.
  - (* sstep_killed: brk cannot kill it either *)
    exfalso.
    match goal with
    | Hsvc' : ms_svc_pending ms = Some ?x,
      Hspec : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hkill : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (brk_step_shape ms x8 model eff model' evs0 Hh Hlazy Hno Hspec) as (_ & Hm & _ & _);
      assert (Hhn : m_halted model' = None) by congruence;
      rewrite (m_killed_of_m_halted_none _ Hhn) in Hkill; discriminate
    end.
  - (* sstep_syscall_unmodeled *)
    exfalso.
    match goal with
    | Hsvc' : ms_svc_pending ms = Some ?x,
      Hspec : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      exact (brk_no_unmodeled segs ms x8 model Hno Hspec)
    end.
Qed.

(* ------------------------------------------------------------------------- *)
(* Trace characterization.                                                    *)
(* ------------------------------------------------------------------------- *)

Definition outcome_trace (fs : Fs.Fs) (o : list (list byte) * word) : list event :=
  wevents (fst o) ++ [ExitEv (snd o) fs].

(** The omni reading of a brk-branching run: every execution ends by
    halting with one of the outcomes, having emitted exactly that
    outcome's trace.  One induction over [to_outcomes]; the leaves are
    [WallSim.to_wallexit_exec], the brk node's successors are exactly the
    admissible resolutions ([sstep_brk_inv]). *)
Definition outcomes_post (fs : Fs.Fs) (U : (list (list byte) * word) -> Prop) : post :=
  fun tr o => exists out, U out /\ tr = outcome_trace fs out /\ exits_with (snd out) tr o.

Lemma to_outcomes_exec : forall ms model U,
  to_outcomes ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  OmniRun.exec segs (mkCfg ms model) (outcomes_post (m_fs model) U).
Proof.
  intros ms model U Hto.
  induction Hto as
    [ ms model bufs code U Hfd Hte Hbm HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hno Hcont IH HU ];
    intros Hh Hlazy.
  - (* tou_wexit *)
    eapply exec_conseq;
      [exact (to_wallexit_exec segs (Z_to_bv 64 1) (Z_to_bv 64 1) fd32_1 bufs code ms model
                Hh Hlazy (fd1chan_fdchan model Hfd) Hbm Hte) |].
    intros tr o (Heq & Hx). exists (bufs, code).
    split; [apply HU; reflexivity |].
    split; [unfold outcome_trace; cbn [fst snd]; rewrite <- wevents_ch_fd1; exact Heq |].
    cbn [snd]. exact Hx.
  - (* tou_step *)
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact (IH Hh Hlazy) |]. intros tr o H. cbn [app]. exact H.
  - (* tou_brk: every admissible resolution is a successor *)
    apply exec_step; [exact Hh | | |].
    + destruct (brk_receptive segs ms x8 model Hno) as (eff & model' & Hspec).
      destruct (brk_step_shape ms x8 model eff model' [] Hh Hlazy Hno Hspec)
        as (_ & Hh' & _ & _ & Hlazy').
      eexists; eexists.
      apply (sstep_syscall segs ms model x8 eff model' model' []); try assumption.
      rewrite (materialize_model_accesses_no_lazy _ _ (eq_trans Hlazy' Hlazy)). reflexivity.
    + intros evs Hss.
      destruct (sstep_brk_inv ms model x8 evs SError Hh Hlazy Hsvc Hno Hss)
        as (eff & model' & _ & _ & Habs). discriminate Habs.
    + intros evs c' Hss.
      destruct (sstep_brk_inv ms model x8 evs (SNext c') Hh Hlazy Hsvc Hno Hss)
        as (eff & model' & Hspec & -> & Hc'). injection Hc' as ->.
      destruct (brk_step_shape ms x8 model eff model' [] Hh Hlazy Hno Hspec)
        as (_ & Hh' & Hfs & _ & Hlazy').
      eapply exec_conseq; [exact (IH eff model' [] Hspec Hh' (eq_trans Hlazy' Hlazy)) |].
      intros tr o (out & Hout & Heq & Hx). exists out.
      split; [apply HU; exists eff, model', []; split; [exact Hspec | exact Hout] |].
      split; [| exact Hx].
      cbn [app]. unfold outcome_trace in Heq |- *. rewrite Hfs in Heq. exact Heq.
Qed.

(** Bites: the judgment names the outcome, so a different reading of the
    same run is refuted — no exit code outside the outcome set, and no
    silence. *)
Lemma to_outcomes_no_other_exit : forall ms model U,
  to_outcomes ms model U -> m_halted model = None -> m_vm_lazy model = [] ->
  forall code', (forall o, U o -> snd o <> code') ->
  ~ OmniRun.exec segs (mkCfg ms model) (exits_with code').
Proof.
  intros ms model U Hto Hh Hlazy code' Hne Hex.
  destruct (exec_realizes _ _ _ (to_outcomes_exec ms model U Hto Hh Hlazy))
    as (tr & [c' | c'] & Hm & (out & Hout & _ & Hx)); [| destruct Hx].
  pose proof (exec_sound _ _ _ Hex _ _ Hm) as Hx'.
  cbn [exits_with] in Hx, Hx'. destruct Hx as (Hx & _). destruct Hx' as (Hx' & _).
  rewrite Hx in Hx'. injection Hx' as Hx'.
  exact (Hne out Hout Hx').
Qed.

Lemma to_outcomes_not_silent : forall ms model U,
  to_outcomes ms model U -> m_halted model = None -> m_vm_lazy model = [] ->
  ~ cosafe segs (mkCfg ms model) (fun tr => tr = []).
Proof.
  intros ms model U Hto Hh Hlazy Hc.
  destruct (exec_realizes _ _ _ (to_outcomes_exec ms model U Hto Hh Hlazy))
    as (tr & [c' | c'] & Hm & (out & _ & Heq & Hx)); [| destruct Hx].
  destruct (mexec_halt_star _ _ _ _ Hm c' eq_refl) as (Hstar & _).
  pose proof (cosafe_star _ _ _ _ _ Hc Hstar) as Hnil.
  subst tr. unfold outcome_trace in Hnil.
  destruct (wevents (fst out)); discriminate Hnil.
Qed.

Lemma to_outcomes_star_only : forall ms model U,
  to_outcomes ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  forall tr c, star segs (mkCfg ms model) tr c ->
    exists o, U o /\ is_prefix tr (outcome_trace (m_fs model) o).
Proof.
  intros ms model U Hto Hh Hlazy tr c Hstar.
  destruct (exec_realizes _ _ _ (exec_star _ _ _ _ _ (to_outcomes_exec ms model U Hto Hh Hlazy) Hstar))
    as (tr' & o & _ & (out & Hout & Heq & _)).
  exists out. split; [exact Hout |]. rewrite <- Heq. apply is_prefix_app.
Qed.

Lemma to_outcomes_star_admits : forall ms model U,
  to_outcomes ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  forall o, U o ->
    exists c, star segs (mkCfg ms model) (outcome_trace (m_fs model) o) c.
Proof.
  intros ms model U Hto.
  induction Hto as
    [ ms model bufs code U Hfd Hte Hbm HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hno Hcont IH HU ];
    intros Hh Hlazy o Ho.
  - (* tou_wexit *)
    apply HU in Ho. subst o.
    unfold outcome_trace; cbn [fst snd].
    rewrite <- wevents_ch_fd1.
    eapply (to_wallexit_star_admits segs (Z_to_bv 64 1) (Z_to_bv 64 1) fd32_1);
      [exact Hh | exact Hlazy | exact (fd1chan_fdchan model Hfd)
      | exact Hbm | exact Hte].
  - (* tou_step *)
    destruct (IH Hh Hlazy o Ho) as [c Hstar].
    exists c.
    replace (outcome_trace (m_fs model) o)
      with ([] ++ outcome_trace (m_fs model) o) by reflexivity.
    eapply star_step; [|exact Hstar].
    apply (sstep_instr segs ms model ms' model); [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
  - (* tou_brk *)
    apply HU in Ho.
    destruct Ho as (eff & model' & evs & Hspec & Ht).
    destruct (brk_step_shape ms x8 model eff model' evs Hh Hlazy Hno Hspec)
      as (Hevs & Hh' & Hfs & _ & Hlazy'). subst evs.
    destruct (IH eff model' [] Hspec Hh' (eq_trans Hlazy' Hlazy) o Ht)
      as [c Hstar].
    exists c.
    replace (outcome_trace (m_fs model) o)
      with ([] ++ outcome_trace (m_fs model') o)
      by (unfold outcome_trace; rewrite Hfs; reflexivity).
    eapply star_step; [|exact Hstar].
    apply (sstep_syscall segs ms model x8 eff model' model' []);
      try assumption.
    rewrite (materialize_model_accesses_no_lazy _ _
      (eq_trans Hlazy' Hlazy)).
    reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* No-error characterization.                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma to_outcomes_no_error : forall ms model U,
  to_outcomes ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ~ reaches_error segs (mkCfg ms model).
Proof.
  intros ms model U Hto Hh Hlazy. apply exec_no_error.
  eapply exec_conseq; [exact (to_outcomes_exec ms model U Hto Hh Hlazy) |].
  intros tr o (out & _ & _ & Hx). exact (exits_with_never_errors _ _ _ Hx).
Qed.

(* ------------------------------------------------------------------------- *)
(* Ergonomic brk node: everything in terms of the resolved break value r.     *)
(* ------------------------------------------------------------------------- *)

(** [tou_brk] specialized to a continuation family indexed by the
    resolved break [r].  Per-binary proofs use this: they receive the
    admissibility facts on [r], the post state written with
    [apply_zeros], and the updated model, and must return the branch
    outcome set [T' r]. *)
Lemma tou_brk_r : forall ms model x8 (T' : word -> (list (list byte) * word) -> Prop) U,
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 214%Z ->
  (forall r,
     brk_resolution_ok model (ms_gpr ms 0) r ->
     to_outcomes
       (advance_past_svc (apply_effect ms
          (mkEffectU r [] (brk_zeros (ms_gpr ms 0) r (vm_brk (m_vmmaps model)))
                          (brk_unmaps r (vm_brk (m_vmmaps model))) [] [])))
       (brk_model (ms_gpr ms 0) r model)
       (T' r)) ->
  (forall o, U o <->
     (exists r, brk_resolution_ok model (ms_gpr ms 0) r /\ T' r o)) ->
  to_outcomes ms model U.
Proof.
  intros ms model x8 T' U Hsvc Hno Hcont HU.
  apply (tou_brk ms model x8 (fun eff _ => T' (eff_ret eff)) U);
    [exact Hsvc | exact Hno | |].
  - intros eff model' evs Hspec.
    apply (brk_ok_iff segs ms x8 model eff model' evs Hno) in Hspec.
    destruct Hspec as (Heff & _ & Hok & ->).
    pose proof (Hcont (eff_ret eff) Hok) as H.
    rewrite <- Heff in H. exact H.
  - intro o. rewrite HU. split.
    + intros (r & Hok & Ht).
      exists (mkEffectU r [] (brk_zeros (ms_gpr ms 0) r (vm_brk (m_vmmaps model)))
                            (brk_unmaps r (vm_brk (m_vmmaps model))) [] []),
             (brk_model (ms_gpr ms 0) r model), [].
      split; [apply brk_ok_intro; [exact Hno | exact Hok] | exact Ht].
    + intros (eff & model' & evs & Hspec & Ht).
      apply (brk_ok_iff segs ms x8 model eff model' evs Hno) in Hspec.
      destruct Hspec as (_ & _ & Hok & _).
      exists (eff_ret eff). auto.
Qed.

(** Singleton leaf, ergonomic form. *)
Lemma tou_wexit_eq : forall ms model bufs code,
  fd1chan model ->
  to_wallexit segs (Z_to_bv 64 1) bufs code ms ->
  bufs_modeled bufs ->
  to_outcomes ms model (fun o => o = (bufs, code)).
Proof.
  intros ms model bufs code Hfd Hte Hbm.
  apply (tou_wexit ms model bufs code); [exact Hfd | exact Hte | exact Hbm | tauto].
Qed.

(** Rewire the outcome set along an extensional equivalence. *)
Lemma tou_equiv : forall ms model U V,
  to_outcomes ms model U ->
  (forall o, V o <-> U o) ->
  to_outcomes ms model V.
Proof.
  intros ms model U V Hto; revert V.
  induction Hto as
    [ ms model bufs code U Hfd Hte Hbm HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hno Hcont IH HU ];
    intros V HV.
  - apply (tou_wexit ms model bufs code); [exact Hfd | exact Hte | exact Hbm |].
    intro o. rewrite (HV o). apply HU.
  - eapply tou_step; [exact Hsvc | exact Hstep | apply IH; exact HV].
  - apply (tou_brk ms model x8 T V); [exact Hsvc | exact Hno | |].
    + intros eff model' evs Hspec. exact (Hcont eff model' evs Hspec).
    + intro o. rewrite (HV o). apply HU.
Qed.

End WithSegs.

(* ========================================================================= *)
(* Run-level packaging and the equivalence glue.                             *)
(* ========================================================================= *)

(** The run-level omni judgment of a brk-branching run. *)
Lemma alloc_omni_run : forall segs pc ph sp brk0 mb rnd lim inp U,
  to_outcomes (run_segments segs inp sp mb)
              (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
              (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
                 (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) U ->
  omni_run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp (outcomes_post (in_fs inp) U).
Proof.
  intros segs pc ph sp brk0 mb rnd lim inp U Hto.
  cbn [omni_run]. unfold init_config.
  exact (to_outcomes_exec (run_segments segs inp sp mb) _ _ U Hto eq_refl eq_refl).
Qed.

Lemma alloc_obs_iff : forall segs pc ph sp brk0 mb rnd lim inp U,
  to_outcomes (run_segments segs inp sp mb)
              (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
              (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
                 (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) U ->
  forall tr, obs_trace (run_segments segs inp sp mb)
               (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) tr
    <-> exists o, U o /\ is_prefix tr (outcome_trace (in_fs inp) o).
Proof.
  intros segs pc ph sp brk0 mb rnd lim inp U Hto tr.
  unfold init_config.
  set (ms := init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) in *.
  set (m0 := with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
               (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) in *.
  assert (Hh : m_halted m0 = None) by reflexivity.
  assert (Hlazy : m_vm_lazy m0 = []) by reflexivity.
  assert (Hfs : m_fs m0 = in_fs inp) by reflexivity.
  split.
  - intros (tr' & c & Hstar & Hp).
    destruct (to_outcomes_star_only (run_segments segs inp sp mb) ms _ U Hto Hh Hlazy tr' c Hstar)
      as (o & Ho & Hp').
    exists o. split; [exact Ho|].
    rewrite Hfs in Hp'. eapply is_prefix_trans; eauto.
  - intros (o & Ho & Hp).
    destruct (to_outcomes_star_admits (run_segments segs inp sp mb) ms _ U Hto Hh Hlazy o Ho) as [c Hstar].
    rewrite Hfs in Hstar.
    exists (outcome_trace (in_fs inp) o), c. split; assumption.
Qed.

Lemma alloc_no_error_run : forall segs pc ph sp brk0 mb rnd lim inp U,
  to_outcomes (run_segments segs inp sp mb)
              (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
              (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
                 (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) U ->
  ~ reaches_error (run_segments segs inp sp mb)
      (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp).
Proof.
  intros segs pc ph sp brk0 mb rnd lim inp U Hto. apply exec_no_error.
  eapply exec_conseq; [exact (alloc_omni_run segs pc ph sp brk0 mb rnd lim inp U Hto) |].
  intros tr o (out & _ & _ & Hx). exact (exits_with_never_errors _ _ _ Hx).
Qed.

(** The omni equivalence for two brk-allocating binaries with the SAME
    outcome set [U], at the two role budgets. *)
Lemma alloc_omni_strong_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd U inp,
  to_outcomes (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso rrnd))
       (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp source_alloc_limit inp)) U ->
  to_outcomes (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso arnd))
       (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp target_alloc_limit inp)) U ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd U inp
    Hsource Htarget.
  split.
  { cbn [img_segments].
    eapply coexec_conseq;
      [apply exec_coexec;
       exact (alloc_omni_run source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit inp U Hsource) |].
    intros tr o (out & _ & _ & Hx).
    exact (never_errors_covered _ _ _ (exits_with_never_errors _ _ _ Hx)). }
  right. split.
  - apply trace_equiv_iff_omni. intro tr. cbn.
    rewrite (alloc_obs_iff source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit inp U Hsource tr).
    rewrite (alloc_obs_iff target_segs apc aph asp abrk amb arnd target_alloc_limit inp U Htarget tr).
    reflexivity.
  - apply bh_errors_iff. cbn.
    apply (alloc_no_error_run target_segs apc aph asp abrk amb arnd target_alloc_limit inp U Htarget).
Qed.

(** The [Equivalence]-level equivalence for two brk-allocating binaries
    with the SAME outcome set [U] (each run at ITS quantified break
    base — [U] must be base-independent, which [Run.valid_brk]'s bounds
    give the examples). *)
Lemma alloc_strong_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
         U inp,
  to_outcomes (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso rrnd))
       (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp rlim inp)) U ->
  to_outcomes (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso arnd))
       (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp alim inp)) U ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
    U inp Hsource Htarget.
  split.
  { apply no_error_run_modeled.
    apply (alloc_no_error_run source_segs rpc rph rsp rbrk rmb rrnd rlim inp U Hsource). }
  right. split.
  - intro tr. cbn.
    rewrite (alloc_obs_iff source_segs rpc rph rsp rbrk rmb rrnd rlim inp U Hsource tr).
    rewrite (alloc_obs_iff target_segs apc aph asp abrk amb arnd alim inp U Htarget tr).
    reflexivity.
  - cbn. apply (alloc_no_error_run target_segs apc aph asp abrk amb arnd alim inp U Htarget).
Qed.
End WithFP1.
