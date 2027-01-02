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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require Import SimInv ExitSim PropExec CatSim CatExec WallSim.

Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_AllocSim () := KReplay.lz_vm "##gAI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s`<7div_mod!sG<3add!t&@2!sD=8positive01!sKG3!sKG!t=-4Init9Datatypes4list01I4!u@&9micromega:ZM!s1';!uU%Proof00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!yO/!uO81!v6<8B!t\&C!y#@CZ!sT$Checker_sound!tB25Logic2eq01!w,=bool00K!sFA!sf3!t$,0!ttA=!tt0C!z7<4f!xz5!t3%5False!#3J=3mul!sC=div!sC<6modulo!sF<=mod_pos_b!v{%!xfG5!#5B=t!uW83and!uU?sub!vV69SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW3!th7not!v;Aneg!v;%!sM+5!t;$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#6#A2K!z0@!#6#/2!w{D5Psatz06!sOK!#7m<3nat!sEC1!t5K4!#47=3Pol!#:7>1Z03!vBN1!#8{?3!sD@2!#6}E8!v1<6option!slH5!}5I3!#7gD2!sIE!slF5!u&F!smF4!y#K5!sOK7!xiN3C4ELinuxProcessSemantics?!s<25State?page_round_up_Z!sdQ9!sd$size!#3s76eq_ind!sB88!sB%_rC99OSSVerify6!u:$s4zlib;gzio_fuzzer3libCasan_halts_any_exit8AllocSim7WithFP1D!u@$8_le_!uO,!#5F;<eq_decidable!#;U8or!#@>7!}n02!sGC3!yoF6!#G=@ad!#B5=prod00I45stdpp9bitvector;definitions2bv!#>Q-!#3g3N02C!sg@7Z_to_bv!sLA;bv_unsigne!#I>=powC8!xe^PropExec9u64_range!y\pBword_neq0!uB,!t-o;u_add_small!vmA6b!xi$!|P87f_equa!#A_<>pow_pos!#>N%!{G84Tru!#Bh>:pow!#?6&!uyoAbrk_r_ok_grow_iff!#@=8iff!tFp8!tF'K!#5?O6VmMaps01!xvqbr!uv&okK!#Dv;!tBq2T1!#82P>stack_max_siz!#5}9ex00!tur!#Sc=pro!v5s8growable!#:K;trans!#;,;sym!sB89False_i!#K27!#>w17!#OR9x!#Q03!#:;+2!u|p@!zO-_keepC!wJ<andb!#8/<lt!sC?eb!zAQ;region_free!#PB=ax!vE<!#\c<6!#>B$!{=26Specif7sum!#SS$!#^K=N00!#7k@5bv_eq!wop<word_add_0_r!vkQ6vm_brk!#CoQalloc_to!y$=3app!xERvm_reserved!s`Q7vm_maps!#FjQvm_backed_bytesC6!sdI3Sys2Mm4Mmap>!|0+!si%!tOP8vm_limi!#T0<7!xA%l!#UC'5Lists4List9app_nil!#GYq!~R0grow!tk<8max_spec".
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
  ltac2:(KReplay.run1z (kr_t_AllocSim ()) [] "#$N3p%1p%2p%3p'2g0000S10Q10g000NS11g000jS12f1O2S13Q13g00?PS14!sK%BLS15f3g00WeS16O2Q12O3g001HS17f4g002FS18g003nS19Q!s%Cg003IS1:O1O1S1;O1S1<O1!s$5S1=g004SS1>g0053S1?O1g005_S1@Q!s3&6?S1AQ10!s3%]S1B!s3'7;S1Cg007_S1D!s;'8JS1Eg008iS1FQ1Fg009IS1Gg009iS1HQ!sQ&Q1EQ!sG$Q!sB$:MS1I!v,%;8S1JQ10Q1=O2S1Kg00;[S1LQ!s<&2O2S1MO4g00<BS1NO7O6S1Og00<b!t+,GO2S1Pg00=Df0f2g00>6g00>PS1Qg00?0S1RO2Q14Q!s6%jf0f2O2Q1RO3dg00@V!t;%f1O3O4S1Si204__ffpB2120i218__varmap!s8$1i225__wit!s5$!t$%0Q1=!x;$S1Tg00A5S1UpB1!y8$Vf0i237__arith!s[$3S1WO3!s`%!xe$1iS1Xg00ARS1YQ!wt$AoS1Zf4!v;$O2Q15!s2+!yI$ENS1[f5Q1=f3O3Q11Q12!vg&\!s4'5f6!sY&!tZ%g00F?S1]!s=$f4O3Q!sR,Zf7!se&^!sU'Q17!s;&g00G0S1_Q1TO1S1`!u0&8Q1XQ!t~$Q1Zf8!ty-!s2'O3!tH+BlS1a!s?&g00D:S1b!u&,cg00DVS1d!u2,9!sA&eO2Q1bQ1e!uB3GIS1f!sM&!sH$=!yJ&gQ1d!s7'5f:!sn&hO2!t'$h!sL$!sn-H0S1i!sM&Q1T!x?'Zf;!s`&j!xI$!sV,VS1k!sC&!sV-5f<!s9$f<!sR'Q1Z!s:&!sG&=!s3,!s%,g00I<S1lQ1?g00I\S1mg00JHS1n!sD%K1S1o!s1&ZS1pQ1pg00L9S1q!~;%rO2S1sQ!sV$Q!sQ$Q1pQ!sD$2S1t!s9'qO2S1uO3!yV$N@S1vO2Q!tF$Q1mQ!t<'LXS1w!s1%MAS1x!s1&bQ1:!sv%yQ1sO3!t<'w!s+$yQ1tO3Q!t+%Q!t#%>Q1?O1!s7%!#3k'NlS1z!sY$z!t#%OJS1{!{m$O2f2Q!#40%O4f1Q!s>%3O2O4Q!#4;+OhS1|!#3c6Q!s=;Og00PLS1}Q1FO1Q!#4I8Q!#4D&R9S1~!s1%2dS20!un'21Q1Lg00R\S22!sF%S?S23!uC$KQ!sZ$Q19!sU+4O3S25!s>';O2S26O3O4Q1NO7O8Q!t]+!u+:!tt>Q26Q1LQ1M!st&Q!uQGQ!u+'TFS27!s7+!to':O2S28Q1KO3!#6~&8!uB+9O3Q!u`%24!sI$O3Q1LQ!sm/!s+&1Q28O3!sm%29!uf-O8Q1PQ1S!#6T$!#6H$!#6?$i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$!tJ$!s%,V!#4B%3!#4B'f2O2f4!#42+!#6m&!~'$!}k'Xg00E1S2:Q1Xf!#4;$!uo,Q1Yf3!#5+&!sI$Q1Xf4!#95$!sP0!t2'!s++124!s+$5!s+$6!s+$7f0f1f?f2f>f7f;O6!#8Z$i281r!s1$8i291q!s1$9i2:2H3!s2$:i2;2H2!s2$;i2<2H!vX%<i2=2H!vj%=i2>1H!s1$>i2?6__sat!sA%?i2@!s6%!s]%@!ur+!uJ%!#9N%!um0Q1Zf5!s=&!uu25f4!uu6g00X]!s|05!sJ2S2;!t#&!#:3$S2!#5q$O2S2=!s`$1!sF%Q1Xf6Q18Q20Q!}5'1S2>O1S2?!sx&<O1S2@O2Q2@O2S2A!tB$!t'$0!u+,f7O2O2i2A1z!yH$Ag00Y9!ts&1ZQ2!#7i%2<!#7:%1Q!sp'!sm&!sh%!sc,Wf5f3O2!ty05Q!td$!t\+g00VgS2Bf5!vj%]!v-&6Q!#Cx$!v-,C!s8&1Q12Q2C!s1+!s<-1Z!sd&8!sd2!s5$!#:b&!{F']Q1Xf7!t^$S2D!ta%!t+&D!s1,@!t+/1Xf9!u7,!sw3[f9Q1=f7!#>h/h!#>^+]f:Q1=f8!sF0j!sF-!u4&:!xz4E!s8&!ta%EO2!#?q-!s\&<!zV4=!tq57Q1Xf;!wJ-1_!{F&2@!#Bp$2FO1!{Y+f<!v=&G!#3-%2@!t?$G!uv&Q15!s3,!#3@+a!s;'Q!#@C$!z5%HQ!#@>,Q1Xf=!t'&I!sG&J!sW%2J!v|0Q1fQ!sI&!sD$!tv$2!#@B%2@!sr&>!sr&K!sr&L!vM%2L!#@M/Q1iQ!sI&Q2F!#@I'Q1Xf?!sg&M!t8&!uE-kQ!s<'!sZ,!tC$@!sZ&N!sD&N!#@Y,Q!s<'!sT+A!w=/!wR$!x#%B!x#7Q!#De&!sK&C!y&4O!#D}-Q2O!#4%&15!s3,!wY0!s;%Q1c!wN0!t,%D!t,4P!s8$S2Q!w=&Q!yf0!w[$!sI%Q!#Do0!sw&E!sw4R!sw&S!w`&S!w`5!sI%!#E'-!st&F!st4T!s8&!wm1T!sg3!t]'G!sg4U!s8%2U!wz0!s<&!sa/H!sa2!sH,7fJ!s3&!#IY&K!#IY/K!vQ&Q15!s2+!wX-!s:&!wW2fL!vF&V!w?&V!s`&!w?+!sH&!w>2fM!s^&W!v~&W!v~3!sH&!#I&/N!ve6!s;+!#Hz,!yR%fO!#Hz-O!vJ-fP!v5-!vW&P!#7'6!#3w+16!#3w%X!#3w'!s^%Q!#8I3Y!vu'6!wk$Y!#7u%!wj$!s3'!{Q0!s;%!#4+%!s1%!{Y4R!t54Z!s8$S2[!w@&[!#9,/!{Y$Z!t#,6!#46-16!t#,S!t#4\!t#&]O!wa%]!{a5!sI%Q2X!{a3T!st4^!s8&!{a1^!sg3!t]'U!sg4_!sQ&_!{a0!s<&!sa/V!sa2!sH'g00[9f?f1O2g00[_S2!{g'?f1O3S2aQ1_Q2a!t=%beQ2bp-!#O+/!s%:!#O<%V;S2c!#N_3!s%8rO1S2dO1S2eO1S2fO1S2g!#A9$hO1S2iO1S2jO2S2k!sw's!#N7%S2l!#O0-Ti!s-%URQ10!#7L%uO3S2m!#N{-g00\9S2!s7%9!#BP-og00\Z!s>$x!s+$!vT,:!s9'2O2O4S2pO3!uN02jO1S2qO1S2rO2!#P<'!u%,!sR$2iO2S2!#Qo02eO2S2tQ1sO3!uJ%!#Pb+O2S2v!#Qh%!s/5!up'!tW1!vm$wO1S2xO2!#Qk3!tA%q!tq-!s9&gO2S2y!s:1fO2!s1'dO2!tm%!th&S2z!t]'!s/P!uD=2cQ!x<-Q!wz+!va+!vV3hO2!uO,2y!tm'!vY-{!vG@xO1S2|!{G%}!t%1wO2Q2t!uc-~!u6F!ul>!uQ:!u4%!zH%2>Q2pO3S3!tS+|!wk$!x|131!sy&!s/+!t`?v!tNH30Q2}!t85!#Xx&!s/+!xEZ{!s/3!t$5!t:6!s\4!w@Y!t$6!vNF!w+6!urY!yM+!u<a!tLY!vt~!vt~!vt~!vtc!#`n+!s$~!s$~!s$M!#cF&Q!#cA,!s+'{Q10f8O2f4!#cB,2!sD0:O2f6!sD,!#cb$!sj49O2f5!sj-3!sD0;O2f7!sj/!#dB+!#ax9g00];!#b9U4Q1L!#aK%2>O2S3!#`R&S34Q1C!sa834O6!#be-!#evP!t]?!#b|%<O2S35!#c{/S36!#c~H!uB&!#\;$!#ev%1S37O1O2S38!#cO2!sU%37O2S39Q35!#cO%S3:!#f:L!s=9!u#K33!u_0!t>\!t3A5g00CSS3;!#gn4g00PnS3<!s|WQ3;Q38!sw+!sS@8g00QRS3=!uc-!uez1M!tg$5!#jP2!u[W1MQ3=!u[M!tG0!uV_!}2:6O!ynK:!{R$!#ko$3!wu'3O3Q38!#nXN!#pu:!#nEI6!tT31KQ21O3!}_'oO2S3>!t_f!x~E1K!x~Ig00Sb!s?7f=O6!#4oG9Q!#3w&?!tG0!w7~!w7+!#53,39!#qQ+!wM-5Q3?!w7~!w7-J!t>$@O2S3@!}Bm!#81'1;!w'%A!}RIA!}R$@!}R|!tLA@!#850!}|J!x7,!vj%?!#Qs$!~72@!#w-$3A!xE~!xE'=Q!#;b'!t1D!srF!#7J3!s[G!#y_0!tS^!#{,%8Q3@O3S3BQ3=!vr'3Q35!vm+!t3`3>!#}V9!vT]9!vTP!uN&7!uh-!yT%4!#71%KO3Q!$$>/!s$?!#}p:!#}h$!#}`$!#}X$!#}P$i2B4__x!s:%Bi2C4__x!sB%Ci2D4__x7!s4$Di2E4__x8!s4$Ei2F4__x9!s4$Fi2G5__x10!s5$Gi2H!s5$!$#-$Hi2I4__p!s4%I!#`;G!#a&'1f6O3S3CQ3CQ!$7-&O!$7O%f8!#~~,f<!#b6%6f9!#b5-!$#Y19!#g>$3DQ3D!s?'bf:!#eE,f;f>O2Q11f>!#dx1bQ12f;O!#fn+f?O2Q1bf?f<!sN/!t]&!tj%U!s</!tq&:f!#lc1XQ1Yf=f<O2f@!u%/!$&$&:!$&$+9O2!t<$!sJ+cQ1dfCQ1bfA!#l;1V!tC0!$4_&!tD1Q1=f:O2fB!sy-!#vK,fBO2S3EQ1bfB!#v702F!uR4M!#wn'f;O2fC!tt/!#yS$!tW$?fB!wg0!#yq%fCO2S3FQ3F!sZ%!s`-Yf<!#db%YfB!s~$!xp'B!w+%3E!sN&?!#v'%!$#i$Xf@fAO!$#h%BO!#zO1!s+t!$,?7!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If!vK&f@O2f2f@fGQ16f3f9fYfZf:fAfHf1f4f5f6f7f8f?fEfFfLfMfRfSfVfWOK!$-J&J3H!~c&Ji2K2r!$-5$Ki2L2q!s2%Li2M3H19!s3$Mi2N3H18!s3$Ni2O3H17!s3$Oi2P3H1!$/K$Pi2Q3H15!s3$Qi2R2r!#3j$Ri2S2q!s2%Si2T3H14!s3$Ti2U3H1!$/h$Ui2V3H1!tN%Vi2W3H1!sZ%Wi2X3H1!u$%Xi2Y2r!s2%Yi2Z2q!s2%Zi2[2H!u#%[i2\2H!t~%\i2]2H!t}%]i2^2H!t|%^i2_2H!t{%_!s+$!sV%9i2`2H!tn%`!s+$:!s+$;!s+$<!s+$=!s+$?!s+$@i2a!$10$!u0%ai2b!s6%!uM%bi2c!s6%!sz%cQ!$-A,!$-c&!#4N$!}>4!s5$^O!$/P-e!sk$>!s\$!}o%g00]_Q2;Q2<Q1=Q1WO4O6!sy%!#5L$5O!$2%2f0!$4F%>i2d7Holddiv!s7$!~<%!$/]&3!$/]1Q2:Q2BQ1Xf4f3O2O1f4!tb$i2e4HmodpB012ei2f2Hn!s2$fi2g4Hol!s@%gi2h1!s?%hi2i3!s>'io").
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
  intros res r w g top ceil Hnowrap Htop Hg Hacp Hceil Hfree.
  pose proof (u64_range r). pose proof (u64_range w).
  pose proof (page_round_up_Z_bounds (bv_unsigned (r + w))
                (proj1 (u64_range (r + w)))).
  assert (Hps : (0 < page_size)%Z) by (vm_compute; reflexivity).
  (* [StepTac.u_Z2bv] is downstream of this file, so reprove it here. *)
  assert (Hu : forall z, (0 <= z)%Z -> (z < 2 ^ 64)%Z ->
                 bv_unsigned (Z_to_bv 64 z) = z).
  { intros z Hlo Hhi. rewrite Z_to_bv_unsigned.
    unfold bv_wrap, bv_modulus. apply Z.mod_small.
    split; [exact Hlo | exact Hhi]. }
  assert (HgU : bv_unsigned g
                = (page_round_up_Z (bv_unsigned (r + w)) - bv_unsigned r)%Z)
    by (subst g; apply Hu; lia).
  repeat split; rewrite ?HgU; try lia.
  (* the gate tests one page more than the grant, so both the request and
     the grant are prefixes of the range [Hfree] covers *)
  - apply (region_free_prefix res r w
             (Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) + page_size
                          - bv_unsigned r)));
      [rewrite Hu by lia; lia | exact Hfree].
  - apply (region_free_prefix res r g
             (Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) + page_size
                          - bv_unsigned r)));
      [rewrite HgU, Hu by lia; lia | exact Hfree].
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
  ltac2:(KReplay.run1z (kr_t_AllocSim ()) [] "#%e}p%1p%2p%3p%4p%5p%6p'2g005_S10g00^@S11g00^`S12g00_CS13g003nS14Q!s%1g003IS15O1O1S16O1S17O1!s4%8O1S19O1S1:Q1:O2S1;O1S1<g0000S1=Q!s>$!s%'0!s%$2Q13Q!si,>O1S1?Q1:g00G0S1@g00?PS1AQ1:f0g00_aS1BQ19g000jS1CO2S1DO3O1g000NS1Eg00`GS1FQ19f6O2S1GQ!s3%1O2S1HO2g00D:S1Ig001iS1J!sE&2O2S1K!s3&4O2S1L!sR$a1g002FS1M!uw$!uo&NQ1MQ!ug%OO2S1PO2Q11Q!u1$O2S1Qg00aNS1Rf4!ti$DVS1SQ1EQ1CQ1LO2Q1IQ1LQ1PO2O2Q1Rf7O1Q!sH,!tS$7O2S1T!sR&T!sR&g00b]S1Uf6f5O2Q1@Q1AQ1=Q1GQ1C!u~&d=f7f9f4O3!sC'F!vP%eVS1V!t%$f9O3O2Q1J!t$$!t=$9O2O2!sY&:Q!sN%8f:O3Q1DO3S1Wg00f;S1X!sE$!s{&O1S1Y!sS&9f;O3S1ZQ1Df0O6!tJ/Q1ZO2!s1'DO2S1[O3g00X]S1\!sL-!sn$:f<O3S1]O2!s@$AQ1=f0Q1[O3i201zpB0120S1^f0Q!x++:!t,'f<O2S1_O2S1`f2!tT,`Q!tA&fXQ1NQ!w|%a!vy$CQ1NO2!wA'O!w7&C!w7$pB1000!s+%S1b!sK'NO2S1cg00g@S1dg00g\!s|%f1O3pB0000i212Ha!t{$1S1eQ1cQ1d!sf'!t$/!sF$f!xk3?O2S1g!tZ&g!sX$g00A5S1hf7!sP0AO2S1iO2S1j!sS$!s;$BO2S1k!s]$!t$$!sA%i!s7$S1lQ1hf<!sl0!|W$m!t>&!s8$!wm$n!tz%-0!vc$=g00I<S1og0053S1pg00I\S1qg00JHS1r!sI%K1S1s!s1&ZS1tQ!s%$g00L9S1u!|O%vO1S1wO2S1xQ!s^$Q!sY$Q1vO2S1y!s4'tQ!sW$2S1zO3!x-$N@S1{!v'$4SS1|Q1pO1O3Q10!s0$g00NlS1}!tL%OJS1~Q1=!~Z$20f2Q!s5%2O2S21O4S22g006]S23Q1=!sd$OhS24g007_S25!s;'8JS26g008iS27Q27g009IS28g009iS29Q!sQ&Q26Q!sG$Q!sB$:MS2:!tX%R\S2;!s1&9S2<!uS$!#3U%2S2=Q!s9$g002d!s;+>O3S2?g00;[S2@g00;8S2!{4%CO2S2BO4g00<BS2CO7g00PLS2DQ27O1Q24!ta:7;S2E!sB7Q!u<9Q!u7$Q2=Q2@Q2BO4Q2CO7O6S2FQ!t;A!swBBg00QRS2GQ2>!s|&S2H!szbQ2GQ2=!su+I!su'g00Sb!s`7f4O6S2JO8O8O8S2KO8g00<!sQ-8O2S2Lg00=Df0f2g00>6S2Mg00>PS2Ng00?0S2OO2Q1AQ!s6%jf0f2O2Q2OO3dg00@V!wy%f1O3O4S2Pi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__p!sB%7!}]+!#5K&Jf0!{a%QQ1C!#8\&f1!s3&h!#5,%2R!~h%f3O2S2SQ2Sf6!#5N-!s+2125!s+$6!s+$7f0Q1h!#39%HO2S2!#9F&FO2S2Uf;f?f6f2O7i287__arith!uO$8i292H!u?%9i2:2H!u=%:f1f0O2n20010!s#$12!s/&i2;2H0!sL$;i2<1H!s1$<!sW?=6__sat1!tA$=i2>!s6%2!s6$>i2?2He!s2$?!s+'012?Q1@Q1WO1S2VeQ2V!#?v$h@fAf@f?f:Q1|Q1;O1S2WQ2Wf>f=Q1]f0Q1aQ1bQ1eQ!#7v4>O2S2XO2S2YQ1IQ2X!#71$2Z!#9c&!#;G,=f?O3S2[O2S2\O2f6!sp0@O2S2]O2S2^Q1lQ1SQ2^!sy$]!sy&_!sy6AfCO3S2`O2S2aO2f;!sy'kO2S2b!sX$m!sf&c!y['=Q1oQ1pQ1qQ!#8%&LXS2d!s1%MA!s-&b!#4`'e!#7],wO1S2fO2O3S2g!#81&!#8:'!#8/'uO2S2hO3S2iO3O3Q1{O2Q!#7}3Q1}!sT$!s+%~Q1=!zk%jf3g006?S2k!}g$O4f1Q21O4Q!#7x%!#3OX!#7E$5O2S2lQ2@Q2;!s=$>!s@'6O2S2mO3S2n!#3s%!#4gC!#6sV>!#6s3o!#5wfm!#5w'p!suD!#78,!#7uCCSS2qQ2l!t,+r!#6V$O8Q2LQ2P!#5F$!#5:$!#51$!#5%$!#4y&@4__x3!s4$@!zA-!#D-&Jf1f!#Ex+=f2!#4u2s!#4u%4O2S2tQ2t!{n%f4!#CM0!#4}?@f0!|u&GO2S2u!s3&EO2S2v!|`0EfGO3S2wO2S2xf=f>!#5<$!#51$!#5'$!#4}B!#4w$!#4rDA!#4b$!vS%Ai2B!s6%4!s6$B!#3|22YQ2Z!v%$kQ!#3E%!#30-2_Q1EQ2UQ!~f&2bQ!~P0!~S3Q!~N$Q!~:/2f!~M%yO3!~74zQ2hO3!~%Q4O2f2Q!}y0j!}yc!#@?$!}UL!|gE!|:P!u$WlQ!#AC-!}-Jl!#A%1z!}%'!}'I!|{%i2C4__x!s@%C!xz1!#>p&Jf2f3!}4-3!}41!}1&5O2S2{Q2{Q1Ef4f6O2Q1Ef5f6!}9@!}?8!s+$Cf0Q2uQ2vQ2x!}A&JO2S2|!}#'fCO9!}%u!|w%!|mC!t]$=O2S2}!|w=1i!|w;!|t2gQ2i!|CI2j!|<3!s2'S2~!|Dg;!yq'mO3!yp'30!#;%wl!#;%231!}@f!#;KE!#:D'32!su,z!|JU!|980!#:G%2RQ2tQ2S!{t%5!#9~Q2uQ2xQ2v!#9S~!{P/O=i2D2r!#H`$D!#Fr$i_S33g00j8S34g00kNS35fAQ!#Fw$?f:f@f>f=O8S36Q1]f0O3Q1Sg00[_S37!#\:$f0Q1]!#3?%:f0f:!#\i$!#MF%lES38Q!sd,2OO3O2!vI$12Dg00m^S39g00n9S3:fAf@g00E1S3;Q2}g00oIS3<O2f<f;f:f6O7S3=g010FS3>!#bI&SQ34Q35fC!u-&Af<fBf@f?O8!#=d%<f>O3S3?f0O3g010`S3@Q3?f=f0f8O4O!v3&S3A!x3'Q!t,5B!t,&@f;fAf?f>!t,+;f=O3S3B!uX$3@Q3Bf<f0f7!t$,O2S3CQ3:fBfAQ3;Q2XQ3<O2S3Df=!uR$7O7!tG'=Q37Q1S!vo$Qf7g0120S3E!#b\$Q1|Q1>O1Q1BQ19Q1MQ16O1O2O4S3FO3Q!w\+;Q1D!s6&EQ1P!#_2+;O2Q2}!#bw$!#b=$:f=!#a;$3G!sq$!sA$Sg012PS3H!u%%Df=f;O5!tc'Q!t^'f<Q1DO4!xb$!vQ5D!vQ&Bf=fCfAf@O8Q2[!vE'2[f>f0f9!vE/f0!uq,8Q!uI1<!uI6_Q2X!uB1>!sL$!u?-!st&9!st+3G!sj02}Q1g!sj1?!sj-!uM6F!uM&Df?fEfCfBO8S3I!x{&?fAO3S3J!x{+Jf@f0f;!x{1Kf0!tf&;!tf$g00Y9S3LQ1QQ3F!s+$!um'A!wc&M!up1iQ1mO2S3N!u//C!sR&OO1S3PO2S3Q!u88J!u8&HfCfIfGfFO8S3R!u8&CfEO3S3Sf0O3S3T!u;$SfDf0f2!u;/!zn%i2E1o!s9$E!u%,@!wp52]Q1k!w+1B!t{&U!w/'7Q3MQ3Q!sH,D!sH&VO1S3Wf0Q3U!s@&E!s@&Xg013fS3Y!sU'Q1Df1Q!s6$Q1DfFQ1Dg014DQ1:!s3$f0O4f0O6O6Q3Vg014`S3ZQ1hfDf0O1O2i2F3HeqpB212F!#6^$Q1@Q3XO1S3[ei2G2Hc!s>$Gf0O1!wZ1kQ1n!uA%W!uF%!sA,mQ2v!sA%[!uV,F!u<&\O1S3]f0!sV-nQ2UO2S3^O2!#Vw>IO2S3_!#fW$3_!#g8%!t,'J!t,&`O1fA!s]0KO2S3aO2S3b!#g9+LO2S3c!#U}$3d!yC$!sD$3a!s~2N!|,&fF!s{0MO2S3eO!#h3,NO2S3f!#h30!#A5&!#A3'22!#@d^g015?Q1=Q!#dj%!{u$9O3S3gQ2GQ2?!#JBJ!#cxDI!#@$`?Q2qQ3g!t^4J!#?}S!#aA-!yG$2QO2Q!#`w'2!wI&Jf3f4O2!wE$!#a&R!xY'R!xY&!x?&RO2S3!#aF&!y>$if;fIf2fM!#@N{=!s+$>!}&/]f0!s5,!s_-2110!s3&!t%&!sF%1!sF1!#<V$PQ1U!~T$!#vf-n!#vf'15bS3j!#672K!#67%IfDfJfHfGO8S3k!#67%DfFO3S3l!#67$mQ3@Q3lfEf0Q3F!#68+fCQ39!su$RQ3SfC!#8u%Sf!s@$FO4!t?'m!s+$!#6R&1Q2w!#BE'1fE!#BE+Q38Q35fL!ti&JfEfKfIfHO8S3nQ2wf1!#BW'S3o!xd%S3p!t+00Q3l!#CK,D!t+2kQ!uL%!sm&!u4$!t%'S3q!sz'rQ3o!vG&M!t\&KfFfLfJfIO8S3s!vG&FfHO3S3tf2O3!sb%f:f0O1f0n21!ws%10120!xt'!#F0%Q3r!#Df$f0fD!vc$!u5'D!u5$S3u!s6'fDO3S3v!u;5D!u;&g016<S3wQ3uQ3vQ2M!s]$O2!s@%VS3x!sW%O!#;:%212<Q3w!#?6&:fCQ3SO3S3y!s6$QQ3F!#AK+DQ1DO4S3z!ve%SQ1@Q3yO1S3{!sT-!yC$|O2!u@${Q3|Q3yQ!#|o+Y!uL$!#|Z-n!#]9%!td$3Q!#|J$2x!#Ke'Q2Uf0O!#_J$0!#|-$2vQ2uO2S3}f=!so+2vQ3}O3!#9N82|!#3E$2|!#8D%hfB!sA&3cO2S3~Q1IQ3e!#yt'3~Q3dQ1hfG!sM'f!#8R-OO2S40!#8R2!#R}31x!#R}<!#8p`!#RV&?!#[tUK!#7>[!#c^%2QO3Q2s!s%$tQ2tf7!#7-=!#74;!#6p&SO2S4!#72&QO2S42f;f>fJf6f2O8!#7#~2>!s+$!#pV03{e!|H$QQ3FO2S43O4O3O4O4i2H4Hut!sf%Hi2I3H!s3&Ii2J5Hcase!sj$Jf<f0O6!tV1!~a-!t|/<f0!$/m$3HfCfBQ3;Q1g!#M^$44f>f<!#Kf'8!}A,=!#Kf+!s`%DfCQ3;Q2]!s`$f?f=!s]+9!s],>!s]&Q3Kf0Q3HfFfE!t?$k!s]%Af?!s]+<!s],A!s]+!#I@$!s>'B!s>$!s9$!#HZ-!#H&-1!#H&0012E!#3@&M!$2\%IQ3N!},%37Q3O!#51$g0184S45Q2N!s4&RS46g00VgS47Q1iO1S48Q47Q3NO1S49O2Q45g018oS4:Q49!uM$n!uM$O2g019LS4;fH!#Pp%48O2!s1&3;Q1JQ49g00WeS4<O2!sD$O2!v|$2On!#<u'0100Q4:g01:FS4=!~s$;Q4!st%O2fGO!#|1&!#Mx4!v2-Q3z!#P&/1Q3P!v#'^!v#,\!#82%!uz'Q46Q47Q1nO1S4>!up$^O1S4?!up$Q4:Q4?!xq$u!uk&Q4;fK!uf'>!uf3?Q!ua%>!ua?Q!u\,?!sQ&fJ!u\1!u/&}!u/+!#9>$G!#MB$!u982vO1S4@!u9$}O1S4A!u9,!#VF$T!u9-L!u9'@!u93A!u9&@!u9JA!sQ&fK!u9-!#PU5N!#={%LfGfMfKfJ!#Xa'GfIO3S4!#Xa'4BfHf0!{w,H!|7%!#UP1IQ1J!w]$_!#F5%!xN$`!v;:TO1S4C!xY$JQ2TQ2|O2O1S4D!vC,DQ3;Q3a!vC-O!vC'C!vC3D!vC&C!vCJD!sQ&fN!vC0!#Da3Q!vC&OfJfPfNfMO8S4E!vF&JfLO3S4Ff0O3S4G!vI$FfK!vI/K!#?3$4H!vL,!sc&IfKO3S4I!#D~&5fP!t:&NfIfOfMfLO8Q4IQ4I!wL&IfJQ4I!t&,J!t&&J!#EL'4G!#DF/1!t9&KfMO3S4K!#EX,K!#EX3R!tL&PfKfQfOfNO8S4LQ4K!#EX-4M!#^#%!#EU04F!#EU,J!t%14EQ!v@%!#EU,!s~+!#ER%4NQ4M!u|&S!tV&QfLfRfPfOO8S4O!u@&LfNO3S4P!#ER,@!#ERF4N!#ER&Q4F!#ES-Q4F!u4$S4Q!s7+fJO3S4R!u;4!u]%!#EV%:cS4SQ4QQ4R!#EV$Q4F!#EW%;=S4TQ3cQ1CO2g01;]S4!#XI$=!s<&3S4VQ1@Q4VO1O2Q!sD,e!sD&W!sD$WO1!tQ-OQ4PQ4P!tQ&!#\q%=Q3f!sZ&Xg01<=S4YQ12!#<[$2f1!#9s%AQ12f2O1f1!#g,$!#Ei$Ff3!#P~$Ff3f1O2O3S4Z!xO'!sI'2f1!sI%2f0!#sk'2f3O1!sA$!x1+[Q4Z!sB&4O1!t$$!sB&g01<[f2!tJ%f0!#@9/!wp&i2K2b!|-%Ki2L2b!$36$Li2M1n!s1$MS4\Q!uR44[!xF$K!s+$L!s+$MS4]f0Q19fPQ1DQ3L!u>$CQ1^!wn$=Q1[O2S4^Q3if1O6O!#}A$<!z}&O!#Yl$4_!s_$:Q1!yU$!|6/V!z^&TfOfUfSfRO8S4`!z^&O!~i%aQ4a!wn&i2N1t!u8$N!sy%fN!sx04`f0!|++i2O1b!sS$OQ3xQ35fU!t<&SfNfTfRfQO8S4bfNO2!t@&!#Zm$g01=?S4cfNO1O6fP!#Bu$!#C8$P2H!$H#$P!vX%@Q4X!#^:$4_Q!#7C73eO1S4d!#7C%3eQ40!#7C$e!#7C+eQ3;Q3i!#7C,T!#7C&d!#7C2e!#7C%d!#7CIe!sQ&fS!#7C'!vO-b!up'fPO3S4fQ4f!{z'4!x4&P!#=,$3Z!w-/!wi+QO3S4gQ4gO3S4h!s`$S4if2!xa31!$L&%f0O2S4j!|u$!x8&!y`&CO2fQf0O6!#b[$Q2H!x+%Q!w0%!vz8fO1S4k!vz'fQ3i!vz%l!vz,l!u|$2!vz-U!vz'k!vz3l!vz&k!vzJl!sQ&fT!vz,3L!tw6!uq$g01>YS4mQ4`O1O2S4nO1S4o!sF+Q4gO2S4pO1S4q!u7,qg01?NS4r!s^+sQ4;g01@FS4tQ1!s1$cS4u!sF$g01A]S4v!sS%3!ua'o!ua3q!ua$S4w!sB$!ud>1Jg01BSS4x!sy$S4yg01CQS4zQ4`!u%$O2S4{g01DTS4|!ts&O2S4}Q2N!w~%f0!v:$!}C%S4~!y3$<fVQ1<!xG:iO1S50!v9,!z,%PfRO3S51!xS$52!vB+52Q4rQ35fW!~@&UfPfVfTfSO8S53O1S54!xj%0!u|&50O2S55!v2052!xm%50!v/BQ4xQ!s|%6!x{,5!s_+2fV!x}+i2R1l!un$R!#6<&JQ40Q42O2S57!#S#%!uw2!uo$!#kK$!xs'!s5$Q!u<'WQ!u12!sF&!xA$58!u8F!u0/!t''!u45!u/$0!u/&!sV-Q57O1Q47Q40O1S59O2S5:O2S5;!uG>!}Y$iQ3h!x+%<!x+,<!uO=5<!wZGf0!u'4!$XC%CQ5;O2g01EKS5=Q5;O1O6Q4pfGO6Q!|L$fVQ2WO3S5>g01ElS5?!s;$O!$Xb%!u@39Q!}R+sQ4;Q5>!yh'9!|q/4w!s7$!u%:S5@!y`'y!vv-q!}B'2fU!uE+e!tT,!s\%4{!sD7}!s5&4hg01FJS5A!}U%Q4gfF!#i<'Q4g!#i=%eg01Gh!v?$!x$$BQ3!#|Z$I!s:'!#7\%5;Q5!$$X%SQ1EQ5:Q1C!sD/1CO3!~O$5C!{t-<!wy&S5D!y&$!#qo<UO2S5EO2S5FQ1IQ5E!#q-$5GQ!$Hm,fTO2S5HO2fM!sc0WO2S5IO2S5J!#_O+XO2S5K!sm&LQ1SQ!sD%5I!s:&M!u]'KO2fR!sw0YO2S5NO2S5O!sw,ZO2S5P!sc&Q!uF$!#qq20!#`#B!$1gD!$0p-r!#_UDS5RQ!#_F,!$9]61O!$`2%f2!$0b3!sh$S!$CM'\O2S5TfU!#E@$!$Q,$S2H!|\%S!s+$9!#_&g!#^|$Ai2T2z!$P|$T!s+$:!wZ&4nO2eQ5BQ5CQ!yR85FQ!y2%5H!#8k/TfVO3S5!ye$V!y?$5JQ!xm+!xb%5K!sY0XfZ!zz%fRQ5OQ!xI&!#en7y!$9v,h!$C=>!$9QE!$8OVm!$8O1!ycD!$9~C!$98f!zq/!$:^Bq!$B^+!$B[VS5W!wd,2s!{^&2!$L^$!$BP$2sQ2{!$L>$!$B&XS5X!{w+^O2!yB0\f^O3O2Q5Tf?fTfU!#h73!|3v!|,34nQ4pO2eO6!#gO%Q!#w}/1!#w}-!sF$Pf0O1i2U1si2V1e!t>$12U!sP%12V1112Mi2W2s!tF%W!#rA,4S!#RL&:!#Y0&S5Y!s7$QQ4JQ4JO3S5Z!#8g%@Q5Y!#Hu$!sD%3F!#WF$9Q5YQ5Z!#U,&IO2!#jF%4JO2!#jC&!uB%i2X3_!$]M%X!v?+!#ix9i2Y2_!$]n$Y!sR=f=!#jr+i2Z2Hg!s2$Z!t+C!vu%1!vu;<Q3C!#a;%3AQ3:fCfBQ44f>f=f<f8O7f0!#^7/E!#Em%Cf>fDfBfA!#aT'>f@O3S5!$7p'5[f?f0f:O4!vv%34Q3IQ3Jf1!$5Z,1f;O4Q3:fGfFQ3;Q1m!#kQ$BfAf@f<!tM$!tG%H!tG&FfAfGfEfDO8Q2`f3!ss%!tQ%BfDO3fCf4f>!#|`+pQ3rQ3q!#]1/2Q3t!#]1'2fF!#^41sQ!#ze$!#]1%!#\@%!#zl$1!#zlAp!#zl'6!#Y;$!tE-6!#}#-6!#}#86!#^P+!sa/7!#~h-7!#~h3nQ2wf7!sa&Q3:fMfLQ3;Q3_!vn%HfGfFfB!vn%!sz'9Q4B!sz+9fG!sz25fO!w:&MfHfNfLfK!x[+HfJO3f:!t?+!$@'':f;!|n&\!|P%fE!|m$!|j,\!|j'fE!|i+:fQfP!t~$e!t~%LfKfJfFO7f6!t$,<!#_y$5]!sf&FQ4H!t$+!sH$=Q4KO3S5^!sH&G!#dD+L!#q|':fSfRQ3;Q40!t;%NfMfLfHO7S5_!#^~%:f?!u`&MfOO3O3S5`!#U^%4f!xV$!#cl,g!#cl,O!vc153Q51!#dX'!td&M!td,R!#f&$5a!tg%YfXQ3;Q5E!#uX$5bfTfSfRfN!$D8&i2[5Hgrow!y|$!#]|$J!z<&!#cB+!#XJ%!s4'fN!tc$4i!tN&L!tN,Q!#u205aQ1Q!tW'!tL+0O7!t1$E!$%b,!sR$!$Bi0!sr$3S5c!s9$!$:S&42Q41O2S5dO!$8|,S!sR&e!$Br-3HfXfW!uw$H!uw&ffSfQO5S5g!tD,5aO3S5h!#79%gQ5hQ39!yq$cO1S5i!tq$IQ5d!#Fd%jQ37Q5!#KC,!#TM-42O1S5kQ47Q5dO1S5!#Yf+5lQ5f!#O3$X!#M0&!#Y^25!#Y^%5!#Y^I5l!sQ&fW!#Lg'O2S5mO2fP!uF$jQ5mfNQ4TQ41!#Ke$!#g,'!s7%3S5n!ud$n!#gK05H!sD&o!sD$o!$?n%!w5$U!#t>=41O1S5p!#R5%41Q5E!#R5$!#ZW+5q!ue$FQ19fVO2S5r!#\r,Z!v:'p!v:3!#Z7$!s?$!v:Hq!sQ&fY!v:-!#iG'5E!uV&sQ4!~N'V!y]&t!uQ95HO1S5u!uQ&5HQ5r!uQ%v!uQ,v!tI$I!uG-[!uG'u!uG3v!uG&u!uGJv!sQ&fZ!uG+S5wQ4\Q!#hZ&W!#hZ24^Q5I!#hO-!#U\%!#e{'5sO1Q3wQ5tQ5wQ1\!#7T+[!#7T%YfTfZfXfWO8S5xQ5UQ5UO3Q4~f4Q!#`[6Q4mQ5xO!}[$yO1S5z!vZ$VO1S5{!vG,{Q4r!sN&Q4;!#Vp$Q4u!s9$Q4v!sA%!#`4&5z!vZ3{!vZ&zO!#]$E!sy$zQ!u4$!w]%|!tI&O2S5|Q5AQ!uP'fK!#Ui+5U!#Ui&!#TT85KO2S5}Q5L!#S<&I!}-$!sD&PO2S5~!#S2+[O2S6!$4T$S61Q1SQ5~Q5Q!sb&60O2fU!sb'TO2S6!$58,]O!#{3$S63Q5RQ!#QU,_O2S64fX!#QU+!xO$!$1Su!u['yO2!v/4!u|+5I!#J:/WfYO!#PV$PQ5~Q!um260!sS0[f]!sS&UQ62Q63Q5WQ!#K?,aO!#K?0_fa!xh$64f;fWfX!$4P~!$4P&!uZ$yQ5V!#K3%!#30%5|!#=$%\Q1<!#^}%\Q2WO3!#fH;5rO1S65!#fH2VfXO3O2S66O1S67!|?+67!#fH%]!}N&[fVf\fZfYO8S68O1S69O!#fH/65O2S6:!|F067!|F%65!|FF!s|%;!#40+67!s_'2f\O!#b5/Rf0f\Q!#aY$\!#aY947Q5EO1S6<!uk3UfW!xh$1S6=!uh,=!uh&\!uh&ZfUf[fYfXO8S6>!#3@%f\!ue'<O2S6?!ue1=!ue&<!ueG>O1!ub-=!s\'2f[!ub+!$AG%66Q!#fM747Q5IO1S6@!#hv9!uG%^!uG&\fWf]f[fZO8S6AO1S6B!uJ%^!uJ'@O2S6C!uJ,58!s:$!uBEA!uB/!tK&!s`&2f]O!#g965r!#5$$6DfN!x-8!zk%6DO1S6E!wm,EQ!z8']Q!z,3E!z,K!y}0E!y}7!wA&!#i2$!#k9-1JQ5IQ5N!yV%F!u]&S6GO2!wl=KO1S6H!se'KQ5P!se%I!uN,I!wt&_!wt&]fXf^f\f[O8!z:'_!wn'H!#:>16I!uo&HO!#kd@^!wQ56GQ5=Q6GO1!wL9@Q6F!tt,FQ!yK,!y@/1JQ6F!tS&!yHA6G!y#-f!#5D$[!s+/!tS7<!vY'EQ5I!vY%J!tc,J!zj$K!#A<,\Q!}Q3J!}QH!y',J!sQ&!}D-!%66$[!#@b-!#Zg8!#Za'4!#YZ%5a!#YZ$fM!#XU+!s+$[!s+$!$d~$6f5O8!#8k11!#997!$De'1@Q5]!#QH'F!#QH&!s@&^!s@+G!#L[$!#P/$@Q5`!s@+!#[g$Q!$e}/:fWfV!{T$1!#Pq$RfQfP!#M_,!#]$$3|!$&M%!#MG'57O2S6KQ5iO2S6LO2S6M!#M3'VfUQ3;Q3h!sz%QfO!$EE&!$Pw/PQ!$kD+9Q3|Q6MQ43Q3wQ4_Q6LQ3wQ!t0$Q5c!$$i0IQ!#Nn%j!#@K%!#Ap+1!|>$IQ1H!s?$O!#pC&!#8b-Sf!y+%!#Jd$1KO2O3!#Bz+!#iP&3O!%P+$O1Q1:Q33Q34Q6!#VU&Vf5O3S6N!$3T$!$8Z/6N!#Sl,V!t7%!#Sl&68Q!sZ&2!$sQ/!sf,H!sf/H!sf4A!#A4'6O3fI!#T]'!$dc,!#k+%7O3!u2%hi2\3Hne!t8$\!#T=-i2]6Bridg!sB%]i2^6Hwant!#e}$^i2_5Huadd!s5$_i2`3Hut!s3$`i2a3Hn!#U4$!%Op$N!w^&3iQ1[!w^5[!w^&[!w^=!$`=%!w_$3h!sY$!w_5!#T?$!w`5>!#>/&!#N$$6O!wa7O!wa-U!vy2>Q!sZ&!wa;G!sf/G!sf4!y1+!tO$fH!wb4!$pr&W!u3%!u5$\!uO,X!uO&:!sX,Kf0O3O!$8Y$Of0fXQ4cfX!#7d$!x`+fX!sq4Y!sq+!u3+L!$;>':fLfZO3S6P!$Bo%Of3fYQ4cfY!t$$!sY+KfYO3S6QQ6Q!$FJ$6PQ6PQ1h!#\i'Mf[O3f3f0!tr&Gf0O1S6RQ6R!$c^/00!s3&pB212J!s+$\!sX$\!#5q-!s+$]!s+$^!s+$_!s+$`!s+$afRf0fM!$c>$fFf8f7f2O!$e/$IQ5ie!vq$4O3!vT$!#6w-\!#6aF!#d['0!#hH3!#7_&!sl<i2b4Hrok!uN$b!#Rl$!sZ$Q!s+$b!s`'10!tN9!s+$D!sL%i2c1x!t3112c!sQ+!#Ss%]!s+$^!s+$_i2d4Hur!v{%d!s+$`i2e3Hur!s3$!$WR$E!vd%i2f2Hs!s2$fi2g3Hr!t$%gi2h1r!s1$hi2i4buf!sL%i!s+$Ni2j2sp!s2$ji2k2m!$87$k!s+$Ui2l3lim!s3$li2m8reserved!s8$mo").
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
