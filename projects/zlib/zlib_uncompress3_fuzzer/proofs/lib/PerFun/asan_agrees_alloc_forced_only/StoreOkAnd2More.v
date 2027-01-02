(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/Footprint.v in place of
   Footprint.v, which is deleted; AS/Footprint.v differs from Footprint.v only in comments and its `Unset Lia Cache.`
   line; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); a
   duplicate tactic deleted (one copy is kept in asan_agrees_alloc_forced_only/Common/PropExec.v); 2 duplicate tactics
   that no file uses deleted (one copy of each stays in asan_agrees_alloc_forced_only/AS/StoreOk.v); the Require of
   AllocSim removed, as another of its Requires already loads it (the Import of AllocSim kept). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 7 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/StoreOk.v, SHA-256
   b3b69d933237467167c893793e8cdafa622939cef4116f54df22c3cf41c13cf2 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/WsegFast.v, SHA-256
   61f5ab76493ae239de216b5f3220e3089fb94e319ebfa7afeda096f977bf6c30; 2 files joined in one, each a module with its old
   name; the target's name and the library's path; the library's path; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/StoreOkAndWsegFast.v, SHA-256
   247ba7ded86a0533344748d7189708eb0cec34f5f0432611c3091530c56a26b9 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/WallSimAnd2More.v, SHA-256
   de6f645903ff7b8a5d16952f0e470dcfb503495c992b15eb810fafbc7b624f6b; 3 modules of those files joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/StoreOkAnd2More.v, SHA-256
   812f94e04f9b1bc7f778155126014805f32f541dd84a327902e6ce4cedb9de0b; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them StoreOkAnd2More.<module>: Hoare, StoreOk,
   WsegFast. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Strings.PrimString
  Numbers.Cyclic.Int63.PrimInt63 Numbers.Cyclic.Int63.Uint63.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.StackLayout LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs
  LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec WalkBasicsAndTraceLemmas_StepTac StreamSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module Hoare.
(** * Hoare — a Hoare/WP-style program logic over [msteps].

    Image-INDEPENDENT: nothing here knows about any particular binary.

    With the step lemmas of [SeqExec], a callee gets its own [msteps] lemma, for any
    return address.  That works, but every such lemma is restated per binary, at
    that binary's addresses, and it carries no discipline about WHAT the callee
    may touch — so a caller cannot reuse any fact it held about its own
    registers or memory across the call without re-deriving it.

    This module packages the same reachability content as a triple with two
    explicit FOOTPRINTS:

      [triple segs C W P a b Q]

    "from any state satisfying [P] with pc = [a], execution reaches pc =
    [b] in a state satisfying [Q], clobbering no register outside [C] and
    no memory byte outside [W]".

    The triple is DEFINED semantically over [CatSim.msteps], so it is
    sound by construction; every rule below is a lemma about that
    definition.  The footprints are what make the frame rule
    ([triple_frame]) available: a callee summary states what it touches,
    and the caller keeps everything else for free instead of the callee's
    postcondition having to re-enumerate the caller's memory.

    This is not partial correctness: [triple] says that a run from each
    [P]-state does reach [b].  That is exactly the strength the equivalence proofs
    need — they build a [to_wexit] witness, i.e. an existential run — and
    [triple_wexit] / [triple_msteps] are the two hand-offs back to the
    shape modules.

    ADDRESS PARAMETRICITY.  A triple mentions the code only through the
    fetch/decode facts used to prove it.  Since the [D_*] decode facts of
    a per-binary [*_code.v] are statements about the instruction WORD, and
    are therefore already binary-independent, a summary of a fixed byte
    sequence (a musl function, say) needs only the [F_*] fetch facts as
    hypotheses, at [at_ base off].  The [at_] lemmas in this module ([at_] itself
    is [Common.PropExec]'s) are the address arithmetic that makes such a section
    go through with no wrap-around side conditions. *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. 
Import AsanTraceLemmas_Writes.CatSim. Import WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Section WithFP1.
Context {fx : FPState}.

(* ========================================================================= *)
(* Address arithmetic for address-parametric summaries                       *)
(* ========================================================================= *)

Lemma at_0 : forall base, at_ base 0 = base.
Proof using . ltac2:(PinC.pin_clear []).
  intros base. unfold at_. rewrite Z.add_0_r. apply bv_eq.
  rewrite Z_to_bv_unsigned. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

(** The workhorse: stepping the pc by any (possibly negative) displacement
    stays inside the [at_] normal form.  Covers [v_addi pc 4] from every
    straight-line step lemma and [btgt pc imm] from every jump/branch. *)
Lemma at_addi : forall base d e, v_addi (at_ base d) e = at_ base (d + e).
Proof using . ltac2:(PinC.pin_clear []).
  intros base d e. unfold at_, v_addi. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

(** [at_] composes: an offset from an already-offset address.  ([v_addi]
    and [at_] are the same function, so this IS [at_addi].) *)
Lemma at_at : forall base d e, at_ (at_ base d) e = at_ base (d + e).
Proof using . ltac2:(PinC.pin_clear []). exact at_addi. Qed.

(* ========================================================================= *)
(* Assertions and footprints                                                 *)
(* ========================================================================= *)

(** An assertion talks about the register file, the writable memory
    overlay and the read-only image.  It deliberately does NOT talk about
    the pc: the pc is the triple's index, exactly as in a Hoare logic for
    machine code. *)
Definition assn := bvmap 5 word -> (word -> option byte) -> (word -> option byte) -> Prop.

Definition regs_agree (C : regset) (regs regs' : bvmap 5 word) : Prop :=
  forall r, ~ C r -> getr regs' r = getr regs r.

Definition mem_agree (W : memset) (m m' : word -> option byte) : Prop :=
  forall x, ~ W x -> m' x = m x.

(* ========================================================================= *)
(* The triple                                                                *)
(* ========================================================================= *)

(** [triple segs C W P a b Q]: from every [P]-state at pc [a] there is an
    [msteps] run to pc [b] landing in [Q], touching only [C] and [W].

    The read-only image [rom] is quantified inside and threaded unchanged:
    [msteps] never writes it, so it is an assertion PARAMETER rather than
    part of the mutable state. *)
Definition triple (segs : list Segment)
                  (C : regset) (W : memset)
                  (P : assn) (a b : word) (Q : assn) : Prop :=
  forall regs mem rom, P regs mem rom ->
    exists regs' mem',
      msteps segs (mkst regs a mem rom) (mkst regs' b mem' rom)
      /\ Q regs' mem' rom
      /\ regs_agree C regs regs'
      /\ mem_agree W mem mem'.

(* ------------------------------------------------------------------ *)
(* The frame rule                                                      *)
(* ------------------------------------------------------------------ *)

(** [R] is FRAMEABLE past a fragment with footprints [(C, W)] when it is
    stable under any change confined to those footprints.  This is the
    "separation-logic-lite" of the design: there is no [*] connective and
    no heap splitting, but the caller-side obligation is exactly the one
    [*] would generate — [R] must not look at what the callee writes. *)
Definition frameable (C : regset) (W : memset) (R : assn) : Prop :=
  forall regs mem rom regs' mem',
    regs_agree C regs regs' -> mem_agree W mem mem' ->
    R regs mem rom -> R regs' mem' rom.

(** FRAME. *)
Lemma triple_frame : forall segs C W P Q R a b,
  triple segs C W P a b Q ->
  frameable C W R ->
  triple segs C W (fun regs mem rom => P regs mem rom /\ R regs mem rom) a b
                  (fun regs mem rom => Q regs mem rom /\ R regs mem rom).
Proof using fx. ltac2:(PinC.pin_clear [@fx]).
  intros segs C W P Q R a b H HR regs mem rom (HP & HRr).
  destruct (H _ _ _ HP) as (regs' & mem' & Hst & HQ & Hr & Hm).
  exists regs', mem'. split; [exact Hst|].
  split; [split; [exact HQ | eapply HR; eassumption]|].
  split; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The call rule                                                       *)
(* ------------------------------------------------------------------ *)

(** [ret_ok k]: [k] is a legal [ret] target, i.e. [jalr x0, 0(ra)] with
    [ra = k] lands on [k].  The ISA model masks bit 0, so this is
    "[k] is even" — always true of a real return address, and discharged
    by [bveq] whenever [k] is a literal. *)
Definition ret_ok (k : word) : Prop := jalr_tgt k 0 = k.

Lemma land_m2_even : forall z : Z, (z mod 2 = 0)%Z -> Z.land z (-2) = z.
Proof using . ltac2:(PinC.pin_clear []).
  intros z Hz.
  assert (Hl : Z.land z 1 = 0%Z).
  { replace 1%Z with (Z.ones 1) by reflexivity. rewrite Z.land_ones by lia. exact Hz. }
  replace (-2)%Z with (Z.lnot 1) by reflexivity.
  rewrite <- Z.ldiff_land.
  rewrite <- (Z.lor_ldiff_and z 1) at 2.
  rewrite Hl, Z.lor_0_r. reflexivity.
Qed.

Lemma ret_ok_even : forall k, (bv_unsigned k mod 2 = 0)%Z -> ret_ok k.
Proof using . ltac2:(PinC.pin_clear []).
  intros k Hk. unfold ret_ok, jalr_tgt, jalr_tgtZ.
  rewrite Z.add_0_r, land_m2_even by exact Hk.
  apply bv_eq. rewrite Z_to_bv_unsigned.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

(* ------------------------------------------------------------------ *)
(* Hand-off to the behaviour-shape relations                           *)
(* ------------------------------------------------------------------ *)

(** Forget the footprints: a triple is an [msteps] lemma, the form that the
    shape modules take. *)
Lemma triple_msteps : forall segs C W P a b Q regs mem rom,
  triple segs C W P a b Q -> P regs mem rom ->
  exists regs' mem',
    msteps segs (mkst regs a mem rom) (mkst regs' b mem' rom) /\ Q regs' mem' rom.
Proof using fx. ltac2:(PinC.pin_clear [@fx]).
  intros segs C W P a b Q regs mem rom H HP.
  destruct (H _ _ _ HP) as (regs' & mem' & Hst & HQ & _ & _).
  exists regs', mem'. split; assumption.
Qed.

(** Prepend a triple to a [to_wexit] derivation: this is how a summary
    whose tail is an [ecall] hands off to [CatSim]'s syscall constructors
    ([tw_write_ret], [tw_exit_coden]).  The continuation is given the
    postcondition and must produce the rest of the behaviour. *)
Lemma triple_wexit : forall segs C W P a b Q bufs code regs mem rom,
  triple segs C W P a b Q ->
  P regs mem rom ->
  (forall regs' mem', Q regs' mem' rom ->
     to_wexit segs (mkst regs' b mem' rom) bufs code) ->
  to_wexit segs (mkst regs a mem rom) bufs code.
Proof using fx. ltac2:(PinC.pin_clear [@fx]).
  intros segs C W P a b Q bufs code regs mem rom H HP Hcont.
  destruct (H _ _ _ HP) as (regs' & mem' & Hst & HQ & _ & _).
  eapply msteps_to_wexit; [exact Hst | apply Hcont, HQ].
Qed.
End WithFP1.
End Hoare.

Module StoreOk.
(** * StoreOk — discharging the machine-store bound

    [RiscvSemantics.store_ok segs m a n] is the premise every machine
    store carries: each of the [n] bytes from [a] must be writable
    in [wview], the overlay merged over the 'w' segments.  It is the
    same view the syscall specs write through, and the SIGSEGV
    analogue when it fails (see the comment at [store_ok] itself for
    why an unbounded store made [strong_universal] falsifiable).

    Proofs never unfold it.  Every store site in the examples is one of
    three shapes, and this module turns each into a one-line side
    condition:

    - the STACK: an address in the RLIMIT_STACK window
      [[Run.stack_window_lo], init_sp) that [Run.init_machine_state]
      (and its proof-side mirror [PropExec.wrap_mem]) zero-maps up
      front — [store_ok_wrap_window];
    - a HEAP grant: an address inside a range some brk/mmap already
      zero-filled — [store_ok_zeros_hit], or [store_ok_zmem] for the
      single-grant spelling the examples actually carry;
    - .data/.bss: an address in a WRITABLE segment, where [wview] falls
      through to the segment image whatever the overlay holds.  The
      per-byte condition is decidable, and is exactly [StreamSim.wseg_ok],
      so an image settles its whole rw- window once by [vm_compute] and
      every store inside it costs two [lia]s — [store_ok_window].

    On top of that: anywhere the proof has ALREADY stored, or that a
    syscall wrote, the overlay only grows, so an earlier [store_ok]
    still holds — [store_ok_mono] and the [mem_grows] instances below.

    The monotonicity story is what keeps store proofs cheap: a store site
    deep in a long [wbytes]/[apply_zeros] chain proves its bound
    against the ORIGINAL memory and lifts it through the chain, instead
    of re-deriving it against a term that grows with every step.  It is
    also what a loop invariant carries when its memory is quantified
    existentially and there is no [wrap_mem] left to peel back to: the
    invariant says [mem_grows wmem mem] and registers the projection in
    [store_ok_db], which is where [AS.StoreOk]'s [solve_store_ok_inv]
    looks. *)

Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
(* [StepTac] rather than just [PropExec]/[CatExec]: the dispatch tactic at
   the bottom reuses [u_norm], and every call site already loads it. *)
(* [StreamSim] for [wseg_ok], the decidable "this concrete range is in a
   writable segment and its bytes are present" check the images already use
   for read buffers — reused here for .data/.bss store targets. *)
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StreamSim.
Import TraceLemmas_MmapAndAllocSim.AllocSim.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Overlay growth

    [store_ok] only ever asks whether a byte is DEFINED, so the
    relevant order on overlays is definedness, not equality: writing
    bytes, or zero-filling a grant, can only add. *)
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Definition mem_grows (m m' : word -> option byte) : Prop :=
  forall x, m x <> None -> m' x <> None.

Lemma mem_grows_refl : forall m, mem_grows m m.
Proof. intros m x H. exact H. Qed.

Lemma mem_grows_trans : forall m1 m2 m3,
  mem_grows m1 m2 -> mem_grows m2 m3 -> mem_grows m1 m3.
Proof. intros m1 m2 m3 H12 H23 x Hx. apply H23, H12, Hx. Qed.

(** [wview]'s segment fallback does not depend on the overlay, so a
    byte that was writable stays writable however the overlay grows:
    if the overlay had it, the larger one does; if it did not, both
    fall through to the same segment. *)
Lemma wview_grows : forall segs m m' x,
  mem_grows m m' ->
  wview segs m x <> None -> wview segs m' x <> None.
Proof.
  intros segs m m' x Hg Hx. unfold wview in *.
  destruct (m' x) as [b'|] eqn:Hm'; [discriminate|].
  destruct (m x) as [b|] eqn:Hm.
  - exfalso. apply (Hg x); [rewrite Hm; discriminate|exact Hm'].
  - exact Hx.
Qed.

Lemma store_ok_mono : forall segs n m m' a,
  mem_grows m m' ->
  store_ok segs m a n = true -> store_ok segs m' a n = true.
Proof.
  intros segs n; induction n as [|n IH]; intros m m' a Hg H; [reflexivity|].
  cbn [store_ok] in *.
  destruct (wview segs m a) as [b|] eqn:Hv; [|discriminate].
  destruct (wview segs m' a) as [b'|] eqn:Hv'.
  - apply (IH m m'); assumption.
  - exfalso. apply (wview_grows segs m m' a Hg); [rewrite Hv; discriminate|exact Hv'].
Qed.

(** *** The overlay operations grow it *)

Lemma wbytes_grows : forall bs m a, mem_grows m (wbytes m a bs).
Proof.
  induction bs as [|b rest IH]; intros m a x Hx; [exact Hx|].
  cbn [wbytes]. apply IH.
  destruct (bv_eqb x a); [discriminate|exact Hx].
Qed.

Lemma apply_zeros_grows : forall zs m, mem_grows m (apply_zeros m zs).
Proof.
  intros zs m x Hx. unfold apply_zeros.
  destruct zs as [|z zs']; [exact Hx|].
  destruct (zeros_cover (z :: zs') x); [discriminate|exact Hx].
Qed.

Lemma zmem_grows : forall m b l, mem_grows m (zmem m b l).
Proof.
  intros m b l x Hx. unfold zmem.
  destruct (Z.leb _ _ && Z.ltb _ _)%bool; [discriminate|exact Hx].
Qed.

Lemma write_to_mem_grows : forall bs m a, mem_grows m (write_to_mem m a bs).
Proof.
  induction bs as [|b rest IH]; intros m a x Hx; [exact Hx|].
  cbn [write_to_mem]. apply IH.
  destruct (bv_eqb x a); [discriminate|exact Hx].
Qed.

Lemma apply_writes_grows : forall ws m, mem_grows m (apply_writes m ws).
Proof.
  induction ws as [|w ws' IH]; intros m x Hx.
  - exact Hx.
  - destruct w as [a bs]. cbn [apply_writes].
    apply IH. apply write_to_mem_grows. exact Hx.
Qed.

(** ** Ranges

    The workhorse: a range every byte of which the overlay already
    defines.  Stated over [wview] so the segment fallback counts too
    (a store into .data needs no overlay entry). *)
Lemma store_ok_of_all : forall segs n m a,
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  (forall x : word,
      bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat n ->
      wview segs m x <> None) ->
  store_ok segs m a n = true.
Proof.
  intros segs n; induction n as [|n IH]; intros m a Hnw Hall; [reflexivity|].
  cbn [store_ok].
  destruct (wview segs m a) as [b|] eqn:Hv.
  2: { exfalso. refine (Hall a _ Hv). rewrite Nat2Z.inj_succ. lia. }
  (* The successor address is only ever needed when bytes remain: on the
     LAST byte [a + 1] may wrap (a one-byte store at the top of the
     address space is legal), and the recursion stops before using it. *)
  destruct n as [|n']; [reflexivity|].
  rewrite Nat2Z.inj_succ in Hnw.
  assert (Hu1 : bv_unsigned (a + 1) = bv_unsigned a + 1)
    by (apply u_add1; rewrite Nat2Z.inj_succ in Hnw; lia).
  apply IH.
  - rewrite Hu1. lia.
  - intros x Hx. rewrite Hu1 in Hx. apply Hall.
    rewrite Nat2Z.inj_succ. lia.
Qed.

(** ** The stack window

    [PropExec.wrap_mem] is the proof-side mirror of the initial
    overlay: Linux's entry block from [sp] up to the stack VMA's end
    [StackLayout.ed_top], then [Some 0] everywhere in
    [[Run.stack_window_lo], sp), what the RLIMIT_STACK window and the
    guard gap above the mmap base leave below [sp].  A store wholly
    inside that window is therefore always in bounds -- which is the
    point of the window, and the reason [store_ok] does not need [sp]
    threaded into [step]. *)
Lemma wrap_mem_window_defined :
  forall inp mbase ph entry sp (x : word) draw,
  stack_window_lo (in_kernel inp) mbase draw <= bv_unsigned x ->
  bv_unsigned x < bv_unsigned sp ->
  wrap_mem inp mbase ph entry sp draw x <> None.
Proof.
  intros inp mbase ph entry sp x draw Hlo Hhi. unfold wrap_mem.
  destruct (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw) x)
    as [b|]; [discriminate|].
  rewrite (proj2 (Z.leb_le _ _) Hlo), (proj2 (Z.ltb_lt _ _) Hhi).
  cbn. discriminate.
Qed.

Lemma store_ok_wrap_window :
  forall segs inp mbase ph entry sp a n draw,
  stack_window_lo (in_kernel inp) mbase draw <= bv_unsigned a ->
  bv_unsigned a + Z.of_nat n <= bv_unsigned sp ->
  store_ok segs (wrap_mem inp mbase ph entry sp draw) a n = true.
Proof.
  intros segs inp mbase ph entry sp a n draw Hlo Hhi.
  assert (Hsp : bv_unsigned sp < 2 ^ 64) by apply bv_unsigned_in_range.
  apply store_ok_of_all; [lia|].
  intros x Hx. unfold wview.
  destruct (wrap_mem inp mbase ph entry sp draw x) as [b|] eqn:Hw;
    [discriminate|].
  exfalso. revert Hw. apply wrap_mem_window_defined; lia.
Qed.

(** How low the window reaches for ANY admissible launch, counted from
    [sp].  Linux counts RLIMIT_STACK from the stack VMA's end
    [StackLayout.ed_top] (mm/vma.c, [expand_downwards], Linux v6.18.46), so what
    is left below [sp] is the 8 MiB less
    the block between [sp] and that end.  [stack_window_reach] is an
    upper bound on that block plus the head room the other floor -- the
    guard gap above the mmap base -- costs; [stack_window_lo_valid]
    proves both floors stay under [sp - stack_window_depth]. *)
Definition stack_window_reach : Z := 2244095.

(** What is left of the 8 MiB below [sp] for every admissible launch:
    [stack_max_size - stack_window_reach] = 6144513 bytes. *)
Definition stack_window_depth : Z := stack_max_size - stack_window_reach.

(** [mmap_base] page-aligns what it returns, and every number it
    subtracts from [STACK_TOP] is already a multiple of the page size,
    so [PAGE_ALIGN] is the identity there and the base is EXACTLY
    [STACK_TOP - gap - rnd].  The lossy "within a page" bound is not
    enough: the whole margin the guard-gap floor leaves is smaller than
    a page in the un-randomized mode. *)
Lemma page_round_up_Z_aligned : forall n,
  (n mod page_size = 0)%Z -> page_round_up_Z n = n.
Proof.
  intros n Hn. unfold page_round_up_Z, page_size in *.
  apply Z.mod_divide in Hn; [|lia]. destruct Hn as [k Hk]. subst n.
  replace (k * 4096 + 4096 - 1)%Z with (k * 4096 + 4095)%Z by lia.
  rewrite Z.div_add_l by lia.
  replace (4095 / 4096)%Z with 0%Z by reflexivity. lia.
Qed.

(** [mmap_base]'s gap under Sv48: the MAX_GAP clamp is dead, because
    linux-process-semantics' SCOPE.md caps [stack_guard_gap] at 0x4aba6a2ab000
    bytes ([State.stack_guard_gap_bytes_bounds]) and [STACK_TOP / 6 * 5] is
    117281240296105.  What is left is the kernel's own
    [gap = RLIMIT_STACK + stack_guard_gap (+ STACK_RND_MASK << PAGE_SHIFT)],
    floored at MIN_GAP (mm/util.c, [mmap_base], Linux v6.18.46). *)
Lemma mmap_gap_sv48 : forall kb,
  mmap_gap Sv48 kb
  = (let g := (stack_max_size + (stack_guard_gap_bytes kb
                 + if kb_aslr kb then stack_rnd_max else 0))%Z in
     if (g <? mmap_min_gap)%Z then mmap_min_gap else g).
Proof.
  intros kb. pose proof (stack_guard_gap_bytes_bounds kb) as Hgg.
  unfold mmap_gap. cbv zeta.
  rewrite Z.mod_small
    by (unfold two_pow_64, stack_max_size, stack_rnd_max;
        destruct (kb_aslr kb); lia).
  assert (Hmax : mmap_max_gap Sv48 = 117281240296105%Z)
    by (vm_compute; reflexivity).
  rewrite !Hmax.
  unfold mmap_min_gap in *. rewrite !Z.gtb_ltb.
  (* the kernel's own overflow guard [gap + pad > gap] first: [pad] is
     never negative, so it decides the branch and the remaining tests
     are between a closed form and literals *)
  destruct (kb_aslr kb); cbv beta iota delta [andb];
  [ destruct (stack_max_size
              <? stack_max_size + (stack_guard_gap_bytes kb + stack_rnd_max))%Z
      eqn:Ein
  | destruct (stack_max_size
              <? stack_max_size + (stack_guard_gap_bytes kb + 0))%Z
      eqn:Ein ];
  try apply Z.ltb_lt in Ein; try apply Z.ltb_ge in Ein;
  cbv beta iota delta [andb];
  repeat (match goal with
          | |- context [(?x <? ?y)%Z] =>
              let E := fresh "E" in destruct (x <? y)%Z eqn:E;
              [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]
          end;
          cbv beta iota delta [andb]);
  unfold stack_max_size, stack_rnd_max in *; lia.
Qed.

Lemma mmap_gap_sv48_mod : forall kb,
  (mmap_gap Sv48 kb mod page_size = 0)%Z.
Proof.
  intros kb.
  assert (H4096 : forall x : Z, ((4096 * x) mod 4096 = 0)%Z)
    by (intro x; rewrite Z.mul_comm; apply Z_mod_mult).
  rewrite mmap_gap_sv48. cbv zeta.
  unfold stack_guard_gap_bytes, mmap_min_gap, stack_max_size,
    stack_rnd_max, page_size.
  destruct (_ <? _)%Z;
    [ replace (128 * 1024 * 1024)%Z with (4096 * 32768)%Z by reflexivity;
      apply H4096 |].
  destruct (kb_aslr kb);
    [ replace (8 * 1024 * 1024
               + (4096 * stack_guard_gap_pages kb + 1073737728))%Z
        with (4096 * (264191 + stack_guard_gap_pages kb))%Z by lia
    | replace (8 * 1024 * 1024 + (4096 * stack_guard_gap_pages kb + 0))%Z
        with (4096 * (2048 + stack_guard_gap_pages kb))%Z by lia ];
    apply H4096.
Qed.

(** The other floor of the window: the guard gap above the mmap base.
    [mmap_base] (mm/util.c, Linux v6.18.46) puts
    the base at [STACK_TOP - gap - rnd] with [gap] at least
    [RLIMIT_STACK + stack_guard_gap] -- and, under PF_RANDOMIZE, at
    least [STACK_RND_MASK << PAGE_SHIFT] more -- so the base PLUS its
    guard gap is at least that much below STACK_TOP.  The MAX_GAP clamp
    cannot fire under Sv48: linux-process-semantics' SCOPE.md caps
    [stack_guard_gap] at 0x4aba6a2ab000 bytes
    ([State.stack_guard_gap_bytes_bounds]), well under [STACK_TOP / 6 * 5]. *)
Lemma launch_base_gap_le : forall kb mbase,
  valid_launch_base Sv48 kb mbase ->
  (bv_unsigned mbase + stack_guard_gap_bytes kb
   <= va_stack_top Sv48
      - (if kb_aslr kb then 0x407ff000 else 8 * 1024 * 1024))%Z.
Proof.
  intros kb mbase (r & Hr & _ & _ & Heq).
  pose proof (stack_guard_gap_bytes_bounds kb) as Hgg.
  rewrite Heq. unfold mmap_base_of.
  assert (Hdiv : (page_size
                  | va_stack_top Sv48 - mmap_gap Sv48 kb - page_size * r)%Z).
  { apply Z.divide_sub_r; [apply Z.divide_sub_r|].
    - exists 34359738368%Z. vm_compute. reflexivity.
    - apply Z.mod_divide; [unfold page_size; lia|]. apply mmap_gap_sv48_mod.
    - exists r. unfold page_size. lia. }
  rewrite page_round_up_Z_aligned
    by (apply Z.mod_divide; [unfold page_size; lia | exact Hdiv]).
  rewrite mmap_gap_sv48. cbv zeta.
  unfold mmap_min_gap, va_stack_top, sp_window_hi, stack_max_size,
    stack_rnd_max, page_size in *.
  destruct (kb_aslr kb); cbv beta iota;
  repeat (match goal with
          | |- context [(?x <? ?y)%Z] =>
              let E := fresh "E" in destruct (x <? y)%Z eqn:E;
              [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]
          end;
          cbv beta iota);
  lia.
Qed.

(** Both floors are below [sp - stack_window_depth] for every launch
    the fifth conjunct of [Run.valid_entry_va] admits.  With
    randomization the base and its gap are at most
    [STACK_TOP - 0x407ff000] while [ed_top] is at least
    [STACK_TOP - 2^30]; without it they are at most
    [STACK_TOP - 8 MiB] while [ed_top] is at least
    [STACK_TOP - 4096].  [launch_top_minus_sp] turns the [ed_top]
    bound into one on [sp]. *)
Lemma stack_window_lo_valid : forall inp (sp brk0 mbase : word) draw,
  valid_launch inp ->
  entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp ->
  stack_window_lo (in_kernel inp) mbase draw
  <= bv_unsigned sp + stack_window_reach - stack_max_size.
Proof.
  intros inp sp brk0 mbase draw Hlaunch (Htop & Hsp & Hbase).
  pose proof (launch_top_minus_sp inp (ed_top draw) sp Hlaunch Hsp) as Hd.
  pose proof (launch_base_gap_le (in_kernel inp) mbase Hbase) as Hg.
  destruct Htop as (_ & Hhi & Hlo).
  unfold stack_window_lo, stack_window_reach, stack_max_size,
    va_stack_top, sp_window_hi, stack_rnd_max, page_size in *.
  destruct (kb_aslr (in_kernel inp)); cbv beta iota in Hg, Hlo;
    apply Z.max_lub; lia.
Qed.

(** The window in the form a [lia] closes: an address [a] with
    [sp + stack_window_reach - stack_max_size <= a] is in it for every
    admissible launch. *)
Lemma store_ok_wrap_window_valid :
  forall segs inp mbase ph entry (sp brk0 : word) a n draw,
  valid_launch inp ->
  entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp ->
  bv_unsigned sp + stack_window_reach - stack_max_size <= bv_unsigned a ->
  bv_unsigned a + Z.of_nat n <= bv_unsigned sp ->
  store_ok segs (wrap_mem inp mbase ph entry sp draw) a n = true.
Proof.
  intros segs inp mbase ph entry sp brk0 a n draw Hvl Hlau Hlo Hhi.
  apply store_ok_wrap_window; [|exact Hhi].
  pose proof (stack_window_lo_valid inp sp brk0 mbase draw Hvl Hlau). lia.
Qed.

(** ** Grants

    A store into a range brk or mmap already zero-filled.  [apply_zeros]
    maps every covered address, so the side condition is exactly
    [zeros_cover] on each byte -- and the caller usually has the grant
    bounds in hand already. *)
Lemma store_ok_zeros_hit : forall segs m zs a n,
  zs <> [] ->
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  (forall x : word,
      bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat n ->
      zeros_cover zs x = true) ->
  store_ok segs (apply_zeros m zs) a n = true.
Proof.
  intros segs m zs a n Hne Hnw Hcov.
  apply store_ok_of_all; [exact Hnw|].
  intros x Hx. unfold wview, apply_zeros.
  destruct zs as [|z zs']; [contradiction|].
  rewrite (Hcov x Hx). discriminate.
Qed.

(** [AllocSim.zmem] is the single-grant spelling of [apply_zeros] the
    brk/mmap examples carry, and the one their store sites actually
    face.  Same fact, without the [zeros_cover] bookkeeping. *)
Lemma store_ok_zmem : forall segs m (b l a : word) (n : nat),
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  bv_unsigned b <= bv_unsigned a ->
  bv_unsigned a + Z.of_nat n <= bv_unsigned b + bv_unsigned l ->
  store_ok segs (zmem m b l) a n = true.
Proof.
  intros segs m b l a n Hnw Hlo Hhi.
  apply store_ok_of_all; [exact Hnw|].
  intros x Hx. unfold wview, zmem.
  rewrite (proj2 (Z.leb_le _ _)) by lia.
  rewrite (proj2 (Z.ltb_lt _ _)) by lia.
  cbn. discriminate.
Qed.

(** The copy-loop lemmas take the memory they write into ABSTRACTLY (a
    read hypothesis), so they cannot appeal to
    [store_ok_zmem] themselves.  [store_grant_ok segs m b l] is the hypothesis
    they carry instead: the whole grant is writable in [m].  One
    hypothesis at the top covers every iteration, since the loop's own
    stores are peeled off ([store_ok_peel]) before it is applied — or
    lifted through with [store_grant_mono] where that is more
    convenient. *)
Definition store_grant_ok (segs : list Segment) (m : word -> option byte)
                    (b l : word) : Prop :=
  forall (a : word) (n : nat),
    bv_unsigned b <= bv_unsigned a ->
    bv_unsigned a + Z.of_nat n <= bv_unsigned b + bv_unsigned l ->
    store_ok segs m a n = true.

Lemma store_grant_zmem : forall segs m b l,
  bv_unsigned b + bv_unsigned l <= 2 ^ 64 ->
  store_grant_ok segs (zmem m b l) b l.
Proof.
  intros segs m b l Hnw a n Hlo Hhi. apply store_ok_zmem; lia.
Qed.

Lemma store_grant_mono : forall segs m m' b l,
  mem_grows m m' -> store_grant_ok segs m b l -> store_grant_ok segs m' b l.
Proof.
  intros segs m m' b l Hg H a n Hlo Hhi.
  eapply store_ok_mono; [exact Hg|]. apply H; assumption.
Qed.

(** ** Writable segments

    A store into .data/.bss needs no overlay entry at all: [wview]
    falls through to the segment.  Stated per byte so the caller can
    reuse whatever segment-bound facts it already [vm_compute]d. *)
Lemma store_ok_seg_writable : forall segs m a n,
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  (forall x : word,
      bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat n ->
      exists seg,
        find_segment segs (bv_unsigned x) 1 = Some seg /\
        seg_writable seg = true /\
        segment_byte_at (seg_bytes seg)
                    (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg))) <> None) ->
  store_ok segs m a n = true.
Proof.
  intros segs m a n Hnw Hall.
  apply store_ok_of_all; [exact Hnw|].
  intros x Hx. unfold wview.
  destruct (m x) as [b|]; [discriminate|].
  destruct (Hall x Hx) as [seg [Hfind [Hw Hb]]].
  rewrite Hfind, Hw. exact Hb.
Qed.

(** *** …decided once per image, for a whole window

    [store_ok_seg_writable] is stated per byte, which is awkward for a
    SYMBOLIC target such as [buf + i]: [find_segment] cannot be
    computed on an open address.  [StreamSim.wseg_ok] decides exactly
    the same per-byte condition on a CONCRETE range, so an image proves
    its writable window good once by [vm_compute] and every store site
    inside it becomes two [lia]s.  Nothing here mentions the overlay:
    the segment fallback is what carries the window, so the fact holds
    for every memory the proof ever reaches. *)
Lemma store_ok_wseg : forall segs m a n,
  wseg_ok segs a n = true -> store_ok segs m a n = true.
Proof.
  intros segs m a n; revert a m; induction n as [|n IH]; intros a m H; [reflexivity|].
  cbn [wseg_ok] in H.
  destruct (find_segment segs (bv_unsigned a) 1) as [seg|] eqn:Hseg; [|discriminate].
  apply andb_true_iff in H as [H Hrec].
  apply andb_true_iff in H as [Hwr Hbyte].
  destruct (segment_byte_at (seg_bytes seg)
              (Z.to_N (bv_unsigned a - Z.of_N (seg_base seg)))) as [b|] eqn:Hb;
    [|discriminate].
  cbn [store_ok]. unfold wview at 1.
  destruct (m a) as [b0|]; [apply IH, Hrec|].
  rewrite Hseg, Hwr, Hb. apply IH, Hrec.
Qed.

(** The converse of [store_ok_of_all]: a good range is good byte by
    byte.  Only used to cut a window down to one of its sub-ranges
    ([store_ok_sub]), which is what a store site actually needs. *)
Lemma store_ok_all : forall segs m n a,
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  store_ok segs m a n = true ->
  forall x : word,
    bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat n ->
    wview segs m x <> None.
Proof.
  intros segs m n; induction n as [|n IH]; intros a Hnw H x Hx;
    [cbn in Hx; lia|].
  cbn [store_ok] in H.
  destruct (wview segs m a) as [b|] eqn:Hv; [|discriminate].
  rewrite Nat2Z.inj_succ in Hnw, Hx.
  destruct (Z.eq_dec (bv_unsigned x) (bv_unsigned a)) as [Heq|Hne].
  { assert (x = a) by (apply bv_eq; exact Heq). subst x.
    rewrite Hv. discriminate. }
  (* [x] is past [a], so at least one byte remains and [a + 1] cannot
     wrap — the only address at which it could is the last one. *)
  assert (Hn : (1 <= Z.of_nat n)%Z) by lia.
  assert (Hu1 : bv_unsigned (a + 1) = bv_unsigned a + 1) by (apply u_add1; lia).
  (* [exact H] is what picks the successor address for the IH; the two
     arithmetic goals are then closed against [Hu1]. *)
  eapply IH; [ | exact H | ]; lia.
Qed.

Lemma store_ok_sub : forall segs m (lo a : word) (N n : nat),
  bv_unsigned lo + Z.of_nat N <= 2 ^ 64 ->
  store_ok segs m lo N = true ->
  bv_unsigned lo <= bv_unsigned a ->
  bv_unsigned a + Z.of_nat n <= bv_unsigned lo + Z.of_nat N ->
  store_ok segs m a n = true.
Proof.
  intros segs m lo a N n Hnw Hok Hl Hh.
  apply store_ok_of_all; [lia|].
  intros x Hx. apply (store_ok_all segs m N lo Hnw Hok). lia.
Qed.

(** The per-image workhorse.  [base]/[hi] are the window's bounds as [Z]
    NUMERALS, tied to the [word] base and the [nat] length by two
    conversions: [lia] is no good at [Z.of_nat] of a large decimal
    literal (it stays an [of_num_uint] atom), and every call site would
    otherwise have to work around that.  So the shape is: two
    [vm_compute]s for the numerals, the [vm_compute]d window fact, and
    the caller's two [Z] bounds. *)
Lemma store_ok_window : forall segs m (lo a : word) (N n : nat) (base hi : Z),
  bv_unsigned lo = base ->
  base + Z.of_nat N = hi ->
  hi <= 2 ^ 64 ->
  wseg_ok segs lo N = true ->
  base <= bv_unsigned a ->
  bv_unsigned a + Z.of_nat n <= hi ->
  store_ok segs m a n = true.
Proof.
  intros segs m lo a N n base hi Hbase Htop Hnw Hw Hl Hh.
  eapply store_ok_sub; [ | apply store_ok_wseg, Hw | | ]; lia.
Qed.

(* ######################################################################### *)
(* The KERNEL side of the same view: a read(2) buffer                        *)
(* ######################################################################### *)

(** ** [store_ok] discharges a read BUFFER's writability too

    [read(2)] into a buffer raises the obligation

      read_bytes_map (ms_writable_byte segs ms) buf cnt = Some w

    ("the kernel may copy [cnt] bytes to [buf]", the copy_to_user /
    EFAULT gate).  [StreamSim.wseg_ok], a decidable predicate over the
    STATIC segment image, settles a buffer in .data/.bss by [vm_compute]
    but says nothing at all about a buffer in memory the process obtained
    from [mmap] or [brk], where the segment image has no bytes and the
    whole grant lives in the overlay.  That is the obligation [Hread] of
    linux-process-semantics' [DrainAlg] for every arena-based drain loop.

    No new theory is needed, because it is the SAME view: [store_ok] is
    "every byte of this range is defined in [wview]" and
    [read_bytes_map] over [ms_writable_byte] is "every byte of this
    range is defined in [wview]", and both recurse on [a + 1] in
    lockstep.  So the bridge below is an eight-line induction, and it
    hands the buffer obligation the ENTIRE store-side toolbox above:
    [store_ok_zmem] / [store_grant_ok] for a grant, [store_ok_window]
    for .data/.bss, [store_ok_wrap_window] for the stack, and
    [store_ok_mono] / [store_ok_peel] to lift any of them through the
    stores the loop has already performed.  In particular a per-binary
    proof discharges a read buffer with the very tactic it already uses
    for stores, [solve_store_ok].

    Note what is NOT required: no no-wrap side condition.  [store_ok]
    stops before dereferencing the successor of its last byte, exactly
    as [read_bytes_aux] does, so a one-byte buffer at the top of the
    address space is fine on both sides. *)
Lemma store_ok_read_aux : forall segs m n (a : word),
  store_ok segs m a n = true ->
  exists w, read_bytes_aux (wview segs m) a n = Some w.
Proof.
  intros segs m n; induction n as [|n IH]; intros a H.
  - exists []. reflexivity.
  - cbn [store_ok] in H. cbn [read_bytes_aux].
    destruct (wview segs m a) as [b|] eqn:Hv; [|discriminate].
    destruct (IH (a + 1)%bv H) as [w Hw]. rewrite Hw. exists (b :: w). reflexivity.
Qed.

Lemma store_ok_wbuf : forall segs ms (buf cnt : word),
  store_ok segs (ms_mem ms) buf (word_to_nat cnt) = true ->
  exists w, read_bytes_map (ms_writable_byte segs ms) buf cnt = Some w.
Proof.
  intros segs ms buf cnt H.
  rewrite read_bytes_map_eq. unfold ms_writable_byte.
  apply store_ok_read_aux. exact H.
Qed.

(** The [word_to_nat]/[bv_unsigned] conversion the two sides differ by:
    the buffer LENGTH arrives as a [word] (it is a register), and every
    bound a caller has about it is in [Z]. *)
Lemma of_nat_word_to_nat : forall w : word,
  Z.of_nat (word_to_nat w) = bv_unsigned w.
Proof.
  intro w. unfold word_to_nat. pose proof (u64_range w). lia.
Qed.

(** ** The grant case

    A buffer inside an [mmap]/[brk] grant, stated against the
    [store_grant_ok] invariant a loop already carries: the whole grant
    is writable, so every sub-range of it is, so every read INTO it is
    admissible.  The two premises are pure [Z] arithmetic — [lia]-level
    effort at the call site, which is the point. *)
Lemma store_grant_wbuf : forall segs ms (b l buf cnt : word),
  store_grant_ok segs (ms_mem ms) b l ->
  bv_unsigned b <= bv_unsigned buf ->
  bv_unsigned buf + bv_unsigned cnt <= bv_unsigned b + bv_unsigned l ->
  exists w, read_bytes_map (ms_writable_byte segs ms) buf cnt = Some w.
Proof.
  intros segs ms b l buf cnt Hg Hlo Hhi.
  apply store_ok_wbuf, Hg; rewrite ?of_nat_word_to_nat; lia.
Qed.

(** A grant straight out of the [mmap]/[brk] step, before any store has
    been layered on: [zmem m b l] is the model's zero-filled overlay
    ([Run.apply_zeros] at one range, [MmapSim.zfill]).  With
    [store_ok_mono]/[store_grant_mono] this is what a loop invariant's
    [store_grant_ok] conjunct is INITIALIZED from. *)
Lemma zmem_wbuf : forall segs ms m (b l buf cnt : word),
  mem_grows (zmem m b l) (ms_mem ms) ->
  bv_unsigned b + bv_unsigned l <= 2 ^ 64 ->
  bv_unsigned b <= bv_unsigned buf ->
  bv_unsigned buf + bv_unsigned cnt <= bv_unsigned b + bv_unsigned l ->
  exists w, read_bytes_map (ms_writable_byte segs ms) buf cnt = Some w.
Proof.
  intros segs ms m b l buf cnt Hgr Hnw Hlo Hhi.
  eapply store_grant_wbuf; [ | exact Hlo | exact Hhi ].
  eapply store_grant_mono; [exact Hgr|]. apply store_grant_zmem. exact Hnw.
Qed.

(** Worked example / regression, in exactly the shape that the hypothesis
    [Hread] of linux-process-semantics' [DrainAlg] asks for: a drain loop that
    has already written into its arena still has a writable read buffer there,
    because the stores only GREW the overlay.  Two peels and three [lia]-level
    facts, and — the point — no [vm_compute] anywhere, which is what
    [StreamSim.wseg_ok] could only offer over a static segment. *)
Example drain_buffer_in_grant : forall segs ms m (b l buf cnt : word) a bs,
  ms_mem ms = wbytes (zmem m b l) a bs ->
  bv_unsigned b + bv_unsigned l <= 2 ^ 64 ->
  bv_unsigned b <= bv_unsigned buf ->
  bv_unsigned buf + bv_unsigned cnt <= bv_unsigned b + bv_unsigned l ->
  exists w, read_bytes_map (ms_writable_byte segs ms) buf cnt = Some w.
Proof.
  intros segs ms m b l buf cnt a bs Hm Hnw Hlo Hhi.
  eapply zmem_wbuf;
    [ rewrite Hm; apply wbytes_grows | exact Hnw | exact Hlo | exact Hhi ].
Qed.

(** ** Dispatch

    The tactic every store site calls.  It peels the overlay
    chain back to something with a known shape and closes the bound
    there; [lia] finishes the address arithmetic. *)
Ltac store_ok_peel :=
  repeat first
    [ eapply store_ok_mono; [apply wbytes_grows|]
    | eapply store_ok_mono; [apply write_to_mem_grows|]
    | eapply store_ok_mono; [apply apply_zeros_grows|]
    | eapply store_ok_mono; [apply apply_writes_grows|] ].

(* [stack_max_size] and [stack_window_reach] have to be unfolded: they
   are atoms to [lia].  A stack store needs the launch's
   [Run.valid_launch] and [Run.entry_launch_ok_va] in context, which
   together place the window's floor below [sp - stack_window_depth]
   ([store_ok_wrap_window_valid]). *)
Ltac store_ok_base :=
  first
    [ eapply store_ok_wrap_window_valid;
      [ eassumption | eassumption
      | unfold stack_window_reach, stack_max_size; u_norm; lia
      | u_norm; lia ]
    | eapply store_ok_zeros_hit;
      [ discriminate | u_norm; lia | intros; u_norm; lia ]
    | apply store_ok_zmem; u_norm; lia ].

(* [zmem] is NOT part of [store_ok_peel]: a store into the grant is
   discharged AT the [zmem] layer ([store_ok_zmem], in [store_ok_base]),
   so peeling past it would lose the only fact that closes it.  A store
   that is NOT in the grant — a stack slot, with a grant sitting on top
   of the memory — falls through to the second branch, which strips the
   [zmem] and keeps going. *)
Ltac solve_store_ok :=
  store_ok_peel;
  first [ store_ok_base
        | eapply store_ok_mono; [apply zmem_grows|];
          store_ok_peel; store_ok_base ].

(** Loop invariants quantify their memory EXISTENTIALLY ("some [mem]
    agreeing with [fmem] outside the scratch window"), so a stack store
    inside such a loop has no [wrap_mem] to peel back to.  The
    invariant carries [mem_grows wmem mem] instead — the overlay only
    ever grows — and the bound is lifted through it. *)
(* The [mem_grows] fact is usually bundled into the example's memory
   invariant ([bg_ok mem], [mem_ok mem], ...), so the dispatcher cannot
   name it.  Each example registers its own projection here instead. *)
Create HintDb store_ok_db.
End StoreOk.

Module WsegFast.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import Stdlib.Strings.PrimString Stdlib.Numbers.Cyclic.Int63.PrimInt63.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StreamSim.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.


Definition hexbyte_ok (s : PrimString.string) (i : N) : bool :=
  match hex_byte_at s i with Some _ => true | None => false end.

Fixpoint hexbytes_ok (s : PrimString.string) (off : N) (n : nat) : bool :=
  match n with
  | O => true
  | S n' => (hexbyte_ok s off && hexbytes_ok s (off + 1)%N n')%bool
  end.

Fixpoint chunks_ok (chunks : list PrimString.string) (off : N) (n : nat) : bool :=
  match chunks with
  | [] => false
  | c :: rest =>
      let cb := Z.to_N (Uint63.to_Z (PrimString.length c) / 2) in
      if (off + N.of_nat n <=? cb)%N then hexbytes_ok c off n
      else if (cb <=? off)%N then chunks_ok rest (off - cb)%N n
      else false
  end.

Fixpoint find_segment_range (segs : list Segment) (lo hi : Z) : option Segment :=
  match segs with
  | [] => None
  | seg :: rest =>
      let base := Z.of_N (seg_base seg) in
      let top  := (base + Z.of_N (seg_size seg))%Z in
      if (Z.leb base lo && Z.leb hi top)%bool then Some seg
      else if (Z.leb hi base || Z.leb top lo)%bool then find_segment_range rest lo hi
      else None
  end.

Definition wseg_fast (segs : list Segment) (a : word) (n : nat) : bool :=
  let lo := bv_unsigned a in
  let hi := (lo + Z.of_nat n)%Z in
  (Z.leb hi (2 ^ 64)
   && match find_segment_range segs lo hi with
      | Some seg =>
          seg_writable seg
          && chunks_ok (seg_bytes seg) (Z.to_N (lo - Z.of_N (seg_base seg))) n
      | None => false
      end)%bool.


Lemma hexbyte_ok_sound : forall s i, hexbyte_ok s i = true -> hex_byte_at s i <> None.
Proof.
  intros s i H. unfold hexbyte_ok in H. destruct (hex_byte_at s i); [discriminate|discriminate H].
Qed.

Lemma hexbytes_ok_sound : forall s n off k,
  hexbytes_ok s off n = true -> (k < n)%nat -> hex_byte_at s (off + N.of_nat k)%N <> None.
Proof.
  intros s n; induction n as [|n IH]; intros off k H Hk; [lia|].
  cbn [hexbytes_ok] in H. apply andb_true_iff in H as [H0 Hr].
  destruct k as [|k].
  - rewrite N.add_0_r. apply hexbyte_ok_sound, H0.
  - replace (off + N.of_nat (S k))%N with (off + 1 + N.of_nat k)%N by lia.
    apply IH; [exact Hr | lia].
Qed.

Lemma chunks_ok_sound : forall chunks off n k,
  chunks_ok chunks off n = true -> (k < n)%nat ->
  segment_byte_at chunks (off + N.of_nat k)%N <> None.
Proof.
  induction chunks as [|c rest IH]; intros off n k H Hk; [discriminate|].
  cbn [chunks_ok] in H. cbn [segment_byte_at].
  set (cb := Z.to_N (Uint63.to_Z (PrimString.length c) / 2)) in *.
  destruct (off + N.of_nat n <=? cb)%N eqn:E1.
  - apply N.leb_le in E1.
    replace (off + N.of_nat k <? cb)%N with true by (symmetry; apply N.ltb_lt; lia).
    apply hexbytes_ok_sound with (n := n); assumption.
  - destruct (cb <=? off)%N eqn:E2; [|discriminate].
    apply N.leb_le in E2. apply N.leb_gt in E1.
    replace (off + N.of_nat k <? cb)%N with false by (symmetry; apply N.ltb_ge; lia).
    replace (off + N.of_nat k - cb)%N with (off - cb + N.of_nat k)%N by lia.
    apply IH with (n := n); assumption.
Qed.

Lemma find_segment_range_sound : forall segs lo hi seg x,
  find_segment_range segs lo hi = Some seg ->
  (lo <= x)%Z -> (x + 1 <= hi)%Z ->
  find_segment segs x 1 = Some seg
  /\ (Z.of_N (seg_base seg) <= lo)%Z /\ (hi <= Z.of_N (seg_base seg) + Z.of_N (seg_size seg))%Z.
Proof.
  induction segs as [|s rest IH]; intros lo hi seg x H Hlo Hhi; [discriminate|].
  cbn [find_segment_range] in H. cbn [find_segment].
  destruct (Z.leb (Z.of_N (seg_base s)) lo && Z.leb hi (Z.of_N (seg_base s) + Z.of_N (seg_size s)))%bool eqn:E1.
  - injection H as <-. apply andb_true_iff in E1 as [Ea Eb].
    apply Z.leb_le in Ea. apply Z.leb_le in Eb.
    replace (Z.of_N (seg_base s) <=? x)%Z with true by (symmetry; apply Z.leb_le; lia).
    replace (x + 1 <=? Z.of_N (seg_base s) + Z.of_N (seg_size s))%Z with true
      by (symmetry; apply Z.leb_le; lia).
    cbn [andb]. repeat split; lia.
  - destruct (Z.leb hi (Z.of_N (seg_base s)) || Z.leb (Z.of_N (seg_base s) + Z.of_N (seg_size s)) lo)%bool eqn:E2;
      [|discriminate].
    assert (Hdis : (hi <= Z.of_N (seg_base s) \/ Z.of_N (seg_base s) + Z.of_N (seg_size s) <= lo)%Z).
    { apply orb_true_iff in E2 as [E|E]; apply Z.leb_le in E; lia. }
    replace (Z.leb (Z.of_N (seg_base s)) x && Z.leb (x + 1) (Z.of_N (seg_base s) + Z.of_N (seg_size s)))%bool
      with false.
    + apply IH; assumption.
    + symmetry. apply andb_false_iff.
      destruct Hdis as [Hd|Hd]; [left|right]; apply Z.leb_gt; lia.
Qed.

Lemma wseg_fast_sound_aux : forall segs seg (lo : Z) (n : nat) (chunks_good :
    forall k, (k < n)%nat ->
      segment_byte_at (seg_bytes seg) (Z.to_N (lo - Z.of_N (seg_base seg)) + N.of_nat k)%N <> None),
  (lo + Z.of_nat n <= 2 ^ 64)%Z ->
  seg_writable seg = true ->
  (forall x, (lo <= x)%Z -> (x + 1 <= lo + Z.of_nat n)%Z ->
     find_segment segs x 1 = Some seg /\ (Z.of_N (seg_base seg) <= lo)%Z /\
     (lo + Z.of_nat n <= Z.of_N (seg_base seg) + Z.of_N (seg_size seg))%Z) ->
  forall m (a : word) k, bv_unsigned a = (lo + Z.of_nat k)%Z -> (k + m <= n)%nat ->
  wseg_ok segs a m = true.
Proof.
  intros segs seg lo n Hbytes Hnw Hw Hfind m.
  induction m as [|m IH]; intros a k Ha Hkm; [reflexivity|].
  cbn [wseg_ok].
  destruct (Hfind (bv_unsigned a)) as [Hf [Hb1 Hb2]]; [lia|lia|].
  rewrite Hf, Hw.
  replace (Z.to_N (bv_unsigned a - Z.of_N (seg_base seg)))
    with (Z.to_N (lo - Z.of_N (seg_base seg)) + N.of_nat k)%N by lia.
  destruct (segment_byte_at (seg_bytes seg) (Z.to_N (lo - Z.of_N (seg_base seg)) + N.of_nat k)%N)
    as [b|] eqn:Eb.
  - cbn [andb]. destruct m as [|m']; [reflexivity|].
    apply (IH (a + 1) (S k)); [|lia].
    rewrite u_add1; [lia|]. pose proof (u64_range a). lia.
  - exfalso. apply (Hbytes k); [lia|exact Eb].
Qed.

Theorem wseg_fast_sound : forall segs a n,
  wseg_fast segs a n = true -> wseg_ok segs a n = true.
Proof.
  intros segs a n H. unfold wseg_fast in H.
  apply andb_true_iff in H as [Hnw H]. apply Z.leb_le in Hnw.
  destruct (find_segment_range segs (bv_unsigned a) (bv_unsigned a + Z.of_nat n)) as [seg|] eqn:Hr;
    [|discriminate].
  apply andb_true_iff in H as [Hw Hc].
  apply (wseg_fast_sound_aux segs seg (bv_unsigned a) n) with (k := 0%nat).
  - intros k Hk. apply chunks_ok_sound with (n := n); assumption.
  - exact Hnw.
  - exact Hw.
  - intros x Hlo Hhi. eapply find_segment_range_sound; eassumption.
  - lia.
  - lia.
Qed.
End WsegFast.
