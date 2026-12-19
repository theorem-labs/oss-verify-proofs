(* Copyright (c) 2026 Theorem Labs, PBC *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-11: its module paths changed; from linux-process-semantics theories/Common/SymExec.v at 2afba80c0da4 *)
(** * Common.SymExec — a REFLECTIVE certified symbolic executor (prototype).

    EXPLORATION / PROTOTYPE.  This file is an alternative to the per-instruction
    tactic route of [PropExec]/[StepTac]: instead of one [eapply step_* ; ...]
    block per instruction, a straight line of instructions is discharged by a
    single application of one soundness theorem whose hypothesis is a
    [vm_compute]d equation over DEEP SYNTAX.

    The three pieces:

    - [expr] — a deep-embedded symbolic value language.  Its constructors mirror
      the ISA's own value primitives ([Sem.alu64], [Sem.alu32], [Sem.mul_div]),
      which is what makes the soundness proof one line per instruction: the
      generic step lemmas [PropExec.step_opimm_gen] & co. are already stated in
      exactly those terms.  Literals are plain [Z] (never [bv]) so that nothing
      [vm_compute] ever touches contains a bitvector — see the OOM trap below.
    - [sym_state] — a literal [Z] pc, a list of [expr] for the 32 registers,
      and a SYMBOLIC MEMORY: a store log over an opaque base memory.  Its
      DENOTATION [st_ok] into a real [machine_state] takes the log to a fold
      of [CatExec.wbytes] — the same layering the tactic route builds by hand.
    - [sym_exec] — a computable fixpoint that fetches, decodes and steps from
      the current symbolic pc, accumulating side conditions, and stops
      cleanly at anything it does not model.  [sym_exec_sound] turns a
      successful run into [CatSim.msteps].

    THE MEMORY MODEL, in one paragraph.  An address is kept in the normal
    form [saddr] = "symbolic base + literal offset", where a base is either
    the literal 0 ([SBLit] — globals, [.data], image constants) or an
    ambient symbolic value ([SBVar n] — the ASLR [sp], a heap pointer, an
    argv-derived pointer).  A load walks the log ([sm_lookup]): with the
    SAME base the offsets decide hit / free-skip / stuck by [Z] arithmetic
    that [vm_compute] settles; with DIFFERENT bases it emits an
    [SCDisjoint] obligation and carries on, so cross-base reasoning is
    first class rather than assumed away.  A load that falls through the
    whole log emits [SCReadBase], the hook for the per-image [rdn] facts a
    proof already has, and its result is a fresh [EVar].  A store emits
    [SCStoreOk] stated against the ORIGINAL memory — [mem_denot_grows] and
    [StoreOk.store_ok_mono] lift it through the chain — so a store site
    never peels an overlay.  [Common/Footprint] is where a binary states
    its layout once and discharges the [SCFlat]/[SCDisjoint] batch.

    TRAP AVOIDANCE.  Everything [sym_exec] computes over is closed: [Z]
    literals, register indices, and the (closed) memory image.  Symbolic
    quantities — the ASLR stack pointer, argc, input bytes — appear only as
    [EVar n], interpreted by a valuation [env : nat -> word] that
    [vm_compute] never sees.  In particular a [vm_compute]d
    [sym_exec segs fuel dirs ss0 []] contains no [bv] variable.

    WHAT IS *NOT* HERE.  Loads [lb] and [lh]
    and stores [sh]/[sw] (no value-precise step lemma exists for them);
    a log hit at anything other than an exact 8-byte slot (a narrow
    reload of a wider slot needs byte-extraction [expr]s); a data-
    dependent offset (a bump allocator advancing by a symbolic length);
    a read spanning several log entries (a buffer filled by a loop);
    [ecall] and compressed encodings.  In every one of those cases
    [sym_step] returns [None], which makes [sym_exec] stop at that
    instruction and hand the state back to the existing tactic layer.
    Nothing is admitted. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.plain_halts_any_exit Require Import CatExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require Import CatSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.plain_halts_any_exit Require Import SeqExec StoreOk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Footprint.
Import ListNotations.
Open Scope bv_scope.

Section WithFP1.
Context {fx : FPState}.

(* ######################################################################### *)
(* 1. The symbolic value language                                            *)
(* ######################################################################### *)

(** A symbolic 64-bit value.  [ELit z] denotes [Z_to_bv 64 z] (so the
    literal is an ordinary [Z] and folding is [Z] arithmetic — no [bv]
    ever enters a [vm_compute]d term).  [EVar n] denotes [E n] for the
    ambient valuation; this is how the quantified initial [sp], [argc]
    and any input-dependent value get in.

    The remaining four constructors are the ISA's own value primitives,
    so that [edenot] of a symbolic register is SYNTACTICALLY the value
    the generic [step_*_gen] lemmas write back. *)
Inductive expr : Type :=
| ELit  (z : Z)
| EVar  (n : nat)
| EAlu  (op : aluop) (a b : expr)   (** [alu64 op a b] *)
| EAluw (op : aluop) (a b : expr)   (** [sext 64 (alu32 op (low32 a) (low32 b))] *)
| EMd   (op : mulop) (a b : expr)   (** [mul_div op a b] *)
| EMdw  (op : mulop) (a b : expr).  (** [sext 64 (mul_div op (low32 a) (low32 b))] *)

Definition env := nat -> word.

Fixpoint edenot (E : env) (e : expr) : word :=
  match e with
  | ELit z => Z_to_bv 64 z
  | EVar n => E n
  | EAlu op a b => alu64 op (edenot E a) (edenot E b)
  | EAluw op a b => sext 64 (alu32 op (low32 (edenot E a)) (low32 (edenot E b)))
  | EMd op a b => mul_div op (edenot E a) (edenot E b)
  | EMdw op a b => sext 64 (mul_div op (low32 (edenot E a)) (low32 (edenot E b)))
  end.

(* ------------------------------------------------------------------ *)
(* Z-level plumbing for literals                                       *)
(* ------------------------------------------------------------------ *)

Lemma Z_to_bv64_wrap_l : forall a b, Z_to_bv 64 (bv_wrap 64 a + b) = Z_to_bv 64 (a + b).
Proof.
  intros a b. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zplus_mod_idemp_l.
Qed.

Lemma Z_to_bv64_wrap_r : forall a b, Z_to_bv 64 (a + bv_wrap 64 b) = Z_to_bv 64 (a + b).
Proof.
  intros a b. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zplus_mod_idemp_r.
Qed.

Lemma Z_to_bv64_wrap_sub : forall a b,
  Z_to_bv 64 (bv_wrap 64 a - bv_wrap 64 b) = Z_to_bv 64 (a - b).
Proof.
  intros a b. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r. reflexivity.
Qed.

(** The pc of a symbolic state is a [Z]; every straight-line instruction
    advances it by 4 through [v_addi].  This is the only lemma that keeps
    the pc a literal. *)
Lemma v_addi_lit : forall p i, v_addi (Z_to_bv 64 p) i = Z_to_bv 64 (p + i).
Proof. intros p i. unfold v_addi. rewrite Z_to_bv_unsigned. apply Z_to_bv64_wrap_l. Qed.

Lemma btgt_lit : forall p i, btgt (Z_to_bv 64 p) i = Z_to_bv 64 (p + i).
Proof. intros. apply v_addi_lit. Qed.

Lemma v_auipc_lit : forall p i, v_auipc (Z_to_bv 64 p) i = Z_to_bv 64 (i + p).
Proof.
  intros p i. unfold v_auipc. rewrite Z_to_bv_unsigned. apply Z_to_bv64_wrap_r.
Qed.

Lemma jalr_tgt_lit : forall z i,
  jalr_tgt (Z_to_bv 64 z) i = Z_to_bv 64 (Z.land (bv_wrap 64 z + i) (-2)).
Proof. intros z i. unfold jalr_tgt, jalr_tgtZ. rewrite Z_to_bv_unsigned. reflexivity. Qed.

(** [sext]/[zext] on a literal.  Both are definitionally [Z_to_bv] of the
    signed/unsigned value, which is what lets the immediates of the decoded
    AST become [ELit]s. *)
Lemma sext64_lit : forall {n} (b : bv n), sext 64 b = Z_to_bv 64 (bv_signed b).
Proof. reflexivity. Qed.

Lemma zext64_lit : forall {n} (b : bv n), zext 64 b = Z_to_bv 64 (bv_unsigned b).
Proof. reflexivity. Qed.

Lemma bv_wrap_32_64 : forall z, bv_wrap 32 (bv_wrap 64 z) = bv_wrap 32 z.
Proof.
  intro z. rewrite bv_wrap32_mod, !bv_wrap64_mod, bv_wrap32_mod.
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity | lia | lia |].
  exists (2^32)%Z. reflexivity.
Qed.

Lemma low32_lit : forall z, low32 (Z_to_bv 64 z) = Z_to_bv 32 z.
Proof.
  intro z. unfold low32. apply bv_eq.
  rewrite bv_extract_unsigned, Z.shiftr_0_r, !Z_to_bv_unsigned.
  apply bv_wrap_32_64.
Qed.

Lemma sext32_low32 : forall {n} (b : bv n), sext 32 b = low32 (Z_to_bv 64 (bv_signed b)).
Proof. intros n b. rewrite low32_lit. reflexivity. Qed.

Lemma zext32_low32 : forall {n} (b : bv n), zext 32 b = low32 (Z_to_bv 64 (bv_unsigned b)).
Proof. intros n b. rewrite low32_lit. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Smart constructors: constant folding                                *)
(* ------------------------------------------------------------------ *)

(** Folding [ALU_ADD]/[ALU_SUB] on literals is what keeps a real compiled
    prologue's [li]/[mv]/[addi] chain collapsed to one [ELit] per register
    instead of a growing tree.  The nested cases
    ([(base + x) + y ~> base + (x+y)]) are what keeps a SYMBOLIC base —
    [sp] after two [addi sp,sp,-16]s, or a heap pointer that has been
    bumped twice — in the [EVar n + literal] normal form that [to_saddr]
    below recognises as an address.  (The other eight [aluop]s and the
    [mulop]s fold the same way; each costs one more three-line lemma of
    the shape below.) *)
Definition mkAlu (op : aluop) (a b : expr) : expr :=
  match op with
  | ALU_ADD =>
      match b with
      | ELit y =>
          match a with
          | ELit x => ELit (x + y)
          | EAlu ALU_ADD a' (ELit x) => EAlu ALU_ADD a' (ELit (x + y))
          | _ => EAlu ALU_ADD a b
          end
      | _ => EAlu ALU_ADD a b
      end
  | ALU_SUB =>
      match b with
      | ELit y =>
          match a with
          | ELit x => ELit (x - y)
          | EAlu ALU_ADD a' (ELit x) => EAlu ALU_ADD a' (ELit (x - y))
          | _ => EAlu ALU_SUB a b
          end
      | _ => EAlu ALU_SUB a b
      end
  | _ => EAlu op a b
  end.

Lemma alu64_add_lit : forall x y,
  alu64 ALU_ADD (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x + y).
Proof.
  intros x y. rewrite alu_add. unfold v_add. rewrite !Z_to_bv_unsigned.
  rewrite Z_to_bv64_wrap_l, Z_to_bv64_wrap_r. reflexivity.
Qed.

Lemma alu64_sub_lit : forall x y,
  alu64 ALU_SUB (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x - y).
Proof.
  intros x y. rewrite alu_sub. unfold v_sub. rewrite !Z_to_bv_unsigned.
  apply Z_to_bv64_wrap_sub.
Qed.

(** [(u + x) + y = u + (x+y)] on the ALU, with [x],[y] literals. *)
Lemma Z_to_bv64_wrap_sub_l : forall a b,
  Z_to_bv 64 (bv_wrap 64 a - b) = Z_to_bv 64 (a - b).
Proof.
  intros a b. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zminus_mod_idemp_l.
Qed.

Lemma Z_to_bv64_wrap_sub_r : forall a b,
  Z_to_bv 64 (a - bv_wrap 64 b) = Z_to_bv 64 (a - b).
Proof.
  intros a b. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zminus_mod_idemp_r.
Qed.

(** The two "register plus literal" normal forms, as [Z] arithmetic on
    [bv_unsigned].  Everything below rewrites through these. *)
Lemma v_add_lit : forall (u : word) x,
  v_add u (Z_to_bv 64 x) = Z_to_bv 64 (bv_unsigned u + x).
Proof.
  intros u x. unfold v_add. rewrite Z_to_bv_unsigned. apply Z_to_bv64_wrap_r.
Qed.

Lemma v_add_comm : forall x y : word, v_add x y = v_add y x.
Proof. intros x y. unfold v_add. f_equal. lia. Qed.

Lemma v_sub_lit : forall (u : word) x,
  v_sub u (Z_to_bv 64 x) = Z_to_bv 64 (bv_unsigned u - x).
Proof.
  intros u x. unfold v_sub. rewrite Z_to_bv_unsigned.
  apply Z_to_bv64_wrap_sub_r.
Qed.

Lemma alu64_add_add_lit : forall (u : word) x y,
  alu64 ALU_ADD (alu64 ALU_ADD u (Z_to_bv 64 x)) (Z_to_bv 64 y)
  = alu64 ALU_ADD u (Z_to_bv 64 (x + y)).
Proof.
  intros u x y. rewrite !alu_add, !v_add_lit, Z_to_bv_unsigned,
    Z_to_bv64_wrap_l. f_equal. lia.
Qed.

Lemma alu64_add_sub_lit : forall (u : word) x y,
  alu64 ALU_SUB (alu64 ALU_ADD u (Z_to_bv 64 x)) (Z_to_bv 64 y)
  = alu64 ALU_ADD u (Z_to_bv 64 (x - y)).
Proof.
  intros u x y. rewrite alu_sub, !alu_add, !v_add_lit, !v_sub_lit,
    !Z_to_bv_unsigned, !Z_to_bv64_wrap_sub_l. f_equal. lia.
Qed.

Lemma mkAlu_denot : forall E op a b,
  edenot E (mkAlu op a b) = alu64 op (edenot E a) (edenot E b).
Proof.
  intros E op a b. destruct op; try reflexivity;
    (destruct b as [y| | | | | ]; [|reflexivity..]);
    (destruct a as [x| |op' a1 a2| | | ]; [| |  |reflexivity..]);
    try reflexivity;
    try (cbn [edenot]; auto using alu64_add_lit, alu64_sub_lit; fail);
    destruct op'; try reflexivity;
    (destruct a2 as [z| | | | | ]; [|reflexivity..]);
    cbn [edenot]; auto using alu64_add_add_lit, alu64_add_sub_lit.
Qed.

(* ######################################################################### *)
(* 2. The symbolic register file and state                                   *)
(* ######################################################################### *)

Definition ridx (r : reg) : nat := Z.to_nat (bv_unsigned r).

Lemma ridx_inj : forall r r' : reg, ridx r = ridx r' -> r = r'.
Proof.
  intros r r' H. apply bv_eq. unfold ridx in H.
  pose proof (u5_range r). pose proof (u5_range r').
  lia.
Qed.

(** Register 0 is not stored: [sr_get] answers [ELit 0] for it, matching
    [getr]'s hard-wired x0. *)
Definition sr_get (sr : list expr) (r : reg) : expr :=
  if bv_eqb r 0 then ELit 0 else nth (ridx r) sr (ELit 0).

(** A total update: extends the list with [ELit 0] padding rather than
    carrying a [length sr = 32] invariant. *)
Fixpoint sr_upd (sr : list expr) (n : nat) (e : expr) : list expr :=
  match n with
  | O => match sr with [] => [e] | _ :: t => e :: t end
  | S n' => match sr with
            | [] => ELit 0 :: sr_upd [] n' e
            | h :: t => h :: sr_upd t n' e
            end
  end.

Lemma nth_sr_upd : forall n sr e i,
  nth i (sr_upd sr n e) (ELit 0) =
    if Nat.eqb i n then e else nth i sr (ELit 0).
Proof.
  induction n as [|n IH]; intros sr e i.
  - destruct sr; destruct i; cbn; try reflexivity;
      destruct i; reflexivity.
  - destruct sr as [|h t]; destruct i as [|i]; cbn; try reflexivity.
    + rewrite IH. destruct (Nat.eqb i n); [reflexivity|].
      destruct i; reflexivity.
    + apply IH.
Qed.

(* ######################################################################### *)
(* 2b. Symbolic addresses and the store log                                  *)
(* ######################################################################### *)

(** An address is kept in the NORMAL FORM "symbolic base + literal
    offset".  A base is either the literal 0 ([SBLit] — absolute
    addresses: globals, .data, an image constant) or one of the ambient
    symbolic values ([SBVar n] — the ASLR [sp], a heap pointer returned
    by mmap/brk, an argv-derived pointer).  Nothing else: this is what
    makes the load resolver's offset arithmetic plain [Z] arithmetic,
    which [vm_compute] decides.

    Cross-base reasoning is FIRST CLASS: two different bases are never
    assumed disjoint, they emit an [SCDisjoint] obligation. *)
Inductive sbase : Type :=
| SBLit
| SBVar (n : nat).

Definition sbase_eqb (b1 b2 : sbase) : bool :=
  match b1, b2 with
  | SBLit, SBLit => true
  | SBVar n, SBVar m => Nat.eqb n m
  | _, _ => false
  end.

Lemma sbase_eqb_eq : forall b1 b2, sbase_eqb b1 b2 = true -> b1 = b2.
Proof.
  intros [|n] [|m] H; try discriminate; [reflexivity|].
  cbn in H. apply Nat.eqb_eq in H. subst. reflexivity.
Qed.

Record saddr : Type := SA { a_base : sbase; a_off : Z }.

(** A store log entry: address, width in bytes, stored value. *)
Record sentry : Type := SE { e_addr : saddr; e_width : nat; e_val : expr }.

Definition bdenot (E : env) (b : sbase) : word :=
  match b with SBLit => Z_to_bv 64 0 | SBVar n => E n end.

(** Written with [v_addi] — exactly the shape the machine's addressing
    mode produces — so that the address side of every load/store lemma
    matches by [rewrite], not by [bv] normalisation. *)
Definition adenot (E : env) (a : saddr) : word :=
  v_addi (bdenot E (a_base a)) (a_off a).

(** Recognise "[expr] used as a base register, plus a displacement" as a
    symbolic address.  Anything else stops the executor. *)
Definition to_saddr (e : expr) (i : Z) : option saddr :=
  match e with
  | ELit z => Some (SA SBLit (z + i))
  | EVar n => Some (SA (SBVar n) i)
  | EAlu ALU_ADD (EVar n) (ELit z) => Some (SA (SBVar n) (z + i))
  | EAlu ALU_ADD (ELit z) (EVar n) => Some (SA (SBVar n) (z + i))
  | _ => None
  end.

Lemma u_Z_to_bv64_0 : bv_unsigned (Z_to_bv 64 0) = 0%Z.
Proof. rewrite Z_to_bv_unsigned. reflexivity. Qed.

Lemma to_saddr_denot : forall E e i a,
  to_saddr e i = Some a -> adenot E a = v_addi (edenot E e) i.
Proof.
  intros E e i a H. unfold adenot.
  destruct e as [z|n|op e1 e2| | | ]; cbn in H;
    try discriminate.
  - injection H as <-. cbn [a_base a_off bdenot edenot].
    unfold v_addi. rewrite u_Z_to_bv64_0, Z_to_bv_unsigned,
      Z_to_bv64_wrap_l. f_equal; lia.
  - injection H as <-. reflexivity.
  - destruct op; cbn in H; try discriminate.
    destruct e1; destruct e2; cbn in H; try discriminate;
      injection H as <-; cbn [a_base a_off bdenot edenot]; rewrite alu_add.
    + (* [ELit z + EVar n]: commute the literal to the right first *)
      rewrite v_add_comm, v_add_lit. unfold v_addi.
      rewrite Z_to_bv_unsigned, Z_to_bv64_wrap_l. f_equal; lia.
    + (* [EVar n + ELit z] *)
      rewrite v_add_lit. unfold v_addi.
      rewrite Z_to_bv_unsigned, Z_to_bv64_wrap_l. f_equal; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The state                                                           *)
(* ------------------------------------------------------------------ *)

(** [s_log] is the store log, MOST RECENT FIRST; [s_next] is the next
    free valuation index (fresh symbolic values for bytes read out of
    the base memory are [EVar] at these indices, starting at 32 —
    indices below 32 are the entry register values, see [sr_id]). *)
Record sym_state : Type := SS {
  s_pc   : Z;
  s_regs : list expr;
  s_log  : list sentry;
  s_next : nat
}.

(** Write [e] to [rd] (x0 discarded) and set the pc. *)
Definition sset (ss : sym_state) (rd : reg) (e : expr) (npc : Z) : sym_state :=
  SS npc (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) e)
     (s_log ss) (s_next ss).

Definition sjump (ss : sym_state) (npc : Z) : sym_state :=
  SS npc (s_regs ss) (s_log ss) (s_next ss).

(* ------------------------------------------------------------------ *)
(* Denotation into the concrete machine state                          *)
(* ------------------------------------------------------------------ *)

Definition regs_ok (E : env) (sr : list expr) (regs : bvmap 5 word) : Prop :=
  forall r : reg, getr regs r = edenot E (sr_get sr r).

(** The log denotes a fold of [wbytes] over the base memory: the oldest
    entry is applied first, so the head of the list is the outermost —
    exactly the layering the tactic route builds by hand. *)
Fixpoint mem_denot (E : env) (base : word -> option byte)
                   (log : list sentry) : word -> option byte :=
  match log with
  | [] => base
  | SE a w v :: rest =>
      wbytes (mem_denot E base rest) (adenot E a)
             (word_to_le_bytes w (edenot E v))
  end.

(** Everything the log does to memory only ADDS defined bytes, which is
    what lets a [store_ok] obligation be stated against the ORIGINAL
    memory and lifted through the whole chain (see [SCStoreOk]). *)
Lemma mem_denot_grows : forall E base log, mem_grows base (mem_denot E base log).
Proof.
  intros E base log. induction log as [|[a w v] rest IH]; cbn [mem_denot].
  - apply mem_grows_refl.
  - eapply mem_grows_trans; [exact IH | apply wbytes_grows].
Qed.

(** Every logged store address is flat (no wraparound).  Established one
    entry at a time from the [SCFlat] the store emits; consumed by every
    later load, which is why a same-base overlap test costs no side
    condition at all. *)
Fixpoint log_flat (E : env) (log : list sentry) : Prop :=
  match log with
  | [] => True
  | SE a w _ :: rest =>
      (0 <= bv_unsigned (bdenot E (a_base a)) + a_off a)%Z
      /\ (bv_unsigned (bdenot E (a_base a)) + a_off a < 2^64)%Z
      /\ (bv_unsigned (bdenot E (a_base a)) + a_off a + Z.of_nat w <= 2^64)%Z
      /\ log_flat E rest
  end.

(** [ms] is described by [ss] under valuation [E]: same registers, same
    pc, and a memory that is the base memory with the log's writes
    layered on top. *)
Definition st_ok (E : env) (base rom : word -> option byte)
                 (ss : sym_state) (ms : machine_state) : Prop :=
  exists regs, ms = mkst regs (Z_to_bv 64 (s_pc ss))
                          (mem_denot E base (s_log ss)) rom
            /\ regs_ok E (s_regs ss) regs
            /\ log_flat E (s_log ss).

Lemma regs_ok_upd : forall E sr regs rd v e,
  regs_ok E sr regs ->
  edenot E e = v ->
  regs_ok E (if bv_eqb rd 0 then sr else sr_upd sr (ridx rd) e)
            (if bv_eqb rd 0 then regs else regupd regs rd v).
Proof.
  intros E sr regs rd v e Hr Hv.
  destruct (bv_eqb rd 0) eqn:Hrd; [exact Hr|].
  assert (Hne : rd <> 0).
  { intro Hc. subst rd. rewrite bv_eqb_refl in Hrd. discriminate. }
  intro r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
  - assert (r = 0) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r. unfold getr. rewrite Hr0. reflexivity.
  - rewrite nth_sr_upd.
    destruct (Nat.eqb (ridx r) (ridx rd)) eqn:Hi.
    + apply Nat.eqb_eq in Hi. apply ridx_inj in Hi. subst r.
      rewrite getr_same by exact Hne. exact (eq_sym Hv).
    + assert (Hrr : r <> rd).
      { intro Hc. subst r. rewrite Nat.eqb_refl in Hi. discriminate. }
      rewrite getr_other by exact Hrr.
      specialize (Hr r). unfold sr_get in Hr. rewrite Hr0 in Hr. exact Hr.
Qed.

(** Pin one register to a symbolic expression, given that the concrete file
    already agrees.  This is how a block's ENTRY state is built: start from
    [sr_id] (nothing known) and pin the registers the caller has facts for. *)
Lemma regs_ok_pin : forall E sr regs (r : reg) e,
  regs_ok E sr regs ->
  getr regs r = edenot E e ->
  regs_ok E (sr_upd sr (ridx r) e) regs.
Proof.
  intros E sr regs r e Hr Hv r'. unfold sr_get.
  destruct (bv_eqb r' 0) eqn:Hr0.
  - assert (r' = 0) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r'. unfold getr. rewrite Hr0. reflexivity.
  - rewrite nth_sr_upd. destruct (Nat.eqb (ridx r') (ridx r)) eqn:Hi.
    + apply Nat.eqb_eq in Hi. apply ridx_inj in Hi. subst r'. exact Hv.
    + specialize (Hr r'). unfold sr_get in Hr. rewrite Hr0 in Hr. exact Hr.
Qed.

(** The "nothing known" symbolic register file: every register is its own
    variable.  Paired with [E0], [regs_ok_id] gives an [st_ok] for ANY
    concrete state, with no hypotheses at all. *)
Definition sr_id : list expr :=
  [EVar 0; EVar 1; EVar 2; EVar 3; EVar 4; EVar 5; EVar 6; EVar 7;
   EVar 8; EVar 9; EVar 10; EVar 11; EVar 12; EVar 13; EVar 14; EVar 15;
   EVar 16; EVar 17; EVar 18; EVar 19; EVar 20; EVar 21; EVar 22; EVar 23;
   EVar 24; EVar 25; EVar 26; EVar 27; EVar 28; EVar 29; EVar 30; EVar 31].

Definition E0 (regs : bvmap 5 word) : env :=
  fun n => getr regs (Z_to_bv 5 (Z.of_nat n)).

Lemma ridx_range : forall r : reg, (ridx r < 32)%nat.
Proof. intro r. unfold ridx. pose proof (u5_range r). lia. Qed.

Lemma ridx_roundtrip : forall r : reg, Z_to_bv 5 (Z.of_nat (ridx r)) = r.
Proof.
  intro r. apply bv_eq. unfold ridx. rewrite Z_to_bv_unsigned.
  pose proof (u5_range r). rewrite Z2Nat.id by lia.
  apply bv_wrap_bv_unsigned.
Qed.

Lemma regs_ok_id : forall regs, regs_ok (E0 regs) sr_id regs.
Proof.
  intros regs r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
  - assert (r = 0) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r. unfold getr. rewrite Hr0. reflexivity.
  - unfold E0. rewrite <- (ridx_roundtrip r) at 1.
    pose proof (ridx_range r) as Hlt.
    set (n := ridx r) in *. clearbody n.
    cbn [edenot].
    do 32 (destruct n as [|n]; [reflexivity|]).
    exfalso. lia.
Qed.

(** [E0] extended with the values of the bytes the block reads OUT OF the
    base memory, in the order the executor meets them: index [32 + k] is
    the [k]-th such read.  This is the only place the caller has to say
    anything about the contents of memory it did not itself write —
    [argc] at [sp], an image word, a syscall's read buffer. *)
Definition Eplus (regs : bvmap 5 word) (vals : list word) : env :=
  fun n => if Nat.ltb n 32
           then getr regs (Z_to_bv 5 (Z.of_nat n))
           else nth (n - 32) vals (Z_to_bv 64 0).

Lemma regs_ok_Eplus : forall regs vals, regs_ok (Eplus regs vals) sr_id regs.
Proof.
  intros regs vals r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
  - assert (r = 0) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r. unfold getr. rewrite Hr0. reflexivity.
  - unfold Eplus. rewrite <- (ridx_roundtrip r) at 1.
    pose proof (ridx_range r) as Hlt.
    set (n := ridx r) in *. clearbody n.
    cbn [edenot].
    do 32 (destruct n as [|n]; [reflexivity|]).
    exfalso. lia.
Qed.

(* ######################################################################### *)
(* 3. The symbolic stepper                                                   *)
(* ######################################################################### *)

(** Deep side conditions.  The executor NEVER guesses and never fails on
    a semantic question: whenever it needs a fact it cannot decide by
    closed arithmetic, it records the fact and carries on.  The caller
    discharges a *batch* of them at the end.

    - [SCBr] — a branch decision (the caller's branch script says which
      way; the path condition is recorded).
    - [SCFlat] — "this address is [base + offset] with no wraparound,
      and the [n] bytes after it stay inside the address space".  One
      [lia] from any [Footprint.covers] fact.  Emitted at every memory
      access; the ones a STORE emits enter the state invariant
      ([log_flat]), which is what lets a later load decide same-base
      overlap by [Z] arithmetic alone.
    - [SCDisjoint] — "these two byte ranges do not overlap" (and neither
      wraps).  Emitted for every log entry a load has to look PAST.  One
      [lia] from two [Footprint.covers] facts and a [rg_disj].
    - [SCStoreOk] — "this range is writable".  Stated against the
      ORIGINAL memory: [mem_denot_grows] + [StoreOk.store_ok_mono] lift
      it through the whole store chain, so [Common/StoreOk]'s
      [solve_store_ok] closes it exactly as it does elsewhere, without any
      peeling.
    - [SCReadBase] — "the load fell through the entire log; here is what
      the base memory holds there".  This is the hook for the per-image
      [rdn] facts ([ArgvEnv.rdn_wmem_stack], [read_argc], an image's
      [srom_*]).  The loaded word is normally the fresh variable
      [EVar i], but the caller's READ SCRIPT can NAME it instead (see
      [sym_step]'s [rds] argument): naming a reloaded return address
      [ELit 0x11020] is what lets the [ret] two instructions later
      resolve to a concrete pc, so a musl wrapper's whole epilogue stays
      inside one block. *)
Inductive sidecond : Type :=
| SCBr       (taken : bool) (c : branch_cond) (a b : expr)
| SCFlat     (a : saddr) (n : nat)
| SCDisjoint (a1 : saddr) (n1 : nat) (a2 : saddr) (n2 : nat)
| SCStoreOk  (a : saddr) (n : nat)
| SCReadBase (a : saddr) (n : nat) (e : expr).

(** "[a] is [base + offset] literally, and [n] bytes fit above it." *)
Definition sc_flat (E : env) (a : saddr) (n : nat) : Prop :=
  (0 <= bv_unsigned (bdenot E (a_base a)) + a_off a)%Z
  /\ (bv_unsigned (bdenot E (a_base a)) + a_off a < 2^64)%Z
  /\ (bv_unsigned (bdenot E (a_base a)) + a_off a + Z.of_nat n <= 2^64)%Z.

Lemma flat_u : forall E a n, sc_flat E a n ->
  bv_unsigned (adenot E a) = (bv_unsigned (bdenot E (a_base a)) + a_off a)%Z.
Proof.
  intros E a n (H1 & H2 & H3). unfold adenot, v_addi.
  rewrite Z_to_bv_unsigned, bv_wrap64_mod. apply Z.mod_small. lia.
Qed.

Definition sc_denot (segs : list Segment) (base : word -> option byte)
                    (E : env) (s : sidecond) : Prop :=
  match s with
  | SCBr t c a b => branch_taken c (edenot E a) (edenot E b) = t
  | SCFlat a n => sc_flat E a n
  | SCDisjoint a1 n1 a2 n2 =>
      (bv_unsigned (adenot E a1) + Z.of_nat n1 <= 2^64)%Z
      /\ (bv_unsigned (adenot E a2) + Z.of_nat n2 <= 2^64)%Z
      /\ ((bv_unsigned (adenot E a1) + Z.of_nat n1 <= bv_unsigned (adenot E a2))%Z
          \/ (bv_unsigned (adenot E a2) + Z.of_nat n2 <= bv_unsigned (adenot E a1))%Z)
  | SCStoreOk a n => RiscvSemantics.store_ok segs base (adenot E a) n = true
  | SCReadBase a n e =>
      exists bs, rdn segs base (adenot E a) n = Some bs
                 /\ bytes_le_to_Z bs = bv_unsigned (edenot E e)
  end.

Definition scs_denot (segs : list Segment) (base : word -> option byte)
                     (E : env) (l : list sidecond) : Prop :=
  Forall (sc_denot segs base E) l.

(* ------------------------------------------------------------------ *)
(* THE FOOTPRINT INTERFACE                                             *)
(* ------------------------------------------------------------------ *)

(** These two lemmas are the whole contract between the executor and
    [Common/Footprint]: state a binary's memory layout ONCE as a handful
    of [region]s with pairwise [rg_disj] facts, and every [SCFlat] /
    [SCDisjoint] the executor emits is discharged by placing its address
    in one of them.  A Hoare-style frame rule can consume the same
    [covers]/[rg_disj] facts for its separating conjunction; neither
    side needs to know about the other.

    The interface is deliberately stated on the CONCRETE address, so a
    moving bound (a bump allocator raising [cur]) is absorbed by
    [Footprint.covers_mono] instead of re-proving anything here. *)
Lemma sc_flat_of_region : forall E a n r,
  rg_wf r -> (1 <= n)%nat ->
  (rg_lo r <= bv_unsigned (bdenot E (a_base a)) + a_off a)%Z ->
  (bv_unsigned (bdenot E (a_base a)) + a_off a + Z.of_nat n <= rg_hi r)%Z ->
  sc_flat E a n.
Proof.
  intros E a n r (H0 & H1 & H2) Hn Hl Hh. unfold sc_flat.
  assert (1 <= Z.of_nat n)%Z by lia. repeat split; lia.
Qed.

Lemma sc_disjoint_of_regions : forall segs base E a1 n1 a2 n2 r1 r2,
  rg_wf r1 -> rg_wf r2 -> rg_disj r1 r2 ->
  covers r1 (adenot E a1) n1 -> covers r2 (adenot E a2) n2 ->
  sc_denot segs base E (SCDisjoint a1 n1 a2 n2).
Proof.
  intros segs base E a1 n1 a2 n2 r1 r2 Hw1 Hw2 Hd Hc1 Hc2.
  cbn [sc_denot]. repeat split.
  - exact (covers_nowrap r1 _ _ Hw1 Hc1).
  - exact (covers_nowrap r2 _ _ Hw2 Hc2).
  - exact (covers_disj r1 r2 _ _ _ _ Hd Hc1 Hc2).
Qed.

(** Same region, disjoint offsets: the case the executor decides by [Z]
    arithmetic.  Kept as a lemma so a caller that wants to discharge an
    [SCDisjoint] between two same-region accesses has the same shape. *)
Lemma sc_disjoint_same_region : forall segs base E a1 n1 a2 n2 r,
  rg_wf r ->
  covers r (adenot E a1) n1 -> covers r (adenot E a2) n2 ->
  (bv_unsigned (adenot E a1) + Z.of_nat n1 <= bv_unsigned (adenot E a2))%Z
  \/ (bv_unsigned (adenot E a2) + Z.of_nat n2 <= bv_unsigned (adenot E a1))%Z ->
  sc_denot segs base E (SCDisjoint a1 n1 a2 n2).
Proof.
  intros segs base E a1 n1 a2 n2 r Hw Hc1 Hc2 Hd.
  cbn [sc_denot]. repeat split;
    [ exact (covers_nowrap r _ _ Hw Hc1)
    | exact (covers_nowrap r _ _ Hw Hc2)
    | exact Hd ].
Qed.

(* ------------------------------------------------------------------ *)
(* Load resolution against the log                                     *)
(* ------------------------------------------------------------------ *)

(** Walk the log (most recent first) looking for the [n] bytes at
    [SA b k].

    - SAME base: the offsets decide.  Exact same address and width 8
      (the only width whose stored bytes read back as the stored word
      with no masking) is a HIT.  Provably-disjoint is a skip, decided
      by [Z] arithmetic with NO side condition — this is the case that
      makes a spill/reload frame free.  Anything else (partial overlap,
      a narrower read of a wider slot) STOPS the executor.
    - DIFFERENT base: an [SCDisjoint] obligation and carry on.  Two
      argv-derived pointers, or a heap pointer versus [sp], land here.

    Result: [None] = stuck; [Some (Some e, scs)] = hit, value [e];
    [Some (None, scs)] = fell through to the base memory. *)
Fixpoint sm_lookup (log : list sentry) (b : sbase) (k : Z) (n : nat)
  : option (option expr * list sidecond) :=
  match log with
  | [] => Some (None, [])
  | SE (SA b' k') w v :: rest =>
      if sbase_eqb b b' then
        (if (Z.eqb k k' && Nat.eqb n 8 && Nat.eqb w 8)%bool
         then Some (Some v, [])
         else if (Z.leb (k + Z.of_nat n) k' || Z.leb (k' + Z.of_nat w) k)%bool
              then sm_lookup rest b k n
              else None)
      else
        match sm_lookup rest b k n with
        | Some (r, scs) =>
            Some (r, SCDisjoint (SA b k) n (SA b' k') w :: scs)
        | None => None
        end
  end.

Definition msize_bytes (sz : msize) : nat :=
  match sz with SZ1 => 1 | SZ2 => 2 | SZ4 => 4 | SZ8 => 8 end.

(** Sign-extend a 32-bit value using the ALU primitives the executor
    already denotes: [sext 64 (alu32 ADD (low32 x) 0)] IS [v_lw x]. *)
Definition mkSext32 (e : expr) : expr := EAluw ALU_ADD e (ELit 0).

(** One instruction.  [None] = "not modelled, stop the block here";
    otherwise the new state, the side conditions it assumed, and the
    unconsumed tail of the READ SCRIPT.

    [rds] is to loads what [dirs] is to branches: an optional caller
    supplied name for each value the block reads out of the BASE memory.
    An empty script gives a fresh [EVar]; a supplied
    [expr] is used instead, and the [SCReadBase] obligation is stated
    against it, so the caller pays exactly the same [rdn] fact and gets
    a value the executor can go on computing with. *)
Definition sym_step (i : instr) (ss : sym_state) (rds : list expr)
  : option (sym_state * list sidecond * list expr) :=
  let g r := sr_get (s_regs ss) r in
  let p := s_pc ss in
  match i with
  | OpImm op rd rs imm =>
      Some (sset ss rd (mkAlu op (g rs) (ELit (bv_signed imm))) (p + 4), [], rds)
  | ShiftImm op rd rs sh =>
      Some (sset ss rd (mkAlu op (g rs) (ELit (bv_unsigned sh))) (p + 4), [], rds)
  | Op op rd rs1 rs2 =>
      Some (sset ss rd (mkAlu op (g rs1) (g rs2)) (p + 4), [], rds)
  | OpImm32 rd rs imm =>
      Some (sset ss rd (EAluw ALU_ADD (g rs) (ELit (bv_signed imm))) (p + 4), [], rds)
  | ShiftImm32 op rd rs sh =>
      Some (sset ss rd (EAluw op (g rs) (ELit (bv_unsigned sh))) (p + 4), [], rds)
  | Op32 op rd rs1 rs2 =>
      Some (sset ss rd (EAluw op (g rs1) (g rs2)) (p + 4), [], rds)
  | Mul op rd rs1 rs2 =>
      Some (sset ss rd (EMd op (g rs1) (g rs2)) (p + 4), [], rds)
  | Mul32 op rd rs1 rs2 =>
      Some (sset ss rd (EMdw op (g rs1) (g rs2)) (p + 4), [], rds)
  | Lui rd imm =>
      Some (sset ss rd (ELit (Z.shiftl (bv_signed imm) 12)) (p + 4), [], rds)
  | Auipc rd imm =>
      Some (sset ss rd (ELit (Z.shiftl (bv_signed imm) 12 + p)) (p + 4), [], rds)
  | Jal rd imm =>
      Some (sset ss rd (ELit (p + 4)) (p + bv_signed imm), [], rds)
  | Jalr rd rs1 imm =>
      (* the jump target must be a literal for the pc to stay concrete *)
      match g rs1 with
      | ELit z => Some (sset ss rd (ELit (p + 4))
                             (Z.land (bv_wrap 64 z + bv_signed imm) (-2)), [], rds)
      | _ => None
      end
  (* ---- loads: ld, lwu, lw, lhu, lbu (lh/lb are not modelled) ---- *)
  | Load sz sgn rd rs imm =>
      let n := msize_bytes sz in
      match to_saddr (g rs) (bv_signed imm) with
      | None => None
      | Some a =>
          match sm_lookup (s_log ss) (a_base a) (a_off a) n with
          | None => None
          | Some (Some v, scs) =>
              (* a hit is only ever an 8-byte slot read back whole *)
              match sz, sgn with
              | SZ8, true => Some (sset ss rd v (p + 4), SCFlat a 8 :: scs, rds)
              | _, _ => None
              end
          | Some (None, scs) =>
              let i := s_next ss in
              let rv := match rds with [] => EVar i | e :: _ => e end in
              let rds' := match rds with [] => [] | _ :: t => t end in
              let scs' := SCFlat a n :: SCReadBase a n rv :: scs in
              let mk e := Some (SS (p + 4)
                                   (if bv_eqb rd 0 then s_regs ss
                                    else sr_upd (s_regs ss) (ridx rd) e)
                                   (s_log ss) (S i), scs', rds') in
              match sz, sgn with
              | SZ8, true => mk rv
              | SZ4, false => mk rv
              | SZ2, false => mk rv
              | SZ1, false => mk rv
              | SZ4, true => mk (mkSext32 rv)
              | _, _ => None
              end
          end
      end
  (* ---- stores: sb, sw and sd (sh has no step lemma yet) ---- *)
  | Store sz rs1 rs2 imm =>
      match sz with
      | SZ1 | SZ4 | SZ8 =>
          let n := msize_bytes sz in
          match to_saddr (g rs1) (bv_signed imm) with
          | None => None
          | Some a =>
              Some (SS (p + 4) (s_regs ss)
                       (SE a n (g rs2) :: s_log ss) (s_next ss),
                    [SCFlat a n; SCStoreOk a n], rds)
          end
      | _ => None
      end
  | _ => None
  end.

(* ------------------------------------------------------------------ *)
(* Extra machine-level step lemmas the executor needs                  *)
(* ------------------------------------------------------------------ *)

(** Signed 32-bit load, value exposed.  ([PropExec] has [step_lh]/[step_lhu]/
    [step_lwu]/[step_ld]/[step_lb]/[step_lbu] but only a zero-valued
    [SeqExec.step_lw_zero] for the signed word load.) *)
Lemma b_lw_val : forall v : word, sext 64 (bv_extract 0 32 v) = v_lw v.
Proof.
  intro v. apply bv_eq. unfold sext, v_lw.
  rewrite bv_sign_extend_unsigned, Z_to_bv_unsigned.
  f_equal. unfold bv_signed.
  rewrite bv_extract_unsigned, Z.shiftr_0_r.
  apply bv_swrap_wrap.
Qed.

Lemma step_lw : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 4%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_lw v))
                  (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs imm bs v Hfetch Hecall Hdecode Hread Hv.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hread; rewrite ?bv_eqb0_is_x0 in Hread.
  rewrite ov_rdn, b_addsext, Hread; cbv beta iota.
  rewrite (le_word_v _ _ Hv), b_lw_val, b_npc4.
  destruct (is_x0 rd); cbv beta iota; reflexivity.
Qed.

Lemma alu32_add_0 : forall x : bv 32, alu32 ALU_ADD x (Z_to_bv 32 0) = x.
Proof.
  intro x. change (alu32 ALU_ADD x (Z_to_bv 32 0)) with (x + Z_to_bv 32 0).
  apply bv_eq. rewrite bv_add_unsigned, Z_to_bv_unsigned.
  replace (bv_wrap 32 0) with 0%Z by reflexivity.
  rewrite Z.add_0_r. apply bv_wrap_bv_unsigned.
Qed.

Lemma mkSext32_denot : forall E e, edenot E (mkSext32 e) = v_lw (edenot E e).
Proof.
  intros E e. cbn [edenot mkSext32].
  rewrite low32_lit, alu32_add_0. apply b_lw_val.
Qed.

Lemma bytes_le_to_Z_1 : forall b : byte, bytes_le_to_Z [b] = bv_unsigned b.
Proof.
  intro b. cbn [bytes_le_to_Z].
  rewrite Z.shiftl_0_l, Z.lor_0_r. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Word store ([sw]): the SZ4 twin of [SeqExec.step_sb]/[step_sd_val]   *)
(* ------------------------------------------------------------------ *)

(** The interpreter stores [Z_to_le_bytes 4] of the LOW 32 BITS of the
    source register ([Sem.store_val]'s [EStore 32 a (low32 v)]), where
    every other width stores [word_to_le_bytes n v] of the full register.
    The two agree because a little-endian byte list of length [n] only
    ever looks at the low [8n] bits; that is [Z_to_le_bytes_mod] below,
    and it is the only reason [sw] needed a lemma of its own. *)
Lemma shiftr8_mod_pow2 : forall (k z : Z), (0 <= k)%Z ->
  (Z.shiftr (z mod 2 ^ (k + 8)) 8 = (Z.shiftr z 8) mod 2 ^ k)%Z.
Proof.
  intros k z Hk. apply Z.bits_inj'. intros i Hi.
  rewrite Z.shiftr_spec by lia.
  destruct (Z.ltb i k) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    rewrite Z.mod_pow2_bits_low by lia.
    rewrite Z.mod_pow2_bits_low by lia.
    rewrite Z.shiftr_spec by lia. reflexivity.
  - apply Z.ltb_ge in Hlt.
    rewrite Z.mod_pow2_bits_high by lia.
    rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma mod_pow2_low : forall (z k m : Z), (0 <= m <= k)%Z ->
  ((z mod 2 ^ k) mod 2 ^ m = z mod 2 ^ m)%Z.
Proof.
  intros z k m Hm. apply Z.bits_inj'. intros i Hi.
  destruct (Z.ltb i m) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - apply Z.ltb_ge in Hlt.
    rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma Z_to_le_bytes_mod : forall (n : nat) (z : Z),
  Z_to_le_bytes n (z mod 2 ^ (8 * Z.of_nat n))%Z = Z_to_le_bytes n z.
Proof.
  induction n as [|n IH]; intro z; [reflexivity|].
  cbn [Z_to_le_bytes]. f_equal.
  - apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
    change (bv_modulus 8) with (2 ^ 8)%Z.
    apply mod_pow2_low. lia.
  - replace (8 * Z.of_nat (S n))%Z with (8 * Z.of_nat n + 8)%Z by lia.
    rewrite shiftr8_mod_pow2 by lia. apply IH.
Qed.

Lemma low32_le_bytes : forall v : word,
  Z_to_le_bytes 4%nat (bv_unsigned (low32 v)) = word_to_le_bytes 4 v.
Proof.
  intro v. unfold word_to_le_bytes, low32.
  rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_wrap 32 (bv_unsigned v)) with (bv_unsigned v mod 2 ^ 32)%Z.
  exact (Z_to_le_bytes_mod 4 (bv_unsigned v)).
Qed.

(** Store word, stored VALUE exposed — the [sw] analogue of
    [SeqExec.step_sd_val]. *)
Lemma step_sw_val : forall segs regs pc mem rom w (rs1 rs2 : reg) (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ4 rs1 rs2 imm, 4%Z) ->
  RiscvSemantics.store_ok segs mem
    (v_addi (getr regs rs1) (bv_signed imm)) 4%nat = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4)
    (wbytes mem (v_addi (getr regs rs1) (bv_signed imm))
            (word_to_le_bytes 4 (getr regs rs2))) rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hfetch Hecall Hdecode Hok.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hok; rewrite ?bv_eqb0_is_x0 in Hok.
  rewrite b_addsext.
  rewrite Hok; cbv beta iota.
  rewrite write_to_mem_wbytes, low32_le_bytes, b_npc4.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Log lookup soundness                                                *)
(* ------------------------------------------------------------------ *)

Section WithSegs.
Variable segs : list Segment.

Lemma scs_denot_cons : forall base E s l,
  scs_denot segs base E (s :: l) -> sc_denot segs base E s /\ scs_denot segs base E l.
Proof. intros base E s l H. inversion H; auto. Qed.

(** The heart of the memory model: a log lookup that the executor
    resolved really does describe the layered memory. *)
Lemma sm_lookup_sound : forall base E log b k n r scs,
  sm_lookup log b k n = Some (r, scs) ->
  scs_denot segs base E scs ->
  log_flat E log ->
  sc_flat E (SA b k) n ->
  match r with
  | None => rdn segs (mem_denot E base log) (adenot E (SA b k)) n
              = rdn segs base (adenot E (SA b k)) n
  | Some v =>
      n = 8%nat /\
      rdn segs (mem_denot E base log) (adenot E (SA b k)) n
        = Some (word_to_le_bytes 8 (edenot E v))
  end.
Proof.
  intros base E log. induction log as [|[[b' k'] w v'] rest IH];
    intros b k n r scs Hl Hsc Hlf Hfl.
  { cbn in Hl. injection Hl as <- <-. reflexivity. }
  cbn [log_flat] in Hlf. destruct Hlf as (Hf1 & Hf2 & Hf3 & Hlf').
  cbn [a_base a_off] in Hf1, Hf2, Hf3.
  pose proof (flat_u E (SA b k) n Hfl) as Hua.
  cbn [a_base a_off] in Hua.
  assert (Hfl2 := Hfl). unfold sc_flat in Hfl2. cbn [a_base a_off] in Hfl2.
  destruct Hfl2 as (Hk1 & Hk2 & Hk3).
  cbn [sm_lookup] in Hl.
  destruct (sbase_eqb b b') eqn:Hb.
  - apply sbase_eqb_eq in Hb. subst b'.
    assert (Hua' : bv_unsigned (adenot E (SA b k')) =
                   (bv_unsigned (bdenot E b) + k')%Z).
    { apply (flat_u E (SA b k') w). unfold sc_flat.
      cbn [a_base a_off]. repeat split; lia. }
    cbn [a_base a_off] in Hua'.
    destruct (Z.eqb k k' && Nat.eqb n 8 && Nat.eqb w 8)%bool eqn:Hhit.
    + injection Hl as <- <-.
      apply andb_prop in Hhit as [Hhit Hw8]. apply andb_prop in Hhit as [Hkk Hn8].
      apply Z.eqb_eq in Hkk. apply Nat.eqb_eq in Hn8. apply Nat.eqb_eq in Hw8.
      subst k' n w. split; [reflexivity|].
      cbn [mem_denot e_addr e_width e_val].
      apply rdn_wbytes_hit8. lia.
    + destruct (Z.leb (k + Z.of_nat n) k' || Z.leb (k' + Z.of_nat w) k)%bool eqn:Hdis;
        [|discriminate].
      assert (Hd : (bv_unsigned (adenot E (SA b k)) + Z.of_nat n
                      <= bv_unsigned (adenot E (SA b k')))%Z
                   \/ (bv_unsigned (adenot E (SA b k')) + Z.of_nat w
                      <= bv_unsigned (adenot E (SA b k)))%Z).
      { apply orb_prop in Hdis as [Hdis|Hdis]; apply Z.leb_le in Hdis;
          [left|right]; lia. }
      specialize (IH b k n r scs Hl Hsc Hlf' Hfl).
      cbn [mem_denot e_addr e_width e_val].
      assert (Hskip : rdn segs (wbytes (mem_denot E base rest)
                                 (adenot E (SA b k'))
                                 (word_to_le_bytes w (edenot E v')))
                          (adenot E (SA b k)) n
                      = rdn segs (mem_denot E base rest) (adenot E (SA b k)) n).
      { destruct Hd as [Hd|Hd].
        - apply rdn_wbytes_below;
            [ lia | rewrite length_N_to_le_bytes; lia ].
        - apply rdn_wbytes_disjoint;
            [ rewrite length_N_to_le_bytes; lia
            | lia ]. }
      destruct r as [v|]; [destruct IH as [Hn8 IH]; split; [exact Hn8|]|];
        rewrite Hskip; exact IH.
  - destruct (sm_lookup rest b k n) as [[r0 scs0]|] eqn:Hrec; [|discriminate].
    injection Hl as <- <-.
    apply scs_denot_cons in Hsc as [Hhd Htl].
    cbn [sc_denot] in Hhd. destruct Hhd as (Hnw1 & Hnw2 & Hd).
    specialize (IH b k n r0 scs0 Hrec Htl Hlf' Hfl).
    cbn [mem_denot e_addr e_width e_val].
    assert (Hskip : rdn segs (wbytes (mem_denot E base rest)
                               (adenot E (SA b' k'))
                               (word_to_le_bytes w (edenot E v')))
                        (adenot E (SA b k)) n
                    = rdn segs (mem_denot E base rest) (adenot E (SA b k)) n).
    { destruct Hd as [Hd|Hd].
      - apply rdn_wbytes_below;
          [ lia | rewrite length_N_to_le_bytes; lia ].
      - apply rdn_wbytes_disjoint;
          [ rewrite length_N_to_le_bytes; lia | lia ]. }
    destruct r0 as [v|]; [destruct IH as [Hn8 IH]; split; [exact Hn8|]|];
      rewrite Hskip; exact IH.
Qed.

(* ------------------------------------------------------------------ *)
(* One instruction                                                     *)
(* ------------------------------------------------------------------ *)

Lemma sym_step_sound : forall E base rom ss ms i ss' scs w rds rds',
  fetch_word segs (Z_to_bv 64 (s_pc ss)) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (i, 4%Z) ->
  sym_step i ss rds = Some (ss', scs, rds') ->
  scs_denot segs base E scs ->
  st_ok E base rom ss ms ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms'
              /\ st_ok E base rom ss' ms'.
Proof.
  intros E base rom ss ms i ss' scs w rds rds' Hf He Hd Hs Hsc
    (regs & -> & Hregs & Hlf).
  set (mem := mem_denot E base (s_log ss)) in *.
  destruct i; cbn [sym_step] in Hs; try discriminate.
  - (* Lui *)
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_lui segs regs _ mem rom w rd imm Hf He Hd) |].
    eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |].
    cbn [s_regs s_log sset]. split; [| exact Hlf].
    apply regs_ok_upd; [exact Hregs | reflexivity].
  - (* Auipc *)
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_auipc segs regs _ mem rom w rd imm Hf He Hd) |].
    eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |].
    cbn [s_regs s_log sset]. split; [| exact Hlf].
    apply regs_ok_upd; [exact Hregs|].
    cbn [edenot]. symmetry. apply v_auipc_lit.
  - (* Jal *)
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_jal_link segs regs _ mem rom w rd imm Hf He Hd) |].
    eexists; split; [ f_equal; cbn [s_pc sset]; apply btgt_lit |].
    cbn [s_regs s_log sset]. split; [| exact Hlf].
    apply regs_ok_upd; [exact Hregs|].
    cbn [edenot]. symmetry. apply v_addi_lit.
  - (* Jalr *)
    destruct (sr_get (s_regs ss) rs1) as [z| | | | |] eqn:Hg; try discriminate.
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_jalr segs regs _ mem rom w rd rs1 imm Hf He Hd) |].
    eexists; split.
    + f_equal. cbn [s_pc sset]. unfold v_jalr.
      specialize (Hregs rs1) as Hg1. rewrite Hg in Hg1. cbn [edenot] in Hg1.
      rewrite Hg1. exact (jalr_tgt_lit z (bv_signed imm)).
    + cbn [s_regs s_log sset]. split; [| exact Hlf].
      apply regs_ok_upd; [exact Hregs|].
      cbn [edenot]. symmetry. apply v_addi_lit.
  - (* Load *)
    destruct (to_saddr (sr_get (s_regs ss) rs1) (bv_signed imm)) as [a|] eqn:Ha;
      [|discriminate].
    assert (Hadr : adenot E a = v_addi (getr regs rs1) (bv_signed imm))
      by (rewrite (to_saddr_denot E _ _ _ Ha), Hregs; reflexivity).
    destruct a as [ab ak]; cbn [a_base a_off] in *.
    destruct (sm_lookup (s_log ss) ab ak (msize_bytes sz))
      as [[[v|] scs0]|] eqn:Hlk; [| |discriminate].
    + (* hit: only ld *)
      destruct sz; try discriminate; destruct signed; try discriminate.
      injection Hs as <- <- <-.
      apply scs_denot_cons in Hsc as [Hfit Hsc0]. cbn [sc_denot] in Hfit.
      destruct (sm_lookup_sound base E (s_log ss) ab ak 8%nat (Some v) scs0
                  Hlk Hsc0 Hlf Hfit) as [_ Hread].
      rewrite Hadr in Hread.
      eexists; split;
        [ exact (step_ld segs regs _ mem rom w rd rs1 imm _ (edenot E v)
                   Hf He Hd Hread (bytes_le_to_Z_8 _)) |].
      eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |].
      cbn [s_regs s_log sset]. split; [| exact Hlf].
      apply regs_ok_upd; [exact Hregs | reflexivity].
    + (* miss: read the base memory into a fresh variable *)
      (* unpack the two leading side conditions once *)
      set (rv := match rds with [] => EVar (s_next ss) | e :: _ => e end) in *.
      assert (Hshape :
        scs = SCFlat (SA ab ak) (msize_bytes sz)
                :: SCReadBase (SA ab ak) (msize_bytes sz) rv :: scs0
        /\ ss' = SS (s_pc ss + 4)
                    (if bv_eqb rd 0 then s_regs ss
                     else sr_upd (s_regs ss) (ridx rd)
                            (match sz, signed with
                             | SZ4, true => mkSext32 rv
                             | _, _ => rv
                             end))
                    (s_log ss) (S (s_next ss))).
      { unfold rv; destruct rds; destruct sz; destruct signed; cbn in Hs;
          try discriminate; injection Hs as <- <- <-; split; reflexivity. }
      destruct Hshape as [-> ->].
      apply scs_denot_cons in Hsc as [Hfit Hsc1].
      apply scs_denot_cons in Hsc1 as [Hrb Hsc0].
      cbn [sc_denot] in Hfit, Hrb.
      destruct Hrb as (bs & Hrdn & Hbs).
      pose proof (sm_lookup_sound base E (s_log ss) ab ak (msize_bytes sz)
                    None scs0 Hlk Hsc0 Hlf Hfit) as Hmiss.
      rewrite Hadr in Hmiss, Hrdn.
      assert (Hread : rdn segs mem (v_addi (getr regs rs1) (bv_signed imm))
                        (msize_bytes sz) = Some bs)
        by (unfold mem; rewrite Hmiss; exact Hrdn).
      clear Hmiss Hrdn. rename Hread into Hrdn.
      pose proof (rdn_length segs mem _ _ _ Hrdn) as Hlen.
      (* every supported width, discharged against its step lemma *)
      destruct sz; destruct signed; cbn in Hs; try discriminate; clear Hs.
      * (* lbu *)
        destruct bs as [|b0 [|??]]; cbn in Hlen; try discriminate.
        rewrite bytes_le_to_Z_1 in Hbs.
        eexists; split;
          [ exact (step_lbu segs regs _ mem rom w rd rs1 imm b0 Hf He Hd Hrdn) |].
        eexists; split; [ f_equal; cbn [s_pc]; apply v_addi_lit |].
        cbn [s_regs s_log]. split; [| exact Hlf].
        apply regs_ok_upd; [exact Hregs|].
        rewrite Hbs. symmetry. apply Z_to_bv_bv_unsigned.
      * (* lhu *)
        eexists; split;
          [ exact (step_lhu segs regs _ mem rom w rd rs1 imm bs (edenot E rv)
                     Hf He Hd Hrdn Hbs) |].
        eexists; split; [ f_equal; cbn [s_pc]; apply v_addi_lit |].
        cbn [s_regs s_log]. split; [| exact Hlf].
        apply regs_ok_upd; [exact Hregs | reflexivity].
      * (* lw *)
        eexists; split;
          [ exact (step_lw segs regs _ mem rom w rd rs1 imm bs (edenot E rv)
                     Hf He Hd Hrdn Hbs) |].
        eexists; split; [ f_equal; cbn [s_pc]; apply v_addi_lit |].
        cbn [s_regs s_log]. split; [| exact Hlf].
        apply regs_ok_upd; [exact Hregs|].
        rewrite mkSext32_denot. reflexivity.
      * (* lwu *)
        eexists; split;
          [ exact (step_lwu segs regs _ mem rom w rd rs1 imm bs (edenot E rv)
                     Hf He Hd Hrdn Hbs) |].
        eexists; split; [ f_equal; cbn [s_pc]; apply v_addi_lit |].
        cbn [s_regs s_log]. split; [| exact Hlf].
        apply regs_ok_upd; [exact Hregs | reflexivity].
      * (* ld *)
        eexists; split;
          [ exact (step_ld segs regs _ mem rom w rd rs1 imm bs (edenot E rv)
                     Hf He Hd Hrdn Hbs) |].
        eexists; split; [ f_equal; cbn [s_pc]; apply v_addi_lit |].
        cbn [s_regs s_log]. split; [| exact Hlf].
        apply regs_ok_upd; [exact Hregs | reflexivity].
  - (* Store *)
    destruct sz; try discriminate;
      destruct (to_saddr (sr_get (s_regs ss) rs1) (bv_signed imm)) as [a|] eqn:Ha;
      try discriminate; injection Hs as <- <- <-;
      (assert (Hadr : adenot E a = v_addi (getr regs rs1) (bv_signed imm))
         by (rewrite (to_saddr_denot E _ _ _ Ha), Hregs; reflexivity));
      apply scs_denot_cons in Hsc as [Hfl Hsc1];
      apply scs_denot_cons in Hsc1 as [Hok _];
      cbn [sc_denot] in Hfl, Hok;
      rewrite Hadr in Hok;
      (assert (Hok' : RiscvSemantics.store_ok segs mem
                        (v_addi (getr regs rs1) (bv_signed imm)) _ = true)
         by (eapply store_ok_mono; [ apply mem_denot_grows | exact Hok ])).
    + (* sb *)
      eexists; split;
        [ exact (step_sb segs regs _ mem rom w rs1 rs2 imm Hf He Hd Hok') |].
      eexists; split.
      * f_equal; [ cbn [s_pc]; apply v_addi_lit |].
        cbn [s_log mem_denot e_addr e_width e_val].
        rewrite Hadr, (Hregs rs2). reflexivity.
      * cbn [s_regs s_log]. split; [exact Hregs|].
        cbn [log_flat]. destruct Hfl as (H1 & H2 & H3). repeat split; assumption.
    + (* sw *)
      eexists; split;
        [ exact (step_sw_val segs regs _ mem rom w rs1 rs2 imm Hf He Hd Hok') |].
      eexists; split.
      * f_equal; [ cbn [s_pc]; apply v_addi_lit |].
        cbn [s_log mem_denot e_addr e_width e_val].
        rewrite Hadr, (Hregs rs2). reflexivity.
      * cbn [s_regs s_log]. split; [exact Hregs|].
        cbn [log_flat]. destruct Hfl as (H1 & H2 & H3). repeat split; assumption.
    + (* sd *)
      eexists; split;
        [ exact (step_sd_val segs regs _ mem rom w rs1 rs2 imm Hf He Hd Hok') |].
      eexists; split.
      * f_equal; [ cbn [s_pc]; apply v_addi_lit |].
        cbn [s_log mem_denot e_addr e_width e_val].
        rewrite Hadr, (Hregs rs2). reflexivity.
      * cbn [s_regs s_log]. split; [exact Hregs|].
        cbn [log_flat]. destruct Hfl as (H1 & H2 & H3). repeat split; assumption.
  - (* OpImm *)
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_opimm_gen segs regs _ mem rom w op rd rs1 imm Hf He Hd) |].
    eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |].
    cbn [s_regs s_log sset]. split; [| exact Hlf].
    apply regs_ok_upd; [exact Hregs|].
    rewrite mkAlu_denot. cbn [edenot]. rewrite <- Hregs, sext64_lit. reflexivity.
  - (* ShiftImm *)
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_shiftimm_gen segs regs _ mem rom w op rd rs1 shamt Hf He Hd) |].
    eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |].
    cbn [s_regs s_log sset]. split; [| exact Hlf].
    apply regs_ok_upd; [exact Hregs|].
    rewrite mkAlu_denot. cbn [edenot]. rewrite <- Hregs, zext64_lit. reflexivity.
  - (* Op *)
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_op_gen segs regs _ mem rom w op rd rs1 rs2 Hf He Hd) |].
    eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |].
    cbn [s_regs s_log sset]. split; [| exact Hlf].
    apply regs_ok_upd; [exact Hregs|].
    rewrite mkAlu_denot. rewrite <- !Hregs. reflexivity.
  - (* OpImm32 *)
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_opimm32_gen segs regs _ mem rom w rd rs1 imm Hf He Hd) |].
    eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |].
    cbn [s_regs s_log sset]. split; [| exact Hlf].
    apply regs_ok_upd; [exact Hregs|].
    cbn [edenot]. rewrite <- Hregs, (sext32_low32 imm). reflexivity.
  - (* ShiftImm32 *)
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_shiftimm32_gen segs regs _ mem rom w op rd rs1 shamt Hf He Hd) |].
    eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |].
    cbn [s_regs s_log sset]. split; [| exact Hlf].
    apply regs_ok_upd; [exact Hregs|].
    cbn [edenot]. rewrite <- Hregs, (zext32_low32 shamt). reflexivity.
  - (* Op32 *)
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_op32_gen segs regs _ mem rom w op rd rs1 rs2 Hf He Hd) |].
    eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |].
    cbn [s_regs s_log sset]. split; [| exact Hlf].
    apply regs_ok_upd; [exact Hregs|].
    cbn [edenot]. rewrite <- !Hregs. reflexivity.
  - (* Mul *)
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_mul_gen segs regs _ mem rom w op rd rs1 rs2 Hf He Hd) |].
    eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |].
    cbn [s_regs s_log sset]. split; [| exact Hlf].
    apply regs_ok_upd; [exact Hregs|].
    cbn [edenot]. rewrite <- !Hregs. reflexivity.
  - (* Mul32 *)
    injection Hs as <- <- <-.
    eexists; split; [ exact (step_mul32_gen segs regs _ mem rom w op rd rs1 rs2 Hf He Hd) |].
    eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |].
    cbn [s_regs s_log sset]. split; [| exact Hlf].
    apply regs_ok_upd; [exact Hregs|].
    cbn [edenot]. rewrite <- !Hregs. reflexivity.
Qed.

(* ######################################################################### *)
(* 4. The executor                                                           *)
(* ######################################################################### *)

(** Run from [ss]'s pc for at most [fuel] instructions.  [dirs] is the
    caller's branch script: one boolean per [Branch] encountered, saying
    which way to go; the assumed path condition is recorded in the
    side-condition list.  Anything else that [sym_step] declines (an
    unrecognised address shape, a partially-overlapping reload, [ecall],
    a compressed encoding, an unresolvable [jalr]) stops the run,
    returning the state AT that instruction. *)
Fixpoint sym_exec (fuel : nat) (dirs : list bool) (rds : list expr)
                  (ss : sym_state) (acc : list sidecond)
  : sym_state * list sidecond :=
  match fuel with
  | O => (ss, acc)
  | S f =>
      match fetch_word segs (Z_to_bv 64 (s_pc ss)) with
      | None => (ss, acc)
      | Some w =>
          if is_ecall w then (ss, acc) else
          match decode_any w with
          | None => (ss, acc)
          | Some (i, sz) =>
              if negb (Z.eqb sz 4) then (ss, acc) else
              match i with
              | Branch c rs1 rs2 imm =>
                  match dirs with
                  | [] => (ss, acc)
                  | t :: dirs' =>
                      sym_exec f dirs' rds
                        (sjump ss (if t then (s_pc ss + bv_signed imm)%Z
                                   else (s_pc ss + 4)%Z))
                        (SCBr t c (sr_get (s_regs ss) rs1)
                                  (sr_get (s_regs ss) rs2) :: acc)
                  end
              | _ =>
                  match sym_step i ss rds with
                  | Some (ss', scs, rds') => sym_exec f dirs rds' ss' (scs ++ acc)
                  | None => (ss, acc)
                  end
              end
          end
      end
  end.

(** The accumulator only grows, so side conditions proved for the RESULT
    list cover every assumption made along the way. *)
Lemma sym_exec_acc : forall fuel dirs rds ss acc,
  exists pre, snd (sym_exec fuel dirs rds ss acc) = pre ++ acc.
Proof.
  induction fuel as [|f IH]; intros dirs rds ss acc; [exists []; reflexivity|].
  cbn [sym_exec].
  destruct (fetch_word segs (Z_to_bv 64 (s_pc ss))) as [w|]; [|exists []; reflexivity].
  destruct (is_ecall w); [exists []; reflexivity|].
  destruct (decode_any w) as [[i sz]|] eqn:Hdec; [|exists []; reflexivity].
  destruct (Z.eqb sz 4); cbn [negb]; [|exists []; reflexivity].
  destruct i;
    try (match goal with
         | |- context [ sym_step ?ii ss rds ] =>
             destruct (sym_step ii ss rds) as [[[ss2 scs2] rds2]|] eqn:Hstep;
               [ destruct (IH dirs rds2 ss2 (scs2 ++ acc)) as [pre Hpre];
                 exists (pre ++ scs2); rewrite <- app_assoc; exact Hpre
               | exists []; reflexivity ]
         end).
  (* Branch *)
  destruct dirs as [|t dirs']; [exists []; reflexivity|].
  destruct (IH dirs' rds (sjump ss (if t then (s_pc ss + bv_signed imm)%Z
                                else (s_pc ss + 4)%Z))
                     (SCBr t c (sr_get (s_regs ss) rs1) (sr_get (s_regs ss) rs2) :: acc))
    as [pre Hpre].
  exists (pre ++ [SCBr t c (sr_get (s_regs ss) rs1) (sr_get (s_regs ss) rs2)]).
  rewrite <- app_assoc. exact Hpre.
Qed.

Lemma scs_denot_app : forall base E l1 l2,
  scs_denot segs base E (l1 ++ l2) ->
  scs_denot segs base E l1 /\ scs_denot segs base E l2.
Proof.
  intros base E l1 l2 H. unfold scs_denot in *.
  split; apply Forall_forall; intros x Hx;
    rewrite Forall_forall in H; apply H, in_or_app; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* THE SOUNDNESS THEOREM                                               *)
(* ------------------------------------------------------------------ *)

(** If the executor reaches [ss'] from [ss] and every side condition it
    assumed holds under the valuation [E], then the concrete machine
    really does reach a state described by [ss'] — INCLUDING its memory,
    which is the base memory with the symbolic store log layered on.

    [sym_exec ... = (ss', scs)] is a CLOSED equation, checked by
    [vm_compute]. *)
Theorem sym_exec_sound : forall fuel dirs rds ss acc ss' scs E base rom ms,
  sym_exec fuel dirs rds ss acc = (ss', scs) ->
  scs_denot segs base E scs ->
  st_ok E base rom ss ms ->
  exists ms', msteps segs ms ms' /\ st_ok E base rom ss' ms'.
Proof.
  induction fuel as [|f IH]; intros dirs rds ss acc ss' scs E base rom ms Hex Hsc Hst.
  { cbn in Hex. injection Hex as <- <-. exists ms. split; [apply mst_refl|exact Hst]. }
  assert (Hstop : (ss, acc) = (ss', scs) ->
                  exists ms', msteps segs ms ms' /\ st_ok E base rom ss' ms').
  { intro HX. injection HX as <- <-. exists ms. split; [apply mst_refl|exact Hst]. }
  cbn [sym_exec] in Hex.
  destruct (fetch_word segs (Z_to_bv 64 (s_pc ss))) as [w|] eqn:Hf; [|exact (Hstop Hex)].
  destruct (is_ecall w) eqn:He; [exact (Hstop Hex)|].
  destruct (decode_any w) as [[i sz]|] eqn:Hd; [|exact (Hstop Hex)].
  destruct (Z.eqb sz 4) eqn:Hsz; cbn [negb] in Hex; [|exact (Hstop Hex)].
  apply Z.eqb_eq in Hsz. subst sz.
  destruct i;
    try (match type of Hex with
         | context [ sym_step ?ii ss rds ] =>
             destruct (sym_step ii ss rds) as [[[ss2 scs2] rds2]|] eqn:Hstep;
               [|exact (Hstop Hex)];
             destruct (sym_exec_acc f dirs rds2 ss2 (scs2 ++ acc)) as [pre Hpre];
             rewrite Hex in Hpre; cbn [snd] in Hpre; subst scs;
             assert (Hsc2 : scs_denot segs base E scs2)
               by (apply scs_denot_app in Hsc as [_ Hsc];
                   apply scs_denot_app in Hsc as [Hsc _]; exact Hsc);
             assert (Hsc' : scs_denot segs base E (pre ++ (scs2 ++ acc)))
               by exact Hsc;
             destruct (sym_step_sound E base rom ss ms ii ss2 scs2 w rds rds2
                         Hf He Hd Hstep Hsc2 Hst)
               as (msA & HstepA & HstA);
             destruct (IH dirs rds2 ss2 (scs2 ++ acc) ss' _ E base rom msA
                         Hex Hsc' HstA)
               as (msB & HmsB & HstB);
             exists msB; split; [| exact HstB];
             eapply mst_step;
               [ destruct Hst as (rr & -> & _); reflexivity
               | exact HstepA | exact HmsB ]
         end).
  (* Branch: the executor consumed one caller-supplied direction. *)
  destruct dirs as [|t dirs']; [exact (Hstop Hex)|].
  destruct Hst as (regs & -> & Hregs & Hlf).
  destruct (sym_exec_acc f dirs' rds
              (sjump ss (if t then (s_pc ss + bv_signed imm)%Z else (s_pc ss + 4)%Z))
              (SCBr t c (sr_get (s_regs ss) rs1) (sr_get (s_regs ss) rs2) :: acc))
    as [pre Hpre].
  rewrite Hex in Hpre. cbn [snd] in Hpre. subst scs.
  assert (Hhd : sc_denot segs base E
                  (SCBr t c (sr_get (s_regs ss) rs1) (sr_get (s_regs ss) rs2))).
  { apply scs_denot_app in Hsc as [_ Hsc]. inversion Hsc; assumption. }
  cbn [sc_denot] in Hhd.
  rewrite <- !Hregs in Hhd.
  assert (HstA : st_ok E base rom
                   (sjump ss (if t then (s_pc ss + bv_signed imm)%Z else (s_pc ss + 4)%Z))
                   (mkst regs (if t then btgt (Z_to_bv 64 (s_pc ss)) (bv_signed imm)
                               else v_addi (Z_to_bv 64 (s_pc ss)) 4)
                         (mem_denot E base (s_log ss)) rom)).
  { eexists; split; [| split; [exact Hregs | exact Hlf]].
    cbn [s_pc s_log sjump]. destruct t; [rewrite btgt_lit | rewrite v_addi_lit]; reflexivity. }
  destruct (IH dirs' rds _ _ ss' _ E base rom _ Hex Hsc HstA) as (msB & HmsB & HstB).
  exists msB. split; [| exact HstB].
  eapply mst_step; [ reflexivity | | exact HmsB ].
  destruct t.
  - exact (step_branch_tk_gen segs regs _ (mem_denot E base (s_log ss)) rom
             w c rs1 rs2 imm Hf He Hd Hhd).
  - exact (step_branch_ft_gen segs regs _ (mem_denot E base (s_log ss)) rom
             w c rs1 rs2 imm Hf He Hd Hhd).
Qed.

(** Continuation form — the shape a per-binary proof actually uses:
    execute a block reflectively, then keep going with the tactic layer
    (or the shape library) from the resulting state. *)
Lemma sym_exec_msteps : forall fuel dirs rds ss ss' scs E base rom ms,
  sym_exec fuel dirs rds ss [] = (ss', scs) ->
  scs_denot segs base E scs ->
  st_ok E base rom ss ms ->
  exists ms', msteps segs ms ms' /\ st_ok E base rom ss' ms'.
Proof. intros. eapply sym_exec_sound; eauto. Qed.

(** ** The FACTORABLE form

    [sym_exec_sound]/[sym_exec_msteps] hand back an EXISTENTIAL machine
    state together with an [st_ok] describing it.  That is the right
    thing for a tactic that immediately consumes both ([SymTac]'s
    [sym_block] destructs them into the goal it is standing in), but it
    is the wrong thing for a lemma STATEMENT: [st_ok] hides the exit
    register file under one more existential, so the caller cannot name
    it in a conclusion.

    Unfolding [st_ok] once puts the register file in front, which is
    what a per-iteration loop-body lemma needs:

      Lemma body : <pre> ->
        exists R, <facts about R> /\ msteps segs ms (mkst R pc' mem' rom).

    Now the block's exit register file IS the lemma's witness, the
    caller [destruct]s the lemma at the top of the enclosing proof, and
    [R] stays in scope for the whole of it.  That is exactly the shape
    [DrainAlg]'s [Hread] hypothesis and a Hoare loop rule ask for, and
    exactly what the pre-[sym_block] [stepiv] style could express only
    because its exit register file was a concrete [regupd] chain.

    [log_flat] is deliberately NOT exported: it is an internal
    invariant of one executor run (a following block starts from an
    EMPTY log, where it is [True]), and carrying it would put a second
    conjunct into every factored statement for nothing. *)
Theorem sym_exec_ex : forall fuel dirs rds ss acc ss' scs E base rom ms,
  sym_exec fuel dirs rds ss acc = (ss', scs) ->
  scs_denot segs base E scs ->
  st_ok E base rom ss ms ->
  exists R, regs_ok E (s_regs ss') R
         /\ msteps segs ms (mkst R (Z_to_bv 64 (s_pc ss'))
                                 (mem_denot E base (s_log ss')) rom).
Proof.
  intros fuel dirs rds ss acc ss' scs E base rom ms Hex Hsc Hst.
  destruct (sym_exec_sound fuel dirs rds ss acc ss' scs E base rom ms Hex Hsc Hst)
    as (ms' & Hms & (R & Heq & Hregs & _)).
  exists R. split; [exact Hregs|]. rewrite <- Heq. exact Hms.
Qed.

End WithSegs.

(* ######################################################################### *)
(* 5. Tactic layer                                                           *)
(* ######################################################################### *)

(** Normalize an [edenot] result into the [v_*] value shapes the rest of
    the library (StepTac's [sp_norm], [bveq], [getr_resolve]) expects. *)
End WithFP1.
Ltac sym_val_norm :=
  cbn [edenot sr_get nth ridx bv_eqb s_regs s_pc];
  rewrite ?alu_add, ?alu_sub, ?alu_and, ?alu_or, ?alu_xor,
          ?alu_slt, ?alu_sltu, ?alu_sll, ?alu_srl, ?alu_sra.
