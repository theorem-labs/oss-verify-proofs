(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/plain_halts_any_exit/PropExec.v, SHA-256
   5f5836ef8da63efc4f772bf9d38786162d7f471d6e97fbf1560cba36db21ad37; the library's path; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/plain_halts_any_exit/PropExec.v, SHA-256
   f3e4bbbd14e9a9956c276c71e6014e93d5eec758112613cbc306712038c806e5; with the module paths of this target. *)
(** * Common.PropExec — propositional symbolic-execution engine.

    Image-INDEPENDENT proof infrastructure: a propositional single-step engine ([mkst]/[getr]/[regupd], value shapes
    [v_addi]/[v_mul]/[v_andi], conditions [c_lts]/[c_eq], the step lemma of jalr, [step_jalr_gen]) together with the
    layout/read lemmas needed to drive a symbolic argv-byte read.

    Built on stdpp-bitvector and the RISC-V ISA semantics in
    semantics: machine values are [word = bv 64], register indices are
    [reg = bv 5], bytes are [byte = bv 8].  The decode hypotheses are
    over [DecodeC.decode_any] (instruction AST + size), the
    value shapes are [Z_to_bv 64] of plain-[Z] expressions over
    [bv_unsigned]/[bv_signed], and there are no branch/jump alignment
    side conditions — the ISA model has no alignment check. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit Require Import PlacementSearch.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Import ListNotations.
Open Scope bv_scope.
(* this copy's own header lines, kept verbatim *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac bvwf_has_var t := match t with context [?x] => is_var x end.
Ltac solve_BvWf_fast :=
  lazymatch goal with
  | |- BvWf ?n ?v =>
      tryif bvwf_has_var v then fail else
      tryif bvwf_has_var n then fail else
      tryif has_evar v then fail else
      tryif has_evar n then fail else
      (vm_compute; exact I)
  end.
#[global] Hint Extern 9 (BvWf _ _) => solve_BvWf_fast : typeclass_instances.

Ltac noncert_clear_all := repeat match goal with H : _ |- _ => clear H end.
Ltac noncert_goal_has_var :=
  match goal with |- ?G => match G with context [?x] => is_var x end end.
Ltac lia ::=
  tryif noncert_goal_has_var then (Zify.zify; xlia zchecker)
  else first [ solve [noncert_clear_all; Zify.zify; xlia zchecker]
             | Zify.zify; xlia zchecker ].
Ltac nia ::=
  tryif noncert_goal_has_var then (Zify.zify; xnia zchecker)
  else first [ solve [noncert_clear_all; Zify.zify; xnia zchecker]
             | Zify.zify; xnia zchecker ].

(* ================================================================= *)
(* State constructors and register helpers                           *)
(* ================================================================= *)

(** The state shape every per-instruction step lemma is stated at.  It
    PINS the four fields no integer instruction touches — no pending
    syscall, no live LR/SC reservation, an empty FP register file and
    a cleared fcsr, all of them exactly what [Run.init_machine_state]
    starts from.  Pinning rather than quantifying is what keeps the
    step lemmas' statements (and so the example proofs) unchanged as
    the machine state grows: an integer instruction PRESERVES these
    fields, so a lemma of the form [step (mkst ...) = MachineOk
    (mkst ...)] stays true and stays provable by computation. *)
(* FP-STATE GENERALIZATION: the FP register file and fcsr are carried by an
   ambient typeclass instance [fx : FPState], so every lemma below is
   polymorphic in the (integer-instruction-preserved) FP state instead
   of pinning it to the initial one.  [fx0] is the FP state at process
   entry.  Files using [mkst] must work inside
   [Section ... Context {fx : FPState}.] or name an instance. *)
Class FPState := mkFP { fp_regs : bvmap 5 word; fp_csr : bv 32 }.
Definition fx0 : FPState := mkFP bvmap_empty (Z_to_bv 32 0).

Definition mkst `{fx : FPState} (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte) : machine_state :=
  {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
     ms_svc_pending := None; ms_resv := None; ms_fcsr := fp_csr;
     ms_mem := mem; ms_rom := rom |}.

Section WithFP1.
Context {fx : FPState}.

(** The register file is a [bvmap 5 word], the same representation the
    ISA core ([Sem.core]) uses; [getr] mirrors [Sem.rget] (x0 forced to
    0, missing keys read as 0 via [reg_get]) and [regupd] is a plain
    map update.  Register-file equalities are STRUCTURAL map equalities
    — no functional extensionality involved. *)
Definition getr (regs : bvmap 5 word) (r : reg) : word :=
  if bv_eqb r 0 then Z_to_bv 64 0 else reg_get regs r.
Definition regupd (regs : bvmap 5 word) (r : reg) (v : word) : bvmap 5 word :=
  bvmap_set r v regs.

(* ================================================================= *)
(* Small conversion helpers (all definitional)                       *)
(* ================================================================= *)

Lemma bv_eqb0_is_x0 : forall r : reg, bv_eqb r 0 = is_x0 r.
Proof. reflexivity. Qed.

Lemma bv_wrap64_mod : forall z : Z, bv_wrap 64 z = (z mod 2^64)%Z.
Proof. reflexivity. Qed.

Lemma bv_eqb_refl : forall {n} (a : bv n), bv_eqb a a = true.
Proof. intros n a. unfold bv_eqb. apply Z.eqb_refl. Qed.

Lemma bv_eqb_neq : forall {n} (a b : bv n), a <> b -> bv_eqb a b = false.
Proof.
  intros n a b Hne. unfold bv_eqb. apply Z.eqb_neq.
  intro Hu. apply Hne. apply bv_eq. exact Hu.
Qed.

(** The argument registers of the raw ecall record, as [reg] indices. These collapse the [Z_to_bv 5 (10 + Z.of_nat k)]
   index shape (from [reg_get regs (10 + k)]) to the literal [reg] a0/a1/a2. Kept here (below every Common sim/exec
   file) so all of them — and the FileSim-based examples — reuse a single copy instead of the inline [assert (E1k : ...)
   by (apply bv_eq; reflexivity)] boilerplate. *)
Lemma arg_reg_0 : Z_to_bv 5 (10 + Z.of_nat 0) = (10 : reg).
Proof. apply bv_eq. reflexivity. Qed.
Lemma arg_reg_1 : Z_to_bv 5 (10 + Z.of_nat 1) = (11 : reg).
Proof. apply bv_eq. reflexivity. Qed.
Lemma arg_reg_2 : Z_to_bv 5 (10 + Z.of_nat 2) = (12 : reg).
Proof. apply bv_eq. reflexivity. Qed.

(* ================================================================= *)
(* Value shapes (Z normal forms over bv_unsigned/bv_signed)          *)
(* ================================================================= *)

Definition v_addi (x : word) (imm : Z) : word := Z_to_bv 64 (bv_unsigned x + imm).
Definition v_mul (x y : word) : word := Z_to_bv 64 (bv_unsigned x * bv_unsigned y).
Definition v_andi (x : word) (imm : Z) : word := Z_to_bv 64 (Z.land (bv_unsigned x) (bv_wrap 64 imm)).

Definition c_eq (x y : word) : bool := bv_eqb x y.
Definition c_lts (x y : word) : bool := bv_lts x y.

(* jalr target: (rs1 + imm) with bit 0 cleared *)
Definition jalr_tgtZ (x : word) (imm : Z) : Z := Z.land (bv_unsigned x + imm) (-2).
Definition jalr_tgt (x : word) (imm : Z) : word := Z_to_bv 64 (jalr_tgtZ x imm).

(* ================================================================= *)
(* Memory read/write mirrors                                         *)
(* ================================================================= *)

Definition seg_rom (segs : list Segment) : word -> option byte :=
  fun addr => match memory_read segs addr 1 with Some (b :: _) => Some b | _ => None end.

Fixpoint rdn (segs : list Segment) (mem : word -> option byte) (a : word) (n : nat) : option (list byte) :=
  match n with
  | O => Some []
  | S n' =>
    match (match mem a with Some b => Some b | None => seg_rom segs a end) with
    | Some b => match rdn segs mem (a+1) n' with Some rest => Some (b :: rest) | None => None end
    | None => None
    end
  end.

(* ================================================================= *)
(* Per-width range views (unfolding [bv_modulus] to literals)        *)
(* ================================================================= *)

Lemma u64_range : forall x : word, (0 <= bv_unsigned x < 2^64)%Z.
Proof. intro x. exact (bv_unsigned_in_range _ x). Qed.

Lemma u8_range : forall b : byte, (0 <= bv_unsigned b < 256)%Z.
Proof. intro b. exact (bv_unsigned_in_range _ b). Qed.

(* ================================================================= *)
(* Value bridges: the exec-produced bv expressions equal the v_*     *)
(* normal forms.                                                     *)
(* ================================================================= *)

Lemma b_addsext : forall (a : word) {n} (imm : bv n),
  a + sext 64 imm = v_addi a (bv_signed imm).
Proof.
  intros. apply bv_eq. unfold v_addi, sext.
  rewrite bv_add_unsigned, bv_sign_extend_unsigned, Z_to_bv_unsigned.
  apply bv_wrap_add_idemp_r.
Qed.

Lemma b_npc4 : forall p : word, p + Z_to_bv 64 4 = v_addi p 4.
Proof.
  intros. apply bv_eq. unfold v_addi.
  rewrite bv_add_unsigned, !Z_to_bv_unsigned.
  apply bv_wrap_add_idemp_r.
Qed.

(* ================================================================= *)
(* The bridge for jalr *)
(* ================================================================= *)

Lemma Z_land_m2_wrap : forall z,
  Z.land (bv_wrap 64 z) (bv_wrap 64 (-2)) = bv_wrap 64 (Z.land z (-2)).
Proof.
  intro z. rewrite !bv_wrap64_mod.
  apply Z.bits_inj'. intros k Hk.
  rewrite Z.land_spec.
  destruct (Z.lt_ge_cases k 64) as [Hlt|Hge].
  - rewrite !Z.mod_pow2_bits_low by lia.
    rewrite Z.land_spec. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia.
    apply andb_false_r.
Qed.

Lemma b_jalr : forall (a : word) (imm : bv 12),
  bv_and (a + sext 64 imm) (bv_not (Z_to_bv 64 1)) = jalr_tgt a (bv_signed imm).
Proof.
  intros. rewrite b_addsext. apply bv_eq.
  unfold jalr_tgt, jalr_tgtZ, v_addi.
  rewrite bv_and_unsigned, bv_not_unsigned, !Z_to_bv_unsigned.
  change (bv_wrap 64 1) with 1%Z.
  change (Z.lnot 1) with (-2)%Z.
  apply Z_land_m2_wrap.
Qed.

End WithFP1.

Ltac step_pipeline Hfetch Hecall Hdecode :=
  unfold RiscvSemantics.step, RiscvSemantics.step_accesses;
  cbn [ms_pc ms_pc_val mkst];
  rewrite Hfetch;
  cbv beta iota;
  unfold RiscvSemantics.drop_access_report,
    RiscvSemantics.decode_exec_accesses;
  rewrite Hecall;
  cbv beta iota;
  rewrite Hdecode;
  cbv beta iota zeta delta
    [RiscvSemantics.interp_eff_accesses
     RiscvSemantics.width_bytes RiscvSemantics.width_bytesZ
     Sem.exec Sem.load_val Sem.store_val
     Sem.rget Sem.rset Sem.with_regs Sem.with_pc Sem.with_resv
     Sem.inval_resv Sem.w0 Sem.w1
     Sem.c_regs Sem.c_fregs Sem.c_pc Sem.c_fcsr Sem.c_resv
     ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom mkst];
  rewrite ?bv_eqb0_is_x0.

Section WithFP2.
Context {fx : FPState}.

(* ================================================================= *)
(* Jumps *)
(* ================================================================= *)

(** General Jalr: rd := pc + 4 (unless rd = x0), jump to the masked
    target.  No alignment side condition (the ISA model has no check). *)
Lemma step_jalr_gen : forall segs regs pc mem rom w rd rs1 (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Jalr rd rs1 imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_addi pc 4))
                  (jalr_tgt (getr regs rs1) (bv_signed imm)) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs1 imm Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  destruct (is_x0 rs1); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_jalr, ?b_npc4; reflexivity.
Qed.

(* ================================================================= *)
(* Register-file helpers                                             *)
(* ================================================================= *)

Lemma getr_same : forall regs (r : reg) v, r <> 0 -> getr (regupd regs r v) r = v.
Proof.
  intros regs r v H. unfold getr, regupd, reg_get.
  rewrite (bv_eqb_neq r 0 H), bvmap_get_set_same. reflexivity.
Qed.

Lemma getr_other : forall regs (r : reg) v r', r' <> r ->
  getr (regupd regs r v) r' = getr regs r'.
Proof.
  intros regs r v r' H. unfold getr, regupd, reg_get.
  destruct (bv_eqb r' 0); [reflexivity|].
  rewrite bvmap_get_set_other by congruence. reflexivity.
Qed.

Lemma getr_nz : forall regs (r : reg), r <> 0 -> getr regs r = reg_get regs r.
Proof.
  intros regs r H. unfold getr. rewrite (bv_eqb_neq r 0 H). reflexivity.
Qed.

Lemma regupd_other : forall regs (r : reg) v r', r' <> r ->
  reg_get (regupd regs r v) r' = reg_get regs r'.
Proof.
  intros regs r v r' H. unfold regupd, reg_get.
  rewrite bvmap_get_set_other by congruence. reflexivity.
Qed.

Lemma regupd_same : forall regs (r : reg) v, reg_get (regupd regs r v) r = v.
Proof.
  intros. unfold regupd, reg_get. rewrite bvmap_get_set_same. reflexivity.
Qed.

End WithFP2.

Section WithFP3.
Context {fx : FPState}.

(* ================================================================= *)
(* Stack memory reads                                                *)
(* ================================================================= *)

Lemma nth_error_skipn_cons : forall {A} (bs : list A) d, (d < length bs)%nat ->
  exists b, nth_error bs d = Some b /\ skipn d bs = b :: skipn (S d) bs.
Proof.
  intros A bs. induction bs as [|x bs IH]; intros d Hd; [cbn in Hd; lia|].
  destruct d as [|d'].
  - exists x. split; reflexivity.
  - cbn [length] in Hd. destruct (IH d' ltac:(lia)) as [b [H1 H2]].
    exists b. split; [exact H1|]. cbn [skipn]. exact H2.
Qed.

Lemma u_add1 : forall a : word, (bv_unsigned a + 1 < 2^64)%Z ->
  bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z.
Proof.
  intros a Ha. rewrite bv_add_unsigned.
  change (bv_unsigned (1 : word)) with 1%Z.
  rewrite bv_wrap64_mod. apply Z.mod_small.
  pose proof (u64_range a). lia.
Qed.

(** The address walk is a wrapping [bv] add, so the read lemmas need
    the (always trivially satisfied in practice) no-overflow bound
    [sp + length bytes < 2^64]. *)
Lemma rdn_stack : forall segs sp bytes k addr,
  (bv_unsigned sp <= bv_unsigned addr)%Z ->
  (Z.to_nat (bv_unsigned addr - bv_unsigned sp) + k <= length bytes)%nat ->
  (bv_unsigned sp + Z.of_nat (length bytes) < 2^64)%Z ->
  rdn segs (stack_to_mem sp bytes) addr k =
  Some (firstn k (skipn (Z.to_nat (bv_unsigned addr - bv_unsigned sp)) bytes)).
Proof.
  intros segs sp bytes k. induction k as [|k IH]; intros addr Hsp Hlen Hnw.
  - cbn. reflexivity.
  - cbn [rdn].
    destruct (nth_error_skipn_cons bytes (Z.to_nat (bv_unsigned addr - bv_unsigned sp)) ltac:(lia)) as [b [Hnth Hskip]].
    unfold stack_to_mem.
    assert (Hle : Z.leb (bv_unsigned sp) (bv_unsigned addr) = true) by (apply Z.leb_le; lia).
    rewrite Hle.
    assert (Hlt : Z.ltb (bv_unsigned addr - bv_unsigned sp) (Z.of_nat (length bytes)) = true)
      by (apply Z.ltb_lt; lia).
    rewrite Hlt. rewrite Hnth.
    assert (Hu1 : bv_unsigned (addr + 1) = (bv_unsigned addr + 1)%Z) by (apply u_add1; lia).
    rewrite IH by lia.
    rewrite Hskip.
    replace (Z.to_nat (bv_unsigned (addr + 1) - bv_unsigned sp))
      with (S (Z.to_nat (bv_unsigned addr - bv_unsigned sp))) by lia.
    reflexivity.
Qed.

Lemma rdn_ext : forall segs k m1 m2 (a : word),
  (bv_unsigned a + Z.of_nat k <= 2^64)%Z ->
  (forall x : word, (bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat k)%Z -> m1 x = m2 x) ->
  rdn segs m1 a k = rdn segs m2 a k.
Proof.
  intros segs k. induction k as [|k IH]; intros m1 m2 a Hnw Hext; [reflexivity|].
  cbn [rdn].
  rewrite (Hext a ltac:(pose proof (u64_range a); lia)).
  destruct k as [|k'].
  - reflexivity.
  - assert (Hu1 : bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z) by (apply u_add1; lia).
    rewrite (IH m1 m2 (a+1) ltac:(lia)
              ltac:(intros x Hx; apply Hext; lia)).
    reflexivity.
Qed.

(* ================================================================= *)
(* Stack layout decomposition                                        *)
(* ================================================================= *)

Lemma length_n_to_le_8 : forall v : word, length (word_le8 v) = 8%nat.
Proof. reflexivity. Qed.

Lemma length_flat_map_le8 : forall l : list word, length (flat_map word_le8 l) = (8 * length l)%nat.
Proof.
  induction l as [|x l IH]; [reflexivity|].
  cbn [flat_map length]. rewrite length_app, IH, length_n_to_le_8. lia.
Qed.

(** The nat-valued companion of [Run.total_arg_bytes]: the spec states
    its bound in [Z], but the stack-image length arithmetic below lives
    in [nat] with [length], so the splitting lemmas use this form and
    [total_arg_bytes_Z] bridges to the spec's bound. *)
Definition total_arg_bytes_nat (args : list (list byte)) : nat :=
  fold_right (fun a acc => length a + 1 + acc)%nat 0%nat args.

Lemma total_arg_bytes_Z : forall l,
  total_arg_bytes l = Z.of_nat (total_arg_bytes_nat l).
Proof.
  induction l as [|x l IH]; [reflexivity|].
  cbv [total_arg_bytes total_arg_bytes_nat] in *. cbn [fold_right].
  rewrite IH. lia.
Qed.

Lemma length_flatten_strings : forall l, length (flatten_strings l) = total_arg_bytes_nat l.
Proof.
  induction l as [|x l IH]; [reflexivity|].
  cbv [flatten_strings total_arg_bytes_nat] in *. cbn [flat_map fold_right].
  rewrite length_app, IH. rewrite length_app. cbn [length]. lia.
Qed.

Lemma len_word_nat : forall {A} (l : list A), len_word l = nat_to_word (length l).
Proof. reflexivity. Qed.

Lemma word1_nat : (1 : word) = nat_to_word 1.
Proof. apply bv_eq. reflexivity. Qed.

Lemma word_add_0 : forall a : word, a + nat_to_word 0 = a.
Proof.
  intro a. apply bv_eq. unfold nat_to_word.
  rewrite bv_add_unsigned, Z_to_bv_unsigned.
  change (bv_wrap 64 (Z.of_nat 0)) with 0%Z.
  rewrite Z.add_0_r. apply bv_wrap_bv_unsigned.
Qed.

Lemma nat_to_word_merge : forall m k : nat,
  nat_to_word m + nat_to_word k = nat_to_word (m + k).
Proof.
  intros m k. apply bv_eq. unfold nat_to_word.
  rewrite bv_add_unsigned, !Z_to_bv_unsigned.
  rewrite bv_wrap_add_idemp_l, bv_wrap_add_idemp_r.
  f_equal. lia.
Qed.

Lemma nat_to_word_add_merge : forall (a : word) (m k : nat),
  a + nat_to_word m + nat_to_word k = a + nat_to_word (m + k).
Proof.
  intros a m k.
  rewrite <- (assoc_L bv_add).
  rewrite nat_to_word_merge. reflexivity.
Qed.

Lemma string_addrs_fst_structure : forall strs (base : word),
  fst (string_addrs base strs) =
  match strs with
  | [] => []
  | s :: rest => base :: fst (string_addrs (base + len_word s + 1) rest)
  end.
Proof.
  intros strs base. destruct strs as [|s rest]; [reflexivity|].
  cbn [string_addrs].
  destruct (string_addrs (base + len_word s + 1) rest) as [ptrs fin] eqn:E.
  reflexivity.
Qed.

Lemma string_addrs_pair : forall strs (base : word),
  string_addrs base strs = (fst (string_addrs base strs), base + nat_to_word (total_arg_bytes_nat strs)).
Proof.
  induction strs as [|s rest IH]; intro base.
  - cbn. rewrite word_add_0. reflexivity.
  - cbn [string_addrs].
    rewrite (IH (base + len_word s + 1)).
    cbn [fst]. f_equal.
    rewrite len_word_nat, word1_nat, !nat_to_word_add_merge.
    cbv [total_arg_bytes_nat]. cbn [fold_right]. f_equal. f_equal. lia.
Qed.

Lemma length_string_addrs_fst : forall strs (base : word),
  length (fst (string_addrs base strs)) = length strs.
Proof.
  induction strs as [|s rest IH]; intro base; [reflexivity|].
  rewrite string_addrs_fst_structure. cbn [length]. rewrite IH. reflexivity.
Qed.

(** The image IS the block.  [Run.entry_stack_image] is
    [StackLayout.build_stack_bytes] at the launch's own auxv facts, so
    a read-back lemma can be stated against either; this is the step
    between the two, and it is a conversion. *)
Lemma entry_stack_image_block : forall inp mbase ph entry (sp : word) draw,
  entry_stack_image inp mbase ph entry sp draw
  = build_stack_bytes (launch_auxv inp sp mbase) ph entry sp (ed_top draw)
      (in_argv inp) (in_envp inp) (in_execfn inp)
      (in_uid inp) (in_gid inp) (in_hwcap inp) draw.
Proof. reflexivity. Qed.

(** CONFIG_RSEQ is the one launch fact that moves the vector's length,
    and [Run.launch_auxv] copies it straight out of the kernel build.
    Named so the length arithmetic below can state its premises over
    [State.kb_rseq], which is what [Run.launch_sp_hi] reads. *)
Lemma la_rseq_launch_auxv : forall inp mbase (sp : word),
  la_rseq (launch_auxv inp sp mbase) = kb_rseq (in_kernel inp).
Proof. reflexivity. Qed.

(** THE ENTRY STACK IMAGE IS EXACTLY [ed_top - sp] BYTES.

    [Run.entry_stack_image] lays Linux's own block, from the entry stack pointer up to the stack VMA's end
    ([setup_arg_pages], fs/exec.c, Linux v6.18.46), so its size is not something a closed form bounds — it IS the
    distance between the two ends. [Run] cannot prove that itself: the layout arithmetic lives here.

    The one thing to check is the pad.  [StackLayout.block_pad_len] is
    "whatever is left over", clamped at 0 by [Z.to_nat] so that the
    block is defined for every [sp] and [top], and the clamp is what
    would break the sum.  It never bites under the launch conjunct: the
    sp rule of [Run.valid_launch_sp] puts [sp] at or below
    [align_down16 (top - 8 - L) - C], and [align_down16] only ever
    rounds down, so [top - 8 - L - sp - C] is at or above zero.

    This REPLACES [build_stack_bytes_within_span], which bounded the
    model's old, shorter block by [Run.entry_stack_span].  That bound is
    false for the kernel's block: a launch whose [arch_align_stack] pad
    is near 4095 bytes lays a block longer than the span, and the span
    says nothing about the strings' NULs or the exec file name the
    model now publishes.  Everything that needs a size for the initial
    stack image goes through this lemma. *)
Lemma length_entry_stack_image_launch :
  forall v inp mbase ph entry (sp brk : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw))
  = (bv_unsigned (ed_top draw) - bv_unsigned sp)%Z.
Proof.
  intros v inp mbase ph entry sp brk draw Hok.
  cbn [entry_launch_ok_va] in Hok.
  destruct Hok as (_ & (_ & _ & Hhi) & _).
  unfold entry_stack_image.
  rewrite length_build_stack_bytes, la_rseq_launch_auxv.
  unfold launch_sp_hi, align_down16 in Hhi.
  pose proof (Z.mod_pos_bound
    (bv_unsigned (ed_top draw) - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                                     (in_execfn inp)))
    16 ltac:(lia)) as Hm.
  unfold block_pad_len.
  rewrite !Nat2Z.inj_add.
  rewrite Z2Nat.id by lia.
  lia.
Qed.

(** The image does not wrap the address space, with no premise beyond
    the launch conjunct: its top is [ed_top], a user address.  This is
    the side condition every read-back lemma below carries, so a
    consumer that has [Run.entry_launch_ok_va] never has to do the
    arithmetic again. *)
Lemma entry_stack_image_no_wrap :
  forall v inp mbase ph entry (sp brk : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  (bv_unsigned sp
   + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw))
     < 2 ^ 64)%Z.
Proof.
  intros v inp mbase ph entry sp brk draw Hok.
  rewrite (length_entry_stack_image_launch v inp mbase ph entry sp brk draw Hok).
  pose proof (u64_range (ed_top draw)) as Hr. lia.
Qed.

(* ================================================================= *)
(* Stack read corollaries                                            *)
(* ================================================================= *)

Lemma read_at_offset : forall segs (sp : word) bytes pre mid post k,
  bytes = pre ++ mid ++ post -> length mid = k ->
  (bv_unsigned sp + Z.of_nat (length bytes) < 2^64)%Z ->
  rdn segs (stack_to_mem sp bytes) (sp + nat_to_word (length pre)) k = Some mid.
Proof.
  intros segs sp bytes pre mid post k Hb Hk Hnw.
  pose proof (u64_range sp) as Hsp64.
  assert (Hlenpre : (length pre <= length bytes)%nat)
    by (rewrite Hb, !length_app; lia).
  assert (Hu : bv_unsigned (sp + nat_to_word (length pre)) = (bv_unsigned sp + Z.of_nat (length pre))%Z).
  { unfold nat_to_word. rewrite bv_add_unsigned, Z_to_bv_unsigned.
    rewrite bv_wrap_add_idemp_r, bv_wrap64_mod.
    apply Z.mod_small. lia. }
  assert (Hsp : (bv_unsigned sp <= bv_unsigned (sp + nat_to_word (length pre)))%Z) by lia.
  assert (Hlen : (Z.to_nat (bv_unsigned (sp + nat_to_word (length pre)) - bv_unsigned sp) + k <= length bytes)%nat)
    by (rewrite Hu, Hb, !length_app; lia).
  rewrite (rdn_stack segs sp bytes k _ Hsp Hlen Hnw).
  rewrite Hu.
  replace (Z.to_nat (bv_unsigned sp + Z.of_nat (length pre) - bv_unsigned sp)) with (length pre) by lia.
  rewrite Hb, skipn_app, skipn_all, Nat.sub_diag.
  cbn [app]. rewrite skipn_O.
  rewrite firstn_app, <- Hk, firstn_all, Nat.sub_diag.
  cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

(** [read_at_offset] against the mapped image.  It is [read_at_offset]
    itself now: the image and the block are one list, so there is no
    step between them and no premise beyond the no-wrap side condition
    [entry_stack_image_no_wrap] discharges. *)
Lemma read_at_offset_image :
  forall segs inp mbase ph entry (sp : word) draw pre mid post k,
  entry_stack_image inp mbase ph entry sp draw = pre ++ mid ++ post ->
  length mid = k ->
  (bv_unsigned sp
   + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw))
     < 2 ^ 64)%Z ->
  rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw))
      (sp + nat_to_word (length pre)) k
  = Some mid.
Proof.
  intros segs inp mbase ph entry sp draw pre mid post k Hb Hk Hnw.
  exact (read_at_offset segs sp _ pre mid post k Hb Hk Hnw).
Qed.

Lemma read_byte_at : forall segs (sp : word) bytes pre s post j,
  bytes = pre ++ s ++ post -> (j < length s)%nat ->
  (bv_unsigned sp + Z.of_nat (length bytes) < 2^64)%Z ->
  rdn segs (stack_to_mem sp bytes) (sp + nat_to_word (length pre + j)) 1%nat
  = Some [nth j s (Z_to_bv 8 0)].
Proof.
  intros segs sp bytes pre s post j Hb Hj Hnw.
  destruct (nth_error_skipn_cons s j Hj) as [b [Hnth Hskip]].
  assert (Hsj : s = firstn j s ++ b :: skipn (S j) s)
    by (rewrite <- Hskip; symmetry; apply firstn_skipn).
  pose proof (read_at_offset segs sp bytes (pre ++ firstn j s) [b] (skipn (S j) s ++ post) 1%nat) as H.
  rewrite length_app in H.
  rewrite firstn_length_le in H by lia.
  replace (nth j s (Z_to_bv 8 0)) with b by (symmetry; apply (nth_error_nth _ _ _ Hnth)).
  apply H; [|reflexivity|exact Hnw].
  rewrite Hb. rewrite Hsj at 1. rewrite <- !app_assoc. reflexivity.
Qed.

(** [read_byte_at] against the mapped image, for the same reason as
    [read_at_offset_image]. *)
Lemma read_byte_at_image :
  forall segs inp mbase ph entry (sp : word) draw pre s post j,
  entry_stack_image inp mbase ph entry sp draw = pre ++ s ++ post ->
  (j < length s)%nat ->
  (bv_unsigned sp
   + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw))
     < 2 ^ 64)%Z ->
  rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw))
      (sp + nat_to_word (length pre + j)) 1%nat
  = Some [nth j s (Z_to_bv 8 0)].
Proof.
  intros segs inp mbase ph entry sp draw pre s post j Hb Hj Hnw.
  exact (read_byte_at segs sp _ pre s post j Hb Hj Hnw).
Qed.

(* ================================================================= *)
(* THE WRAPPER BRIDGE                                                 *)
(* This repo's [init_machine_state] sets [ms_mem] to a wrapper that,  *)
(* for stack addresses below [sp] (and at or above                    *)
(* [Run.stack_window_lo]), returns [Some 0], else defers to the raw   *)
(* [stack_to_mem].  Every                                             *)
(* read the binaries perform is at [addr >= sp], where the zero-fill  *)
(* guard is false, so the wrapper agrees with [stack_to_mem].         *)
(* ================================================================= *)

(** The proof-side mirror of [Run.init_machine_state]'s [ms_mem].  Its
    arguments are the launch's, in [Run.entry_stack_image]'s own order:
    the inputs (which now carry the kernel build and the exec file
    name), the mmap base that the auxv's AT_SYSINFO_EHDR and the
    window's guard-gap floor read, the program headers, the entry
    point, the stack pointer and the entry draw. *)
Definition wrap_mem (inp : ProcInput) (mbase : word) (ph : PhdrInfo)
    (entry sp : word) (draw : EntryDraw) : word -> option byte :=
  fun addr =>
    match stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw) addr with
    | Some b => Some b
    | None =>
      if andb (Z.leb (stack_window_lo (in_kernel inp) mbase draw)
                     (bv_unsigned addr))
              (Z.ltb (bv_unsigned addr) (bv_unsigned sp))
      then Some (Z_to_bv 8 0) else None
    end.

End WithFP3.
