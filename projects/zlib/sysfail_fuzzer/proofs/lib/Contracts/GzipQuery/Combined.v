(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Mem Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU GzqStmtSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Handle Factor Operation Continuation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require Import Spec ABI.
Import ListNotations.
Open Scope Z_scope.

Section Shadow.
Context {rc : runConstT}.
#[local] Abbreviation entry := (site (footprint * Z)).
Definition region_of (s : entry) := fst (extra s).
Definition low (s : entry) := snd (extra s).
Definition sp (s : entry) := bv_unsigned (x2 (regs s)).

Definition pre (op : operation) (s : entry) :=
  let p := ptr s in let m := mem (regs s) in let i := values s in
  let lo := low s in let rng0 := region_of s in
  mem_inv psegsAUS m /\ stk psegsAUS m lo (sp s) /\ lo + 16 <= sp s /\ ATOP <= lo /\
  rng rng0 lo (sp s - lo) /\ rng rng0 AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  (p = 0 \/
    ((match op with
      | Eof => gzeof_cells psegsAUS m p (mode i) (past i)
      | Tell => gztell_cells psegsAUS m p (mode i) (past i) (position i) (skip i)
      end) /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA rng0 p /\
      match op with
      | Eof => (p + 248 <= sp s - 16 \/ sp s <= p)
      | Tell => (p + 248 <= sp s - 16 \/ sp s <= p) /\ position i + skip i <= GzBoundS.GZ_OFF_MAX
          /\ -2^63 < position i + skip i
      end)).

Definition post (op : operation) (s : entry) (v : Z) ms :=
  let r := regs s in
  exists m a1 a2 a3 a4, ms = returned (seg_rom psegsAUS) r m v a1 a2 a3
    (match op with Eof => x14 r | Tell => a4 end) /\
    munch [(sp s - 16, sp s)] (mem r) m /\ wmono psegsAUS (mem r) m /\
    mem_inv psegsAUS m /\ stk psegsAUS m (low s) (sp s).

Definition execute (op : operation) (s : entry) :=
  let pc := match op with Eof => AddrAUS.f_gzeof | Tell => AddrAUS.f_gztell end in
  Continuation.step (evtF psegsAUS (region_of s))
    (at_pc (seg_rom psegsAUS) (regs s) (Z_to_bv 64 pc) (Z_to_bv 64 (ptr s))).

Definition machine (op : operation) : Operation.layout request Z.
Proof.
  refine {| Operation.context := entry; Operation.argument := argument; Operation.memory := fun s => mem (regs s);
    Operation.scratch := fun s w => sp s - 16 <= bv_unsigned w < sp s; Operation.valid := pre op;
    Operation.run := execute op; Operation.returns := post op |}.
  - intros s P Q. apply Continuation.mono.
  - intros s v ms (m & a & b & c & d & -> & M & _) w Out. exact (M w (conj Out I)).
Defined.

Definition image (op : operation) : layout.
Proof.
  refine (Write.bind _ _ (machine op)
    (fun t => Handle.present (ptr t) (owned psegsAUS op t) (Handle.checked psegsAUS (ptr t) 248))
    (fun _ _ => emp) _ _ _).
  - intro t. Handle.expose (pre op t). unfold pre. cbv zeta.
    destruct op.
    + unfold gzeof_cells.
      let body := eval cbn [owned] in (owned psegsAUS Eof t) in
      Handle.extract (ptr t) body (mem (regs t)) (gz_blkA (mem (regs t)) (ptr t)).
    + unfold gztell_cells.
      let body := eval cbn [owned] in (owned psegsAUS Tell t) in
      Handle.extract (ptr t) body (mem (regs t)) (gz_blkA (mem (regs t)) (ptr t)).
  - intros. exact I.
  - intros t v x H. contradiction.
Defined.

Theorem lift : gzeof_stmtSAU -> gztell_stmtSAU -> forall op, contract (image op) op.
Proof.
  intros E T op. apply Write.lift. intros s (Inv & Stack & Room & Floor & Range & Code & Cells).
  change (execute op s (post op s (model op (argument s)))).
  destruct op.
  - rewrite eof_value. intros Q K. eapply (E _ Q _ (mode (values s)) (past (values s)) (low s));
      [exact Inv|exact Stack|exact Room|exact Floor|exact Range|exact Code|exact Cells|].
    intros m a b c M W I S. apply K. exists m, a, b, c, a. exact (conj eq_refl (conj M (conj W (conj I S)))).
  - rewrite tell_value. intros Q K. eapply (T _ Q _ (mode (values s)) (past (values s))
      (position (values s)) (skip (values s)) (low s));
      [exact Inv|exact Stack|exact Room|exact Floor|exact Range|exact Code|exact Cells|].
    intros m a b c d M W I S. apply K. exists m, a, b, c, d. exact (conj eq_refl (conj M (conj W (conj I S)))).
Qed.

Theorem lower_eof : contract (image Eof) Eof -> gzeof_stmtSAU.
Proof.
  intros H. intros until x31. intros Inv Stack Room Floor Range Code Cells K.
  Leaf.with_registers ltac:(fun r tag k =>
    refine (Write.lower _ _ H (pack r p (fields mode past 0 0) (RNG, lo)) (conj Inv (conj Stack (conj Room (conj Floor (conj Range (conj Code Cells)))))) Q _)).
  intros ms (n & a & b & c & d & -> & M & W & I & S). rewrite eof_value. exact (K n a b c M W I S).
Qed.

Theorem lower_tell : contract (image Tell) Tell -> gztell_stmtSAU.
Proof.
  intros H. intros until x31. intros Inv Stack Room Floor Range Code Cells K.
  Leaf.with_registers ltac:(fun r tag k =>
    refine (Write.lower _ _ H (pack r p (fields mode past pos skip) (RNG, lo)) (conj Inv (conj Stack (conj Room (conj Floor (conj Range (conj Code Cells)))))) Q _)).
  intros ms (n & a & b & c & d & -> & M & W & I & S). rewrite tell_value. exact (K n a b c d M W I S).
Qed.
End Shadow.
