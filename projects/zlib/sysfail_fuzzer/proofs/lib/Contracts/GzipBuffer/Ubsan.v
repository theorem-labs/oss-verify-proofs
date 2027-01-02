(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzBufferStmtP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzBufferSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf LeafStore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Handle Factor Operation Continuation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBuffer Require Import Spec ABI.
Open Scope Z_scope.

Section Adapter.
Context {rc : runConstT}.
#[local] Abbreviation native := (GzBufferSU.gzbuffer_stmtSU psegsUS AddrUS.f_gzbuffer).
#[local] Abbreviation entry := (site unit).

Definition pre (t : entry) :=
  let p := file t in let m := mem (regs t) in
  mem_inv psegsUS m /\
  0 <= amount t < 2^32 /\
  (p = 0 \/ (0 < p /\ p mod 8 = 0)) /\
  (p = 0 \/ (gzbuffer_cells psegsUS m p (kind t) (current t)
  )).

Definition post (t : entry) v ms :=
  let r := regs t in let q := file t + 44 in
  exists n a b c d, ms = returned r (seg_rom psegsUS) n (status v) a b c d (x15 r) (x16 r) /\
    direct psegsUS (mem r) n q (write v).

Definition execute (t : entry) :=
  let r := regs t in
  Continuation.step (evt psegsUS)
    (at_args (seg_rom psegsUS) r (Z_to_bv 64 AddrUS.f_gzbuffer) (Z_to_bv 64 (file t))
      (sx32 (Z_to_bv 64 (amount t))) (x12 r) (x13 r)).

Definition machine : Operation.layout request result.
Proof.
  refine {| Operation.context := entry; Operation.argument := argument; Operation.memory := fun t => mem (regs t);
    Operation.scratch := fun t => cell (file t + 44);
    Operation.valid := pre; Operation.run := execute; Operation.returns := post |}.
  - intros t P Q. unfold execute. apply Continuation.mono.
  - intros t v ms (n & a & b & c & d & -> & H). exact (direct_frame _ _ _ _ _ H).
Defined.

Definition image : layout.
Proof.
  refine (Write.bind _ _ machine
    (fun t => Handle.present (file t) (owned psegsUS t) emp)
    (updated psegsUS) _ _ _).
  - intro t. Handle.expose (pre t). unfold pre. cbv zeta.
    unfold gzbuffer_cells.
    let body := eval cbn [owned] in (owned psegsUS t) in
    Handle.extract (file t) body (mem (regs t)) True.
  - intros t v ms (n & a & b & c & d & -> & H).
    destruct v; [exact I|]. intros _. exact (proj1 H).
  - intros t v x. apply ABI.contained.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Write.lift.
  intros t (Inv & Size & Aligned & File).
  change (execute t (post t (model (argument t)))). rewrite route. intros Q K.
  eapply (Run Q _ (kind t) (current t) (amount t)); [exact Inv|exact Size|exact File|exact Aligned| |].
  - intros a b c d D. apply K. change (stores t = false) in D. rewrite D.
    exists (mem (regs t)),a,b,c,d. split; reflexivity.
  - intros n a b c d D C M W I. apply K. change (stores t = true) in D. rewrite D.
    replace (file t + 48) with (file t + 44 + 4) in M by lia.
    exists n,a,b,c,d. exact (conj eq_refl (conj C (conj M (conj W I)))).
Qed.

Theorem lower : contract image -> native.
Proof.
  intros H. intros until x31.
  intros Inv Size File Aligned Skip Store.
  Leaf.with_registers ltac:(fun r tag k => pose (t := pack r p mode size sz tt)).
  assert (V : pre t).
  { exact (conj Inv (conj Size (conj Aligned File))). }
  pose proof (Write.lower _ _ H t V) as Run.
  change (execute t (post t (model (argument t)))) in Run. rewrite route in Run.
  refine (Run Q _). destruct (stores t) eqn:D.
  - intros ms (n & a & b & c & d & -> & C & M & W & I).
    replace (file t + 44 + 4) with (file t + 48) in M by lia.
    exact (Store n a b c d D C M W I).
  - intros ms (n & a & b & c & d & -> & E). change (n = m) in E. subst n. exact (Skip a b c d D).
Qed.
End Adapter.
