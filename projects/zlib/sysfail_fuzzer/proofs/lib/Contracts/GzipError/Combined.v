(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU GzqStmtSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf LeafStore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation Continuation Write Factor OptionalCell.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipError Require Import Spec ABI.
Import ListNotations.
Open Scope Z_scope.

Section Shadow.
Context {rc : runConstT}.
#[local] Abbreviation entry := (site (footprint * Z)).
Definition region_of (s : entry) := fst (extra s).
Definition low (s : entry) := snd (extra s).
Definition sp (s : entry) := bv_unsigned (x2 (regs s)).

Definition pre (s : entry) :=
  let p := file s in let q := output s in let m := mem (regs s) in
  let lo := low s in let rng0 := region_of s in
  mem_inv psegsAUS m /\ stk psegsAUS m lo (sp s) /\ lo + 16 <= sp s /\ ATOP <= lo /\
  rng rng0 lo (sp s - lo) /\ rng rng0 AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  (p = 0 \/ (gzerror_cells psegsAUS m p (kind s) (err s) (msg s) /\ shbase_ok psegsAUS m /\
    gz_blkA m p /\ gz_fpA rng0 p /\ (p + 248 <= sp s - 16 \/ sp s <= p))) /\
  (q = 0 \/ (0 < q /\ q + 4 <= 2 ^ 64 /\ (exists w, rw_cells psegsAUS m q [C4 w]) /\
    q mod 4 = 0 /\
    shz psegsAUS m q 4 /\ amem_rng q 4 /\ rng rng0 q 4 /\ rng rng0 (shadow_of q) (Z.of_nat (nshz q 4)) /\
    (q + 4 <= p \/ p + 248 <= q) /\ (q + 4 <= sp s - 16 \/ sp s <= q))).

Definition post (s : entry) (v : result) ms :=
  let r := regs s in let q := output s in
  exists n a b c d e f, ms = returned r (seg_rom psegsAUS) n
    (encode s AddrAUS.d_gzlib____str__1 AddrAUS.d_gzlib____str__2 (fst v)) a b c d e f /\
  shadow psegsAUS (mem r) n q (low s) (sp s) (snd v).

Definition execute (s : entry) :=
  Continuation.step (evtF psegsAUS (region_of s)) (start s (seg_rom psegsAUS) AddrAUS.f_gzerror).

Definition abi : Operation.layout request result.
Proof.
  refine {| Operation.context := entry; Operation.argument := argument; Operation.memory := fun s => mem (regs s);
    Operation.scratch := fun s => both (output s) (sp s);
    Operation.valid := pre; Operation.run := execute; Operation.returns := post |}.
  - intros s P Q. unfold execute. apply Continuation.mono.
  - intros s v ms (n & a & b & c & d & e & f & -> & H). exact (shadow_frame _ _ _ _ _ _ _ H).
Defined.

Definition image : layout.
Proof.
  refine (Write.bind _ _ abi
    (fun s => OptionalCell.supplied psegsAUS (output s) (OptionalCell.checked psegsAUS (output s)))
    (fun s v => OptionalCell.stored psegsAUS (output s) (snd v)) _ _ _).
  - intro s. lazymatch goal with |- Factor.factor _ ?X => change (Factor.factor (pre s) X) end.
    unfold pre. cbn beta iota zeta.
    OptionalCell.extract psegsAUS (mem (regs s)) (output s) (shz psegsAUS (mem (regs s)) (output s) 4).
  - intros s [msg [z|]] ms (n & a & b & c & d & e & f & -> & _ & _ & _ & H).
    + exact (fun _ => proj1 H).
    + exact I.
  - intros s v x. apply OptionalCell.contained.
Defined.

Theorem lift : gzerror_stmtSAU -> contract image.
Proof.
  intro Run. apply Write.lift. intros s (Inv & Stack & Room & Floor & Range & Code & File & Out).
  change (execute s (post s (model (argument s)))). unfold post. rewrite value, write.
  intros Q K. eapply (Run _ Q _ _ (kind s) (err s) (msg s) (low s));
    [exact Inv|exact Stack|exact Room|exact Floor|exact Range|exact Code|exact File|exact Out| |].
  - intros n a b c d e f D M W I S. apply K. exists n, a, b, c, d, e, f.
    refine (conj eq_refl (conj W (conj I (conj S _)))).
    change (stores s = false) in D. rewrite D. exact M.
  - intros n a b c d e f D C M W I S. apply K. exists n, a, b, c, d, e, f.
    refine (conj eq_refl (conj W (conj I (conj S _)))).
    change (stores s = true) in D. rewrite D. exact (conj C M).
Qed.

Theorem lower : contract image -> gzerror_stmtSAU.
Proof.
  intros H. intros until x31. intros Inv Stack Room Floor Range Code File Out Skip Store.
  Leaf.with_registers ltac:(fun r tag k => pose (s := pack r p q mode err msg (RNG, lo))).
  refine (Write.lower _ _ H s (conj Inv (conj Stack (conj Room (conj Floor
    (conj Range (conj Code (conj File Out))))))) Q _).
  intros ms (n & a & b & c & d & e & f & -> & W & I & S & Facts).
  rewrite value. rewrite write in Facts. destruct (stores s) eqn:D.
  - destruct Facts as [C M]. exact (Store n a b c d e f D C M W I S).
  - exact (Skip n a b c d e f D Facts W I S).
Qed.
End Shadow.
