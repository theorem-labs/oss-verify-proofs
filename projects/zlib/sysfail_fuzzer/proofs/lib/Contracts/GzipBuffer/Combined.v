(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzBufferStmtP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU ShadowA LayoutA GzBufferSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf LeafStore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Handle Factor Operation Continuation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBuffer Require Import Spec ABI.
Open Scope Z_scope.

Section Adapter.
Context {rc : runConstT}.
#[local] Abbreviation native := gzbuffer_stmtSAU.
#[local] Abbreviation entry := (site (footprint * Z)).
Definition sp (t : entry) := bv_unsigned (x2 (regs t)).
Definition low (t : entry) := snd (extra t).
Definition region_of (t : entry) := fst (extra t).

Definition pre (t : entry) :=
  let p := file t in let m := mem (regs t) in
  mem_inv psegsAUS m /\
  stk psegsAUS m (low t) (sp t) /\ low t + 16 <= sp t /\ ATOP <= low t /\
  rng (region_of t) (low t) (sp t - low t) /\
  rng (region_of t) AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  0 <= amount t < 2^32 /\
  (p = 0 \/ (gzbuffer_cells psegsAUS m p (kind t) (current t)
    /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA (region_of t) p /\ (p + 248 <= sp t - 16 \/ sp t <= p)
  )).

Definition post (t : entry) v ms :=
  let r := regs t in let q := file t + 44 in
  exists n a b c d e, ms = returned r (seg_rom psegsAUS) n (status v) a b c d e (x16 r) /\
    shadow psegsAUS (mem r) n q (low t) (sp t) (write v).

Definition execute (t : entry) :=
  let r := regs t in
  Continuation.step (evtF psegsAUS (region_of t))
    (at_args (seg_rom psegsAUS) r (Z_to_bv 64 AddrAUS.f_gzbuffer) (Z_to_bv 64 (file t))
      (sx32 (Z_to_bv 64 (amount t))) (x12 r) (x13 r)).

Definition machine : Operation.layout request result.
Proof.
  refine {| Operation.context := entry; Operation.argument := argument; Operation.memory := fun t => mem (regs t);
    Operation.scratch := fun t => both (file t + 44) (sp t);
    Operation.valid := pre; Operation.run := execute; Operation.returns := post |}.
  - intros t P Q. unfold execute. apply Continuation.mono.
  - intros t v ms (n & a & b & c & d & e & -> & H). exact (shadow_frame _ _ _ _ _ _ _ H).
Defined.

Definition image : layout.
Proof.
  refine (Write.bind _ _ machine
    (fun t => Handle.present (file t) (owned psegsAUS t) (Handle.checked psegsAUS (file t) 248))
    (updated psegsAUS) _ _ _).
  - intro t. Handle.expose (pre t). unfold pre. cbv zeta.
    unfold gzbuffer_cells.
    let body := eval cbn [owned] in (owned psegsAUS t) in
    Handle.extract (file t) body (mem (regs t)) (gz_blkA (mem (regs t)) (file t)).
  - intros t v ms (n & a & b & c & d & e & -> & _ & _ & _ & H).
    destruct v; [exact I|]. intros _. exact (proj1 H).
  - intros t v x. apply ABI.contained.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Write.lift.
  intros t (Inv & St & Room & Floor & Range & Code & Size & File).
  change (execute t (post t (model (argument t)))). rewrite route. intros Q K.
  eapply (Run _ Q _ (kind t) (current t) (amount t) (low t));
    [exact Inv|exact St|exact Room|exact Floor|exact Range|exact Code|exact Size|exact File| |].
  - intros n a b c d e D M W I S. apply K. change (stores t = false) in D. rewrite D.
    exists n,a,b,c,d,e. exact (conj eq_refl (conj W (conj I (conj S M)))).
  - intros n a b c d e D C M W I S. apply K. change (stores t = true) in D. rewrite D.
    replace (file t + 48) with (file t + 44 + 4) in M by lia.
    exists n,a,b,c,d,e. exact (conj eq_refl (conj W (conj I (conj S (conj C M))))).
Qed.

Theorem lower : contract image -> native.
Proof.
  intros H. intros until x31.
  intros Inv St Room Floor Range Code Size File Skip Store.
  Leaf.with_registers ltac:(fun r tag k => pose (t := pack r p mode size sz (RNG,lo))).
  assert (V : pre t).
  { exact (conj Inv (conj St (conj Room (conj Floor (conj Range (conj Code (conj Size File))))))). }
  pose proof (Write.lower _ _ H t V) as Run.
  change (execute t (post t (model (argument t)))) in Run. rewrite route in Run.
  refine (Run Q _). destruct (stores t) eqn:D.
  - intros ms (n & a & b & c & d & e & -> & W & I & S & C & M).
    replace (file t + 44 + 4) with (file t + 48) in M by lia.
    exact (Store n a b c d e D C M W I S).
  - intros ms (n & a & b & c & d & e & -> & W & I & S & M). exact (Skip n a b c d e D M W I S).
Qed.
End Adapter.
