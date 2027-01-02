(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Mem Cells Step Frame Exec SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzqStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Handle Factor Operation Continuation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOffset Require Import Spec ABI.
Import ListNotations.
Open Scope Z_scope.

Section Adapter.
Context {rc : runConstT}.
#[local] Abbreviation entry := (site footprint).
#[local] Abbreviation depth := GZOFF_DEPTH_A.
#[local] Abbreviation base := AddrAUS.d_fabsent.
#[local] Abbreviation top := (TrampSysStmt.SYS_END base).
#[local] Abbreviation bottom := (TrampSysStmt.PLAN_TAB base).

Definition pre (t : entry) :=
  let p := file t in let m := mem (regs t) in let x := sp t in let e := ep t in
  mem_inv psegsAUS m /\
  (p = 0 \/ (gzoffset_cells psegsAUS m p (kind t) (descriptor t) (avail t)
    /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA (extra t) p
  )) /\
  TrampSysStmt.sys_cells psegsAUS base m (state t) /\ rw_cells psegsAUS m e [C4 (err t)] /\
  stk psegsAUS m (low t) x /\ low t <= x - depth /\
  ATOP <= low t /\ rng (extra t) (low t) (x - low t) /\
  rng (extra t) AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  rng (extra t) e 4 /\ amem_rng e 4 /\
  164 <= bv_unsigned (x4 (regs t)) /\
  (e + 4 <= x - depth \/ x <= e) /\ (top <= x - depth \/ x <= bottom) /\
  (top <= e \/ e + 4 <= bottom) /\
  (p = 0 \/ ((p + 248 <= x - depth \/ x <= p) /\
    (p + 248 <= bottom \/ top <= p) /\ (p + 248 <= e \/ e + 4 <= p))).

Definition execute (t : entry) :=
  Continuation.step (evtF psegsAUS (extra t))
    (at_pc (seg_rom psegsAUS) (regs t) (Z_to_bv 64 AddrAUS.f_gzoffset) (Z_to_bv 64 (file t))).

Definition machine : Operation.layout request result.
Proof.
  refine {| Operation.context := entry; Operation.argument := argument; Operation.memory := fun t => mem (regs t);
    Operation.scratch := fun t => writes t base depth; Operation.valid := pre; Operation.run := execute;
    Operation.returns := fun t => post t psegsAUS base depth 48 |}.
  - intros t P Q. unfold execute. apply Continuation.mono.
  - intros t v ms. apply preserve. discriminate.
Defined.

Definition image : layout.
Proof.
  refine (Write.bind _ _ machine
    (fun t => Handle.present (file t) (owned psegsAUS t) (Handle.checked psegsAUS (file t) 248))
    (fun _ _ => emp) _ _ _).
  - intro t. Handle.expose (pre t). unfold pre. cbv zeta.
    unfold gzoffset_cells.
    let body := eval cbn [owned] in (owned psegsAUS t) in
    Handle.extract (file t) body (mem (regs t)) (gz_blkA (mem (regs t)) (file t)).
  - intros. exact I.
  - intros t v x H. contradiction.
Defined.

Theorem lift : gzoffset_stmtSAU -> contract image.
Proof.
  intro Run. apply Write.lift.
  intros t (Inv & File & Sys & Cell & St & Room & Floor & Stack & Code & Range & Reg & Tp & Sep1 & Sep2 & Sep3 & Sep4).
  change (execute t (post t psegsAUS base depth 48 (model (argument t)))).
  intros Q K.
  eapply (Run (extra t) Q _ (kind t) (descriptor t) (avail t) _ _ _ (state t) (err t) (low t));
    [exact Inv|exact File|exact Sys|exact Cell|exact St|exact Room|
     exact Floor|exact Stack|exact Code|exact Range|exact Reg|
     exact Tp|exact Sep1|exact Sep2|exact Sep3|exact Sep4| |].
  - intros n d e D M W I S. apply K. rewrite (skip t D).
    exists n. refine (conj W (conj I (conj S (conj M _)))). exists d, e. reflexivity.
  - intros n a b c d e f g h i j k l m o D.
    destruct (SysState.sys_lseek (state t) (bv_unsigned (err t)) (descriptor t) 0 1) as [[r z] next] eqn:E.
    intros M W I S Y C. apply K. rewrite (sought t r z next D E).
    exists n. refine (conj W (conj I (conj S (conj M (conj Y (conj C _)))))).
    exists a,b,c,d,e,f,g,h,i,j,k,l,m,o. reflexivity.
Qed.

Theorem lower : contract image -> gzoffset_stmtSAU.
Proof.
  intros H. intros until x31.
  intros Inv File Sys Cell St Room.
  intros Floor Stack Code Range Reg.
  intros Tp Sep1 Sep2 Sep3 Sep4 Skip Seek.
  Leaf.with_registers ltac:(fun r tag k => pose (t := pack r p mode fd avail s errv lo RNG)).
  assert (V : pre t).
  { refine (conj Inv (conj File (conj Sys (conj Cell (conj St (conj Room _)))))).
    refine (conj Floor (conj Stack (conj Code (conj Range (conj Reg _))))).
    exact (conj Tp (conj Sep1 (conj Sep2 (conj Sep3 Sep4)))). }
  refine (Write.lower _ _ H t V Q _).
  intros ms (n & W & I & S & Facts).
  destruct (calls t) eqn:D.
  - destruct (SysState.sys_lseek s (bv_unsigned errv) fd 0 1) as [[r z] next] eqn:E.
    rewrite (sought t r z next D E) in Facts.
    destruct Facts as (M & Y & C & a & b & c & d & e & f & g & h & i & j & k & l & u & o & ->).
    exact (Seek n a b c d e f g h i j k l u o D M W I S Y C).
  - rewrite (skip t D) in Facts. destruct Facts as (M & d & e & ->). exact (Skip n d e D M W I S).
Qed.
End Adapter.
