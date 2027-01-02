(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: abstract the I_asan_memcpy interface and derive the copy frame. *)
(* Modified by Theorem Labs, 2026-12: interpret the I_asan_memset interface with the copy runtime and buffer frame. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Contracts/Memory/Instrumented.v, SHA-256
   79c564cd1fc1ed925a792933b52352026c2dd01451f2d10397d314076e580083 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Contracts/Memory/FillInstrumented.v, SHA-256
   1fe5b00426d28b18efda44470714a93360403564bf208f710a85f2f57b43e663; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Contracts/Memory/InstrumentedAndFillInstrumented.v, SHA-256
   d080ac287a41f346e1b85ef35ae3d1be2a75df4c0fa45d8945d31a717ea19f12; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them InstrumentedAndFillInstrumented.<module>:
   Instrumented, FillInstrumented. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals RegsEquivAnd2More Arr ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Memory Require SpecAndFill.

Module Instrumented.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr MemAnd3More.Bytes.
Import Shadow StepFAndExecF.ExecF.
Import ProtectedAnd6More.Spatial.
Import SpecAndFill.Spec.
Import ListNotations.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Open Scope Z_scope.

Record runtime := {
  segments : list Segment; entry : word; depth : Z;
  globals : heap -> Prop; readable : footprint -> Prop
}.

Record args := {
  access : footprint;
  ra : word; sp : word; gp : word; tp : word;
  t0 : word; t1 : word; t2 : word; s0 : word; s1 : word;
  a0 : word; a1 : word; a2 : word; a3 : word;
  a4 : word; a5 : word; a6 : word; a7 : word;
  s2 : word; s3 : word; s4 : word; s5 : word; s6 : word;
  s7 : word; s8 : word; s9 : word; s10 : word; s11 : word;
  t3 : word; t4 : word; t5 : word; t6 : word;
  fp : bvmap 5 word; fc : bv 32; mem : heap; lo : Z;
  junk : list byte; sl : Z; sh : Z; dl : Z; dh : Z
}.

Definition band (base n low high : Z) :=
  low <= base /\ base + n <= high /\ low mod 64 = 0 /\ high mod 64 = 0 /\
  0 <= low /\ high <= KEND.

Lemma read_array ss m p bs :
  bytes_at ss m (bv_unsigned p) bs -> holds (contents ss p bs) m.
Proof.
  intros R. split; [exact (proj1 (proj2 R))|].
  pose proof (bytes_at_rdn ss m (bv_unsigned p) bs 0 (length bs) R (Nat.le_refl _)) as E.
  rewrite Z.add_0_r, firstn_all in E.
  assert (A : wa (bv_unsigned p) = p).
  { unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. }
  now rewrite A in E.
Qed.

Section Image.
Variable L : runtime.
Let ss := segments L.
Definition stack (s : args) : region :=
  fun x => bv_unsigned (sp s) - depth L <= bv_unsigned x < bv_unsigned (sp s).

Definition pre (s : args) (bs : list byte) :=
  let m := mem s in let r := access s in let top := bv_unsigned (sp s) in
  let d := bv_unsigned (a0 s) in let p := bv_unsigned (a1 s) in let n := bv_unsigned (a2 s) in
  mem_inv ss m /\ stk ss m (lo s) top /\ lo s <= top - depth L /\ KHIGH <= lo s /\
  globals L m /\ bytes_at ss m p bs /\ length bs = Z.to_nat n /\
  rw_cells ss m d [CB (Z.to_nat n) (junk s)] /\
  (p + n <= d \/ d + n <= p) /\ (p + n <= top - depth L \/ top <= p) /\
  (d + n <= lo s \/ top <= d) /\ app_blk p (p + n) /\ app_blk d (d + n) /\
  unpoisoned m p (p+n) /\ unpoisoned m d (d+n) /\ n <= 2^40 /\
  band p n (sl s) (sh s) /\ band d n (dl s) (dh s) /\
  wr_at ss m (shad (sl s)) (shad (sh s) - shad (sl s)) /\
  wr_at ss m (shad (dl s)) (shad (dh s) - shad (dl s)) /\
  readable L r /\ rng r (lo s) (top - lo s) /\ rng r p n /\ rng r d n /\
  rng r (shad (sl s)) (shad (sh s) - shad (sl s)) /\
  rng r (shad (dl s)) (shad (dh s) - shad (dl s)).

Definition start (s : args) :=
  MS (mkR (ra s) (sp s) (gp s) (tp s) (t0 s) (t1 s) (t2 s) (s0 s) (s1 s)
          (a0 s) (a1 s) (a2 s) (a3 s) (a4 s) (a5 s) (a6 s) (a7 s)
          (s2 s) (s3 s) (s4 s) (s5 s) (s6 s) (s7 s) (s8 s) (s9 s) (s10 s) (s11 s)
          (t3 s) (t4 s) (t5 s) (t6 s))
     (fp s) (entry L) (fc s) None (mem s) (seg_rom ss).

Definition finish (s : args) (tail : heap -> Prop) (ms : machine_state) :=
  let top := bv_unsigned (sp s) in let d := bv_unsigned (a0 s) in let n := bv_unsigned (a2 s) in
  exists u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m',
    ms = MS (mkR (ra s) (sp s) (gp s) (tp s) u0 u1 u2 (s0 s) (s1 s)
                 (a0 s) b1 b2 b3 b4 b5 b6 b7
                 (s2 s) (s3 s) (s4 s) (s5 s) (s6 s) (s7 s) (s8 s) (s9 s) (s10 s) (s11 s)
                 u3 u4 u5 u6)
            (fp s) (ret_pc (ra s)) (fc s) None m' (seg_rom ss) /\
    munch [(top - depth L,top);(d,d+n)] (mem s) m' /\
    wmono ss (mem s) m' /\ mem_inv ss m' /\ stk ss m' (lo s) top /\
    tail m'.

Definition post (s : args) (bs : list byte) :=
  finish s (fun m' =>
    rw_cells ss m' (bv_unsigned (a0 s)) [CB (Z.to_nat (bv_unsigned (a2 s))) bs] /\
    bytes_at ss m' (bv_unsigned (a1 s)) bs).

Definition ret s bs out :=
  exists ms, mstepsF ss (access s) (start s) ms /\ post s bs ms /\ ms_mem ms = out.
Definition instrumented := Build_layout ss args mem a0 a1 (fun s => bv_unsigned (a2 s))
  stack pre ret.
Definition native := forall s bs, pre s bs -> evtF ss (access s) (post s bs) (start s).

Lemma lift : native -> contract instrumented.
Proof.
  intros H. apply provide. intros s bs [[Len Ready] _].
  destruct (H s bs Ready) as (ms & Run & P).
  exists (ms_mem ms). split.
  - exists ms. exact (conj Run (conj P eq_refl)).
  - destruct P as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                   out & -> & W & _ & _ & _ & [[_ B] _] & _).
    split.
    + apply read_array. change (bytes_at ss out (bv_unsigned (a0 s)) (bs ++ [])) in B.
      now rewrite app_nil_r in B.
    + intros x X. apply W. split.
      * intros A. apply X. right. exact A.
      * split; [intros A; apply X; left; exact A|exact I].
Qed.

Lemma lower : contract instrumented -> native.
Proof.
  intros C s bs Ready.
  assert (U : usable instrumented s bs).
  { pose proof Ready as H. destruct H as (_ & _ & _ & _ & _ & Read & Len & _ & Sep & Safe & _ ).
    pose proof (bv_unsigned_in_range 64 (a2 s)) as B. unfold bv_modulus in B.
    assert (N : bv_unsigned (a2 s) = Z.of_nat (length bs)) by lia.
    split; [split; [exact N|exact Ready]|].
    split; [unfold fits; lia|]. split; [apply read_array; exact Read|].
    intros x [W|W] X;
      change (bv_unsigned (a1 s) <= bv_unsigned x < bv_unsigned (a1 s) + bv_unsigned (a2 s)) in X.
    - change (bv_unsigned (a0 s) <= bv_unsigned x < bv_unsigned (a0 s) + bv_unsigned (a2 s)) in W. lia.
    - change (bv_unsigned (sp s) - depth L <= bv_unsigned x < bv_unsigned (sp s)) in W. lia. }
  destruct (SpecAndFill.Spec.invoke instrumented C s bs U) as (n & (ms & Run & P & _) & _).
  exists ms. exact (conj Run P).
Qed.
End Image.

Ltac derive proof g r :=
  let ty := type of proof in
  lazymatch ty with
  | context [evtF ?segs _ _ (MS _ _ ?pc _ _ _ _)] =>
    lazymatch ty with
    | context [Z.sub (bv_unsigned _) ?k] => exact (Build_runtime segs pc k g r)
    end
  end.

Ltac connect proof :=
  apply lift;
  intros [R ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3'
          s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' F c m l old l1 h1 l2 h2] bs
         (MI & ST & LO & KH & (G1 & G2 & G3 & G4 & G5 & G6) & Read & Len & Write &
          Dis & S & D & BS & BD & US & UD & Max & A & B & WS & WD & RI & RT & RS & RD & X & Y);
  exact (proof R ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3'
          s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' F c m l bs old l1 h1 l2 h2
          MI ST LO KH G1 G2 G3 G4 G5 G6 Read Len Write Dis S D BS BD US UD Max A B WS WD RI RT RS RD X Y).

Ltac expose :=
  cbv beta iota zeta delta [pre post finish access ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fp fc mem lo junk sl sh dl dh
    segments depth globals readable].
End Instrumented.

Module FillInstrumented.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr MemAnd3More.Bytes.
Import Shadow StepFAndExecF.ExecF.
Import SpecAndFill.Fill Instrumented.
Import ListNotations.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Open Scope Z_scope.

Definition size (s : args) := Z.to_nat (bv_unsigned (a2 s)).
Definition request (s : args) := fill (Z_to_bv 8 (bv_unsigned (a1 s) mod 256)) (size s).

Section Image.
Variable L : runtime.
Let ss := segments L.

Definition pre (s : args) :=
  let m := mem s in let r := access s in let top := bv_unsigned (sp s) in
  let d := bv_unsigned (a0 s) in let n := bv_unsigned (a2 s) in
  mem_inv ss m /\ stk ss m (lo s) top /\ lo s <= top - depth L /\ KHIGH <= lo s /\
  globals L m /\ rw_cells ss m d [CB (Z.to_nat n) (junk s)] /\
  (d + n <= lo s \/ top <= d) /\ app_blk d (d+n) /\ unpoisoned m d (d+n) /\
  n <= 2^40 /\ band d n (dl s) (dh s) /\ wr_at ss m (shad (dl s)) (shad (dh s) - shad (dl s)) /\
  readable L r /\ rng r (lo s) (top - lo s) /\ rng r d n /\
  rng r (shad (dl s)) (shad (dh s) - shad (dl s)).

Definition post s bs := finish L s (fun m' =>
  rw_cells ss m' (bv_unsigned (a0 s)) [CB (size s) bs]).
Definition ret s bs out :=
  exists ms, mstepsF ss (access s) (start L s) ms /\ post s bs ms /\ ms_mem ms = out.
Definition instrumented := SpecAndFill.Fill.Build_layout ss args mem a0 size (stack L)
  (fun s q => request s = q /\ pre s) ret.
Definition native := forall s, pre s ->
  evtF ss (access s) (post s (output (request s))) (start L s).

Lemma lift : native -> SpecAndFill.Fill.contract instrumented.
Proof.
  intros H. apply SpecAndFill.Fill.provide. intros s q [_ [<- Ready]] _.
  destruct (H s Ready) as (ms & Run & P).
  exists (ms_mem ms). split.
  - exists ms. exact (conj Run (conj P eq_refl)).
  - destruct P as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                   out & -> & W & _ & _ & _ & [[_ B] _]).
    split.
    + apply read_array.
      change (bytes_at ss out (bv_unsigned (a0 s)) (output (request s) ++ [])) in B.
      now rewrite app_nil_r in B.
    + intros x X. apply W. split.
      * intros A. apply X. right. exact A.
      * split; [|exact I]. intros A. apply X. left.
        change (SpecAndFill.Spec.span (a0 s) (Z.of_nat (size s)) x).
        unfold size. rewrite Z2Nat.id; [exact A|apply bv_unsigned_in_range].
Qed.

Lemma lower : SpecAndFill.Fill.contract instrumented -> native.
Proof.
  intros C s Ready.
  destruct (SpecAndFill.Fill.invoke instrumented C s (request s)) as (n & (ms & Run & P & _) & _).
  - split; [reflexivity|exact (conj eq_refl Ready)].
  - change (Z.of_nat (size s) < 2^64). unfold size.
    rewrite Z2Nat.id; apply bv_unsigned_in_range.
  - exists ms. exact (conj Run P).
Qed.
End Image.

Ltac connect proof :=
  apply lift;
  intros [R ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3'
          s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' F c m l old l1 h1 l2 h2]
         (MI & ST & LO & KH & (G1 & G2 & G3 & G4 & G5 & G6) & Write &
          D & BD & UD & Max & B & WD & RI & RT & RD & Y);
  exact (proof R ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3'
          s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' F c m l old l2 h2
          MI ST LO KH G1 G2 G3 G4 G5 G6 Write D BD UD Max B WD RI RT RD Y).

Ltac expose :=
  cbv beta iota zeta delta [pre post request size output value count];
  Instrumented.expose.
End FillInstrumented.
