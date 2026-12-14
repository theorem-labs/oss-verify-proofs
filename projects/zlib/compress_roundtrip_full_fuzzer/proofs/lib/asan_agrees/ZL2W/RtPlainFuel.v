(** * ZL2W.RtPlainFuel (unit-d,           ;           s2 /        s1: PLAIN's (c)). NEW.
    FUEL STABILITY of the round trip's whole program at any allocator: at two fuels at which the main program never
    reaches its unreachable leaf, the whole program (main, then exit) has the SAME trace set ([tsem]), at every
    model state and leaf continuation. So the canonical [T] of PLAIN (the plain whole's tsem at any unr-free fuel)
    is the tsem at EVERY unr-free fuel.
    - [fext t1 t2]: [t2] is [t1] with some [Unr] leaves replaced (by anything): a larger fuel's tree;
    - [tsem_fext_ebind]: [fext] trees, the smaller one unr-free, have the same tsem under any continuation;
    - section 3: every fuel loop of ZL2/RtMProg is monotone in its fuel for any relation with [unr] at its bottom
      (generic in the effect record), so RtMProg.rt_fuzz_one is;
    - section 4: the Spec monad instance ([mfext]), Target_rt.target_run_g and Driver_rt.main_model are congruent in
      their harness, hence RtPairA.rt_main_g / rt_whole_g are monotone in the fuel;
    - [rt_whole_g_fuel_stable]: the theorem. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Target Driver Prog ZTarget.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg asan_agrees.ZL2.RtMSpec asan_agrees.ZL2.RtPairA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module TR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt expanded *)
(* kitfix4 alias stage: Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA expanded *)

(** ** 1. Trees that differ only at Unr leaves of the first *)

Fixpoint fext {R} (t1 t2 : itree node (exc R)) : Prop :=
  match t1 with
  | Ret Unr => True
  | Ret (Ok a) => t2 = Ret (Ok a)
  | Vis n k1 => exists k2, t2 = Vis n k2 /\ forall x, fext (k1 x) (k2 x)
  | Pick k1 => exists k2, t2 = Pick k2 /\ forall bs, fext (k1 bs) (k2 bs)
  end.

Lemma fext_refl : forall {R} (t : itree node (exc R)), fext t t.
Proof.
  intros R t. induction t as [[|a]|n k IH|k IH]; cbn [fext]; [exact I| reflexivity| |].
  - exists k. split; [reflexivity| exact IH].
  - exists k. split; [reflexivity| exact IH].
Qed.

Lemma fext_ebind : forall {A B} (t1 t2 : itree node (exc A)) (f1 f2 : A -> itree node (exc B)),
  fext t1 t2 -> (forall a, fext (f1 a) (f2 a)) -> fext (ebind t1 f1) (ebind t2 f2).
Proof.
  intros A B t1. induction t1 as [[|a]|n k IH|k IH]; intros t2 f1 f2 H Hf; cbn [fext] in H.
  - unfold ebind. cbn [bind]. exact I.
  - subst t2. unfold ebind. cbn [bind]. exact (Hf a).
  - destruct H as (k2 & -> & Hk). unfold ebind. cbn [bind fext].
    exists (fun x => ITree.bind node (k2 x) (fun r => match r with Unr => Ret Unr | Ok a => f2 a end)).
    split; [reflexivity|]. intros x. exact (IH x (k2 x) f1 f2 (Hk x) Hf).
  - destruct H as (k2 & -> & Hk). unfold ebind. cbn [bind fext].
    exists (fun bs => ITree.bind node (k2 bs) (fun r => match r with Unr => Ret Unr | Ok a => f2 a end)).
    split; [reflexivity|]. intros bs. exact (IH bs (k2 bs) f1 f2 (Hk bs) Hf).
Qed.

(** ** 2. Their trace sets agree where the first never reaches Unr *)

Section TS.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.

Lemma tsem_fext_ebind : forall {A B} (t1 t2 : itree node (exc A)) (g : A -> itree node (exc B)) mo K,
  fext t1 t2 -> (forall tr mo', ~ tpath step t1 mo tr Unr mo') ->
  forall tr, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.tsem step nexit (ebind t1 g) mo K tr <-> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.tsem step nexit (ebind t2 g) mo K tr.
Proof.
  intros A B t1. induction t1 as [[|a]|n k IH|k IH]; intros t2 g mo K H HU tr; cbn [fext] in H.
  - exfalso. apply (HU [] mo). cbn [tpath]. auto.
  - subst t2. reflexivity.
  - destruct H as (k2 & -> & Hk).
    assert (HU' : forall rsp mo' evs, step n mo rsp mo' evs -> forall tr mo'', ~ tpath step (k rsp) mo' tr Unr mo'').
    { intros rsp mo' evs Hs tr0 mo'' Hp. apply (HU (evs ++ tr0) mo''). cbn [tpath].
      exists rsp, mo', evs, tr0. auto. }
    assert (E : forall rsp mo' evs, step n mo rsp mo' evs -> forall tr1,
               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.tsem step nexit (ebind (k rsp) g) mo' K tr1 <-> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.tsem step nexit (ebind (k2 rsp) g) mo' K tr1).
    { intros rsp mo' evs Hs tr1. exact (IH rsp (k2 rsp) g mo' K (Hk rsp) (HU' rsp mo' evs Hs) tr1). }
    unfold ebind in *. cbn [bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.tsem]. unfold t_emit.
    split.
    + intros [Hx|(rsp & mo' & evs & Hs & (tr0 & H0) & He)]; [left; exact Hx| right].
      exists rsp, mo', evs. split; [exact Hs|].
      split; [exists tr0; exact (proj1 (E rsp mo' evs Hs tr0) H0)|].
      destruct He as [Hp|(tr' & -> & Ht)]; [left; exact Hp|].
      right. exists tr'. split; [reflexivity| exact (proj1 (E rsp mo' evs Hs tr') Ht)].
    + intros [Hx|(rsp & mo' & evs & Hs & (tr0 & H0) & He)]; [left; exact Hx| right].
      exists rsp, mo', evs. split; [exact Hs|].
      split; [exists tr0; exact (proj2 (E rsp mo' evs Hs tr0) H0)|].
      destruct He as [Hp|(tr' & -> & Ht)]; [left; exact Hp|].
      right. exists tr'. split; [reflexivity| exact (proj2 (E rsp mo' evs Hs tr') Ht)].
  - destruct H as (k2 & -> & Hk).
    assert (HU' : forall bs tr mo'', ~ tpath step (k bs) mo tr Unr mo'').
    { intros bs tr0 mo'' Hp. apply (HU tr0 mo''). cbn [tpath]. exists bs. exact Hp. }
    unfold ebind in *. cbn [bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.tsem].
    split; intros (bs & Hb); exists bs.
    + exact (proj1 (IH bs (k2 bs) g mo K (Hk bs) (HU' bs) tr) Hb).
    + exact (proj2 (IH bs (k2 bs) g mo K (Hk bs) (HU' bs) tr) Hb).
Qed.

End TS.

(** ** 3. RtMProg's loops are monotone in the fuel, at any relation with the fuel's [unr] at its bottom *)

Section Mono.
Context {M : Type -> Type} {ptr : Type}.
Variable e : rt_eff M ptr.
Variable z : rt_zc M ptr.
Variable Rm : forall {A}, M A -> M A -> Prop.
Hypothesis Rrefl : forall A (m : M A), Rm m m.
Hypothesis Rbind : forall A B (m1 m2 : M A) (k1 k2 : A -> M B),
  Rm m1 m2 -> (forall a, Rm (k1 a) (k2 a)) -> Rm (e_bind e m1 k1) (e_bind e m2 k2).
Hypothesis Runr : forall A (m : M A), Rm (e_unr e) m.
Variable pl : rt_plan.

Ltac mono_go hint :=
  repeat first
    [ exact (Rrefl _ _)
    | hint
    | apply Rbind; [| intros ?]
    | match goal with
      | |- Rm (match ?x with _ => _ end) _ => destruct x
      end
    | progress cbv beta iota zeta ].

Lemma mono_mexpect_file : forall f1 f2, (f1 <= f2)%nat -> forall r q,
  Rm (mexpect_file e z f1 r q) (mexpect_file e z f2 r q).
Proof.
  intros f1. induction f1 as [|f1 IH]; intros f2 Hf r q; [apply Runr|].
  destruct f2 as [|f2]; [lia|]. cbn [mexpect_file].
  mono_go ltac:(apply IH; lia).
Qed.

Lemma mono_mexpect : forall f1 f2, (f1 <= f2)%nat -> forall r q,
  Rm (mexpect e z f1 r q) (mexpect e z f2 r q).
Proof.
  intros f1 f2 Hf r q. unfold mexpect.
  mono_go ltac:(apply mono_mexpect_file; lia).
Qed.

Lemma mono_minflate_call : forall f1 f2, (f1 <= f2)%nat -> forall r,
  Rm (minflate_call e z pl f1 r) (minflate_call e z pl f2 r).
Proof.
  intros f1 f2 Hf r. unfold minflate_call.
  mono_go ltac:(apply mono_mexpect; lia).
Qed.

Lemma mono_minflate_feed : forall f1 f2, (f1 <= f2)%nat -> forall r rest stall last,
  Rm (minflate_feed e z pl f1 r rest stall last) (minflate_feed e z pl f2 r rest stall last).
Proof.
  intros f1. induction f1 as [|f1 IH]; intros f2 Hf r rest stall last; [apply Runr|].
  destruct f2 as [|f2]; [lia|]. cbn [minflate_feed].
  mono_go ltac:(first [apply IH; lia| apply mono_minflate_call; lia]).
Qed.

Lemma mono_minflate_drain : forall f1 f2, (f1 <= f2)%nat -> forall r stall,
  Rm (minflate_drain e z pl f1 r stall) (minflate_drain e z pl f2 r stall).
Proof.
  intros f1. induction f1 as [|f1 IH]; intros f2 Hf r stall; [apply Runr|].
  destruct f2 as [|f2]; [lia|]. cbn [minflate_drain].
  mono_go ltac:(first [apply IH; lia| apply mono_minflate_call; lia]).
Qed.

Lemma mono_mdloop : forall f1 f2, (f1 <= f2)%nat -> forall r fl room stall,
  Rm (mdloop e z pl f1 r fl room stall) (mdloop e z pl f2 r fl room stall).
Proof.
  intros f1. induction f1 as [|f1 IH]; intros f2 Hf r fl room stall; [apply Runr|].
  destruct f2 as [|f2]; [lia|]. cbn [mdloop].
  mono_go ltac:(first [apply IH; lia| apply mono_minflate_feed; lia]).
Qed.

Lemma mono_mdeflate_step : forall f1 f2, (f1 <= f2)%nat -> forall r p fl room,
  Rm (mdeflate_step e z pl f1 r p fl room) (mdeflate_step e z pl f2 r p fl room).
Proof.
  intros f1 f2 Hf r p fl room. unfold mdeflate_step.
  mono_go ltac:(first [apply mono_mdloop; lia| apply mono_minflate_drain; lia]).
Qed.

Lemma mono_mmem_loop : forall f1 f2, (f1 <= f2)%nat -> forall r data off dk finished,
  Rm (mmem_loop e z pl f1 r data off dk finished) (mmem_loop e z pl f2 r data off dk finished).
Proof.
  intros f1. induction f1 as [|f1 IH]; intros f2 Hf r data off dk finished; [apply Runr|].
  destruct f2 as [|f2]; [lia|]. cbn [mmem_loop].
  mono_go ltac:(first [apply IH; lia| apply mono_mdeflate_step; lia]).
Qed.

Lemma mono_mstream_mem : forall f1 f2, (f1 <= f2)%nat -> forall data,
  Rm (mstream_mem e z pl f1 data) (mstream_mem e z pl f2 data).
Proof using All.
  intros f1 f2 Hf data. unfold mstream_mem.
  mono_go ltac:(first [apply mono_mmem_loop; lia| apply mono_mdeflate_step; lia]).
Qed.

Lemma mono_mfile_loop : forall f1 f2, (f1 <= f2)%nat -> forall r fd1 rbuf total dk,
  Rm (mfile_loop e z pl f1 r fd1 rbuf total dk) (mfile_loop e z pl f2 r fd1 rbuf total dk).
Proof.
  intros f1. induction f1 as [|f1 IH]; intros f2 Hf r fd1 rbuf total dk; [apply Runr|].
  destruct f2 as [|f2]; [lia|]. cbn [mfile_loop].
  mono_go ltac:(first [apply IH; lia| apply mono_mdeflate_step; lia]).
Qed.

Lemma mono_mstream_file : forall f1 f2, (f1 <= f2)%nat -> forall name,
  Rm (mstream_file e z pl f1 name) (mstream_file e z pl f2 name).
Proof using All.
  intros f1 f2 Hf name. unfold mstream_file.
  mono_go ltac:(apply mono_mfile_loop; lia).
Qed.

End Mono.

Lemma mono_rt_fuzz_one : forall {M : Type -> Type} {ptr : Type} (e : rt_eff M ptr) (z : rt_zc M ptr)
    (Rm : forall A, M A -> M A -> Prop),
  (forall A (m : M A), Rm A m m) ->
  (forall A B (m1 m2 : M A) (k1 k2 : A -> M B),
     Rm A m1 m2 -> (forall a, Rm B (k1 a) (k2 a)) -> Rm B (e_bind e m1 k1) (e_bind e m2 k2)) ->
  (forall A (m : M A), Rm A (e_unr e) m) ->
  forall f1 f2, (f1 <= f2)%nat -> forall d, Rm Z (rt_fuzz_one e z f1 d) (rt_fuzz_one e z f2 d).
Proof.
  intros M ptr e z Rm Rr Rb Ru f1 f2 Hf d. unfold rt_fuzz_one.
  destruct (plan_decode d) as [pl rest]. cbv beta iota zeta.
  apply Rb; [| intros _; apply Rr].
  destruct (p_file pl).
  - exact (mono_mstream_file e z (fun A => Rm A) Rr Rb Ru pl f1 f2 Hf rest).
  - apply Rb; [apply Rr| intros _]. exact (mono_mstream_mem e z (fun A => Rm A) Rr Rb Ru pl f1 f2 Hf rest).
Qed.

(** ** 4. The Spec monad instance *)

Section Spec.
Context {St : Type}.

Definition mfext {A} (m1 m2 : M St A) : Prop := forall s, fext (m1 s) (m2 s).

Lemma mfext_refl : forall {A} (m : M St A), mfext m m.
Proof. intros A m s. apply fext_refl. Qed.

Lemma mfext_bind : forall {A B} (m1 m2 : M St A) (k1 k2 : A -> M St B),
  mfext m1 m2 -> (forall a, mfext (k1 a) (k2 a)) -> mfext (mbind m1 k1) (mbind m2 k2).
Proof.
  intros A B m1 m2 k1 k2 H Hk s. unfold mbind. apply fext_ebind; [exact (H s)|].
  intros p. exact (Hk (fst p) (snd p)).
Qed.

Lemma mfext_unr : forall {A} (m : M St A), mfext munr m.
Proof. intros A m s. exact I. Qed.

End Spec.

Ltac mfext_go hint :=
  repeat first
    [ exact (mfext_refl _)
    | hint
    | apply mfext_bind; [| intros ?]
    | match goal with
      | |- mfext (match ?x with _ => _ end) _ => destruct x
      end
    | progress cbv beta iota zeta ].

(** target_run_g at the Spec monad's ops is congruent in its harness *)
Lemma mfext_run_calls_g : forall {St ptr} (ops : ZTarget.target_ops (M St) ptr),
  (forall A B (m1 m2 : M St A) (k1 k2 : A -> M St B),
     mfext m1 m2 -> (forall a, mfext (k1 a) (k2 a)) -> mfext (ZTarget.bind ops m1 k1) (ZTarget.bind ops m2 k2)) ->
  forall fz1 fz2, (forall d, mfext (fz1 d) (fz2 d)) ->
  forall d n rc, mfext (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.run_calls_g ops fz1 d n rc) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.run_calls_g ops fz2 d n rc).
Proof.
  intros St ptr ops Hb fz1 fz2 Hfz d n. induction n as [|n IH]; intros rc; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.run_calls_g].
  - apply mfext_refl.
  - apply Hb; [exact (Hfz d)| intros rc']. apply Hb; [apply mfext_refl| intros _]. apply IH.
Qed.

Lemma mfext_target_run_g : forall {St ptr} (ops : ZTarget.target_ops (M St) ptr),
  (forall A B (m1 m2 : M St A) (k1 k2 : A -> M St B),
     mfext m1 m2 -> (forall a, mfext (k1 a) (k2 a)) -> mfext (ZTarget.bind ops m1 k1) (ZTarget.bind ops m2 k2)) ->
  forall fz1 fz2, (forall d, mfext (fz1 d) (fz2 d)) ->
  forall d cfg, mfext (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.target_run_g ops fz1 d cfg) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.target_run_g ops fz2 d cfg).
Proof.
  intros St ptr ops Hb fz1 fz2 Hfz d cfg. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.target_run_g. cbv zeta.
  apply Hb; [apply mfext_refl| intros [owned|]]; [| apply mfext_refl].
  apply Hb; [exact (mfext_run_calls_g ops Hb fz1 fz2 Hfz d _ 0)| intros rc]. apply mfext_refl.
Qed.

(** Driver_rt.main_model is congruent in its run *)
Lemma mfext_main_model : forall {St ptr} io (dm : Z -> M St (option ptr)) df stage ai ac run1 run2,
  (forall c p, mfext (run1 c p) (run2 c p)) ->
  forall argv, mfext (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model io dm df stage ai run1 ac argv) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model io dm df stage ai run2 ac argv).
Proof.
  intros St ptr io dm df stage ai ac run1 run2 Hr argv. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model.
  mfext_go ltac:(apply Hr).
Qed.

(** ** 5. Fuel stability of the round trip's whole program *)

Section Whole.
Context {CE__ : Ceiling}.
Variable al : rt_alloc.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable stage : Z.

Lemma mfext_rt_prog_g : forall f1 f2, (f1 <= f2)%nat -> forall d,
  mfext (rt_prog_g al cu u2win f1 d) (rt_prog_g al cu u2win f2 d).
Proof.
  intros f1 f2 Hf d. unfold rt_prog_g.
  exact (mono_rt_fuzz_one (reff_g al) (rzc_g al cu u2win) (fun A => @mfext Prog.PState A)
           (fun A m => mfext_refl m)
           (fun A B m1 m2 k1 k2 H Hk => mfext_bind m1 m2 k1 k2 H Hk)
           (fun A m => mfext_unr m) f1 f2 Hf d).
Qed.

Lemma mfext_rt_main_g : forall f1 f2, (f1 <= f2)%nat -> forall argv,
  mfext (rt_main_g al cu u2win stage f1 argv) (rt_main_g al cu u2win stage f2 argv).
Proof.
  intros f1 f2 Hf argv. unfold rt_main_g. apply mfext_main_model. intros c p.
  apply mfext_target_run_g.
  - intros A B m1 m2 k1 k2 H Hk. exact (mfext_bind m1 m2 k1 k2 H Hk).
  - intros d. exact (mfext_rt_prog_g f1 f2 Hf d).
Qed.

(** THE THEOREM: at two fuels at which the main program never reaches Unr, the whole has the same trace set *)
Theorem rt_whole_g_fuel_le : forall step nexit f1 f2 argv s mo K, (f1 <= f2)%nat ->
  (forall tr mo', ~ tpath step (rt_main_g al cu u2win stage f1 argv s) mo tr Unr mo') ->
  t_eq (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.tsem step nexit (rt_whole_g al cu u2win stage f1 argv s) mo K)
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.tsem step nexit (rt_whole_g al cu u2win stage f2 argv s) mo K).
Proof.
  intros step nexit f1 f2 argv s mo K Hf HU tr. unfold rt_whole_g, mbind.
  exact (tsem_fext_ebind step nexit _ _ _ mo K (mfext_rt_main_g f1 f2 Hf argv s) HU tr).
Qed.

Theorem rt_whole_g_fuel_stable : forall step nexit f1 f2 argv s mo K,
  (forall tr mo', ~ tpath step (rt_main_g al cu u2win stage f1 argv s) mo tr Unr mo') ->
  (forall tr mo', ~ tpath step (rt_main_g al cu u2win stage f2 argv s) mo tr Unr mo') ->
  t_eq (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.tsem step nexit (rt_whole_g al cu u2win stage f1 argv s) mo K)
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.tsem step nexit (rt_whole_g al cu u2win stage f2 argv s) mo K).
Proof.
  intros step nexit f1 f2 argv s mo K H1 H2.
  destruct (Nat.le_ge_cases f1 f2) as [Hle|Hge].
  - exact (rt_whole_g_fuel_le step nexit f1 f2 argv s mo K Hle H1).
  - apply t_eq_sym. exact (rt_whole_g_fuel_le step nexit f2 f1 argv s mo K Hge H2).
Qed.

End Whole.
