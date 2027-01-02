(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Checksum Require Import Spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Resource.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Checksum Require Access.
Local Open Scope Z_scope.

Inductive registers :=
  Regs (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
       (F : bvmap 5 word) (fc : bv 32).

Section Calls.
Context {SP : Type}.

Record call := {
  regs : registers; stack : SP; low : Z; ram : heap;
  initial : Z; ptr : Z; data : list byte
}.

Definition raw (rom m : heap) (p : Z) (d : list byte) :=
  0 <= p /\ p + Z.of_nat (length d) <= 2^64 /\
  forall i, (i < length d)%nat ->
    let a := Z_to_bv 64 (p + Z.of_nat i) in
    match m a with Some b => Some b | None => rom a end = nth_error d i.

Lemma read_bytes rom m p d :
  holds (Resource.data rom p (map bv_unsigned d)) m <-> raw rom m p d.
Proof.
  assert (B : map (Z_to_bv 8) (map bv_unsigned d) = d).
  { induction d as [|b d IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal. apply bv_eq.
    rewrite Z_to_bv_unsigned. unfold bv_wrap. apply Z.mod_small.
    exact (bv_unsigned_in_range 8 b). }
  assert (R : Forall (fun z => 0 <= z < 256) (map bv_unsigned d)).
  { apply Forall_forall. intros z H. apply in_map_iff in H.
    destruct H as [b [<- _]]. exact (bv_unsigned_in_range 8 b). }
  cbn [Resource.data holds]. rewrite B. exact (conj (@proj1 _ _) (fun H => conj H R)).
Qed.

Definition check_byte (b : byte) a :=
  bv_unsigned b = 0 \/ (0 < bv_unsigned b < 8 /\ a mod 8 < bv_unsigned b).

Definition index (base a : Z) := a / 8 + base.
Definition observed (rom : heap) base m p n :=
  forall i, 0 <= i < n -> exists b,
    raw rom m (index base (p+i)) (b :: nil) /\ check_byte b (p+i).

Definition monitor (rom : heap) (base p n : Z) : assertion.
Proof.
  refine {| support := fun x => exists i, 0 <= i < n /\ x = Z_to_bv 64 (index base (p+i));
            holds := fun m => observed rom base m p n |}.
  intros m m' E H i I. destruct (H i I) as (b & (L & U & R) & Ok).
  exists b. split; [|exact Ok]. split; [exact L|]. split; [exact U|].
  intros j J. specialize (R j J). cbn zeta. rewrite E; [exact R|].
  exists i. split; [exact I|]. cbn in J. replace j with O by lia.
  now rewrite Z.add_0_r.
Defined.

Definition shadow rom base := Resource.Build_interpretation rom
  (fun p bs => monitor rom base p (Z.of_nat (length bs))).

Lemma shadow_below (rom : heap) base lo p (d : list byte) :
  0 <= base < 2^32 -> 0 < p -> p + Z.of_nat (length d) < 2^47 ->
  0x7fff7f800000 <= lo -> forall x,
  support (Resource.access (shadow rom base) p (map bv_unsigned d)) x -> bv_unsigned x < lo.
Proof.
  intros B P H L x [i [I ->]]. rewrite length_map in I.
  unfold index. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  rewrite Z.mod_small by (change (0 <= (p+i)/8 + base < 2^64); lia). lia.
Qed.

Definition view I m p (d : list byte) :=
  holds (Resource.footprint (Resource.points_to I p (map bv_unsigned d))) m.

Lemma direct_view rom m p d :
  view (Resource.direct rom) m p d <-> raw rom m p d.
Proof.
  unfold view. change (holds (Resource.data rom p (map bv_unsigned d)) m /\ True <-> raw rom m p d).
  rewrite read_bytes. tauto.
Qed.

Lemma shadow_view rom base m p d :
  view (shadow rom base) m p d <->
  raw rom m p d /\ observed rom base m p (Z.of_nat (length d)).
Proof.
  unfold view.
  change (holds (Resource.data rom p (map bv_unsigned d)) m /\
     observed rom base m p (Z.of_nat (length (map bv_unsigned d))) <->
    raw rom m p d /\ observed rom base m p (Z.of_nat (length d))).
  now rewrite read_bytes, length_map.
Qed.

Record layout := {
  height : SP -> Z;
  bottom : Z -> Z -> Z;
  resources : heap -> Z -> Z -> Z -> list byte -> registers -> Prop;
  setup : heap -> Z -> Z -> Z -> list byte -> registers -> Prop;
  interpret : Resource.interpretation;
  split : forall m lo sp p d r, resources m lo sp p d r <->
    setup m lo sp p d r /\ view interpret m p d;
  below : forall m lo sp p d r, 0 < p -> resources m lo sp p d r ->
    forall x, support (Resource.access interpret p (map bv_unsigned d)) x -> bv_unsigned x < lo;
  execute : call -> machine_state -> Prop;
  post : call -> Z -> machine_state -> Prop
}.

Variable L : layout.

Definition query s := Build_input (initial s) (ptr s) (map bv_unsigned (data s)).
Definition top s := height L (stack s).
Definition floor s := bottom L (low s) (top s).
Definition writes (s : call) : region := fun x => floor s <= bv_unsigned x < top s.

Definition conditions s :=
  0 <= initial s < 2^64 /\ 0 < ptr s /\ low s <= floor s /\
  (ptr s + Z.of_nat (length (data s)) <= low s \/ top s <= ptr s).

Definition pre s :=
  0 <= initial s < 2^64 /\ 0 < ptr s /\ low s <= floor s /\
  (ptr s + Z.of_nat (length (data s)) <= low s \/ top s <= ptr s) /\
  resources L (ram s) (low s) (top s) (ptr s) (data s) (regs s).

Lemma parts_of_pre s : pre s <-> conditions s /\
  resources L (ram s) (low s) (top s) (ptr s) (data s) (regs s).
Proof. unfold pre, conditions. tauto. Qed.

Definition reader : Access.layout :=
  {| Access.context := call; Access.memory := ram; Access.writes := writes;
     Access.setup := fun s q => conditions s /\
       setup L (ram s) (low s) (top s) (ptr s) (data s) (regs s) /\ q = query s;
     Access.interpret := fun _ => interpret L;
     Access.result := fun s v n => exists last, execute L s last /\
       post L s v last /\ ms_mem last = n |}.
Definition image := Access.abi reader.

Variable compute : input -> Z.
Variable answer : call -> Z.
Hypothesis value : forall s, pre s -> answer s = compute (query s).

Definition native := forall s, pre s ->
  exists last, execute L s last /\ post L s (answer s) last.

Lemma lift_value :
  (forall s v last, post L s v last -> modifies (writes s) (ram s) (ms_mem last)) ->
  native -> implements image compute.
Proof.
  intros Frame Run. apply (Access.lift reader compute).
  intros s q [C [S ->]] Live.
  assert (H : pre s) by (apply parts_of_pre; exact (conj C (proj2 (split L _ _ _ _ _ _) (conj S Live)))).
  destruct (Run s H) as (last & E & R). exists (ms_mem last).
  split; [exists last; rewrite <- (value s H); auto|exact (Frame _ _ _ R)].
Qed.

Lemma lower_value : implements image compute -> native.
Proof.
  intros C s H. apply parts_of_pre in H. destruct H as [Base N].
  destruct (proj1 (split L _ _ _ _ _ _) N) as [S Live].
  destruct (Access.run reader compute C s (query s) (conj Base (conj S eq_refl)))
    as (n & (last & E & R & _) & _).
  - destruct Base as (_ & P & B & D). intros x W [X|X].
    + change (ptr s <= bv_unsigned x < ptr s + Z.of_nat (length (map bv_unsigned (data s)))) in X.
      rewrite length_map in X. change (floor s <= bv_unsigned x < top s) in W. lia.
    + pose proof (below L _ _ _ _ _ _ P N x X).
      change (floor s <= bv_unsigned x < top s) in W. lia.
  - exact Live.
  - exists last. now rewrite (value s (proj2 (parts_of_pre s) (conj Base N))).
Qed.
End Calls.
