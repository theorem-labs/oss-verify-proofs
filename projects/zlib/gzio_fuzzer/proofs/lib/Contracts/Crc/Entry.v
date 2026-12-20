(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Checksum Require Fold.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Checksum Require Import Event Entry.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Crc Require Import Spec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Framework Require Resource.
Local Open Scope Z_scope.

Definition abi := @layout word.
Definition framed (L : abi) := contract (image L).
Definition update := Fold.crc32_upd.

(* Comparing the updates directly expands eight nested polynomial steps.
   Compare the step before either model applies it to a byte. *)
Ltac same_fold iter1 iter2 step1 step2 fold1 fold2 :=
  assert (H : iter1 = iter2) by reflexivity;
  assert (S : step1 = step2) by (unfold step1, step2; rewrite H; reflexivity);
  unfold fold1, fold2; rewrite S; reflexivity.

Ltac same_update iter step fold_bytes model upd :=
  unfold update;
  assert (F : ZChecksum.crc_fold = fold_bytes) by
    (same_fold ZChecksum.xtn iter ZChecksum.crc_step step ZChecksum.crc_fold fold_bytes);
  assert (M : ZChecksum.crc32_model = model) by
    (unfold ZChecksum.crc32_model, model; rewrite F; reflexivity);
  unfold Fold.crc32_upd, upd; rewrite M; reflexivity.

Section Model.
Variable upd : Z -> list Z -> Z.
Hypothesis same : update = upd.
Definition answer (s : @call word) := upd (initial s) (map bv_unsigned (data s)).
Lemma nonnull (L : abi) s : pre L s -> answer s = checksum (query s).
Proof.
  intros (_ & P & _). unfold checksum, query. cbn [pointer].
  rewrite (proj2 (Z.eqb_neq (ptr s) 0) (Z.neq_sym _ _ (Z.lt_neq _ _ P))).
  unfold answer. rewrite <- same. reflexivity.
Qed.

Definition lift (L : abi) := lift_value L checksum answer (nonnull L).
Definition lower (L : abi) := lower_value L checksum answer (nonnull L).
End Model.

Definition even_return r :=
  let 'Regs ra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := r in
  bv_unsigned ra mod 2 = 0.

Ltac source_layout segs pc trace stack_ok bytes_ok invariant P :=
  refine ({| height := fun sp : word => bv_unsigned sp;
             bottom := fun lo _ => lo;
             resources := fun m lo sp p d r =>
               p + Z.of_nat (length d) < 2^63 /\ Z.of_nat (length d) < 2^32 /\
               bytes_ok segs m p d /\ invariant segs m /\ stack_ok segs m lo sp /\
               lo <= sp - 80 /\ sp < 2^63 /\ p + Z.of_nat (length d) <= lo /\ even_return r;
             setup := fun m lo sp p d r =>
               p + Z.of_nat (length d) < 2^63 /\ Z.of_nat (length d) < 2^32 /\
               invariant segs m /\ stack_ok segs m lo sp /\
               lo <= sp - 80 /\ sp < 2^63 /\ p + Z.of_nat (length d) <= lo /\ even_return r;
             interpret := Resource.direct (loaded segs);
             split := _; below := _;
             execute := fun s => trace segs (start (fun w => w) segs pc s);
             post := _ |});
  [ intros m lo sp p d r; rewrite direct_view; intuition assumption
  | intros m lo sp p d r _ _ x H; contradiction
  | ordinary_post P ].

Ltac source_proof same proof :=
  apply (lift _ same); [frame_post|];
  intros [[ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc] sp lo m a p d]
    (A & B & _ & _ & End & Len & Bytes & Inv & St & Low & High & D & Even);
  exact (proof ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m a p lo d A B End Len Bytes Inv St Low High D Even).

Ltac source_link same L verified :=
  intros ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m a p lo d A B End Len Bytes Inv St Low High D Even;
  let args := constr:(@Build_call word
    (Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    sp lo m a p d) in
  refine (lower _ same L verified args _);
  exact (conj A (conj B (conj (Z.le_refl lo) (conj (or_introl D)
    (conj End (conj Len (conj Bytes (conj Inv (conj St (conj Low (conj High (conj D Even)))))))))))).

Ltac ubsan_proof same proof :=
  apply (lift _ same); [frame_post|];
  intros [[ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc] sp lo m a p d]
    (A & B & _ & D & End & Len & Bytes & Inv & St & Low & High);
  exact (proof a p lo d ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m A B End Len Bytes Inv St Low High D).

Ltac ubsan_link same L verified :=
  intros a p lo d ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m A B End Len Bytes Inv St Low High D;
  let args := constr:(@Build_call word
    (Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    sp lo m a p d) in
  exact (lower _ same L verified args (conj A (conj B (conj (Z.le_refl lo) (conj D
    (conj End (conj Len (conj Bytes (conj Inv (conj St (conj Low High))))))))))).

Ltac shadow_layout segs k pc trace stack_ok bytes_ok invariant constants allowed runtime stack_bound high P :=
  refine ({| height := fun sp : word => bv_unsigned sp;
             bottom := fun lo _ => lo;
             resources := fun m lo sp p d _ =>
               invariant segs m /\ constants m /\ runtime m lo /\
               stack_ok segs m lo sp /\ lo + k <= sp /\ sp + 16 <= high /\
               p + Z.of_nat (length d) < 2^47 /\ Z.of_nat (length d) < 2^32 /\
               bytes_ok segs m p d /\ allowed segs m p (Z.of_nat (length d));
             setup := fun m lo sp p d _ =>
               invariant segs m /\ constants m /\ runtime m lo /\
               stack_ok segs m lo sp /\ lo + k <= sp /\ sp + 16 <= high /\
               p + Z.of_nat (length d) < 2^47 /\ Z.of_nat (length d) < 2^32;
             interpret := shadow (loaded segs) 0x7fff8000;
             split := _; below := _;
             execute := fun s => trace segs (start (fun w => w) segs pc s);
             post := _ |});
  [ intros m lo sp p d r; rewrite shadow_view; intuition assumption
  | intros m lo sp p d r Pos H;
    apply shadow_below; [split; reflexivity || lia | exact Pos | | ];
    destruct H as (_ & _ & [t [Art Limit]] & _ & _ & _ & End & _);
    [exact End | pose proof (stack_bound t m Art) as Bound; lazymatch type of Limit with ?z - _ <= _ => change (z - 0x800000 <= lo) in Limit end; lia]
  | ordinary_post P ].

Ltac shadow_proof same proof :=
  apply (lift _ same); [frame_post|];
  intros [[ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc] sp lo m a p d]
    (A & B & _ & D & Inv & C & (sig & Art & Limit) & St & Low & High & End & Len & Bytes & Acc);
  exact (proof sig lo a p d ra sp gp tp t0 t1 t2 s0 s1 _ _ _ a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Inv C Art Limit St Low High A B End Len D Bytes Acc
    eq_refl eq_refl eq_refl).

Ltac shadow_link same L verified :=
  intros sig lo a p d ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m Inv C Art Limit St Low High A B End Len D Bytes Acc -> -> ->;
  let args := constr:(@Build_call word
    (Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    sp lo m a p d) in
  refine (lower _ same L verified args _);
  refine (conj A (conj B (conj (Z.le_refl lo) (conj D
    (conj Inv (conj C (conj _ (conj St (conj Low (conj High (conj End (conj Len (conj Bytes Acc)))))))))))));
  exists sig; exact (conj Art Limit).
