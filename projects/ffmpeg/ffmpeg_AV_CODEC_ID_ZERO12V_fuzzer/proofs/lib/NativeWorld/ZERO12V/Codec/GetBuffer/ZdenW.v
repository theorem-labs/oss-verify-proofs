(* SPDX-License-Identifier: MIT *)
(** A Z-valued evaluator for the engine's symbolic terms ([ZdenBase.zden] plus the 32-bit multiply/divide
    [SMdw]), and the way the callee proofs use it: a term whose only atom is one register atom [n] has a value that
    depends only on that atom ([zdenw_ext]), so a fact about all values of the atom in a finite set (the aligned
    widths/heights, 16 to 16384) is checked by computation over the set ([forall_range]).  Generic: no image, no
    address. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ZdenBase.
Import ListNotations.
Open Scope Z_scope.

Fixpoint zdenw (E : env) (v : sv) : Z :=
match v with
| SLit z => zcanon z
| SOff n z => zcanon (u E n + z)
| SAlu op a b => zalu64 op (zdenw E a) (zdenw E b)
| SAluw op a b => zalu32 op (zdenw E a) (zdenw E b)
| SMd op a b => zmd64 op (zdenw E a) (zdenw E b)
| SMdw op a b => zmd32 op (zdenw E a) (zdenw E b)
| SExt sg w a => zext_low sg w (zdenw E a)
| _ => bv_unsigned (sv_denot E v)
end.
Lemma zdenw_ok : forall E v, sv_denot E v = Z_to_bv 64 (zdenw E v).
Proof.
intros E v. induction v; cbn [zdenw sv_denot];
  try (rewrite IHv1, IHv2); try (symmetry; apply lit_of_word).
- rewrite Z_to_bv64_canon. reflexivity.
- unfold u. rewrite Z_to_bv64_canon. reflexivity.
- apply zalu64_sound.
- apply zalu32_sound.
- apply zmd64_sound.
- apply zmd32_sound.
- rewrite IHv. apply zext_low_sound.
Qed.

(** terms built from literals, the one atom [n] and the arithmetic constructors *)
Fixpoint only_atom (n : nat) (v : sv) : bool :=
match v with
| SLit _ => true
| SOff m _ => Nat.eqb m n
| SAlu _ a b | SAluw _ a b | SMd _ a b | SMdw _ a b => only_atom n a && only_atom n b
| SExt _ _ a => only_atom n a
| _ => false
end.
Lemma zdenw_ext : forall n E E' v, only_atom n v = true -> u E n = u E' n -> zdenw E v = zdenw E' v.
Proof.
intros n E E' v. induction v; cbn [only_atom zdenw]; intros H Hu; try discriminate;
  try (apply andb_prop in H as [H1 H2]; rewrite (IHv1 H1 Hu), (IHv2 H2 Hu); reflexivity).
- reflexivity.
- apply Nat.eqb_eq in H. subst. rewrite Hu. reflexivity.
- rewrite (IHv H Hu). reflexivity.
Qed.

(** the environment in which every atom has value z *)
Definition envz (z : Z) : env := mkEnv (fun _ => Z_to_bv 64 z) (fun _ => []).
Lemma u_envz : forall z n, 0 <= z < 2 ^ 64 -> u (envz z) n = z.
Proof. intros z n H. unfold u, envz. cbn [ew]. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. Qed.

(** evaluation of a term over one atom, at a value *)
Definition evz (z : Z) (v : sv) : Z := zdenw (envz z) v.
Lemma zdenw_evz : forall n E v, only_atom n v = true -> zdenw E v = evz (u E n) v.
Proof. intros n E v H. unfold evz. apply (zdenw_ext n); [exact H|]. rewrite u_envz by apply u_range. reflexivity. Qed.
Lemma denot_evz : forall n E v, only_atom n v = true -> sv_denot E v = Z_to_bv 64 (evz (u E n) v).
Proof. intros n E v H. rewrite zdenw_ok. f_equal. apply (zdenw_evz n). exact H. Qed.

(** a property of all multiples of [st] in [st, st * k] (k + 1 >= 1) *)
Lemma forall_range : forall (f : Z -> bool) st k z,
  forallb (fun i => f (st * Z.of_nat i)) (seq 1 k) = true -> 0 < st -> st <= z <= st * Z.of_nat k -> z mod st = 0 -> f z = true.
Proof.
intros f st k z H Hst Hz Hm. rewrite forallb_forall in H.
apply Z.mod_divide in Hm as [q ->]; [|lia].
assert (Hq : 1 <= q <= Z.of_nat k) by nia.
specialize (H (Z.to_nat q) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia. rewrite Z.mul_comm. exact H.
Qed.

(** branch conditions over one atom *)
Definition cond_check (z : Z) (c : acond) : bool :=
  branch_taken (ac_c c) (Z_to_bv 64 (evz z (ac_a c))) (Z_to_bv 64 (evz z (ac_b c))).
Definition conds_atom (n : nat) (cs : list acond) : bool := forallb (fun c => only_atom n (ac_a c) && only_atom n (ac_b c)) cs.
Lemma conds_of_check : forall n E cs, conds_atom n cs = true -> forallb (cond_check (u E n)) cs = true -> conds_ok E cs.
Proof.
intros n E cs. induction cs as [|c cs IH]; cbn [conds_atom forallb conds_ok]; intros H1 H2; [exact I|].
apply andb_prop in H1 as [H1 H1']. apply andb_prop in H2 as [H2 H2']. apply andb_prop in H1 as [Ha Hb].
split; [|exact (IH H1' H2')]. unfold acond_ok. rewrite (denot_evz n E _ Ha), (denot_evz n E _ Hb). exact H2.
Qed.
