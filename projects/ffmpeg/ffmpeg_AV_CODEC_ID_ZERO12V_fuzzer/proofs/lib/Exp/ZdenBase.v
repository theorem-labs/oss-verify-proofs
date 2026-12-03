(* Decoder-neutral: the Z denotation zden of engine terms and its arithmetic lemmas.
   Split out of Y216NestArith (runs/split-neutral/split.py). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov.
Import ListNotations.
Open Scope Z_scope.

Definition u (E : env) (n : nat) : Z := bv_unsigned (ew E n).
Lemma u_range : forall E n, 0 <= u E n < 2 ^ 64.
Proof. intros E n. unfold u. pose proof (bv_unsigned_in_range 64 (ew E n)) as H. unfold bv_modulus in H. exact H. Qed.

Fixpoint zden (E : env) (v : sv) : Z :=
match v with
| SLit z => zcanon z
| SOff n z => zcanon (u E n + z)
| SAlu op a b => zalu64 op (zden E a) (zden E b)
| SAluw op a b => zalu32 op (zden E a) (zden E b)
| SMd op a b => zmd64 op (zden E a) (zden E b)
| _ => bv_unsigned (sv_denot E v)
end.
Lemma zden_ok : forall E v, sv_denot E v = Z_to_bv 64 (zden E v).
Proof.
intros E v. induction v; cbn [zden sv_denot];
  try (rewrite IHv1, IHv2); try (symmetry; apply lit_of_word).
- rewrite Z_to_bv64_canon. reflexivity.
- unfold u. rewrite Z_to_bv64_canon. reflexivity.
- apply zalu64_sound.
- apply zalu32_sound.
- apply zmd64_sound.
Qed.
Lemma u_den : forall E v, bv_unsigned (sv_denot E v) = zcanon (zden E v).
Proof. intros E v. rewrite zden_ok. apply unsigned_lit. Qed.

Lemma zc_small : forall z, 0 <= z < 2 ^ 64 -> zcanon z = z.
Proof. intros z H. unfold zcanon, M64. apply Z.mod_small. exact H. Qed.
Lemma zc_u : forall E n, zcanon (u E n) = u E n.
Proof. intros E n. apply zc_small, u_range. Qed.

Lemma den_add : forall E a b, bv_unsigned (sv_denot E (SAlu ALU_ADD (SOff a 0) (SOff b 0))) = (u E a + u E b) mod 2 ^ 64.
Proof.
intros E a b. rewrite u_den. cbn [zden]. rewrite !Z.add_0_r, !zc_u. unfold zalu64, zalu_raw. rewrite !zc_u.
unfold zcanon, M64. apply Z.mod_mod. lia.
Qed.
Lemma den_off : forall E a c, bv_unsigned (sv_denot E (SOff a c)) = (u E a + c) mod 2 ^ 64.
Proof. intros E a c. rewrite u_den. cbn [zden]. unfold zcanon, M64. apply Z.mod_mod. lia. Qed.
Lemma den_addw1 : forall E a, 0 <= u E a < 2 ^ 30 ->
  bv_unsigned (sv_denot E (SAluw ALU_ADD (SOff a 0) (SLit 1))) = u E a + 1.
Proof.
intros E a H. rewrite u_den. cbn [zden]. rewrite Z.add_0_r, zc_u.
unfold zalu32, zalu_raw, zu32, M32.
rewrite (zc_small 1) by lia. rewrite (Z.mod_small (u E a)) by lia. rewrite (Z.mod_small 1 (2 ^ 32)) by lia.
rewrite bv_swrap_small by (unfold bv_half_modulus, bv_modulus; change (2 ^ Z.of_N 32) with (2 ^ 32);
  replace (2 ^ 32 / 2) with (2 ^ 31) by reflexivity; lia).
rewrite (zc_small (u E a + 1)) by lia. apply zc_small. lia.
Qed.
Lemma zalu_add : forall x y, 0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 -> zalu64 ALU_ADD x y = zcanon (x + y).
Proof. intros x y Hx Hy. unfold zalu64, zalu_raw. rewrite (zc_small x Hx), (zc_small y Hy). reflexivity. Qed.
Lemma zmd_mul : forall x y, 0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 -> zmd64 M_MUL x y = zcanon (x * y).
Proof. intros x y Hx Hy. unfold zmd64, zmd_raw. rewrite (zc_small x Hx), (zc_small y Hy). reflexivity. Qed.
Lemma den_t6 : forall E a b c d, 0 <= u E a + u E b + u E c * u E d < 2 ^ 64 ->
  bv_unsigned (sv_denot E (SAlu ALU_ADD (SOff a 0) (SAlu ALU_ADD (SOff b 0) (SMd M_MUL (SOff c 0) (SOff d 0)))))
  = u E a + u E b + u E c * u E d.
Proof.
intros E a b c d H. pose proof (u_range E a) as Ra. pose proof (u_range E b) as Rb.
pose proof (u_range E c) as Rc. pose proof (u_range E d) as Rd.
assert (Hcd : 0 <= u E c * u E d < 2 ^ 64) by (split; [apply Z.mul_nonneg_nonneg; lia | lia]).
rewrite u_den. cbn [zden]. rewrite !Z.add_0_r, !zc_u.
rewrite (zmd_mul _ _ Rc Rd), (zc_small _ Hcd), (zalu_add _ _ Rb Hcd), (zc_small (u E b + _)) by lia.
rewrite (zalu_add _ _ Ra) by lia. rewrite Z.add_assoc. rewrite (zc_small (u E a + u E b + _)) by lia. apply zc_small. lia.
Qed.
