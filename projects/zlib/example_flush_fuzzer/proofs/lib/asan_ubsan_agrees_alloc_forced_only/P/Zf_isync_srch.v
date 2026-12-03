(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_dkit Z_ikit Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zf_isync_defs.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the plain stepper's form of the branch-free miss value (`snez ; subw ; add -1 ; and`): k when the byte is 0,
    else 0 (k = 4 - got) *)
Lemma miss_valP : forall u k, 0 <= u -> 0 <= k < 256 ->
  Z.land (Z.land (Z.b2z (0 <? u) + -1) 18446744073709551615) k = if u =? 0 then k else 0.
Proof.
  intros u k Hu Hk. destruct (Z.ltb_spec 0 u) as [H|H].
  - cbn [Z.b2z]. replace (u =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - assert (E : u = 0) by lia. subst u. cbn [Z.b2z].
    change (Z.land (0 + -1) 18446744073709551615) with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. rewrite Z.eqb_refl. apply Z.mod_small. lia.
Qed.

(* a literal branch taken / not taken (no `if` is left when the stepper folded it) *)
Local Ltac bt := first [ br_true | idtac ].
Local Ltac bf := first [ br_false | idtac ].

(* the expected byte in the beq's hypothesis, as a literal *)
Local Ltac fold_K K :=
  match type of K with context [Z.land ?a 255] => let v := eval vm_compute in (Z.land a 255) in change (Z.land a 255) with v in K end.

(* one step of the model, the new count G' a literal; tac proves sync_step g (bv_unsigned c) = G' *)
Local Ltac model_step g G' tac :=
  lazymatch goal with |- context [syncsearch_loop (bz8 (?c :: ?d)) g ?idx] =>
    let EM := fresh "EM" in
    assert (EM : syncsearch_loop (bz8 (c :: d)) g idx = syncsearch_loop (bz8 d) G' (idx + 1))
      by (rewrite bz8_cons, ssl_cons by lia; f_equal; tac);
    rewrite EM; clear EM end.

Local Ltac s_done := apply evt_done; do 2 eexists; cbn [fst snd]; zreg_eq.

(* a miss: snez ; subw ; add -1 ; and ; j *)
Local Ltac s_miss_steps c K4 :=
  zs; zs; zs; zs; zs; rewrite (miss_valP (bv_unsigned c) K4) by lia.

(* ---- the search over next_in (0x1f074) ---- *)

(* the turn's tail from 0x1f0a8 (add a4 ; add a3 ; bgeu a4,a5), the new count G' < 4 in a1:
   out at the input's end, else bltu a1,a6 back to the head and the induction hypothesis *)
Local Ltac s2_tail_go IH BY' MI d p idx n G' :=
  zs; zs; zs;
  destruct d as [|?c2 ?d2];
  [ cbn [length] in *; br_true; change (bz8 []) with (@nil Z); rewrite ssl_nil; s_done
  | cbn [length] in *; rewrite !Nat2Z.inj_succ in *; br_false; zs; bt;
    eapply evt_mono;
    [ eapply evt_eq;
      [| eapply IH with (p := p) (idx := idx + 1) (n := n) (got := G');
         [exact BY' | discriminate | lia | lia | lia | lia | lia | lia | exact MI]];
      zreg_eq
    | let ms' := fresh "ms'" in intros ms' (?t0' & ?a7' & ->); do 2 eexists; zreg_eq ] ].

(* the same tail with the new count 4: out either way (bgeu at the input's end, or bltu not taken) *)
Local Ltac s2_tail_stop d :=
  zs; zs; zs;
  destruct d as [|?c2 ?d2];
  [ cbn [length] in *; br_true; change (bz8 []) with (@nil Z); rewrite ssl_nil; s_done
  | cbn [length] in *; rewrite !Nat2Z.inj_succ in *; br_false; zs; bf; rewrite ssl_full by lia; s_done ].

Lemma isy_s2_loop : forall (d : list byte) (ra sp' gp tp t0 t1 t2 s0 s1 a0 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p idx n got : Z),
  bytes_at psegs m (p + idx) d -> d <> [] ->
  0 <= p -> 0 <= idx -> p + idx + Z.of_nat (length d) < 2^63 -> n = idx + Z.of_nat (length d) -> n < 2^32 -> 0 <= got < 4 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0' a7',
      ms' = MS (mkR ra sp' gp tp t0' t1 t2 s0 s1 a0 (wz (fst (syncsearch_loop (bz8 d) got idx))) (wz p)
                   (wz (snd (syncsearch_loop (bz8 d) got idx))) (wz (snd (syncsearch_loop (bz8 d) got idx))) (wz n) (wz 4) a7'
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz ZF_ISY_G) fc None m (seg_rom psegs))
    (MS (mkR ra sp' gp tp t0 t1 t2 s0 s1 a0 (wz got) (wz p) (wz idx) (wz idx) (wz n) (wz 4) a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZF_ISY_S2) fc None m (seg_rom psegs)).
Proof.
  induction d as [|c d IH]; intros until got; intros BY NE Hp Hi Hl Hn Hn32 Hg MI; [congruence|].
  cbn [length] in Hl, BY, Hn |- *. rewrite Nat2Z.inj_succ in *.
  pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
  assert (BY' : bytes_at psegs m (p + (idx + 1)) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. replace (p + (idx + 1)) with (p + idx + 1) by lia. exact (proj2 BY). }
  pose proof (u8ro_read psegs m (p + idx) (c :: d) 0 c (wa (p + idx + 0)) BY eq_refl ltac:(lia) eq_refl) as RD.
  replace (p + idx + 0) with (p + idx) in RD by lia.
  unfold ZF_ISY_S2, ZF_ISY_G in *.
  (* add a7,a2,a4 ; lbu a7,0(a7) *)
  zs. zs. clear RD BY.
  assert (GC : got = 0 \/ got = 1 \/ got = 2 \/ got = 3) by lia.
  destruct GC as [-> | [-> | [-> | ->]]].
  - (* got = 0, the expected byte is 0: sext.w t0,a1 ; sltiu t0,t0,2 ; add t0,t0,-1 ; zext.b t0,t0 ; beq t0,a7 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + zs. model_step 0 1 ltac:(rewrite sync_step_hit; [reflexivity | symmetry; exact K]).
      s2_tail_go IH BY' MI d p idx n 1.
    + s_miss_steps c 4.
      replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      model_step 0 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | lia]).
      s2_tail_go IH BY' MI d p idx n 0.
  - (* got = 1, the expected byte is 0 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + zs. model_step 1 2 ltac:(rewrite sync_step_hit; [reflexivity | symmetry; exact K]).
      s2_tail_go IH BY' MI d p idx n 2.
    + s_miss_steps c 3.
      replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      model_step 1 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | lia]).
      s2_tail_go IH BY' MI d p idx n 0.
  - (* got = 2, the expected byte is 255 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + zs. model_step 2 3 ltac:(rewrite sync_step_hit; [reflexivity | symmetry; exact K]).
      s2_tail_go IH BY' MI d p idx n 3.
    + s_miss_steps c 2.
      destruct (Z.eq_dec (bv_unsigned c) 0) as [Z0|NZ].
      * replace (bv_unsigned c =? 0) with true by (symmetry; apply Z.eqb_eq; exact Z0). cbv iota.
        model_step 2 2 ltac:(rewrite sync_step_z; [reflexivity | intros X; apply K; rewrite X; reflexivity | exact Z0]).
        s2_tail_go IH BY' MI d p idx n 2.
      * replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
        model_step 2 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | exact NZ]).
        s2_tail_go IH BY' MI d p idx n 0.
  - (* got = 3, the expected byte is 255; a hit ends the search *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + zs. model_step 3 4 ltac:(rewrite sync_step_hit; [reflexivity | symmetry; exact K]).
      s2_tail_stop d.
    + s_miss_steps c 1.
      destruct (Z.eq_dec (bv_unsigned c) 0) as [Z0|NZ].
      * replace (bv_unsigned c =? 0) with true by (symmetry; apply Z.eqb_eq; exact Z0). cbv iota.
        model_step 3 1 ltac:(rewrite sync_step_z; [reflexivity | intros X; apply K; rewrite X; reflexivity | exact Z0]).
        s2_tail_go IH BY' MI d p idx n 1.
      * replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
        model_step 3 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | exact NZ]).
        s2_tail_go IH BY' MI d p idx n 0.
Qed.

(* ---- the search over buf (0x1eff8) ---- *)

(* the turn's tail from 0x1f02c (add a3 ; bgeu a3,a2), the new count G' < 4 in a1:
   out at the bytes' end, else bltu a1,a5 back to the head and the induction hypothesis *)
Local Ltac s1_tail_go IH BY' MI d p idx n G' :=
  zs; zs;
  destruct d as [|?c2 ?d2];
  [ cbn [length] in *; br_true; change (bz8 []) with (@nil Z); rewrite ssl_nil; s_done
  | cbn [length] in *; rewrite !Nat2Z.inj_succ in *; br_false; zs; bt;
    eapply evt_mono;
    [ eapply evt_eq;
      [| eapply IH with (p := p) (idx := idx + 1) (n := n) (got := G');
         [exact BY' | discriminate | lia | lia | lia | lia | lia | lia | exact MI]];
      zreg_eq
    | let ms' := fresh "ms'" in intros ms' (?a6' & ?a7' & ->); do 2 eexists; zreg_eq ] ].

(* the same tail with the new count 4: out either way (bgeu at the bytes' end, or bltu not taken and `j`) *)
Local Ltac s1_tail_stop d :=
  zs; zs;
  destruct d as [|?c2 ?d2];
  [ cbn [length] in *; br_true; change (bz8 []) with (@nil Z); rewrite ssl_nil; s_done
  | cbn [length] in *; rewrite !Nat2Z.inj_succ in *; br_false; zs; bf; zs; rewrite ssl_full by lia; s_done ].

Lemma isy_s1_loop : forall (d : list byte) (ra sp' gp tp t0 t1 t2 s0 s1 a0 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p idx n got : Z),
  bytes_at psegs m (p + idx) d -> d <> [] ->
  0 <= p -> 0 <= idx -> p + idx + Z.of_nat (length d) < 2^63 -> n = idx + Z.of_nat (length d) -> n < 2^32 -> 0 <= got < 4 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists a6' a7',
      ms' = MS (mkR ra sp' gp tp t0 t1 t2 s0 s1 a0 (wz (fst (syncsearch_loop (bz8 d) got idx))) (wz n)
                   (wz (snd (syncsearch_loop (bz8 d) got idx))) (wz p) (wz 4) a6' a7'
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz ZF_ISY_J) fc None m (seg_rom psegs))
    (MS (mkR ra sp' gp tp t0 t1 t2 s0 s1 a0 (wz got) (wz n) (wz idx) (wz p) (wz 4) a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZF_ISY_S1) fc None m (seg_rom psegs)).
Proof.
  induction d as [|c d IH]; intros until got; intros BY NE Hp Hi Hl Hn Hn32 Hg MI; [congruence|].
  cbn [length] in Hl, BY, Hn |- *. rewrite Nat2Z.inj_succ in *.
  pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
  assert (BY' : bytes_at psegs m (p + (idx + 1)) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. replace (p + (idx + 1)) with (p + idx + 1) by lia. exact (proj2 BY). }
  pose proof (u8ro_read psegs m (p + idx) (c :: d) 0 c (wa (p + idx + 0)) BY eq_refl ltac:(lia) eq_refl) as RD.
  replace (p + idx + 0) with (p + idx) in RD by lia.
  unfold ZF_ISY_S1, ZF_ISY_J in *.
  (* add a6,a4,a3 ; lbu a6,0(a6) *)
  zs. zs. clear RD BY.
  assert (GC : got = 0 \/ got = 1 \/ got = 2 \/ got = 3) by lia.
  destruct GC as [-> | [-> | [-> | ->]]].
  - (* got = 0: sext.w a7,a1 ; sltiu a7,a7,2 ; add a7,a7,-1 ; zext.b a7,a7 ; beq a7,a6 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + zs. model_step 0 1 ltac:(rewrite sync_step_hit; [reflexivity | symmetry; exact K]).
      s1_tail_go IH BY' MI d p idx n 1.
    + s_miss_steps c 4.
      replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      model_step 0 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | lia]).
      s1_tail_go IH BY' MI d p idx n 0.
  - (* got = 1 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + zs. model_step 1 2 ltac:(rewrite sync_step_hit; [reflexivity | symmetry; exact K]).
      s1_tail_go IH BY' MI d p idx n 2.
    + s_miss_steps c 3.
      replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      model_step 1 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | lia]).
      s1_tail_go IH BY' MI d p idx n 0.
  - (* got = 2 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + zs. model_step 2 3 ltac:(rewrite sync_step_hit; [reflexivity | symmetry; exact K]).
      s1_tail_go IH BY' MI d p idx n 3.
    + s_miss_steps c 2.
      destruct (Z.eq_dec (bv_unsigned c) 0) as [Z0|NZ].
      * replace (bv_unsigned c =? 0) with true by (symmetry; apply Z.eqb_eq; exact Z0). cbv iota.
        model_step 2 2 ltac:(rewrite sync_step_z; [reflexivity | intros X; apply K; rewrite X; reflexivity | exact Z0]).
        s1_tail_go IH BY' MI d p idx n 2.
      * replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
        model_step 2 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | exact NZ]).
        s1_tail_go IH BY' MI d p idx n 0.
  - (* got = 3; a hit ends the search *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + zs. model_step 3 4 ltac:(rewrite sync_step_hit; [reflexivity | symmetry; exact K]).
      s1_tail_stop d.
    + s_miss_steps c 1.
      destruct (Z.eq_dec (bv_unsigned c) 0) as [Z0|NZ].
      * replace (bv_unsigned c =? 0) with true by (symmetry; apply Z.eqb_eq; exact Z0). cbv iota.
        model_step 3 1 ltac:(rewrite sync_step_z; [reflexivity | intros X; apply K; rewrite X; reflexivity | exact Z0]).
        s1_tail_go IH BY' MI d p idx n 1.
      * replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
        model_step 3 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | exact NZ]).
        s1_tail_go IH BY' MI d p idx n 0.
Qed.
