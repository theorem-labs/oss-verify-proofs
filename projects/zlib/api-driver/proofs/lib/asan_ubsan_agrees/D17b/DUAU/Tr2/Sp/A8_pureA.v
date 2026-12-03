(*                      (                      ;                   ): D17b/DUAU/Tr2/Sp/A8_pureA.v, the CODE-FREE part of the
   11-15 D17b/Both/DUA/Sp/A8_segA.v (md5                                 , no replay text), under the 11-15 names, for the AU
   texts that Required A8_segA for its helpers (            adds NAME rules A8_segA.<name> -> A8_pureA.<name> to rules-AU).
   A8_segA itself has NO AU twin: its walk part (A8_ENTRY / A8_RET_* / A8_Z / A8_EXIT, a8A_s1 .. a8A_s20) names 11-15
   f_dsl_step offsets; AU arm 8's r2 walk is          's AU_A08 walk.
   Carried: hset_findA (+ hset_findA_some), zeros_nthA, shr3_rngA, lbu_le8_0A, set_nth_mid, land_m257A, A_FMT_def_headerA,
   and the two code-free tactics shz_rd / shk (11-15 A_reportWA names A8_segA.shk).
   NOT carried: hblkA. It has no code address, but its body fixes the 11-15 arm-8 FRAME span (h apart from [S1, S1 + 224));
   r2 AU arm 8's frame is [SB, SB + 536) (         's AU_A08_walkB hblk8), so the 11-15 predicate would be wrong in AU.
   Its users (11-15 A8_axA, A8_tailA) are arm-8 texts.
   Changes against the 11-15 text: the imports (AU paths, only what these names need); lbu_le8_0A's proof names
   CellBridge.le8_Z_to_bv and Mem.zext_extract_byte by module (as          's AU_A08_walkD); shk names
   LibA.StepF.if_false by module; one RETARGET (A_FMT_def_headerA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.

Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the inlined dsl_hset's scan: the first slot from [t] of kind K_DEF (3) holding [pv] *)
Fixpoint hset_findA (hs : list (Z * Z * Z)) (t : Z) (c : nat) (pv : Z) : option Z :=
  match c with
  | O => None
  | S c' => match nth_error hs (Z.to_nat t) with
            | Some (k, p, _) => if (k =? 3) && (p =? pv) then Some t else hset_findA hs (t + 1) c' pv
            | None => None
            end
  end.

Lemma hset_findA_some : forall hs t c pv slot, hset_findA hs t c pv = Some slot ->
  t <= slot /\ slot < t + Z.of_nat c /\ exists n, nth_error hs (Z.to_nat slot) = Some (3, pv, n).
Proof.
  intros hs t c pv. revert t. induction c as [|c IH]; intros t slot H; cbn [hset_findA] in H; [discriminate|].
  destruct (nth_error hs (Z.to_nat t)) as [[[k p] n]|] eqn:E; [| discriminate].
  destruct (Z.eqb_spec k 3) as [->|NK]; destruct (Z.eqb_spec p pv) as [->|NP]; cbn [andb] in H.
  - injection H as <-. split; [lia|]. split; [lia|]. exists n. exact E.
  - destruct (IH _ _ H) as (A & B & C). split; [lia|]. split; [lia| exact C].
  - destruct (IH _ _ H) as (A & B & C). split; [lia|]. split; [lia| exact C].
  - destruct (IH _ _ H) as (A & B & C). split; [lia|]. split; [lia| exact C].
Qed.

(* an explicit read fact for the shadow byte at granule offset k of a zero-shadow region H (u8ro base zeros), as
   DUA/A_u16's shz_rd *)
Lemma zeros_nthA : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.
Ltac shz_rd H k :=
  lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (B + k)) H
                  (zeros_nthA n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

(* the shadow granule of a field at offset c <= 72 of a block at x lies among the block's first 10 shadow bytes *)
Lemma shr3_rngA : forall x c, 0 <= x -> 0 <= c <= 72 -> Z.shiftr x 3 <= Z.shiftr (x + c) 3 < Z.shiftr x 3 + 10.
Proof.
  intros x c Hx Hc. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(* lbu of the low byte of an le8 cell, as the footprint stepper leaves it *)
Lemma lbu_le8_0A : forall hn,
  bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (wz hn))))))) = hn mod 256.
Proof.
  intros hn. rewrite CellBridge.le8_Z_to_bv. cbn [Z_to_le_bytes skipn firstn]. rewrite Mem.zext_extract_byte. unfold zxb.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8. change (Z.of_N 64) with 64.
  rewrite (Z.mod_small (hn mod 2 ^ 8) (2 ^ 64)) by (pose proof (Z.mod_pos_bound hn (2 ^ 8) ltac:(lia)); lia).
  reflexivity.
Qed.

(* a shadow check's bnez on a literal 0 byte (lb or lbu): not taken *)
Ltac shk :=
  first [ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.StepF.if_false
        | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF ?s ?r ?q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF s r q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R Fr b x y z w)) end
        | idtac ].

Lemma set_nth_mid {A} : forall (pre post : list A) e v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth (length pre) (pre ++ e :: post) v = pre ++ v :: post.
Proof. induction pre as [|x pre IH]; intros post e v; [reflexivity|]. cbn [length app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth]. rewrite IH. reflexivity. Qed.

Lemma land_m257A : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

(* RETARGET (         ): the 11-15 .str.51 ("def_header wb=%d xlen=%u name=%d comm=%d hcrc=%d rw=%d rc=%d\n") is the AU
   image's .str.50, the format r2 AU arm 8 passes to its printf (         's AU_A08_walkD P8_FMT, whose walk computes it
   from the arm's own address instructions); AU .str numbering differs from 11-15, so it is named by content. *)
Definition A_FMT_def_headerA : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__50.
