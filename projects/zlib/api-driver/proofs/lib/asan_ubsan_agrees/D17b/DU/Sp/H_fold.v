(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]








 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_FOLD : Z := AddrU.f_dsl_fold.

(** the kit's fold, one byte at a time from the left *)
Lemma fnv_fold_nil : forall h, fnv_fold h [] = h.
Proof. reflexivity. Qed.
Lemma fnv_fold_cons : forall h b l, fnv_fold h (b :: l) = fnv_fold (fnv_step h b) l.
Proof. reflexivity. Qed.
Lemma fnv_fold_app1 : forall h l b, fnv_fold h (l ++ [b]) = fnv_step (fnv_fold h l) b.
Proof. intros h l b. unfold fnv_fold. rewrite fold_left_app. reflexivity. Qed.
Lemma fnv_step_range : forall h b, 0 <= fnv_step h b < 2^64.
Proof. intros h b. rewrite fnv_step_spec. unfold two64. apply Z.mod_pos_bound. lia. Qed.
Lemma fnv_fold_range : forall l h, 0 <= h < 2^64 -> 0 <= fnv_fold h l < 2^64.
Proof. induction l as [|b l IH]; intros h Hh; [rewrite fnv_fold_nil; exact Hh|]. rewrite fnv_fold_cons. apply IH. apply fnv_step_range. Qed.

Lemma firstn_S_snoc : forall {A} (l : list A) n x, nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof.
  induction l as [|y l IH]; intros [|n] x H; cbn in H; try discriminate.
  - inversion H. reflexivity.
  - cbn [firstn]. rewrite (IH n x H). reflexivity.
Qed.

Lemma fold_wf : forall v d, vmc_wf v -> 0 <= d < 2^64 -> vmc_wf (set_out v (mv_out_bytes v) (mv_out_written v) d).
Proof. intros v d WF Hd. destruct WF; split; cbn; try assumption. Qed.

Definition dsl_fold_post (x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (vA : Z) (v : vmc) (bs : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegs)
    /\ munch [(vA + 160, vA + 168)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (set_out v (mv_out_bytes v) (mv_out_written v) (fnv_fold (mv_digest v) (map bv_unsigned bs))).

Section Proof.
  Variables (x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (vA : Z) (v : vmc) (bs : list byte) (P n : Z) (m : word -> option byte).
  Hypothesis WF : vmc_wf v.
  Hypothesis AL : vA mod 8 = 0.
  Hypothesis VP : 0 < vA.
  Hypothesis VB : vA + VSIZE <= 2^64.
  Hypothesis PB : bytes_at psegs m P bs.
  Hypothesis PP : 0 < P.
  Hypothesis LEN : Z.of_nat (length bs) = n.
  Hypothesis MI : mem_inv psegs m.

  Let POST := dsl_fold_post x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc vA v bs m.

  (** the loop at        : i bytes folded (a3 = h_i), a1 = p + i, a2 = n - i > 0, a4 = i, a5 = ~p, a6 = the prime;
      V open as one chunk [VC] (the digest cell still holds the entry value) *)
  Lemma fold_loop : forall (k : nat) (i : Z) (x17 : word),
    Z.to_nat (n - i) = k -> 0 <= i < n ->
    rw_cells psegs m vA (vcells v) ->
    evt psegs POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 (P + i)) (Z_to_bv 64 (n - i))
               (Z_to_bv 64 (fnv_fold (mv_digest v) (map bv_unsigned (firstn (Z.to_nat i) bs)))) (Z_to_bv 64 i)
               (Z_to_bv 64 (18446744073709551615 - P)) (Z_to_bv 64 1099511628211) x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_dsl_fold + 0x24))) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros i x17 Hk Hi V; [lia|].
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. unfold VSIZE in VB.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_digest v WF) as Rdg. unfold zu64 in Rdg.
    pose proof (fnv_fold_range (map bv_unsigned (firstn (Z.to_nat i) bs)) (mv_digest v) Rdg) as Rh.
    pose proof (munch_refl [(vA + 160, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    pose proof (u8ro_read psegs _ P bs i b (wa (P + i)) PB NB ltac:(lia) eq_refl) as RD.
    (* bltu ~p, i -> trap: never (p + i < 2^64) *)
    zstep. br_f K0. clear K0.
    (* lbu ; i+1 ; n-1 ; xor ; mul ; p+1 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* the register now holds h_{i+1} *)
    replace (Z_to_bv 64 (Z.lxor (fnv_fold (mv_digest v) (map bv_unsigned (firstn (Z.to_nat i) bs))) (bv_unsigned b) * 1099511628211))
      with (Z_to_bv 64 (fnv_fold (mv_digest v) (map bv_unsigned (firstn (Z.to_nat (i + 1)) bs))))
      by (rewrite Z.add_1_r, Z2Nat.inj_succ, (firstn_S_snoc _ _ _ NB), map_app by lia; cbn [map];
          rewrite fnv_fold_app1; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
          rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
    replace (P + i + 1) with (P + (i + 1)) by lia.
    (* bne n-i-1, 0 *)
    zstep.
    destruct (Z.eq_dec (i + 1) n) as [END|MORE].
    - (* last byte: sd h,160(V); ret *)
      br_f K1. clear K1.
      vat_open V.
      zstep. zstep.
      apply evt_done. unfold POST, dsl_fold_post. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
      vat_close.
      replace (fnv_fold (mv_digest v) (map bv_unsigned bs)) with (fnv_fold (mv_digest v) (map bv_unsigned (firstn (Z.to_nat (i + 1)) bs)))
        by (rewrite firstn_all2 by lia; reflexivity).
      exact V.
    - br_t K1. clear K1.
      replace (n - i + -1) with (n - (i + 1)) by lia.
      apply (IH (i + 1)); [lia | lia | exact V].
  Qed.

  Lemma dsl_fold_spec_ : forall (x13 x14 x15 x16 x17 : word),
    VAT psegs m vA v ->
    evt psegs POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 P) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_FOLD) fc None m (seg_rom psegs)).
  Proof.
    intros x13 x14 x15 x16 x17 V. unfold U_DSL_FOLD, VSIZE in *.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_digest v WF) as Rdg. unfold zu64 in Rdg.
    pose proof (munch_refl [(vA + 160, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* andi a3,a0,7 ; bnez -> trap *)
    zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K0. clear K0.
    (* ld h,160(V) ; beqz n *)
    zstep. zstep.
    assert (Hn : 0 <= n < 2^64) by lia.
    destruct (Z.eq_dec n 0) as [N0|NP].
    - (* nothing to fold: store h back, return *)
      br_t K1. clear K1.
      zstep. zstep.
      apply evt_done. unfold POST, dsl_fold_post. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
      vat_close. destruct bs; [| cbn [length] in LEN; lia]. cbn [map]. rewrite fnv_fold_nil. exact V.
    - br_f K1. clear K1.
      (* i = 0 ; a5 = ~p ; a6 = the FNV prime *)
      zstep. zstep. zstep. zstep. zstep.
      rewrite (lxor_ones64 P) by lia.
      replace (Z_to_bv 64 P) with (Z_to_bv 64 (P + 0)) by (f_equal; lia).
      replace (Z_to_bv 64 n) with (Z_to_bv 64 (n - 0)) by (f_equal; lia).
      change (Z_to_bv 64 (mv_digest v)) with (Z_to_bv 64 (fnv_fold (mv_digest v) (map bv_unsigned (firstn (Z.to_nat 0) bs)))).
      apply (fold_loop (Z.to_nat n) 0); [lia | lia |].
      match goal with H : rw_cells _ _ vA _ |- _ => exact H end.
  Qed.
End Proof.

Lemma dsl_fold_spec : forall (vA : Z) (v : vmc) (bs : list byte) (P n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  bytes_at psegs m P bs -> 0 < P -> Z.of_nat (length bs) = n -> mem_inv psegs m ->
  evt psegs (dsl_fold_post x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc vA v bs m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 P) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_FOLD) fc None m (seg_rom psegs)).
Proof. intros. eapply dsl_fold_spec_; eassumption. Qed.

(** the digest written is a 64-bit value; the record stays well formed *)
Lemma dsl_fold_wf : forall v (bs : list byte), vmc_wf v -> vmc_wf (set_out v (mv_out_bytes v) (mv_out_written v) (fnv_fold (mv_digest v) (map bv_unsigned bs))).
Proof. intros v bs WF. apply fold_wf; [exact WF|]. apply fnv_fold_range. pose proof (wf_digest v WF) as R. exact R. Qed.
