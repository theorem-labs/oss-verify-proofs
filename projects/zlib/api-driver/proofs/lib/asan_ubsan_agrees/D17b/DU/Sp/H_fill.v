(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]







 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes DslState.   (* first: kit [byte] = Z must not shadow BvBase.byte *)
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

Definition U_DSL_FILL : Z := AddrU.f_dsl_fill.

(* ================================================================= *)
(** ** the machine's arithmetic = the kit's pure functions *)
(* ================================================================= *)
Lemma xs_eq : forall x, 0 <= x < 2^64 ->
  Z.lxor (Z.shiftr (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25 mod 18446744073709551616) (Z.lxor (Z.shiftr x 12) x)) 27)
         (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25 mod 18446744073709551616) (Z.lxor (Z.shiftr x 12) x))
  = xorshift_next x.
Proof.
  intros x Hx. unfold xorshift_next, shr64, shl64. rewrite m64_mod. unfold two64.
  rewrite (Z.lxor_comm (Z.shiftr x 12) x).
  set (x1 := Z.lxor x (Z.shiftr x 12)).
  rewrite (Z.lxor_comm (Z.shiftl x1 25 mod 18446744073709551616) x1).
  set (x2 := Z.lxor x1 (Z.shiftl x1 25 mod 18446744073709551616)).
  apply Z.lxor_comm.
Qed.

Lemma lxor_range64 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lxor a b < 2^64.
Proof. intros a b Ha Hb. apply Z_lxor_range; assumption. Qed.

Lemma xorshift_next_range : forall x, 0 <= x < 2^64 -> 0 <= xorshift_next x < 2^64.
Proof.
  intros x Hx. unfold xorshift_next, shr64, shl64. rewrite m64_mod. unfold two64.
  assert (R1 : 0 <= Z.lxor x (Z.shiftr x 12) < 2^64).
  { apply lxor_range64; [lia|]. rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  set (x1 := Z.lxor x (Z.shiftr x 12)) in *.
  assert (R2 : 0 <= Z.lxor x1 (Z.shiftl x1 25 mod 18446744073709551616) < 2^64).
  { apply lxor_range64; [lia|]. pose proof (Z.mod_pos_bound (Z.shiftl x1 25) 18446744073709551616 ltac:(lia)). lia. }
  set (x2 := Z.lxor x1 (Z.shiftl x1 25 mod 18446744073709551616)) in *.
  apply lxor_range64; [lia|]. rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

(** the byte stored: low 8 bits of [(x' * 0x4f6cdd1d) mod 2^64 >> 24] = the kit's [fill_byte x'] *)
Lemma fill_byte_eq : forall x, 0 <= x ->
  (Z.shiftr ((x * 1332534557) mod 18446744073709551616) 24) mod 256 = fill_byte x.
Proof.
  intros x Hx. unfold fill_byte, rand_mult_lo. rewrite !m32_mod. unfold two32.
  change 1332534557 with 0x4F6CDD1D. set (M := 0x4F6CDD1D).
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia. change 256 with (2^8). change 18446744073709551616 with (2^64). change 4294967296 with (2^32).
  apply Z.bits_inj'. intros k Hk.
  destruct (Z_lt_dec k 8).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia.
    rewrite !Z.mod_pow2_bits_low by lia.
    replace (Z.testbit (x mod 2 ^ 32 * M) (k + 24)) with (Z.testbit ((x mod 2 ^ 32 * M) mod 2^32) (k + 24)) by (rewrite Z.mod_pow2_bits_low by lia; reflexivity).
    replace (Z.testbit (x * M) (k + 24)) with (Z.testbit ((x * M) mod 2^32) (k + 24)) by (rewrite Z.mod_pow2_bits_low by lia; reflexivity).
    rewrite <- (Z.mul_mod_idemp_l x M (2^32)) by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** the kit's accumulator recursion, as head recursion *)
Fixpoint fb_list (k : nat) (x : Z) : list Z :=
  match k with O => [] | S k' => fill_byte (xorshift_next x) :: fb_list k' (xorshift_next x) end.
Fixpoint fb_last (k : nat) (x : Z) : Z :=
  match k with O => x | S k' => fb_last k' (xorshift_next x) end.

Lemma fill_bytes_fb : forall k x acc, fill_bytes k x acc = (rev acc ++ fb_list k x, fb_last k x).
Proof.
  induction k as [|k IH]; intros x acc; cbn [fill_bytes fb_list fb_last].
  - unfold rev'. rewrite <- rev_alt, app_nil_r. reflexivity.
  - rewrite IH. cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma fb_last_range : forall k x, 0 <= x < 2^64 -> 0 <= fb_last k x < 2^64.
Proof. induction k as [|k IH]; intros x Hx; cbn [fb_last]; [exact Hx|]. apply IH. apply xorshift_next_range. exact Hx. Qed.
Lemma fb_list_length : forall k x, length (fb_list k x) = k.
Proof. induction k as [|k IH]; intros x; cbn [fb_list length]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma fb_list_S : forall k x, fb_list (S k) x = fill_byte (xorshift_next x) :: fb_list k (xorshift_next x).
Proof. reflexivity. Qed.
Lemma fill_byte_range : forall x, 0 <= fill_byte x < 256.
Proof. intros x. unfold fill_byte. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

Lemma set_rng_wf : forall v x, vmc_wf v -> 0 <= x < 2^64 -> vmc_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_rng v x).
Proof. intros v x WF Hx. destruct WF; split; cbn; try assumption. Qed.

Lemma Z_to_bv8_mod : forall e, Z_to_bv 8 (e mod 256) = Z_to_bv 8 e.
Proof. intros e. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. rewrite Z.mod_mod by lia. reflexivity. Qed.

Lemma le1_fill : forall x, 0 <= x ->
  le1 (Z_to_bv 64 (Z.shiftr ((x * 1332534557) mod 18446744073709551616) 24)) = [Z_to_bv 8 (fill_byte x)].
Proof.
  intros x Hx. unfold le1. cbn [Z_to_le_bytes].
  assert (R : 0 <= Z.shiftr ((x * 1332534557) mod 18446744073709551616) 24 < 2^64).
  { rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.mod_pos_bound (x * 1332534557) 18446744073709551616 ltac:(lia)).
    split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  rewrite unsigned_lit by exact R. rewrite <- Z_to_bv8_mod, fill_byte_eq by lia. reflexivity.
Qed.

Lemma upd_at_app : forall {A} (done : list A) x rest b, upd (done ++ x :: rest) (length done) b = done ++ b :: rest.
Proof. induction done as [|y done IH]; intros x rest b; cbn [app length upd]; [reflexivity|]. rewrite IH. reflexivity. Qed.

Definition fillW (vA Q n : Z) : list (Z * Z) := [(vA + 168, vA + 176); (Q, Q + n)].

Section Proof.
  Variables (x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (vA : Z) (v : vmc) (Q n : Z) (junk : list BvBase.byte) (m : word -> option BvBase.byte).
  Hypothesis WF : vmc_wf v.
  Hypothesis AL : vA mod 8 = 0.
  Hypothesis VP : 0 < vA.
  Hypothesis VB : vA + VSIZE <= 2^64.
  Hypothesis QC : rw_cells psegs m Q [CB (Z.to_nat n) junk].
  Hypothesis QP : 0 < Q.
  Hypothesis SEPQ : Q + n <= vA \/ vA + VSIZE <= Q.
  Hypothesis MI : mem_inv psegs m.

  (** the post, generic in the bytes already written [done], the iterations left [k] and the current state [r] *)
  Definition fill_gpost (done : list BvBase.byte) (k : nat) (r : Z) : machine_state -> Prop :=
    fun ms' => exists (x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option BvBase.byte),
      ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               F (ret_pc x1) fc None m' (seg_rom psegs)
      /\ munch (fillW vA Q n) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ VAT psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_rng v (fb_last k r))
      /\ rw_cells psegs m' Q [CB (Z.to_nat n) (done ++ map (Z_to_bv 8) (fb_list k r))].

  Lemma fill_loop : forall (k : nat) (i r : Z) (done rest : list BvBase.byte) (x16 x17 : word) (mm : word -> option BvBase.byte),
    Z.to_nat (n - i) = k -> 0 <= i < n -> length done = Z.to_nat i -> Z.of_nat (length (done ++ rest)) = n -> 0 <= r < 2^64 ->
    VAT psegs mm vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_rng v r) -> u8arr psegs mm Q (done ++ rest) -> mem_inv psegs mm ->
    munch (fillW vA Q n) m mm -> wmono psegs m mm ->
    evt psegs (fill_gpost done k r)
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 (Q + i)) (Z_to_bv 64 (n - i)) (Z_to_bv 64 i)
               (Z_to_bv 64 (18446744073709551615 - Q)) (Z_to_bv 64 1332534557) x16 x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_dsl_fill + 0x18))) fc None mm (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros i r done rest x16 x17 mm Hk Hi LD LDR Hr V QA MIm MU WM; [lia|].
    unfold VSIZE, fillW in *.
    pose proof (rw_cells_bound _ _ _ _ QC) as QB. cbn [cells_size csize Nat.add] in QB.
    pose proof (wf_h_len v WF) as HL.
    pose proof (xorshift_next_range r Hr) as Hr'.
    rewrite length_app in LDR.
    vat_open V.
    (* ld rng ; xorshift ; sd rng *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite (xs_eq r) by lia.
    zstep.
    (* bltu ~q, i -> trap: never *)
    zstep. br_f K0. clear K0.
    (* mul ; i+1 ; n-1 ; srli 24 *)
    zstep. zstep. zstep. zstep.
    (* sb byte, 0(q + i): into the buffer array *)
    pose proof (u8arr_store_ok psegs _ _ _ i (Z_to_bv 64 (Q + i)) QA ltac:(rewrite length_app; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    zstep. rewrite (le1_fill (xorshift_next r)) by lia.
    pose proof (u8arr_write psegs _ _ _ i (Z_to_bv 8 (fill_byte (xorshift_next r))) QA ltac:(rewrite length_app; lia)) as QA2. clear QA. store_done. try clear SOK.
    destruct rest as [|x0 rest']; [cbn [length] in LDR; lia|].
    replace (Z.to_nat i) with (length done) in QA2 by lia. rewrite upd_at_app in QA2.
    (* q+1 ; bne n-i-1 *)
    zstep. zstep.
    destruct (Z.eq_dec (n - i) 1) as [LAST|MORE].
    - (* last byte: fall through to ret *)
      br_f K1. clear K1. zstep.
      apply evt_done. unfold fill_gpost. do 8 eexists.
      split; [reflexivity|].
      split; [match goal with H : munch _ m _ |- _ => exact H end|].
      split; [match goal with H : wmono _ m _ |- _ => exact H end|].
      split; [assumption|].
      replace k with 0%nat by lia. cbn [fb_last fb_list map].
      split. { vat_close. match goal with H : rw_cells _ _ vA _ |- _ => exact H end. }
      destruct rest' as [|? ?]; [| cbn [length] in LDR; lia].
      pose proof (rw_cells_of_u8arr _ _ _ _ QA2) as QC2. rewrite length_app in QC2. cbn [length] in QC2.
      replace (length done + 1)%nat with (Z.to_nat n) in QC2 by lia. exact QC2.
    - br_t K1. clear K1.
      replace (Q + i + 1) with (Q + (i + 1)) by lia. replace (n - i + -1) with (n - (i + 1)) by lia.
      eapply evt_mono.
      { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
          eapply (IH (i + 1) (xorshift_next r) (done ++ [Z_to_bv 8 (fill_byte (xorshift_next r))]) rest' _ _ mx) end.
        all: try lia.
        - rewrite length_app. cbn [length]. lia.
        - rewrite <- app_assoc. cbn [app]. rewrite length_app. cbn [length] in LDR |- *. lia.
        - vat_close. match goal with H : rw_cells _ _ vA _ |- _ => exact H end.
        - rewrite <- app_assoc. cbn [app]. exact QA2.
        - assumption.
        - match goal with H : munch _ m _ |- _ => exact H end.
        - match goal with H : wmono _ m _ |- _ => exact H end. }
      cbv beta. intros ms' P. unfold fill_gpost in P |- *.
      destruct P as (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & -> & MU' & WM' & MI' & V' & Q').
      exists y11, y12, y13, y14, y15, y16, y17, m'. split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|].
      split; [exact V'|]. rewrite <- app_assoc in Q'. exact Q'.
  Qed.

  Definition dsl_fill_post : machine_state -> Prop :=
    fun ms' => exists (x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option BvBase.byte),
      ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               F (ret_pc x1) fc None m' (seg_rom psegs)
      /\ munch (fillW vA Q n) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ VAT psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_rng v (fb_last (Z.to_nat n) (mv_rng v)))
      /\ rw_cells psegs m' Q [CB (Z.to_nat n) (map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng v)))].

  Lemma dsl_fill_spec_ : forall (x13 x14 x15 x16 x17 : word), 0 <= n ->
    VAT psegs m vA v ->
    evt psegs dsl_fill_post
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 Q) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_FILL) fc None m (seg_rom psegs)).
  Proof.
    intros x13 x14 x15 x16 x17 Hn V. unfold U_DSL_FILL, VSIZE in *.
    pose proof (rw_cells_bound _ _ _ _ QC) as QB. cbn [cells_size csize Nat.add] in QB.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_rng v WF) as Rr. unfold zu64 in Rr.
    pose proof (munch_refl (fillW vA Q n) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold fillW in MU.
    assert (Hn' : 0 <= n < 2^64) by lia.
    assert (LJ : length junk = Z.to_nat n) by (destruct QC as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
    vat_open V.
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    - (* nothing to fill *)
      br_t K0. clear K0. zstep.
      apply evt_done. unfold dsl_fill_post. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      rewrite N0 in QC, LJ |- *. change (Z.to_nat 0) with 0%nat in QC, LJ |- *. cbn [fb_last fb_list map].
      split; [vat_close; exact V|]. destruct junk; [exact QC | cbn in LJ; lia].
    - br_f K0. clear K0.
      zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K1. clear K1.
      zstep. rewrite (lxor_ones64 Q) by lia. zstep. zstep.
      replace (Z_to_bv 64 Q) with (Z_to_bv 64 (Q + 0)) by (f_equal; lia).
      replace (Z_to_bv 64 n) with (Z_to_bv 64 (n - 0)) by (f_equal; lia).
      eapply evt_mono.
      { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
          eapply (fill_loop (Z.to_nat n) 0 (mv_rng v) [] junk _ _ mx) end; try lia.
        - reflexivity.
        - cbn [app]. lia.
        - vat_close. exact V.
        - cbn [app]. apply (u8arr_of_rw_cells _ _ _ _ _ QC).
        - exact MI.
        - unfold fillW. exact MU.
        - exact WM. }
      cbv beta. intros ms' P. exact P.
  Qed.
End Proof.

Lemma dsl_fill_spec : forall (vA : Z) (v : vmc) (Q n : Z) (junk : list BvBase.byte) (m : word -> option BvBase.byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  rw_cells psegs m Q [CB (Z.to_nat n) junk] -> 0 <= n -> 0 < Q -> (Q + n <= vA \/ vA + VSIZE <= Q) -> mem_inv psegs m ->
  evt psegs (dsl_fill_post x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc vA v Q n m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 Q) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_FILL) fc None m (seg_rom psegs)).
Proof. intros. eapply dsl_fill_spec_; eassumption. Qed.

(** the kit's [fill_bytes] in terms of the post's functions; the record stays well formed *)
Lemma fill_bytes_post : forall n r, fill_bytes n r [] = (fb_list n r, fb_last n r).
Proof. intros n r. rewrite fill_bytes_fb. reflexivity. Qed.
Lemma dsl_fill_wf : forall v n, vmc_wf v -> vmc_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_rng v (fb_last n (mv_rng v))).
Proof. intros v n WF. apply set_rng_wf; [exact WF|]. apply fb_last_range. pose proof (wf_rng v WF) as R. exact R. Qed.
