(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                        ,                
   11-15 ASan+UBSan text D17b/Both/DUA/ShadowA.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(*           (ASan line, statement layer part 1,           ): the shadow vocabulary of every Part D-style walk on the
   dsl ASan image (DUA arms, the ASan zlib walks, the A-RT call contracts), so that all of them state their ASan premises
   the same way.
   ASan's riscv64 mapping: the shadow byte of address x is at (x >> 3) + SHB, SHB = 0x7fff8000. The instrumented code
   reads SHB from __asan_shadow_memory_dynamic_address, through that variable's .got slot.
   A byte x is addressable when its shadow byte k is 0, or 1 <= k <= 7 and x mod 8 < k (the partial last granule of a
   heap block whose size is not a multiple of 8). [shz m P len] says that of a client range [P, P + len): its shadow
   bytes, granule (P >> 3) to granule ((P + len - 1) >> 3), are all 0 except possibly the last, a partial-granule value
   covering P + len - 1. [shz0] is the all-zero case (the spike's form). Shadow facts are u8ro facts (Lib.Arr), so
   Part D's store tactic carries them across stores outside the shadow. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Cells Arr Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition SHB : Z := 2147450880.
Definition shadow_of (x : Z) : Z := Z.shiftr x 3 + SHB.
(* __asan_shadow_memory_dynamic_address, and the .got slot that holds its address (AddrA names it after its first
   reader, __asan_memcpy) *)
Definition A_SHVAR : Z := AddrAU.d___asan_shadow_memory_dynamic_address.
Definition A_SHGOT : Z := AddrAU.a___asan_memcpy_2.

(* the number of shadow bytes covering [P, P + len) *)
Definition nshz (P len : Z) : nat := Z.to_nat (Z.shiftr (P + len - 1) 3 - Z.shiftr P 3 + 1).
(* the shadow of [P, P + len) when its last granule's byte is r *)
Definition shz_bytes (P len r : Z) : list byte := repeat (Z_to_bv 8 0) (Nat.pred (nshz P len)) ++ [Z_to_bv 8 r].
Definition shz_last_ok (P len r : Z) : Prop := r = 0 \/ (1 <= r <= 7 /\ (P + len - 1) mod 8 < r).
(* the addressability of one byte x with shadow byte k, as the instrumented checks test it *)
Definition addr_ok (x k : Z) : Prop := k = 0 \/ (1 <= k <= 7 /\ x mod 8 < k).

Section WithSegs.
Variable segs : list Segment.

Definition shbase_ok (m : word -> option byte) : Prop :=
  rw_cells segs m A_SHGOT [C8 (Z_to_bv 64 A_SHVAR)] /\ rw_cells segs m A_SHVAR [C8 (Z_to_bv 64 SHB)].

Definition shz0 (m : word -> option byte) (P len : Z) : Prop :=
  u8ro segs m (shadow_of P) (repeat (Z_to_bv 8 0) (nshz P len)).

Definition shz (m : word -> option byte) (P len : Z) : Prop :=
  exists r, shz_last_ok P len r /\ u8ro segs m (shadow_of P) (shz_bytes P len r).

(** kit: shift facts for granule arithmetic (as in the spike DUA.A_u16) *)
Lemma shr3_add : forall x k, x mod 8 = 0 -> 0 <= x -> 0 <= k -> Z.shiftr (x + 8 * k) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k Hm Hx Hk. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z.mul_comm, Z.div_add by lia. reflexivity.
Qed.

Lemma shr3_mono : forall a b, 0 <= a -> a <= b -> Z.shiftr a 3 <= Z.shiftr b 3.
Proof. intros a b Ha Hab. rewrite !Z.shiftr_div_pow2 by lia. apply Z.div_le_mono; lia. Qed.

Lemma nshz_pos : forall P len, 0 <= P -> 0 < len -> (1 <= nshz P len)%nat.
Proof.
  intros P len HP Hl. unfold nshz.
  pose proof (shr3_mono P (P + len - 1) HP ltac:(lia)). lia.
Qed.

Lemma shz_bytes_zero : forall P len, 0 <= P -> 0 < len -> shz_bytes P len 0 = repeat (Z_to_bv 8 0) (nshz P len).
Proof.
  intros P len HP Hl. unfold shz_bytes.
  pose proof (nshz_pos P len HP Hl) as Hn.
  destruct (nshz P len) as [|n] eqn:E; [lia|]. simpl Nat.pred.
  rewrite <- repeat_cons. reflexivity.
Qed.

Lemma shz0_shz : forall m P len, 0 <= P -> 0 < len -> shz0 m P len -> shz m P len.
Proof.
  intros m P len HP Hl H. exists 0. split; [left; reflexivity|].
  rewrite shz_bytes_zero by assumption. exact H.
Qed.

(** the read fact a symbolic-index check needs: every byte of the range is addressable by its shadow byte *)
Lemma shz_read : forall m P len x,
  0 <= P -> 0 < len -> P + len <= 2 ^ 60 -> shz m P len -> P <= x < P + len ->
  exists k, mrd segs m (wa (shadow_of x)) = Some (Z_to_bv 8 k) /\ addr_ok x k.
Proof.
  intros m P len x HP Hl HT [r [Hr Hu]] Hx.
  destruct Hu as (_ & _ & Hu).
  pose proof (nshz_pos P len HP Hl) as Hn.
  set (i := Z.shiftr x 3 - Z.shiftr P 3).
  assert (Hi0 : 0 <= i) by (subst i; pose proof (shr3_mono P x HP ltac:(lia)); lia).
  assert (HiN : Z.shiftr x 3 <= Z.shiftr (P + len - 1) 3) by (apply shr3_mono; lia).
  assert (Hil : (Z.to_nat i < length (shz_bytes P len r))%nat).
  { unfold shz_bytes. rewrite app_length, repeat_length. simpl. unfold nshz in *. subst i. lia. }
  specialize (Hu (Z.to_nat i) Hil).
  replace (shadow_of P + Z.of_nat (Z.to_nat i)) with (shadow_of x) in Hu
    by (unfold shadow_of; subst i; rewrite Z2Nat.id by lia; lia).
  unfold shz_bytes in Hu.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (Nat.pred (nshz P len))) as [Hlt|Hge].
  - rewrite nth_error_app1 in Hu by (rewrite repeat_length; exact Hlt).
    rewrite nth_error_repeat in Hu by exact Hlt.
    exists 0. split; [exact Hu|left; reflexivity].
  - rewrite nth_error_app2 in Hu by (rewrite repeat_length; exact Hge).
    rewrite repeat_length in Hu.
    assert (E : (Z.to_nat i - Nat.pred (nshz P len) = 0)%nat).
    { unfold nshz in *. subst i. lia. }
    rewrite E in Hu. simpl in Hu.
    exists r. split; [exact Hu|].
    destruct Hr as [->|(R1 & R2)]; [left; reflexivity|right; split; [exact R1|]].
    (* x is in the last granule, at or before P + len - 1 *)
    assert (Hg : Z.shiftr x 3 = Z.shiftr (P + len - 1) 3) by (unfold nshz in *; subst i; lia).
    rewrite !Z.shiftr_div_pow2 in Hg by lia. change (2 ^ 3) with 8 in Hg.
    Z.div_mod_to_equations. lia.
Qed.

End WithSegs.
