(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A (g-residue,           ): the callees' stack window's shadow, cut and joined. __asan_memcpy (Callee6a r3)
   takes and gives back stk_shz0 over its own 4 KiB (AM_STK) below sp, while IBMEM keeps it over IB_CSTK = 16 KiB:
   the 16 KiB fact gives the 4 KiB one, and after the call the old lower 12 KiB and the new upper 4 KiB give the 16 KiB
   one back. Also the sub-range forms of shz and asan_win, for __asan_memcpy's ranges inside IBMEM's buffers. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Lemma bytes_at_rep_split : forall (m : word -> option byte) (A : Z) (n1 n2 : nat) (x : byte),
  Mem.bytes_at s6a_segs m A (repeat x (n1 + n2)) <->
  Mem.bytes_at s6a_segs m A (repeat x n1) /\ Mem.bytes_at s6a_segs m (A + Z.of_nat n1) (repeat x n2).
Proof.
  intros m A n1 n2 x. unfold Mem.bytes_at. rewrite !repeat_length. split.
  - intros (H0 & H1 & H). split.
    + split; [exact H0|]. split; [lia|]. intros i Hi.
      rewrite ?repeat_length in Hi. specialize (H i ltac:(lia)).
      rewrite nth_error_repeat in H by lia. rewrite nth_error_repeat by lia. exact H.
    + split; [lia|]. split; [lia|]. intros i Hi.
      rewrite ?repeat_length in Hi. specialize (H (n1 + i)%nat ltac:(lia)).
      rewrite nth_error_repeat in H by lia. rewrite nth_error_repeat by lia.
      replace (A + Z.of_nat n1 + Z.of_nat i) with (A + Z.of_nat (n1 + i)) by lia. exact H.
  - intros ((H0 & H1 & Ha) & (H2 & H3 & Hb)). split; [exact H0|]. split; [lia|]. intros i Hi.
    rewrite ?repeat_length in Hi. rewrite nth_error_repeat by lia.
    destruct (Nat.lt_ge_cases i n1) as [L|L].
    + specialize (Ha i ltac:(rewrite ?repeat_length; lia)). rewrite nth_error_repeat in Ha by lia. exact Ha.
    + specialize (Hb (i - n1)%nat ltac:(rewrite ?repeat_length; lia)). rewrite nth_error_repeat in Hb by lia.
      replace (A + Z.of_nat n1 + Z.of_nat (i - n1)) with (A + Z.of_nat i) in Hb by lia. exact Hb.
Qed.

(* an 8-aligned range of 8k bytes has k shadow bytes, the next range's starting k later *)
Lemma nshz_al : forall P k, P mod 8 = 0 -> 0 <= P -> 0 < k -> nshz P (8 * k) = Z.to_nat k.
Proof.
  intros P k Hm H0 Hk. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
  replace (P + 8 * k - 1) with (P + (8 * k - 1)) by lia.
  rewrite (ShadowSym.shr3_add_off P (8 * k - 1) Hm).
  assert (E : (8 * k - 1) / 8 = k - 1).
  { symmetry. apply Z.div_unique with (r := 7); lia. }
  rewrite E. f_equal. lia.
Qed.

Lemma shadow_of_al : forall P k, P mod 8 = 0 -> 0 <= P -> 0 <= k -> shadow_of (P + 8 * k) = shadow_of P + k.
Proof.
  intros P k Hm H0 Hk. rewrite !ShadowSym.shadow_of_div.
  rewrite (ShadowSym.shr3_add_off P (8 * k) Hm). assert (E : 8 * k / 8 = k) by (symmetry; apply Z.div_unique with (r := 0); lia). rewrite E.
  lia.
Qed.

(** shz0 over [P, P + 8 (a + c)) is shz0 over its first 8a bytes and its last 8c *)
Lemma shz0_split : forall (m : word -> option byte) (P a c : Z), P mod 8 = 0 -> 0 <= P -> 0 < a -> 0 < c ->
  shz0 s6a_segs m P (8 * (a + c)) <-> shz0 s6a_segs m P (8 * a) /\ shz0 s6a_segs m (P + 8 * a) (8 * c).
Proof.
  intros m P a c Hm H0 Ha Hc. unfold shz0, Arr.u8ro.
  assert (Hm' : (P + 8 * a) mod 8 = 0) by (replace (P + 8 * a) with (P + a * 8) by lia; rewrite Z.mod_add by lia; exact Hm).
  rewrite (nshz_al P (a + c) Hm H0 ltac:(lia)), (nshz_al P a Hm H0 Ha), (nshz_al (P + 8 * a) c Hm' ltac:(lia) Hc).
  rewrite (shadow_of_al P a Hm H0 ltac:(lia)).
  replace (Z.to_nat (a + c)) with (Z.to_nat a + Z.to_nat c)%nat by lia.
  rewrite bytes_at_rep_split. rewrite Z2Nat.id by lia. reflexivity.
Qed.

(** the callees' 16 KiB window, its upper 4 KiB (Callee6a's AM_STK) and its lower 12 KiB *)
Lemma stk16_split : forall (m : word -> option byte) (sp : Z), sp mod 8 = 0 -> 16384 <= sp ->
  StackA.stk_shz0 s6a_segs m sp 16384 <->
  shz0 s6a_segs m (sp - 16384) 12288 /\ StackA.stk_shz0 s6a_segs m sp 4096.
Proof.
  intros m sp Hm Hsp. unfold StackA.stk_shz0.
  assert (Hm0 : (sp - 16384) mod 8 = 0).
  { replace (sp - 16384) with (sp + (-2048) * 8) by lia. rewrite Z.mod_add by lia. exact Hm. }
  pose proof (shz0_split m (sp - 16384) 1536 512 Hm0 ltac:(lia) ltac:(lia) ltac:(lia)) as E.
  replace (8 * (1536 + 512)) with 16384 in E by lia. replace (8 * 1536) with 12288 in E by lia.
  replace (sp - 16384 + 12288) with (sp - 4096) in E by lia. replace (8 * 512) with 4096 in E by lia.
  exact E.
Qed.

(** after a callee that changed only its own 4 KiB and gave back its stk_shz0: the 16 KiB fact again, from the old
    lower 12 KiB (its shadow [shadow_of (sp - 16384), + 1536) unchanged) *)
Lemma stk16_join : forall (m m' : word -> option byte) (F : franges) (sp : Z), sp mod 8 = 0 -> 16384 <= sp ->
  agree_out F m m' -> disj_franges F (shadow_of (sp - 16384)) 1536 ->
  StackA.stk_shz0 s6a_segs m sp 16384 -> StackA.stk_shz0 s6a_segs m' sp 4096 -> StackA.stk_shz0 s6a_segs m' sp 16384.
Proof.
  intros m m' F sp Hm Hsp HA D H16 H4. apply (stk16_split m' sp Hm Hsp). split; [|exact H4].
  pose proof (proj1 (proj1 (stk16_split m sp Hm Hsp) H16)) as L.
  assert (Hm0 : (sp - 16384) mod 8 = 0).
  { replace (sp - 16384) with (sp + (-2048) * 8) by lia. rewrite Z.mod_add by lia. exact Hm. }
  eapply ShadowE1.shz0_agree; [exact HA | | exact L].
  pose proof (nshz_al (sp - 16384) 1536 Hm0 ltac:(lia) ltac:(lia)) as E. replace (8 * 1536) with 12288 in E by lia.
  rewrite E. exact D.
Qed.

(** the callee's ranges (stk_out of its 4 KiB) lie in the callees' 16 KiB ranges *)
Lemma stk_out_sub : forall (sp x : Z), sp mod 8 = 0 -> 16384 <= sp ->
  in_franges (StackA.stk_out sp 4096) x -> in_franges (StackA.stk_out sp 16384) x.
Proof.
  intros sp x Hm Hsp H. unfold StackA.stk_out in *.
  assert (Hm0 : (sp - 16384) mod 8 = 0).
  { replace (sp - 16384) with (sp + (-2048) * 8) by lia. rewrite Z.mod_add by lia. exact Hm. }
  assert (Hm4 : (sp - 4096) mod 8 = 0).
  { replace (sp - 4096) with (sp + (-512) * 8) by lia. rewrite Z.mod_add by lia. exact Hm. }
  pose proof (shadow_of_al (sp - 16384) 1536 Hm0 ltac:(lia) ltac:(lia)) as E1.
  replace (sp - 16384 + 8 * 1536) with (sp - 4096) in E1 by lia.
  pose proof (nshz_al (sp - 4096) 512 Hm4 ltac:(lia) ltac:(lia)) as E2. replace (8 * 512) with 4096 in E2 by lia.
  pose proof (nshz_al (sp - 16384) 2048 Hm0 ltac:(lia) ltac:(lia)) as E3. replace (8 * 2048) with 16384 in E3 by lia.
  rewrite E1, E2 in H. rewrite E3. change (Z.of_nat (Z.to_nat 512)) with 512 in H.
  change (Z.of_nat (Z.to_nat 2048)) with 2048. cbn [in_franges] in *. lia.
Qed.

(** shz of a range gives shz of every non-empty range inside it *)
Lemma shz_bytes_length : forall P len r, 0 <= P -> 0 < len -> length (shz_bytes P len r) = nshz P len.
Proof.
  intros P len r HP Hl. unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  pose proof (nshz_pos P len HP Hl). lia.
Qed.

Lemma shz_bytes_nth : forall P len r i, 0 <= P -> 0 < len -> (i < nshz P len)%nat ->
  nth_error (shz_bytes P len r) i = Some (Z_to_bv 8 (if Nat.eqb i (nshz P len - 1) then r else 0)).
Proof.
  intros P len r i HP Hl Hi. unfold shz_bytes. pose proof (nshz_pos P len HP Hl) as Hn.
  rewrite <- Nat.sub_1_r.
  destruct (Nat.lt_ge_cases i (nshz P len - 1)) as [Hlt|Hge].
  - rewrite nth_error_app1 by (rewrite repeat_length; exact Hlt). rewrite nth_error_repeat by exact Hlt.
    replace (Nat.eqb i (nshz P len - 1)) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
  - rewrite nth_error_app2 by (rewrite repeat_length; exact Hge). rewrite repeat_length.
    replace (i - (nshz P len - 1))%nat with 0%nat by lia.
    replace (Nat.eqb i (nshz P len - 1)) with true by (symmetry; apply Nat.eqb_eq; lia). reflexivity.
Qed.

Lemma shz_sub : forall (m : word -> option byte) (P len P' len' : Z),
  0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len -> P + len <= 2 ^ 60 ->
  shz s6a_segs m P len -> shz s6a_segs m P' len'.
Proof.
  intros m P len P' len' HP HPP Hl' HE HT [r [Hr Hu]].
  pose proof (shr3_mono P P' HP HPP) as M1.
  pose proof (shr3_mono (P' + len' - 1) (P + len - 1) ltac:(lia) ltac:(lia)) as M2.
  pose proof (shr3_mono P' (P' + len' - 1) ltac:(lia) ltac:(lia)) as M3.
  pose proof (shr3_mono P (P + len - 1) ltac:(lia) ltac:(lia)) as M4.
  pose proof (proj2 (Z.shiftr_nonneg P 3) HP) as M5.
  assert (NE : Z.of_nat (nshz P len) = Z.shiftr (P + len - 1) 3 - Z.shiftr P 3 + 1) by (unfold nshz; lia).
  assert (NE' : Z.of_nat (nshz P' len') = Z.shiftr (P' + len' - 1) 3 - Z.shiftr P' 3 + 1) by (unfold nshz; lia).
  assert (SO : shadow_of P' = Z.shiftr P' 3 + SHB) by reflexivity.
  assert (SO0 : shadow_of P = Z.shiftr P 3 + SHB) by reflexivity.
  set (A := Z.shiftr P 3) in *. set (A' := Z.shiftr P' 3) in *.
  set (B := Z.shiftr (P + len - 1) 3) in *. set (B' := Z.shiftr (P' + len' - 1) 3) in *.
  exists (if B' =? B then r else 0). split.
  - unfold shz_last_ok in *. destruct (Z.eqb_spec B' B) as [E|E]; [|left; reflexivity].
    destruct Hr as [Hr|Hr]; [left; exact Hr | right]. split; [lia|].
    unfold B, B' in E. rewrite !Z.shiftr_div_pow2 in E by lia. change (2 ^ 3) with 8 in E.
    clear - E Hr HE HP HPP Hl'. Z.div_mod_to_equations. lia.
  - destruct Hu as (U0 & U1 & Hu). unfold Arr.u8ro, Mem.bytes_at.
    rewrite shz_bytes_length by lia. rewrite shz_bytes_length in Hu, U1 by lia.
    split; [rewrite SO; unfold SHB; lia|]. split; [rewrite SO; rewrite SO0 in U1; lia|].
    intros i Hi.
    specialize (Hu (Z.to_nat (A' - A) + i)%nat ltac:(lia)).
    rewrite shz_bytes_nth in Hu by lia. rewrite shz_bytes_nth by lia.
    replace (shadow_of P' + Z.of_nat i) with (shadow_of P + Z.of_nat (Z.to_nat (A' - A) + i)) by (rewrite SO, SO0; lia).
    rewrite Hu. f_equal. f_equal.
    destruct (Nat.eqb_spec (Z.to_nat (A' - A) + i) (nshz P len - 1)) as [E1|E1];
      destruct (Nat.eqb_spec i (nshz P' len' - 1)) as [E2|E2];
      destruct (Z.eqb_spec B' B) as [E3|E3]; first [reflexivity | exfalso; lia].
Qed.

(** asan_win of a range gives it for every range inside it (the same aligned window) *)
Lemma asan_win_sub : forall (m : word -> option byte) (P n P' n' : Z),
  P <= P' -> 0 <= n' -> P' + n' <= P + n -> Callee6a.asan_win m P n -> Callee6a.asan_win m P' n'.
Proof.
  intros m P n P' n' H1 H2 H3 (Ha & Hn & RLO & RHI & R1 & R2 & R3 & R4 & Hw).
  split; [unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
  split; [exact R1|]. split; [exact R2|]. split; [lia|]. split; [lia | exact Hw].
Qed.
