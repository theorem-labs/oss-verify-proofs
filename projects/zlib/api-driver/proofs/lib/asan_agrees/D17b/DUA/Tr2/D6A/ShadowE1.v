(*                          (            ,        row 33): r2 port of         D17b/D6A/ShadowE1.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ShadowE1. *)
(* g-residue (ASan line,           ;                  item 2):          's frozen shadow vocabulary (DUA/ShadowA:
   shz0 / shz / shbase_ok, Lib.Arr u8ro facts; DUA/StackA: stk_shz0) in the E1 form that the J6B-style walks read
   memory in (E1.MemRel.cell over PropExec.rdn), and kept across those walks' stores (E1.MemRel.agree_out). For every
   ASan walk in that style: a shadow check's load reads [cell segs M (shadow_of x) 1 k] for the byte x it checks.
   ShadowA and StackA are used unchanged. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Arr CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section WithSegs.
Variable segs : list Segment.

(* Lib.Mem's one-byte read is rdn's *)
Lemma mrd_rdn1 : forall (M : word -> option byte) (a : Z) (b : byte),
  Mem.mrd segs M (Mem.wa a) = Some b -> rdn segs M (zw a) 1 = Some [b].
Proof.
  intros M a b H. unfold Mem.mrd, Mem.wa in H. change (Z_to_bv 64 a) with (zw a) in H. cbn [rdn].
  destruct (M (zw a)) as [b0|] eqn:E; try rewrite E in H.
  - injection H as <-. reflexivity.
  - assert (H' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.seg_rom segs (zw a) = Some b) by exact H.
    rewrite H'. reflexivity.
Qed.

Lemma shiftr3_le : forall a b, 0 <= a -> a <= b -> Z.shiftr a 3 <= Z.shiftr b 3.
Proof. intros a b Ha Hab. rewrite !Z.shiftr_div_pow2 by lia. apply Z.div_le_mono; lia. Qed.

(** reads: the shadow byte a check loads *)
(* every byte of an shz0 range has the shadow byte 0 *)
Lemma shz0_cell : forall (M : word -> option byte) (P len x : Z),
  0 <= P -> 0 < len -> P + len <= 2 ^ 60 -> shz0 segs M P len -> P <= x < P + len ->
  cell segs M (shadow_of x) 1 0.
Proof.
  intros M P len x HP Hl HT H Hx. unfold shz0, Arr.u8ro, Mem.bytes_at in H. destruct H as (_ & _ & H).
  set (i := Z.shiftr x 3 - Z.shiftr P 3).
  assert (Hi0 : 0 <= i) by (subst i; pose proof (shiftr3_le P x HP ltac:(lia)); lia).
  assert (HiN : Z.shiftr x 3 <= Z.shiftr (P + len - 1) 3) by (apply shiftr3_le; lia).
  assert (Hil : (Z.to_nat i < length (repeat (Z_to_bv 8 0) (nshz P len)))%nat).
  { rewrite repeat_length. unfold nshz. subst i. lia. }
  specialize (H (Z.to_nat i) Hil). rewrite nth_error_repeat in H by (rewrite repeat_length in Hil; exact Hil).
  replace (shadow_of P + Z.of_nat (Z.to_nat i)) with (shadow_of x) in H by (unfold shadow_of; subst i; lia).
  unfold cell. rewrite (mrd_rdn1 M (shadow_of x) _ H). reflexivity.
Qed.

(* any byte of an shz range: its shadow byte k, addressable for x (the slow path's fact) *)
Lemma shz_cell : forall (M : word -> option byte) (P len x : Z),
  0 <= P -> 0 < len -> P + len <= 2 ^ 60 -> shz segs M P len -> P <= x < P + len ->
  exists k, cell segs M (shadow_of x) 1 k /\ addr_ok x k /\ 0 <= k < 8.
Proof.
  intros M P len x HP Hl HT H Hx.
  destruct (shz_read segs M P len x HP Hl HT H Hx) as (k & Hrd & Hok).
  exists k. split; [|split; [exact Hok | unfold addr_ok in Hok; lia]].
  unfold cell. rewrite (mrd_rdn1 M (shadow_of x) _ Hrd). cbn [Z_to_le_bytes]. reflexivity.
Qed.

(* the shadow base: the .got slot and the variable, as E1 cells *)
Lemma shbase_cells : forall (M : word -> option byte), shbase_ok segs M ->
  cell segs M A_SHGOT 8 A_SHVAR /\ cell segs M A_SHVAR 8 SHB.
Proof.
  intros M [H1 H2].
  apply CellBridge.rw_cells_C8_cell in H1. apply CellBridge.rw_cells_C8_cell in H2.
  change (Z_to_bv 64 A_SHVAR) with (zw A_SHVAR) in H1. change (Z_to_bv 64 SHB) with (zw SHB) in H2.
  rewrite u_zw_small in H1, H2 by (unfold A_SHVAR, SHB; lia). split; assumption.
Qed.

(* the use-after-return flag (1 after the start-up: the fake stack is on), as an E1 cell *)
Lemma uar_on_cell : forall (M : word -> option byte), StackA.uar_on segs M -> cell segs M StackA.A_UAR 4 1.
Proof. intros M H. apply CellBridge.rw_cells_C4_cell in H. exact H. Qed.

(** kept: the shadow facts survive any change outside their shadow bytes *)
Lemma u8ro_agree : forall (F : franges) (M M' : word -> option byte) (A : Z) (bs : list byte),
  agree_out F M M' -> disj_franges F A (Z.of_nat (length bs)) -> Arr.u8ro segs M A bs -> Arr.u8ro segs M' A bs.
Proof.
  intros F M M' A bs HA D (H0 & H1 & H). unfold Arr.u8ro, Mem.bytes_at. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold Mem.mrd, Mem.wa.
  change (Z_to_bv 64 (A + Z.of_nat i)) with (zw (A + Z.of_nat i)).
  rewrite (HA (zw (A + Z.of_nat i))); [reflexivity|].
  rewrite u_zw_small by lia. apply D. lia.
Qed.

Lemma shz0_agree : forall (F : franges) (M M' : word -> option byte) (P len : Z),
  agree_out F M M' -> disj_franges F (shadow_of P) (Z.of_nat (nshz P len)) -> shz0 segs M P len -> shz0 segs M' P len.
Proof.
  intros F M M' P len HA D H. unfold shz0 in *. eapply u8ro_agree; [exact HA | | exact H].
  rewrite repeat_length. exact D.
Qed.

Lemma shz_agree : forall (F : franges) (M M' : word -> option byte) (P len : Z),
  0 <= P -> 0 < len ->
  agree_out F M M' -> disj_franges F (shadow_of P) (Z.of_nat (nshz P len)) -> shz segs M P len -> shz segs M' P len.
Proof.
  intros F M M' P len HP Hl HA D (r & Hr & H). exists r. split; [exact Hr|]. eapply u8ro_agree; [exact HA | | exact H].
  pose proof (nshz_pos P len HP Hl) as Hn.
  unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  intros x Hx. apply D. lia.
Qed.

(** the stack form (StackA): reads and keeping, as for shz0 *)
Lemma stk_shz0_cell : forall (M : word -> option byte) (sp STK x : Z),
  0 <= sp - STK -> 0 < STK -> sp <= 2 ^ 60 -> StackA.stk_shz0 segs M sp STK -> sp - STK <= x < sp ->
  cell segs M (shadow_of x) 1 0.
Proof.
  intros M sp STK x H0 H1 H2 H Hx. unfold StackA.stk_shz0 in H.
  eapply shz0_cell; [exact H0 | exact H1 | lia | exact H | lia].
Qed.

Lemma stk_shz0_agree : forall (F : franges) (M M' : word -> option byte) (sp STK : Z),
  agree_out F M M' -> disj_franges F (shadow_of (sp - STK)) (Z.of_nat (nshz (sp - STK) STK)) ->
  StackA.stk_shz0 segs M sp STK -> StackA.stk_shz0 segs M' sp STK.
Proof. intros F M M' sp STK HA D H. unfold StackA.stk_shz0 in *. exact (shz0_agree F M M' _ _ HA D H). Qed.
End WithSegs.
