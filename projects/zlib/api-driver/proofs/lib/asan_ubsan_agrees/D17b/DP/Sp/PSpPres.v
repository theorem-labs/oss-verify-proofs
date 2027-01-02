(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export] *)
(* [comment removed for export]






 *)
(* Modified by Theorem Labs, 2026-12. Use the shared client memory frame. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
(* tablify: table AddrP.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Client.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Pres.
  Context {rc : runConstT}.

  Local Abbreviation writable := (fun m x => wview psegs m x <> None).

  Definition rpres (LB : list block) (SP : Z) (X : Z -> Prop) (m m' : word -> option byte) : Prop :=
    forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ X a ->
      Client.kept_cell wa psegs m m' a.

  Lemma rpres_refl : forall LB SP X m, rpres LB SP X m m.
  Proof. intros LB SP X m. exact (Client.same writable (rclient_addr LB SP) X m). Qed.

  Lemma rpres_trans : forall LB SP X m1 m2 m3, rpres LB SP X m1 m2 -> rpres LB SP X m2 m3 -> rpres LB SP X m1 m3.
  Proof. intros LB SP X m1 m2 m3. exact (Client.chain writable (rclient_addr LB SP) X m1 m2 m3). Qed.

  Lemma rpres_weaken : forall LB LB' SP SP' (X X' : Z -> Prop) m m',
    rpres LB SP X m m' -> SP <= SP' -> (forall b, In b LB' -> In b LB) -> (forall a, X a -> X' a) -> rpres LB' SP' X' m m'.
  Proof.
    intros LB LB' SP SP' X X' m m' H HS HL HX.
    refine (Client.restrict writable (rclient_addr LB SP) X (rclient_addr LB' SP') X' m m' H _ HX).
    intros a HC.
    destruct HC as [HC|[HC|(b & Hb & Hr)]]; [left; lia| right; left; exact HC| right; right].
    exists b. split; [apply HL; exact Hb| exact Hr].
  Qed.

  (** composing fragments with different exclusion sets: the union *)
  Lemma rpres_trans_union : forall LB SP (X1 X2 : Z -> Prop) m1 m2 m3,
    rpres LB SP X1 m1 m2 -> rpres LB SP X2 m2 m3 -> rpres LB SP (fun a => X1 a \/ X2 a) m1 m3.
  Proof. intros LB SP X Y m n p. exact (Client.union writable (rclient_addr LB SP) X Y m n p). Qed.

  (** a silent machine fragment: footprint [W]; every interval of W is inside X or strictly between the heap top and SP *)
  Lemma rpres_of_munch : forall s LB SP lo (X : Z -> Prop) W m m',
    RHEAP s LB m -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (forall a, fst iv <= a < snd iv -> X a) \/ (lo <= fst iv /\ snd iv <= SP)) W ->
    ATOP <= lo -> AddrP.img_hi <= lo ->
    rpres LB SP X m m'.
  Proof.
    intros s LB SP lo X W m m' HP MU WM FW CE GT a Ha HC NX. split; [| intros W0; apply WM; exact W0].
    apply MU. rewrite wa_unsigned by lia.
    assert (LOW : forall x, (x < lo \/ SP <= x) -> ~ X x -> outside W x).
    { intros x Hx Nx. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|F1]; [| lia]. intros In1. apply Nx. apply F1. exact In1. }
    apply LOW; [| exact NX]. destruct HC as [HC|[HC|HC]]; [lia| lia|].
    destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _). lia.
  Qed.

  (** transport of chunks on client addresses outside X *)
  Lemma rpres_bytes_at : forall LB SP X m m' A bs,
    rpres LB SP X m m' -> bytes_at psegs m A bs -> rclient_range LB SP A (Z.of_nat (length bs)) ->
    (forall a, A <= a < A + Z.of_nat (length bs) -> ~ X a) -> bytes_at psegs m' A bs.
  Proof.
    intros LB SP X m m' A bs HP (H0 & H1 & HB) HR NX. split; [exact H0|]. split; [exact H1|].
    intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    pose proof (Client.unchanged writable (rclient_addr LB SP) X m m' (A + Z.of_nat i)
      HP ltac:(lia) ltac:(eapply rclient_range_addr; [exact HR|lia]) ltac:(apply NX; lia)) as E.
    change (m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))) in E. rewrite E. reflexivity.
  Qed.

  Lemma rpres_wr_at : forall LB SP X m m' A n,
    rpres LB SP X m m' -> wr_at psegs m A n -> rclient_range LB SP A n -> (forall a, A <= a < A + n -> ~ X a) -> wr_at psegs m' A n.
  Proof.
    intros LB SP X m m' A n HP (H0 & H1 & HW) HR NX. split; [exact H0|]. split; [exact H1|].
    intros i Hi. destruct (HP (A + i) ltac:(lia) ltac:(eapply rclient_range_addr; [exact HR|lia]) ltac:(apply NX; lia)) as [_ W].
    apply W. apply HW. exact Hi.
  Qed.

  Lemma rpres_rw_cells : forall LB SP X m m' A cs,
    rpres LB SP X m m' -> rw_cells psegs m A cs -> rclient_range LB SP A (Z.of_nat (cells_size cs)) ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ X a) -> rw_cells psegs m' A cs.
  Proof.
    intros LB SP X m m' A cs HP [[Hwf HB] HW] HR NX. split; [split; [exact Hwf|]|].
    - eapply rpres_bytes_at; eauto; rewrite cells_bytes_length by assumption; [exact HR| exact NX].
    - eapply rpres_wr_at; eauto.
  Qed.

  (** addresses whose bytes are unchanged keep [None] (the relro page stays pristine) *)
  Lemma rpres_none : forall LB SP X m m' a,
    rpres LB SP X m m' -> 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ X a -> m (wa a) = None -> m' (wa a) = None.
  Proof. intros LB SP X m m' a HP Ha HC NX E.
    exact (eq_trans (Client.unchanged writable (rclient_addr LB SP) X m m' a HP Ha HC NX) E). Qed.
End Pres.
