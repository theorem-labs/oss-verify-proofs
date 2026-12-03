(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import PrimString PrimInt63.
From Stdlib Require Uint63.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require MsgA.
Import ListNotations.
Open Scope Z_scope.

 
Definition gem_chunkA : PrimString.string :=
  match seg_bytes Asan_segment_000 with c :: _ => c | [] => ""%pstring end.

 
Fixpoint gem_cstrA (lo : N) (k : nat) : bool :=
  match k with
  | O => match hex_byte_at gem_chunkA lo with Some b => Z.eqb (bv_unsigned b) 0 | None => false end
  | S k' => match hex_byte_at gem_chunkA lo with
            | Some b => negb (Z.eqb (bv_unsigned b) 0) && gem_cstrA (N.succ lo) k'
            | None => false
            end
  end.

 
Definition gem_rowA (p : Z) : option Z :=
  match find (fun g => Z.eqb (fst g) p) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.ASAN_GLOBALS_A with Some g => Some (snd g) | None => None end.

Definition gem_relro_bA (P : Z) : bool :=
  (AddrAS.d_switch__table__dsl_op_name <=? P)
  && (P <? AddrAS.d__ZTVN9libunwind12UnwindCursorINS_17LocalAddressSpaceENS_15Registers_riscvEEE).

 
Definition gem_addr_okA (p : Z) : bool :=
  match gem_rowA p with
  | Some n =>
      negb (gem_relro_bA p) && (1 <=? n) && (AddrAS.img_lo <=? p) && (p + n + 7 <=? AddrAS.seg1_lo)
      && (Z.of_N (seg_base Asan_segment_000) =? AddrAS.img_lo)
      && seg_readable Asan_segment_000
      && (match seg_bytes Asan_segment_000 with [_] => true | _ => false end)
      && (p + n - AddrAS.img_lo <=? Uint63.to_Z (PrimString.length gem_chunkA) / 2)
      && gem_cstrA (Z.to_N (p - AddrAS.img_lo)) (Z.to_nat (n - 1))
  | None => false
  end.

 
Lemma gem_msg_tableA : forall c, forallb gem_addr_okA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.MsgA.msgA_addrs c) = true.
Proof.
  intros c. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.MsgA.msgA_addrs.
  repeat match goal with
         | |- context [if (c =? ?k) then _ else _] => destruct (c =? k); [vm_compute; reflexivity|]
         end.
  reflexivity.
Qed.

 
Lemma gem_negctl1A : gem_addr_okA (AddrAS.d_inflate____str__1 + 1) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma gem_negctl2A : gem_addr_okA AddrAS.d_dsl_alloc_armed = false.
Proof. vm_compute. reflexivity. Qed.

 
Lemma gem_cstrA_sound : forall k lo, gem_cstrA lo k = true ->
  (forall i, (i < k)%nat -> exists b, hex_byte_at gem_chunkA (lo + N.of_nat i) = Some b /\ bv_unsigned b <> 0)
  /\ (exists b, hex_byte_at gem_chunkA (lo + N.of_nat k) = Some b /\ bv_unsigned b = 0).
Proof.
  induction k as [| k IH]; intros lo H; cbn [gem_cstrA] in H.
  - split; [intros i Hi; lia|].
    destruct (hex_byte_at gem_chunkA lo) as [b|] eqn:E; [| discriminate H].
    exists b. replace (lo + N.of_nat 0)%N with lo by lia. split; [exact E | apply Z.eqb_eq; exact H].
  - destruct (hex_byte_at gem_chunkA lo) as [b|] eqn:E; [| discriminate H].
    apply andb_true_iff in H as [H1 H2]. apply negb_true_iff in H1. apply Z.eqb_neq in H1.
    destruct (IH (N.succ lo) H2) as (A & B).
    split.
    + intros i Hi. destruct i as [| i].
      * exists b. replace (lo + N.of_nat 0)%N with lo by lia. split; [exact E | exact H1].
      * destruct (A i ltac:(lia)) as (b' & E' & N'). exists b'. split; [| exact N'].
        replace (lo + N.of_nat (S i))%N with (N.succ lo + N.of_nat i)%N by lia. exact E'.
    + destruct B as (b' & E' & Z'). exists b'. split; [| exact Z'].
      replace (lo + N.of_nat (S k))%N with (N.succ lo + N.of_nat k)%N by lia. exact E'.
Qed.

 
Lemma gem_seg_readA : forall (x : word) (b : byte),
  find_segment psegsAS (bv_unsigned x) 1 = Some Asan_segment_000 ->
  seg_readable Asan_segment_000 = true ->
  seg_bytes Asan_segment_000 = [gem_chunkA] ->
  (Z.to_N (bv_unsigned x - Z.of_N (seg_base Asan_segment_000))
     < Z.to_N (Uint63.to_Z (PrimString.length gem_chunkA) / 2))%N ->
  hex_byte_at gem_chunkA (Z.to_N (bv_unsigned x - Z.of_N (seg_base Asan_segment_000))) = Some b ->
  seg_rom psegsAS x = Some b.
Proof.
  intros x b FS RD SB LT HX.
  assert (MR : memory_read psegsAS x 1 = Some [b]).
  { unfold memory_read. change (Z.of_N 1) with 1. rewrite FS, RD.
    cbv zeta. rewrite SB. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes segment_byte_at]. cbv zeta.
    match goal with |- context [N.ltb ?a ?b] => rewrite (proj2 (N.ltb_lt a b) LT) end.
    rewrite HX. reflexivity. }
  unfold seg_rom. rewrite MR. reflexivity.
Qed.

Lemma gem_img_orderA : 0 <= AddrAS.img_lo /\ AddrAS.img_lo <= AddrAS.seg1_lo /\ AddrAS.seg1_lo <= AddrAS.seg2_lo
  /\ AddrAS.seg2_lo <= 2 ^ 64.
Proof. repeat split; apply Z.leb_le; vm_compute; reflexivity. Qed.

 
Lemma gem_addr_okA_sound : forall p, gem_addr_okA p = true ->
  exists n, In (p, n) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.ASAN_GLOBALS_A /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.relro_globA p /\ 1 <= n
    /\ AddrAS.img_lo <= p /\ p + n + 7 <= AddrAS.seg1_lo
    /\ (forall i, 0 <= i < n - 1 -> exists b, seg_rom psegsAS (Mem.wa (p + i)) = Some b /\ bv_unsigned b <> 0)
    /\ (exists b, seg_rom psegsAS (Mem.wa (p + (n - 1))) = Some b /\ bv_unsigned b = 0).
Proof.
  intros p H. unfold gem_addr_okA in H.
  destruct (gem_rowA p) as [n|] eqn:R; [| discriminate H].
  repeat rewrite andb_true_iff in H.
  destruct H as ((((((((NR & N1) & L0) & L1) & B0) & RD) & SB1) & LEN) & CS).
  apply negb_true_iff in NR. apply Z.leb_le in N1, L0, L1, LEN. apply Z.eqb_eq in B0.
  assert (SB : seg_bytes Asan_segment_000 = [gem_chunkA]).
  { revert SB1. unfold gem_chunkA.
    destruct (seg_bytes Asan_segment_000) as [| c [| c' l]]; intro SB1;
      [discriminate SB1 | reflexivity | discriminate SB1]. }
  pose proof gem_img_orderA as (O0 & O1 & O2 & O3).
  unfold gem_rowA in R.
  destruct (find (fun g => Z.eqb (fst g) p) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.ASAN_GLOBALS_A) as [[P n0]|] eqn:F; [| discriminate R].
  cbn [snd] in R. injection R as R. subst n0.
  apply find_some in F as (IN & EQ). cbn [fst] in EQ. apply Z.eqb_eq in EQ. subst P.
  destruct (gem_cstrA_sound (Z.to_nat (n - 1)) (Z.to_N (p - AddrAS.img_lo)) CS) as (BY & NU).
  assert (RDX : forall i b, 0 <= i <= n - 1 ->
            hex_byte_at gem_chunkA (Z.to_N (p - AddrAS.img_lo) + N.of_nat (Z.to_nat i)) = Some b ->
            seg_rom psegsAS (Mem.wa (p + i)) = Some b).
  { intros i b Hi HX.
    assert (UX : bv_unsigned (Mem.wa (p + i)) = p + i) by (apply Mem.wa_unsigned; lia).
    apply gem_seg_readA; rewrite ?UX, ?B0.
    - rewrite p_find_segment_1 by lia.
      rewrite (proj2 (Z.leb_le AddrAS.img_lo (p + i))) by lia.
      rewrite (proj2 (Z.leb_le (p + i + 1) AddrAS.seg1_lo)) by lia. reflexivity.
    - exact RD.
    - exact SB.
    - lia.
    - replace (Z.to_N (p + i - AddrAS.img_lo)) with (Z.to_N (p - AddrAS.img_lo) + N.of_nat (Z.to_nat i))%N by lia.
      exact HX. }
  exists n. split; [exact IN|].
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.relro_globA. unfold gem_relro_bA in NR. intros (X1 & X2).
    rewrite (proj2 (Z.leb_le _ _) X1), (proj2 (Z.ltb_lt _ _) X2) in NR. cbn in NR. discriminate NR. }
  split; [lia|]. split; [lia|]. split; [lia|].
  split.
  - intros i Hi. destruct (BY (Z.to_nat i) ltac:(lia)) as (b & E & NZ).
    exists b. split; [exact (RDX i b ltac:(lia) E) | exact NZ].
  - destruct NU as (b & E & Z0). exists b. split; [| exact Z0].
    exact (RDX (n - 1) b ltac:(lia) E).
Qed.

 
Lemma gem_msgA_rowsA : forall c p, In p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.MsgA.msgA_addrs c) ->
  exists n, In (p, n) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.ASAN_GLOBALS_A /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.relro_globA p /\ 1 <= n
    /\ AddrAS.img_lo <= p /\ p + n + 7 <= AddrAS.seg1_lo
    /\ (forall i, 0 <= i < n - 1 -> exists b, seg_rom psegsAS (Mem.wa (p + i)) = Some b /\ bv_unsigned b <> 0)
    /\ (exists b, seg_rom psegsAS (Mem.wa (p + (n - 1))) = Some b /\ bv_unsigned b = 0).
Proof.
  intros c p I. pose proof (gem_msg_tableA c) as T. rewrite forallb_forall in T.
  exact (gem_addr_okA_sound p (T p I)).
Qed.

Section GemMemA.
  Context {rc : runConstT}.

   
  Lemma gem_msgA_staticA : forall (m : word -> option byte) c p,
    Mem.mem_inv psegsAS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_shz_tabA m -> In p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.MsgA.msgA_addrs c) ->
    exists n, 1 <= n /\ AddrAS.img_lo <= p /\ p + n + 7 <= AddrAS.seg1_lo
      /\ shz psegsAS m p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m p n
      /\ (forall i, 0 <= i < n - 1 -> exists b, Mem.mrd psegsAS m (Mem.wa (p + i)) = Some b /\ bv_unsigned b <> 0)
      /\ (exists b, Mem.mrd psegsAS m (Mem.wa (p + (n - 1))) = Some b /\ bv_unsigned b = 0).
  Proof.
    intros m c p MI G I.
    destruct (gem_msgA_rowsA c p I) as (n & IN & NR & N1 & L0 & L1 & BY & NU).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_okA m p n G IN NR) as (SZ & AW).
    pose proof gem_img_orderA as (O0 & O1 & O2 & O3).
    assert (OV : forall x, AddrAS.img_lo <= x < AddrAS.seg1_lo ->
              Mem.mrd psegsAS m (Mem.wa x) = seg_rom psegsAS (Mem.wa x)).
    { intros x Hx. unfold Mem.mrd. destruct (m (Mem.wa x)) as [b|] eqn:E; [| reflexivity].
      exfalso. pose proof (MI _ _ E) as RO. rewrite p_ro_addr in RO.
      rewrite Mem.wa_unsigned in RO by lia.
      rewrite (proj2 (Z.leb_le AddrAS.img_lo x)) in RO by lia.
      rewrite (proj2 (Z.ltb_lt x AddrAS.seg2_lo)) in RO by lia. discriminate RO. }
    exists n. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact SZ|]. split; [exact AW|]. split.
    - intros i Hi. destruct (BY i Hi) as (b & E & NZ). exists b. rewrite OV by lia. split; [exact E | exact NZ].
    - destruct NU as (b & E & Z0). exists b. rewrite OV by lia. split; [exact E | exact Z0].
  Qed.
End GemMemA.
