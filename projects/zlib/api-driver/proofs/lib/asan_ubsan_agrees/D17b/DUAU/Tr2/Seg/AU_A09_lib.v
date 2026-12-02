(*                      (             ): the LIBRARY LEMMAS of row AU_A09, part 1: the arm's frame bookkeeping. Tree path
   D17b/DUAU/Tr2/Seg/AU_A09_lib.v. Arm 9 writes three things of target_run's frames that ArmStmtA.pscratchA describes: the hn
   word (s1 + 504, the first word of A_SCR4), pending360.i / pbits.i (ac_fr F + 176 / + 192, in the locals band) and their two
   shadow bytes (shadow_of (ac_fr F) + 22 / + 24, band indices 18 / 20 of ASpFrame.fkband_cells, 0xf8 at entry and exit). The
   rest of pscratchA is carried as [f9] (untouched by the arm): [pscr9_split] opens pscratchA at the entry, [pscr9_join]
   closes it at the exit, [f9_keep] carries f9 across any step that keeps its addresses ([f9_rng]).
       local copies, each cited: cb_split = DUAU/Tr2/Zi/A_hookF.rw_cells_split_CBA; c8_cb8 = my D17b/DU/Tr2/Pf/U_A09_proof.c8_cb8. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation SHO a := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).
#[local] Abbreviation shz0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs).
#[local] Abbreviation shw := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs).
#[local] Abbreviation FKB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells.

(* ===================================================================== *)
(** ** cells: split and join                                             *)
(* ===================================================================== *)
(** a byte cell is its first k bytes and the rest (DUAU/Tr2/Zi/A_hookF.rw_cells_split_CBA,    ) *)
Lemma cb_split : forall (m : mem) A n k bs, (k <= n)%nat ->
  rw_cells psegs m A [CB n bs] ->
  rw_cells psegs m A [CB k (firstn k bs)] /\ rw_cells psegs m (A + Z.of_nat k) [CB (n - k) (skipn k bs)].
Proof.
  intros m A n k bs Hk H.
  assert (L : length bs = n) by (destruct H as [[[W _] _] _]; exact W).
  assert (R : rw_cells psegs m A ([CB k (firstn k bs)] ++ [CB (n - k) (skipn k bs)])).
  { eapply rw_cells_recast; [exact H| | |].
    - cbn. split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia| exact I].
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn.
    - cbn [cells_size csize app]. lia. }
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A _ _)) in R.
  destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. rewrite Nat.add_0_r in R2. exact R2.
Qed.

(** two adjacent byte cells are one *)
Lemma cb_join : forall (m : mem) A k n b1 b2,
  rw_cells psegs m A [CB k b1] -> rw_cells psegs m (A + Z.of_nat k) [CB n b2] ->
  rw_cells psegs m A [CB (k + n) (b1 ++ b2)].
Proof.
  intros m A k n b1 b2 H1 H2.
  assert (L1 : length b1 = k) by (destruct H1 as [[[W _] _] _]; exact W).
  assert (L2 : length b2 = n) by (destruct H2 as [[[W _] _] _]; exact W).
  assert (R : rw_cells psegs m A ([CB k b1] ++ [CB n b2])).
  { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A _ _)). split; [exact H1|].
    cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. exact H2. }
  eapply rw_cells_recast; [exact R| | |].
  - cbn. split; [rewrite length_app; lia| exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize app]. lia.
Qed.

(** a word / half-word cell as its bytes (my U_A09_proof.c8_cb8,    ) *)
Lemma c8_cb8 : forall (m : mem) A (w : word), rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 w)].
Proof.
  intros m A w H. eapply rw_cells_recast; [exact H| cbn; split; [reflexivity| exact I]| cbn; reflexivity| reflexivity].
Qed.
Lemma cb8_c8 : forall (m : mem) A (w : word), rw_cells psegs m A [CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 w)] -> rw_cells psegs m A [C8 w].
Proof.
  intros m A w H. eapply rw_cells_recast; [exact H| cbn; repeat split| cbn; reflexivity| reflexivity].
Qed.
Lemma c4_cb4 : forall (m : mem) A (w : word), rw_cells psegs m A [C4 w] -> rw_cells psegs m A [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4 w)].
Proof.
  intros m A w H. eapply rw_cells_recast; [exact H| cbn; split; [reflexivity| exact I]| cbn; reflexivity| reflexivity].
Qed.

(* ===================================================================== *)
(** ** byte runs: keep                                                   *)
(* ===================================================================== *)
Lemma bytes_at_keep9 : forall (m m' : mem) A bs,
  (forall x, A <= x < A + Z.of_nat (length bs) -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' A bs.
Proof.
  intros m m' A bs K (Ha & Hl & Hb). split; [lia|]. split; [lia|]. intros i Hi.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd in *. rewrite (K (A + Z.of_nat i)) by lia. apply Hb. exact Hi.
Qed.
Lemma wr_at_keep9 : forall (m m' : mem) A n,
  (forall x, A <= x < A + n -> wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None ->
                               wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m A n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m' A n.
Proof.
  intros m m' A n K (Ha & Hn & Hw). split; [lia|]. split; [lia|]. intros i Hi. apply K; [lia| apply Hw; exact Hi].
Qed.

Section Frame9.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** the part of pscratchA arm 9 does not write *)
  Definition f9 (F : actxA) (m : mem) : Prop :=
    (exists j, rw_cells psegs m (ac_s1 F + 112) [CB 64 j]) /\ (exists j, rw_cells psegs m (ac_s1 F + 232) [CB 8 j])
    /\ (exists j, rw_cells psegs m (ac_s1 F + 360) [CB 8 j]) /\ (exists j, rw_cells psegs m (ac_s1 F + 512) [CB 24 j])
    /\ (exists j, rw_cells psegs m (ac_fr F + 32) [CB 144 j]) /\ (exists j, rw_cells psegs m (ac_fr F + 180) [CB 12 j])
    /\ (exists j, rw_cells psegs m (ac_fr F + 196) [CB 284 j])
    /\ rw_cells psegs m (SHO (ac_fr F) + 4) (firstn 18 FKB)
    /\ rw_cells psegs m (SHO (ac_fr F) + 23) (firstn 1 (skipn 19 FKB))
    /\ rw_cells psegs m (SHO (ac_fr F) + 25) (skipn 21 FKB)
    /\ shz0 m (ac_s1 F + 112) 64 /\ shw m (ac_s1 F + 112) 64
    /\ shz0 m (ac_s1 F + 232) 8 /\ shw m (ac_s1 F + 232) 8
    /\ shz0 m (ac_s1 F + 360) 8 /\ shw m (ac_s1 F + 360) 8
    /\ shz0 m (ac_s1 F + 512) 24 /\ shw m (ac_s1 F + 512) 24.

  (** the addresses f9 reads *)
  Definition f9_rng (F : actxA) (x : Z) : Prop :=
    (ac_s1 F + 112 <= x < ac_s1 F + 176) \/ (ac_s1 F + 232 <= x < ac_s1 F + 240) \/ (ac_s1 F + 360 <= x < ac_s1 F + 368)
    \/ (ac_s1 F + 512 <= x < ac_s1 F + 536)
    \/ (ac_fr F + 32 <= x < ac_fr F + 176) \/ (ac_fr F + 180 <= x < ac_fr F + 192) \/ (ac_fr F + 196 <= x < ac_fr F + 480)
    \/ (SHO (ac_fr F) + 4 <= x < SHO (ac_fr F) + 22) \/ x = SHO (ac_fr F) + 23 \/ (SHO (ac_fr F) + 25 <= x < SHO (ac_fr F) + 60)
    \/ (SHO (ac_s1 F + 112) <= x < SHO (ac_s1 F + 112) + 8) \/ x = SHO (ac_s1 F + 232) \/ x = SHO (ac_s1 F + 360)
    \/ (SHO (ac_s1 F + 512) <= x < SHO (ac_s1 F + 512) + 3).

  (** the shadow run of an 8-aligned range of 8k bytes is k bytes long *)
  Lemma nshz8 : forall P len, P mod 8 = 0 -> 0 < len -> len mod 8 = 0 ->
    Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) = len / 8.
  Proof.
    intros P len HP HL HM. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
  Qed.
  (** the shadow of an 8-aligned address is its eighth plus SHB *)
  Lemma sho8 : forall P, 0 <= P -> SHO P = P / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Proof.
    intros P HP. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
  Qed.

  Local Ltac kp9 RK H := eapply RK; [exact H|]; cbn [cells_size csize Nat.add];
    intros x Hx; unfold f9_rng; split; [lia| lia].
  (* speed: the shadow runs' bounds by lia over three facts only, the f9_rng disjunct chosen by [sel] *)
  Local Ltac kb9 K H N SS DB sel := eapply bytes_at_keep9; [| exact H]; rewrite repeat_length, N;
    intros x Hx; apply (proj1 (K x ltac:(clear - Hx SS DB; lia) ltac:(unfold f9_rng; sel; clear - Hx; lia))).
  Local Ltac kw9 K H N SS DB sel := eapply wr_at_keep9; [| exact H]; rewrite N;
    intros x Hx; apply (proj2 (K x ltac:(clear - Hx SS DB; lia) ltac:(unfold f9_rng; sel; clear - Hx; lia))).

  (** f9 rides through a step that keeps its addresses (contents and writability) *)
  Lemma f9_keep : forall F (m m' : mem), ac_s1 F mod 32 = 0 -> ac_fr F mod 32 = 0 -> 0 <= ac_s1 F -> ac_s1 F + 536 <= 2^47 ->
    0 <= ac_fr F -> ac_fr F + 2048 <= 2^47 ->
    (forall x, 0 <= x < 2^64 -> f9_rng F x ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)) ->
    f9 F m -> f9 F m'.
  Proof.
    intros F m m' S32 F32 S0 S47 F0 F47 K
      ((j1 & C1) & (j2 & C2) & (j3 & C3) & (j4 & C4') & (j5 & C5) & (j6 & C6) & (j7 & C7) & B1 & B2 & B3
       & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    assert (RK : forall A cs, rw_cells psegs m A cs ->
                 (forall x, A <= x < A + Z.of_nat (cells_size cs) -> 0 <= x < 2^64 /\ f9_rng F x) -> rw_cells psegs m' A cs).
    { intros A cs H R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|].
      intros x Hx. destruct (R x Hx) as [XB XR]. destruct (K x XB XR) as [E W].
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W]. }
    pose proof (sho8 (ac_fr F) ltac:(lia)) as SF.
    pose proof (sho8 (ac_s1 F + 112) ltac:(lia)) as SS1. pose proof (sho8 (ac_s1 F + 232) ltac:(lia)) as SS2.
    pose proof (sho8 (ac_s1 F + 360) ltac:(lia)) as SS3. pose proof (sho8 (ac_s1 F + 512) ltac:(lia)) as SS4.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF, SS1, SS2, SS3, SS4.
    assert (D1 : (ac_s1 F + 112) / 8 = ac_s1 F / 8 + 14) by (clear - S32 S0; Z.div_mod_to_equations; lia).
    assert (D2 : (ac_s1 F + 232) / 8 = ac_s1 F / 8 + 29) by (clear - S32 S0; Z.div_mod_to_equations; lia).
    assert (D3 : (ac_s1 F + 360) / 8 = ac_s1 F / 8 + 45) by (clear - S32 S0; Z.div_mod_to_equations; lia).
    assert (D4 : (ac_s1 F + 512) / 8 = ac_s1 F / 8 + 64) by (clear - S32 S0; Z.div_mod_to_equations; lia).
    assert (DB : 0 <= ac_s1 F / 8 < 2^44 /\ 0 <= ac_fr F / 8 < 2^44) by (clear - S0 S47 F0 F47; Z.div_mod_to_equations; lia).
    rewrite D1 in SS1. rewrite D2 in SS2. rewrite D3 in SS3. rewrite D4 in SS4.
    unfold f9.
    split; [exists j1; kp9 RK C1|]. split; [exists j2; kp9 RK C2|]. split; [exists j3; kp9 RK C3|]. split; [exists j4; kp9 RK C4'|].
    split; [exists j5; kp9 RK C5|]. split; [exists j6; kp9 RK C6|]. split; [exists j7; kp9 RK C7|].
    split; [eapply RK; [exact B1|]; change (Z.of_nat (cells_size (firstn 18 FKB))) with 18; intros x Hx; unfold f9_rng; split; [lia| lia]|].
    split; [eapply RK; [exact B2|]; change (Z.of_nat (cells_size (firstn 1 (skipn 19 FKB)))) with 1; intros x Hx; unfold f9_rng; split; [lia| lia]|].
    split; [eapply RK; [exact B3|]; change (Z.of_nat (cells_size (skipn 21 FKB))) with 35; intros x Hx; unfold f9_rng; split; [lia| lia]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    assert (N1 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 112) 64) = 8)
      by (rewrite nshz8 by (clear - S32; lia); reflexivity).
    assert (N2 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 232) 8) = 1)
      by (rewrite nshz8 by (clear - S32; lia); reflexivity).
    assert (N3 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 360) 8) = 1)
      by (rewrite nshz8 by (clear - S32; lia); reflexivity).
    assert (N4 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 512) 24) = 3)
      by (rewrite nshz8 by (clear - S32; lia); reflexivity).
    split; [kb9 K Z1 N1 SS1 DB ltac:(do 10 right; left)|]. split; [kw9 K W1 N1 SS1 DB ltac:(do 10 right; left)|].
    split; [kb9 K Z2 N2 SS2 DB ltac:(do 11 right; left)|]. split; [kw9 K W2 N2 SS2 DB ltac:(do 11 right; left)|].
    split; [kb9 K Z3 N3 SS3 DB ltac:(do 12 right; left)|]. split; [kw9 K W3 N3 SS3 DB ltac:(do 12 right; left)|].
    split; [kb9 K Z4 N4 SS4 DB ltac:(do 13 right)| kw9 K W4 N4 SS4 DB ltac:(do 13 right)].
  Qed.
  (** the shadow run of an 8-aligned range of 8k bytes, as a nat *)
  Lemma nshz8n : forall P len, P mod 8 = 0 -> 0 < len -> len mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len = Z.to_nat (len / 8).
  Proof. intros P len HP HL HM. rewrite <- (nshz8 P len HP HL HM). rewrite Nat2Z.id. reflexivity. Qed.

  (** the byte 0xf8 as the walk's [li a0,-8 ; sb] leaves it *)
  Lemma bvm8 : Z_to_bv 8 (-8) = Z_to_bv 8 248.
  Proof. apply bv_eq. rewrite !Z_to_bv_unsigned. reflexivity. Qed.

  (** the locals band's shadow, its two use-after-scope bytes apart (indices 18 / 20 of fkband_cells) *)
  Lemma fkb_split : FKB = firstn 18 FKB ++ [C1 (Z_to_bv 8 248)] ++ firstn 1 (skipn 19 FKB) ++ [C1 (Z_to_bv 8 248)] ++ skipn 21 FKB.
  Proof. reflexivity. Qed.

  Lemma wr_at_join9 : forall (m : mem) A n1 n2, 0 <= n1 -> 0 <= n2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m A n1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m (A + n1) n2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m A (n1 + n2).
  Proof.
    intros m A n1 n2 N1 N2 (H0 & H1 & H) (G0 & G1 & G). split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_le_dec i n1) as [L|L]; [apply H; lia|].
    replace (A + i) with (A + n1 + (i - n1)) by lia. apply G. lia.
  Qed.

  (** pscratchA, opened for arm 9: f9, the hn word, pending360.i / pbits.i and their two shadow bytes *)
  Lemma pscr9_split : forall F (m : mem), ac_s1 F mod 32 = 0 -> ac_fr F mod 32 = 0 -> 0 <= ac_s1 F -> ac_s1 F + 536 <= 2^47 ->
    0 <= ac_fr F -> ac_fr F + 2048 <= 2^47 -> pscratchA F m ->
    f9 F m /\ (exists j8, rw_cells psegs m (ac_s1 F + 504) [CB 8 j8]) /\ shz0 m (ac_s1 F + 504) 8 /\ shw m (ac_s1 F + 504) 8
    /\ (exists j, rw_cells psegs m (ac_fr F + 176) [CB 4 j]) /\ (exists j, rw_cells psegs m (ac_fr F + 192) [CB 4 j])
    /\ rw_cells psegs m (SHO (ac_fr F) + 22) [C1 (Z_to_bv 8 248)] /\ rw_cells psegs m (SHO (ac_fr F) + 24) [C1 (Z_to_bv 8 248)].
  Proof.
    intros F m S32 F32 S0 S47 F0 F47
      ((j1 & C1') & (j2 & C2) & (j3 & C3) & (j4 & C4') & (j5 & C5) & BK & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in *.
    (* SCR4 = the hn word + 24 bytes *)
    destruct (cb_split m (ac_s1 F + 504) 32 8 j4 ltac:(lia) C4') as [H8 H24].
    replace (ac_s1 F + 504 + Z.of_nat 8) with (ac_s1 F + 512) in H24 by lia. cbn [Nat.sub] in H24.
    (* the band = 144 | pend360 4 | 12 | pbits 4 | 284 *)
    destruct (cb_split m (ac_fr F + 32) 448 144 j5 ltac:(lia) C5) as [B1 R1].
    replace (ac_fr F + 32 + Z.of_nat 144) with (ac_fr F + 176) in R1 by lia. cbn [Nat.sub] in R1.
    destruct (cb_split m (ac_fr F + 176) 304 4 _ ltac:(lia) R1) as [BP R2].
    replace (ac_fr F + 176 + Z.of_nat 4) with (ac_fr F + 180) in R2 by lia. cbn [Nat.sub] in R2.
    destruct (cb_split m (ac_fr F + 180) 300 12 _ ltac:(lia) R2) as [B2 R3].
    replace (ac_fr F + 180 + Z.of_nat 12) with (ac_fr F + 192) in R3 by lia. cbn [Nat.sub] in R3.
    destruct (cb_split m (ac_fr F + 192) 288 4 _ ltac:(lia) R3) as [BB R4].
    replace (ac_fr F + 192 + Z.of_nat 4) with (ac_fr F + 196) in R4 by lia. cbn [Nat.sub] in R4.
    (* the band's shadow *)
    rewrite fkb_split in BK.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in BK. destruct BK as [K1 BK].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in BK. destruct BK as [K2 BK].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in BK. destruct BK as [K3 BK].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in BK. destruct BK as [K4 K5].
    change (Z.of_nat (cells_size (firstn 18 FKB))) with 18 in K2, K3, K4, K5.
    change (Z.of_nat (cells_size [C1 (Z_to_bv 8 248)])) with 1 in K3, K4, K5.
    change (Z.of_nat (cells_size (firstn 1 (skipn 19 FKB)))) with 1 in K4, K5.
    replace (SHO (ac_fr F) + 4 + 18) with (SHO (ac_fr F) + 22) in K2 by lia.
    replace (SHO (ac_fr F) + 4 + 18 + 1) with (SHO (ac_fr F) + 23) in K3 by lia.
    replace (SHO (ac_fr F) + 4 + 18 + 1 + 1) with (SHO (ac_fr F) + 24) in K4 by lia.
    replace (SHO (ac_fr F) + 4 + 18 + 1 + 1 + 1) with (SHO (ac_fr F) + 25) in K5 by lia.
    (* the SCR4 shadow: hn's byte + 3 *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in Z4, W4 |- *.
    rewrite (nshz8n (ac_s1 F + 504) 32) in Z4 by lia. rewrite (nshz8 (ac_s1 F + 504) 32) in W4 by lia.
    rewrite (nshz8 (ac_s1 F + 504) 8) by lia. rewrite (nshz8n (ac_s1 F + 504) 8) by lia.
    change (Z.to_nat (32 / 8)) with 4%nat in Z4. change (Z.to_nat (8 / 8)) with 1%nat.
    change (32 / 8) with 4 in W4. change (8 / 8) with 1.
    assert (E8 : SHO (ac_s1 F + 512) = SHO (ac_s1 F + 504) + 1)
      by (rewrite !sho8 by lia; clear - S32 S0; Z.div_mod_to_equations; lia).
    change (repeat (Z_to_bv 8 0) 4) with (repeat (Z_to_bv 8 0) 1 ++ repeat (Z_to_bv 8 0) 3) in Z4.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app psegs m _ _ _)) in Z4. destruct Z4 as [Z4a Z4b].
    change (Z.of_nat (length (repeat (Z_to_bv 8 0) 1))) with 1 in Z4b.
    split.
    { unfold f9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro.
      rewrite (nshz8 (ac_s1 F + 512) 24) by lia. rewrite (nshz8n (ac_s1 F + 512) 24) by lia.
      change (Z.to_nat (24 / 8)) with 3%nat. change (24 / 8) with 3. rewrite E8.
      split; [eexists; exact C1'|]. split; [eexists; exact C2|]. split; [eexists; exact C3|]. split; [eexists; exact H24|].
      split; [eexists; exact B1|]. split; [eexists; exact B2|]. split; [eexists; exact R4|].
      split; [exact K1|]. split; [exact K3|]. split; [exact K5|].
      split; [exact Z1|]. split; [exact W1|]. split; [exact Z2|]. split; [exact W2|]. split; [exact Z3|]. split; [exact W3|].
      split; [exact Z4b|]. eapply InitMem.wr_at_sub; [exact W4| lia| lia]. }
    split; [eexists; exact H8|]. split; [exact Z4a|]. split; [eapply InitMem.wr_at_sub; [exact W4| lia| lia]|].
    split; [eexists; exact BP|]. split; [eexists; exact BB|]. split; [exact K2| exact K4].
  Qed.

  (** pscratchA, closed again by arm 9's exit *)
  Lemma pscr9_join : forall F (m : mem) (w x y : word), ac_s1 F mod 32 = 0 -> ac_fr F mod 32 = 0 -> 0 <= ac_s1 F -> ac_s1 F + 536 <= 2^47 ->
    0 <= ac_fr F -> ac_fr F + 2048 <= 2^47 ->
    f9 F m -> rw_cells psegs m (ac_s1 F + 504) [C8 w] -> shz0 m (ac_s1 F + 504) 8 -> shw m (ac_s1 F + 504) 8 ->
    rw_cells psegs m (ac_fr F + 176) [C4 x] -> rw_cells psegs m (ac_fr F + 192) [C4 y] ->
    rw_cells psegs m (SHO (ac_fr F) + 22) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m (SHO (ac_fr F) + 24) [C1 (Z_to_bv 8 (-8))] ->
    pscratchA F m.
  Proof.
    intros F m w x y S32 F32 S0 S47 F0 F47
      ((j1 & C1') & (j2 & C2) & (j3 & C3) & (j4 & H24) & (j5 & B1) & (j6 & B2) & (j7 & R4) & K1 & K3 & K5
       & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4b & W4b) HN ZH WH PE PB K2 K4.
    rewrite bvm8 in K2, K4.
    unfold pscratchA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS.
    split; [eexists; exact C1'|]. split; [eexists; exact C2|]. split; [eexists; exact C3|].
    split.
    { eexists. apply c8_cb8 in HN. replace (ac_s1 F + 512) with (ac_s1 F + 504 + Z.of_nat 8) in H24 by lia.
      exact (cb_join m _ 8 24 _ _ HN H24). }
    split.
    { eexists. apply c4_cb4 in PE. apply c4_cb4 in PB.
      replace (ac_fr F + 176) with (ac_fr F + 32 + Z.of_nat 144) in PE by lia.
      pose proof (cb_join m _ 144 4 _ _ B1 PE) as J1.
      replace (ac_fr F + 180) with (ac_fr F + 32 + Z.of_nat (144 + 4)) in B2 by lia.
      pose proof (cb_join m _ _ 12 _ _ J1 B2) as J2.
      replace (ac_fr F + 192) with (ac_fr F + 32 + Z.of_nat (144 + 4 + 12)) in PB by lia.
      pose proof (cb_join m _ _ 4 _ _ J2 PB) as J3.
      replace (ac_fr F + 196) with (ac_fr F + 32 + Z.of_nat (144 + 4 + 12 + 4)) in R4 by lia.
      exact (cb_join m _ _ 284 _ _ J3 R4). }
    split.
    { rewrite fkb_split.
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)). split; [exact K1|].
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)).
      change (Z.of_nat (cells_size (firstn 18 FKB))) with 18. replace (SHO (ac_fr F) + 4 + 18) with (SHO (ac_fr F) + 22) by lia.
      split; [exact K2|].
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)).
      change (Z.of_nat (cells_size [C1 (Z_to_bv 8 248)])) with 1. replace (SHO (ac_fr F) + 22 + 1) with (SHO (ac_fr F) + 23) by lia.
      split; [exact K3|].
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)).
      change (Z.of_nat (cells_size (firstn 1 (skipn 19 FKB)))) with 1. replace (SHO (ac_fr F) + 23 + 1) with (SHO (ac_fr F) + 24) by lia.
      split; [exact K4|].
      change (Z.of_nat (cells_size [C1 (Z_to_bv 8 248)])) with 1. replace (SHO (ac_fr F) + 24 + 1) with (SHO (ac_fr F) + 25) by lia.
      exact K5. }
    split; [exact Z1|]. split; [exact W1|]. split; [exact Z2|]. split; [exact W2|]. split; [exact Z3|]. split; [exact W3|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in ZH, WH, Z4b, W4b |- *.
    rewrite (nshz8 (ac_s1 F + 504) 32) by lia. rewrite (nshz8n (ac_s1 F + 504) 32) by lia.
    rewrite (nshz8n (ac_s1 F + 504) 8) in ZH by lia. rewrite (nshz8 (ac_s1 F + 504) 8) in WH by lia.
    rewrite (nshz8n (ac_s1 F + 512) 24) in Z4b by lia. rewrite (nshz8 (ac_s1 F + 512) 24) in W4b by lia.
    change (Z.to_nat (32 / 8)) with 4%nat. change (Z.to_nat (8 / 8)) with 1%nat in ZH. change (Z.to_nat (24 / 8)) with 3%nat in Z4b.
    change (32 / 8) with 4. change (8 / 8) with 1 in WH. change (24 / 8) with 3 in W4b.
    assert (E8 : SHO (ac_s1 F + 512) = SHO (ac_s1 F + 504) + 1)
      by (rewrite !sho8 by lia; clear - S32 S0; Z.div_mod_to_equations; lia).
    rewrite E8 in Z4b, W4b.
    split.
    - change (repeat (Z_to_bv 8 0) 4) with (repeat (Z_to_bv 8 0) 1 ++ repeat (Z_to_bv 8 0) 3).
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app psegs m _ _ _)). split; [exact ZH| exact Z4b].
    - change 4 with (1 + 3). apply wr_at_join9; [lia| lia| exact WH| exact W4b].
  Qed.
End Frame9.
