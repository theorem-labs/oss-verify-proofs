(*         (Part D,           ): dsl_ser_bytes(S, p, n) on the UBSan image (dsl.c; table form), compositional: the S cells
   (FNV-1a over the first 4 MiB of the stream so far, its count, the truncation flag) for a stream [s] go to the S cells for
   [s ++ the n bytes at p]. H_fold's style; one statement for all four serializers. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_fold.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_SER_BYTES : Z := AddrU.f_dsl_ser_bytes.

(** the S cells for a stream: h over the accepted prefix (the first 4 MiB), its length, the truncation flag
    (ArmStmtP.S_cellsN at an arbitrary address) *)
Definition scells (m : word -> option byte) (A : Z) (s : list Z) : Prop :=
  rw_cells psegs m A [C8 (Z_to_bv 64 (fnv64 (firstn (Z.to_nat 4194304) s))); C8 (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) s)));
                      C4 (Z_to_bv 64 (if zlength s <=? 4194304 then 0 else 1))].

Definition ser_bytes_post (x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (s : list Z) (bs : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegs)
    /\ munch [(A, A + 20)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ scells m' A (s ++ map bv_unsigned bs).

(** the accepted prefix of [s ++ bz]: the bytes taken until the cap *)
Lemma acc_cap : forall (K : nat) (s bz : list Z) (i : nat),
  (i <= length bz)%nat -> (length (firstn K s) + i = K)%nat -> firstn K (s ++ bz) = firstn K s ++ firstn i bz.
Proof.
  intros K s bz i Hi Hc. rewrite firstn_app. rewrite length_firstn in Hc. f_equal. f_equal. lia.
Qed.
Lemma acc_all : forall (K : nat) (s bz : list Z),
  (length (firstn K s) + length bz <= K)%nat -> firstn K (s ++ bz) = firstn K s ++ bz.
Proof.
  intros K s bz Hc. rewrite firstn_app. rewrite length_firstn in Hc. f_equal. apply firstn_all2. lia.
Qed.
Lemma fnv64_snoc : forall l b, fnv64 (l ++ [b]) = fnv_step (fnv64 l) b.
Proof. intros l b. unfold fnv64. apply fnv_fold_app1. Qed.
Lemma fnv64_range : forall l, 0 <= fnv64 l < 2^64.
Proof. intros l. unfold fnv64. apply fnv_fold_range. unfold fnv_basis. lia. Qed.

(** clang's cap counter: [((cnt >> 22) != 0) - 1) & (cnt - 4 MiB)] is [cnt - 4 MiB] for a count up to the cap *)
Lemma cap_ctr : forall c, 0 <= c <= 4194304 ->
  Z.land ((Z.b2z (0 <? Z.shiftr c 22) + -1) mod 18446744073709551616) ((c + -4194304) mod 18446744073709551616)
  = (c - 4194304) mod 18446744073709551616.
Proof.
  intros c Hc. destruct (Z.eq_dec c 4194304) as [->|NE].
  - reflexivity.
  - replace (Z.shiftr c 22) with 0.
    + cbn [Z.ltb Z.compare Z.b2z]. change ((0 + -1) mod 18446744073709551616) with (Z.ones 64).
      rewrite Z.land_comm, Z.land_ones by lia. rewrite Z.mod_mod by lia. f_equal; lia.
    + rewrite Z.shiftr_div_pow2 by lia. symmetry. apply Z.div_small. change (2^22) with 4194304. lia.
Qed.


(** what the loop leaves in S over an ABSTRACT accepted prefix [acc] (the cap stays out of the walk's terms: a computed
    [Z.to_nat 4194304] under the stepping tactic's reductions is a 4-million-deep unary numeral) *)
Definition ser_loop_post (x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegs)
    /\ munch [(A, A + 20)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ ((zlength acc + n <= 4194304
         /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ bz))); C8 (Z_to_bv 64 (zlength acc + n)); C4 (Z_to_bv 64 tr)])
        \/ (exists j, 0 <= j < n /\ zlength acc + j = 4194304
            /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat j) bz))); C8 (Z_to_bv 64 (zlength acc + j));
                                    C4 (Z_to_bv 64 1)])).

Section Loop.
  Variables (x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (A : Z) (acc : list Z) (tr : Z) (bs : list byte) (P n : Z) (m : word -> option byte).
  Hypothesis AL : A mod 8 = 0.
  Hypothesis AP : 0 < A.
  Hypothesis AB : A + 24 <= 2^64.
  Hypothesis PP : 0 < P.
  Hypothesis LEN : Z.of_nat (length bs) = n.
  Hypothesis APART : P + n <= A \/ A + 20 <= P.
  Hypothesis ACL : 0 <= zlength acc <= 4194304.

  Let POST := ser_loop_post x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A acc tr
                (map bv_unsigned bs) n m.

  (** the loop at +0x44: i bytes taken since the entry (S = h_i, c + i, tr), a2 = n - i > 0, a4 = c + 1 + i, a5 = c + i - 4 MiB,
      a7 = t0 = p + i, a3 = (p != 0), a6 = the FNV prime *)
  Lemma ser_loop : forall (k : nat) (i : Z) (mi : word -> option byte) (x6 x7 : word),
    Z.to_nat (n - i) = k -> 0 <= i < n -> zlength acc + i <= 4194304 ->
    munch [(A, A + 20)] m mi -> wmono psegs m mi -> mem_inv psegs mi -> bytes_at psegs mi P bs ->
    rw_cells psegs mi A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                         C8 (Z_to_bv 64 (zlength acc + i)); C4 (Z_to_bv 64 tr)] ->
    evt psegs POST
      (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (P + i)) x6 x7 x8 x9 (Z_to_bv 64 A) (Z_to_bv 64 P) (Z_to_bv 64 (n - i))
               (Z_to_bv 64 (Z.b2z (0 <? P))) (Z_to_bv 64 (zlength acc + 1 + i))
               (Z_to_bv 64 (zlength acc + i - 4194304)) (Z_to_bv 64 1099511628211) (Z_to_bv 64 (P + i))
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_dsl_ser_bytes + 0x44))) fc None mi (seg_rom psegs)).
  Proof using AL AP AB PP LEN APART ACL.
    induction k as [|k IH]; intros i mi x6 x7 Hk Hi Hc MU WM MIi PBi SC; [lia|].
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PBi) as PBB.
    pose proof (fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    (* beqz a5 *)
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - (* the cap: truncated := 1 ; ret *)
      br_t K0. clear K0.
      zstep. zstep. zstep.
      apply evt_done. unfold POST, ser_loop_post. do 11 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|].
      right. exists i. split; [lia|]. split; [exact CAP|].
      exact SC.
    - br_f K0. clear K0.
      (* bltu p+i, p -> trap *)
      zstep. br_f K1. clear K1.
      (* seqz ; xor ; beqz -> trap *)
      zstep. zstep. rewrite (ptr_guard_xor P (P + i)) by lia.
      zstep. br_f K2. clear K2.
      (* beqz p -> trap *)
      zstep. br_f K3. clear K3.
      (* lbu b ; ld h ; a5+1 ; a2-1 ; t0+1 ; xor ; mul *)
      destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      pose proof (u8ro_read psegs _ P bs i b (wa (P + i)) PBi NB ltac:(lia) eq_refl) as RD.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      fold (acc ++ firstn (Z.to_nat i) bz).
      replace (Z_to_bv 64 (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
        with (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
        by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
            rewrite (firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
            rewrite app_assoc, fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
            rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      (* sd h ; sd count ; a4+1 ; a7+1 ; bnez a2 *)
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec (i + 1) n) as [END|MORE].
      + br_f K4. clear K4. zstep.
        apply evt_done. unfold POST, ser_loop_post. do 11 eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|].
        left. split; [lia|].
        rewrite firstn_all2 in SC by (rewrite LBZ; lia).
        replace (zlength acc + n) with (c + 1 + i) by (subst c; lia). exact SC.
      + br_t K4. clear K4.
        replace (P + i + 1) with (P + (i + 1)) by lia. replace (n - i + -1) with (n - (i + 1)) by lia.
        replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia. replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
        apply (IH (i + 1)); [lia| lia| lia| exact MU| exact WM| exact MIi| exact PBi|].
        replace (c + (i + 1)) with (c + 1 + i) by lia. exact SC.
  Qed.
End Loop.

(** the cells over an abstract cap [K] (never computed: 4194304 in unary is the stepping tactics' trap) *)
Lemma ser_cells_conv : forall (K : nat) (m' : word -> option byte) (A : Z) (s bz : list Z) (n : Z),
  Z.of_nat K = 4194304 -> Z.of_nat (length bz) = n -> 0 < n ->
  ((zlength (firstn K s) + n <= 4194304
    /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (firstn K s ++ bz))); C8 (Z_to_bv 64 (zlength (firstn K s) + n));
                            C4 (Z_to_bv 64 (if zlength s <=? 4194304 then 0 else 1))])
   \/ (exists j, 0 <= j < n /\ zlength (firstn K s) + j = 4194304
       /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (firstn K s ++ firstn (Z.to_nat j) bz))); C8 (Z_to_bv 64 (zlength (firstn K s) + j));
                               C4 (Z_to_bv 64 1)])) ->
  rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (firstn K (s ++ bz)))); C8 (Z_to_bv 64 (zlength (firstn K (s ++ bz))));
                       C4 (Z_to_bv 64 (if zlength (s ++ bz) <=? 4194304 then 0 else 1))].
Proof.
  intros K m' A s bz n EK LEN N0 CASES.
  assert (LACC : zlength (firstn K s) = Z.min 4194304 (zlength s)) by (unfold zlength; rewrite length_firstn; lia).
  destruct CASES as [(ROOMn & SC)|(j & Hj & CAPj & SC)].
  - (* every byte taken: the stream so far is below the cap, its flag 0 *)
    rewrite LACC in ROOMn.
    assert (SL : zlength s + n <= 4194304) by lia.
    rewrite (acc_all K s bz) by (rewrite length_firstn; unfold zlength in SL; lia).
    replace (zlength s <=? 4194304) with true in SC by (symmetry; apply Z.leb_le; lia).
    replace (zlength (s ++ bz) <=? 4194304) with true by (symmetry; apply Z.leb_le; unfold zlength in *; rewrite length_app; lia).
    replace (zlength (firstn K s ++ bz)) with (zlength (firstn K s) + n) by (unfold zlength; rewrite length_app; lia).
    exact SC.
  - (* the cap reached after j bytes *)
    rewrite LACC in CAPj.
    rewrite (acc_cap K s bz (Z.to_nat j)) by (rewrite ?length_firstn; unfold zlength in *; lia).
    replace (zlength (s ++ bz) <=? 4194304) with false by (symmetry; apply Z.leb_gt; unfold zlength in *; rewrite length_app; lia).
    replace (zlength (firstn K s ++ firstn (Z.to_nat j) bz)) with (zlength (firstn K s) + j)
      by (unfold zlength; rewrite length_app, (length_firstn (Z.to_nat j)); lia).
    exact SC.
Qed.

(** the loop's post over acc = the stream's accepted prefix, tr = its flag, is the S cells of [s ++ bytes] *)
Lemma ser_post_conv : forall (x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (s : list Z) (bs : list byte) (n : Z) (m : word -> option byte) (ms' : machine_state),
  Z.of_nat (length bs) = n -> 0 < n ->
  ser_loop_post x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A (firstn (Z.to_nat 4194304) s)
    (if zlength s <=? 4194304 then 0 else 1) (map bv_unsigned bs) n m ms' ->
  ser_bytes_post x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A s bs m ms'.
Proof.
  intros until ms'. intros LEN N0 (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & m' & E & MU & WM & MI & CASES).
  exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, m'.
  split; [exact E|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  unfold scells.
  exact (ser_cells_conv (Z.to_nat 4194304) m' A s (map bv_unsigned bs) n ltac:(lia) ltac:(rewrite length_map; exact LEN) N0 CASES).
Qed.

(** the bv form of the cap counter *)
Lemma cap_ctr_bv : forall c, 0 <= c <= 4194304 ->
  Z_to_bv 64 (Z.land ((Z.b2z (0 <? Z.shiftr c 22) + -1) mod 18446744073709551616) ((c + -4194304) mod 18446744073709551616))
  = Z_to_bv 64 (c - 4194304).
Proof. intros c Hc. rewrite cap_ctr by exact Hc. apply Z_to_bv_mod64'. Qed.

Section Proof.
  Variables (x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (A : Z) (s : list Z) (bs : list byte) (P n : Z) (m : word -> option byte).
  Hypothesis AL : A mod 8 = 0.
  Hypothesis AP : 0 < A.
  Hypothesis AB : A + 24 <= 2^64.
  Hypothesis PB : bytes_at psegs m P bs.
  Hypothesis PP : 0 < P.
  Hypothesis LEN : Z.of_nat (length bs) = n.
  Hypothesis APART : P + n <= A \/ A + 20 <= P.
  Hypothesis MI : mem_inv psegs m.

  Let POST := ser_bytes_post x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A s bs m.

  Lemma dsl_ser_bytes_spec_ : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 : word),
    scells m A s ->
    evt psegs POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) (Z_to_bv 64 P) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_SER_BYTES) fc None m (seg_rom psegs)).
  Proof.
    intros x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 SC. unfold U_DSL_SER_BYTES, scells in *.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (munch_refl [(A, A + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
    set (acc := firstn (Z.to_nat 4194304) s) in *.
    (* beqz n -> ret *)
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    - br_t K0. clear K0.
      zstep.
      apply evt_done. unfold POST, ser_bytes_post. do 11 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      unfold scells. destruct bs; [| cbn [length] in LEN; lia]. rewrite app_nil_r. exact SC.
    - br_f K0. clear K0.
      (* andi ; bnez -> trap *)
      zstep. zstep. rewrite (land7_mod8 A) by lia. br_f K1. clear K1.
      (* ld cnt ; the cap counter ; the prime ; a7 = t0 = p *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (cap_ctr_bv _ ACL).
      pose proof (ser_loop x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A
                    acc (if zlength s <=? 4194304 then 0 else 1) bs P n m AL AP AB PP LEN APART ACL
                    (Z.to_nat n) 0 m x6 x7) as L0.
      rewrite !Z.add_0_r, Z.sub_0_r in L0. change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L0. rewrite app_nil_r in L0.
      eapply evt_mono; [apply L0; [reflexivity| lia| lia| exact MU| exact WM| exact MI| exact PB| exact SC]|].
      intros ms' Hm. apply (ser_post_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc A s bs n m ms' LEN ltac:(lia) Hm).
  Qed.
End Proof.

Lemma dsl_ser_bytes_spec : forall (A P n : Z) (s : list Z) (bs : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> bytes_at psegs m P bs -> 0 < P -> Z.of_nat (length bs) = n ->
  (P + n <= A \/ A + 20 <= P) -> mem_inv psegs m -> scells m A s ->
  evt psegs (ser_bytes_post x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A s bs m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) (Z_to_bv 64 P) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20
             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_SER_BYTES) fc None m (seg_rom psegs)).
Proof. intros. eapply dsl_ser_bytes_spec_; eassumption. Qed.
