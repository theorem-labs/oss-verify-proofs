(*         (Part D,           ): the window copy of the plain serializers (set-15 PLAIN image): after inflateGetDictionary /
   deflateGetDictionary filled dsl.c's ser_win, dsl_serialize folds its first dict_len bytes into S with dsl_ser_bytes INLINED, a
   count-down loop (s1 = bytes left, s2 = the read pointer) that stops at the 4 MiB cap.
                         (edition sr2): RE-WALKED on the             plain image. The r2 copies: K_INF + 0x210 (loop + 0x23c),
   K_DEF + 0x3d0 (loop + 0x3fc); the cap at + 0x440 (li a0,1 ; sw a0,16(s0)) falls into + 0x448 (li a0,0, the epilogue), the
   loop's end jumps to + 0x448. r2 registers: a0 = the FNV prime (computed inline), a1 = c + 1 + i, a2 = c + i - 4 MiB,
   a3 / a4 the byte and the hash; s1 = bytes left, s2 = the read pointer as before. The posts are at + 0x448 and leave
   s1 s2 a0 .. a4 anything; s3 (x19) is a parameter now (the r2 serializer does not keep the prime there). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_fold H_serbytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import P_serraw P_seru32.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** the loop's post over an ABSTRACT accepted prefix [acc] and flag [tr]: at the epilogue + 0x448, s1 / s2 / a0 .. a4 anything *)
Definition pwin_postL (x1 x2 x3 x4 x5 x6 x7 x8 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x9 x10 x11 x12 x13 x14 x18 : word) (m' : mem),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x448))) fc None m' (seg_rom psegs)
    /\ munch [(A, A + 20)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ ((zlength acc + n <= 4194304
         /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ bz))); C8 (Z_to_bv 64 (zlength acc + n)); C4 (Z_to_bv 64 tr)])
        \/ (exists j, 0 <= j < n /\ zlength acc + j = 4194304
            /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat j) bz))); C8 (Z_to_bv 64 (zlength acc + j));
                                    C4 (Z_to_bv 64 1)])).

(** ... and over the stream: S extended by the bytes *)
Definition pwin_post (x1 x2 x3 x4 x5 x6 x7 x8 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (s out : list Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x9 x10 x11 x12 x13 x14 x18 : word) (m' : mem),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x448))) fc None m' (seg_rom psegs)
    /\ munch [(A, A + 20)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ pscells m' A (s ++ out).

Lemma pwin_conv : forall (x1 x2 x3 x4 x5 x6 x7 x8 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (s bz : list Z) (m : mem) (ms' : machine_state),
  0 < zlength bz ->
  pwin_postL x1 x2 x3 x4 x5 x6 x7 x8 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A
    (firstn (Z.to_nat 4194304) s) (if zlength s <=? 4194304 then 0 else 1) bz (zlength bz) m ms' ->
  pwin_post x1 x2 x3 x4 x5 x6 x7 x8 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A s bz m ms'.
Proof.
  intros until ms'. intros N0 (y9 & y10 & y11 & y12 & y13 & y14 & y18 & m' & E & MU' & WM' & MI' & CASES).
  exists y9, y10, y11, y12, y13, y14, y18, m'. split; [exact E|].
  split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|].
  unfold pscells. eapply (p_cells_conv (Z.to_nat 4194304) m' A s bz (zlength bz));
    [rewrite Z2Nat.id by lia; reflexivity| reflexivity| exact N0| exact CASES].
Qed.

(* ===================================================================== *)
(** ** the K_INF copy: + 0x210, the loop at + 0x23c                       *)
(* ===================================================================== *)
Section PWinI.
  Variables (x1 x2 x3 x4 x5 x6 x7 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (A W n : Z) (acc : list Z) (tr : Z) (bs : list byte) (m : mem) (lo : Z).
  Hypothesis AP : 0 < A.
  Hypothesis AB : A + 24 <= 2^64.
  Hypothesis WP : 0 < W.
  Hypothesis LEN : Z.of_nat (length bs) = n.
  Hypothesis NB : n <= 32768.
  Hypothesis WLO : W + n <= lo.
  Hypothesis ALO : lo <= A.
  Hypothesis ACL : 0 <= zlength acc <= 4194304.

  Let POST := pwin_postL x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27
                x28 x29 x30 x31 F fc A acc tr (map bv_unsigned bs) n m.

  (** the loop at + 0x23c: s1 = n - i, a0 = the FNV prime, a1 = c + 1 + i, a2 = c + i - 4 MiB, s2 = W + i *)
  Lemma pwin_loopI : forall (k : nat) (i : Z) (mi : mem) (x13 x14 : word),
    Z.to_nat (n - i) = k -> 0 <= i < n -> zlength acc + i <= 4194304 ->
    munch [(A, A + 20)] m mi -> wmono psegs m mi -> mem_inv psegs mi -> bytes_at psegs mi W bs ->
    rw_cells psegs mi A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                         C8 (Z_to_bv 64 (zlength acc + i)); C4 (Z_to_bv 64 tr)] ->
    evt psegs POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (n - i)) (Z_to_bv 64 1099511628211)
               (Z_to_bv 64 (zlength acc + 1 + i)) (Z_to_bv 64 (zlength acc + i - 4194304)) x13 x14 x15 x16 x17
               (Z_to_bv 64 (W + i)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x23c))) fc None mi (seg_rom psegs)).
  Proof using AP AB WP LEN NB WLO ALO ACL.
    induction k as [|k IH]; intros i mi x13 x14 Hk Hi Hc MU WM MIi PBi SC; [lia|].
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PBi) as PBB.
    pose proof (H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    (* beqz a2 *)
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - (* the cap: + 0x440: li a0,1 ; sw a0,16(s0) ; into the epilogue + 0x448 *)
      br_t K0. clear K0.
      zstep. zstep.
      apply evt_done. unfold POST, pwin_postL. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|].
      right. exists i. split; [lia|]. split; [exact CAP| exact SC].
    - br_f_by K0 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia). clear K0.
      destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NBb & ZB).
      pose proof (u8ro_read psegs _ W bs i b (wa (W + i)) PBi NBb ltac:(lia) eq_refl) as RD.
      (* lbu a3,0(s2) ; ld a4,0(s0) ; s1-1 ; s2+1 ; xor ; mul *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      fold (acc ++ firstn (Z.to_nat i) bz).
      replace (Z_to_bv 64 (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
        with (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
        by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
            rewrite (H_fold.firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NBb; reflexivity);
            rewrite app_assoc, H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
            rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      (* sd h ; sd count ; a1+1 ; a2+1 ; bnez s1 *)
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec (i + 1) n) as [END|MORE].
      + (* all taken: j the epilogue *)
        br_f_by K1 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia).
        clear K1.
        zstep.
        apply evt_done. unfold POST, pwin_postL. do 8 eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|].
        left. split; [lia|].
        rewrite firstn_all2 in SC by (rewrite LBZ; lia).
        replace (zlength acc + n) with (c + 1 + i) by (subst c; lia). exact SC.
      + br_t_by K1 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia).
        clear K1.
        replace (W + i + 1) with (W + (i + 1)) by lia. replace (n - i + -1) with (n - (i + 1)) by lia.
        replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia. replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
        apply (IH (i + 1)); [lia| lia| lia| exact MU| exact WM| exact MIi| exact PBi|].
        replace (c + (i + 1)) with (c + 1 + i) by lia. exact SC.
  Qed.

  Lemma pwin_loopI0 : forall (x13 x14 : word),
    0 < n -> mem_inv psegs m -> bytes_at psegs m W bs ->
    rw_cells psegs m A [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 tr)] ->
    evt psegs POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 n) (Z_to_bv 64 1099511628211) (Z_to_bv 64 (zlength acc + 1))
               (Z_to_bv 64 (zlength acc - 4194304)) x13 x14 x15 x16 x17
               (Z_to_bv 64 W) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x23c))) fc None m (seg_rom psegs)).
  Proof using AP AB WP LEN NB WLO ALO ACL.
    intros x13 x14 N0 MI PB SC.
    pose proof (pwin_loopI (Z.to_nat n) 0 m x13 x14) as L.
    rewrite !Z.add_0_r, Z.sub_0_r in L. change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L. rewrite app_nil_r in L.
    apply L; [reflexivity| lia| lia| apply munch_refl| apply wmono_refl| exact MI| exact PB| exact SC].
  Qed.
End PWinI.

(** the K_INF window from + 0x210 (s1 = dict_len > 0, s2 = ser_win): the counter set-up, then the loop *)
Lemma pwin_I : forall (A W : Z) (s : list Z) (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
    (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> lo <= A -> 0 < W -> W + Z.of_nat (length bs) <= lo -> 0 < Z.of_nat (length bs) <= 32768 ->
  mem_inv psegs m -> pscells m A s -> bytes_at psegs m W bs ->
  evt psegs (pwin_post x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27
               x28 x29 x30 x31 F fc A s (map bv_unsigned bs) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (Z.of_nat (length bs))) x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 W) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x210))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros A8 A0 AB ALO W0 WLO NR MI SC PB.
  unfold pscells in SC.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL.
  (* li a0,1 ; ld a2,8(s0) ; lui a3,-4M ; slli a0,40 ; addi a0,435 ; addi a1,a2,1 ; add a3,a2,a3 ; srli a2,22 ; snez ; addi -1 ; and *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  first [rewrite (p32_counter0 (zlength acc) ACL)| rewrite (p32_counter (zlength acc) ACL)].
  eapply evt_mono.
  { eapply (pwin_loopI0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc A W (Z.of_nat (length bs)) acc
              (if zlength s <=? 4194304 then 0 else 1) bs m lo); first [ exact MI| exact PB| exact SC| exact ACL| reflexivity| lia ]. }
  intros ms' PO. rewrite EACC in PO. eapply pwin_conv; [unfold zlength; rewrite length_map; lia|].
  replace (zlength (map bv_unsigned bs)) with (Z.of_nat (length bs)) by (unfold zlength; rewrite length_map; reflexivity). exact PO.
Qed.

(* ===================================================================== *)
(** ** the K_DEF copy: + 0x3d0, the loop at + 0x3fc                       *)
(* ===================================================================== *)
Section PWinD.
  Variables (x1 x2 x3 x4 x5 x6 x7 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (A W n : Z) (acc : list Z) (tr : Z) (bs : list byte) (m : mem) (lo : Z).
  Hypothesis AP : 0 < A.
  Hypothesis AB : A + 24 <= 2^64.
  Hypothesis WP : 0 < W.
  Hypothesis LEN : Z.of_nat (length bs) = n.
  Hypothesis NB : n <= 32768.
  Hypothesis WLO : W + n <= lo.
  Hypothesis ALO : lo <= A.
  Hypothesis ACL : 0 <= zlength acc <= 4194304.

  Let POST := pwin_postL x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27
                x28 x29 x30 x31 F fc A acc tr (map bv_unsigned bs) n m.

  (** the loop at + 0x3fc: as the K_INF copy *)
  Lemma pwin_loopD : forall (k : nat) (i : Z) (mi : mem) (x13 x14 : word),
    Z.to_nat (n - i) = k -> 0 <= i < n -> zlength acc + i <= 4194304 ->
    munch [(A, A + 20)] m mi -> wmono psegs m mi -> mem_inv psegs mi -> bytes_at psegs mi W bs ->
    rw_cells psegs mi A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                         C8 (Z_to_bv 64 (zlength acc + i)); C4 (Z_to_bv 64 tr)] ->
    evt psegs POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (n - i)) (Z_to_bv 64 1099511628211)
               (Z_to_bv 64 (zlength acc + 1 + i)) (Z_to_bv 64 (zlength acc + i - 4194304)) x13 x14 x15 x16 x17
               (Z_to_bv 64 (W + i)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x3fc))) fc None mi (seg_rom psegs)).
  Proof using AP AB WP LEN NB WLO ALO ACL.
    induction k as [|k IH]; intros i mi x13 x14 Hk Hi Hc MU WM MIi PBi SC; [lia|].
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PBi) as PBB.
    pose proof (H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - br_t K0. clear K0.
      zstep. zstep.
      apply evt_done. unfold POST, pwin_postL. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|].
      right. exists i. split; [lia|]. split; [exact CAP| exact SC].
    - br_f_by K0 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia). clear K0.
      destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NBb & ZB).
      pose proof (u8ro_read psegs _ W bs i b (wa (W + i)) PBi NBb ltac:(lia) eq_refl) as RD.
      zstep. zstep. zstep. zstep. zstep. zstep.
      fold (acc ++ firstn (Z.to_nat i) bz).
      replace (Z_to_bv 64 (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
        with (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
        by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
            rewrite (H_fold.firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NBb; reflexivity);
            rewrite app_assoc, H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
            rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec (i + 1) n) as [END|MORE].
      + br_f_by K1 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia).
        clear K1.
        zstep.
        apply evt_done. unfold POST, pwin_postL. do 8 eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|].
        left. split; [lia|].
        rewrite firstn_all2 in SC by (rewrite LBZ; lia).
        replace (zlength acc + n) with (c + 1 + i) by (subst c; lia). exact SC.
      + br_t_by K1 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia).
        clear K1.
        replace (W + i + 1) with (W + (i + 1)) by lia. replace (n - i + -1) with (n - (i + 1)) by lia.
        replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia. replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
        apply (IH (i + 1)); [lia| lia| lia| exact MU| exact WM| exact MIi| exact PBi|].
        replace (c + (i + 1)) with (c + 1 + i) by lia. exact SC.
  Qed.

  Lemma pwin_loopD0 : forall (x13 x14 : word),
    0 < n -> mem_inv psegs m -> bytes_at psegs m W bs ->
    rw_cells psegs m A [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 tr)] ->
    evt psegs POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 n) (Z_to_bv 64 1099511628211) (Z_to_bv 64 (zlength acc + 1))
               (Z_to_bv 64 (zlength acc - 4194304)) x13 x14 x15 x16 x17
               (Z_to_bv 64 W) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x3fc))) fc None m (seg_rom psegs)).
  Proof using AP AB WP LEN NB WLO ALO ACL.
    intros x13 x14 N0 MI PB SC.
    pose proof (pwin_loopD (Z.to_nat n) 0 m x13 x14) as L.
    rewrite !Z.add_0_r, Z.sub_0_r in L. change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L. rewrite app_nil_r in L.
    apply L; [reflexivity| lia| lia| apply munch_refl| apply wmono_refl| exact MI| exact PB| exact SC].
  Qed.
End PWinD.

(** the K_DEF window from + 0x3d0 (s1 = dict_len > 0, s2 = ser_win): the counter set-up, then the loop *)
Lemma pwin_D : forall (A W : Z) (s : list Z) (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
    (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> lo <= A -> 0 < W -> W + Z.of_nat (length bs) <= lo -> 0 < Z.of_nat (length bs) <= 32768 ->
  mem_inv psegs m -> pscells m A s -> bytes_at psegs m W bs ->
  evt psegs (pwin_post x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27
               x28 x29 x30 x31 F fc A s (map bv_unsigned bs) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (Z.of_nat (length bs))) x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 W) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x3d0))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros A8 A0 AB ALO W0 WLO NR MI SC PB.
  unfold pscells in SC.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  first [rewrite (p32_counter0 (zlength acc) ACL)| rewrite (p32_counter (zlength acc) ACL)].
  eapply evt_mono.
  { eapply (pwin_loopD0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc A W (Z.of_nat (length bs)) acc
              (if zlength s <=? 4194304 then 0 else 1) bs m lo); first [ exact MI| exact PB| exact SC| exact ACL| reflexivity| lia ]. }
  intros ms' PO. rewrite EACC in PO. eapply pwin_conv; [unfold zlength; rewrite length_map; lia|].
  replace (zlength (map bv_unsigned bs)) with (Z.of_nat (length bs)) by (unfold zlength; rewrite length_map; reflexivity). exact PO.
Qed.
