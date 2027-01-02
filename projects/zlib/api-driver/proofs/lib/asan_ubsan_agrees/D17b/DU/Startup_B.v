(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes ITree Nodes Decode SysStep RegsEquiv InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_memset F_memcpy Startup_A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Import ITree.Exc.
(* build-time tuning (perf10, asboot10): cheaper store / call bookkeeping (Lib/StoreFast), local to this file *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Notation rsegs := DUImg.psegs.
(* ================================================================= *)
(** ** Z-level wrappers of the reference memset / memcpy specs *)
(* ================================================================= *)

Definition rmemsetZ_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (A n c : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 A) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(A, A + n)]%Z m m' /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ rw_cells rsegs m' A [CB (Z.to_nat n) (repeat (Z_to_bv 8 c) (Z.to_nat n))].

Lemma rmemset_specZ : forall (A n c : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  rw_cells rsegs m A [CB (Z.to_nat n) junk] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 c -> a2 = Z_to_bv 64 n ->
  (0 <= c < 256)%Z -> (0 <= n < 2^64)%Z -> (A < 2^64)%Z ->
  evt rsegs (rmemsetZ_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc A n c m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_memset) fc None m (seg_rom rsegs)).
Proof.
  intros until junk. intros DST MI -> -> -> Hc Hn Hl.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  assert (EA : bv_unsigned (Z_to_bv 64 A) = A) by (apply unsigned_lit; lia).
  assert (En : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  assert (Ec : (bv_unsigned (Z_to_bv 64 c) mod 256 = c)%Z) by (rewrite unsigned_lit by lia; apply Z.mod_small; lia).
  eapply evt_mono. { eapply memset_spec; [|exact MI]. rewrite EA, En. exact DST. }
  intros ms' PO. unfold memset_post in PO. rewrite EA, En, Ec in PO. exact PO.
Qed.

Definition rmemcpyZ_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (A S n : Z) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 A) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(A, A + n)]%Z m m' /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ rw_cells rsegs m' A [CB (Z.to_nat n) src]
    /\ bytes_at rsegs m' S src.

Lemma rmemcpy_specZ : forall (A S n : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (src junk : list byte),
  bytes_at rsegs m S src ->
  length src = Z.to_nat n ->
  rw_cells rsegs m A [CB (Z.to_nat n) junk] ->
  (S + n <= A \/ A + n <= S)%Z ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 n ->
  (0 <= n < 2^64)%Z -> (A < 2^64)%Z -> (S < 2^64)%Z ->
  evt rsegs (rmemcpyZ_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc A S n src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_memcpy) fc None m (seg_rom rsegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI -> -> -> Hn HA HS.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B2.
  assert (EA : bv_unsigned (Z_to_bv 64 A) = A) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
  assert (En : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  eapply evt_mono. { eapply memcpy_spec; [| | | | exact MI]; rewrite ?EA, ?ES, ?En; [exact SRC | exact LEN | exact DST | lia]. }
  intros ms' PO. unfold memcpy_post in PO. rewrite EA, ES, En in PO. exact PO.
Qed.

(* ================================================================= *)
(** ** __init_ssp (       ) *)
(* ================================================================= *)
(*                                                                                                           
                                                                                                                   *)
Notation RGOT_SSP := AddrU.a___init_ssp_1%Z (only parsing).
Notation RGUARD := AddrU.d___stack_chk_guard%Z (only parsing).


(* [comment removed for export] *)
Section LeRoundtrip.
Local Open Scope Z_scope.
Lemma testbit_small_high : forall a k, 0 <= a < 2 ^ 8 -> 8 <= k -> Z.testbit a k = false.
Proof.
  intros a k Ha Hk. destruct (Z.eq_dec a 0) as [->|Hnz]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|]. apply (Z.lt_le_trans _ 8); [| lia]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma lor_byte_testbit : forall a r k, 0 <= a < 2 ^ 8 -> 0 <= r -> 0 <= k ->
  Z.testbit (Z.lor a (Z.shiftl r 8)) k = if k <? 8 then Z.testbit a k else Z.testbit r (k - 8).
Proof.
  intros a r k Ha Hr Hk. rewrite Z.lor_spec, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec0 k 8).
  - rewrite (Z.testbit_neg_r r (k - 8)) by lia. apply orb_false_r.
  - rewrite (testbit_small_high a k) by lia. reflexivity.
Qed.

Lemma lor_byte_low : forall (b : byte) r, 0 <= r -> Z_to_bv 8 (Z.lor (bv_unsigned b) (Z.shiftl r 8)) = b.
Proof.
  intros b r Hr. pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb.
  apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2 ^ 8).
  apply Z.bits_inj'. intros k Hk.
  destruct (Z.ltb_spec0 k 8).
  - rewrite Z.mod_pow2_bits_low by lia. rewrite lor_byte_testbit by lia.
    replace (k <? 8) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite (testbit_small_high (bv_unsigned b) k) by lia. reflexivity.
Qed.

Lemma lor_byte_high : forall a r, 0 <= a < 2 ^ 8 -> 0 <= r -> Z.shiftr (Z.lor a (Z.shiftl r 8)) 8 = r.
Proof.
  intros a r Ha Hr. apply Z.bits_inj'. intros k Hk.
  rewrite Z.shiftr_spec by lia. rewrite lor_byte_testbit by lia.
  replace (k + 8 <? 8) with false by (symmetry; apply Z.ltb_ge; lia). f_equal. lia.
Qed.

Lemma bytes_le_to_Z_nonneg : forall bs : list byte, 0 <= bytes_le_to_Z bs.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z]; [lia|].
  apply Z.lor_nonneg. split; [apply bv_unsigned_in_range|]. apply Z.shiftl_nonneg. exact IH.
Qed.

Lemma Z_to_le_bytes_bytes_le_to_Z : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bytes_le_to_Z_nonneg bs) as Hr. pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb.
  rewrite lor_byte_low by exact Hr. rewrite lor_byte_high by lia. rewrite IH. reflexivity.
Qed.

Lemma bytes_le_to_Z_bound : forall bs : list byte, bytes_le_to_Z bs < 2 ^ (8 * Z.of_nat (length bs)).
Proof.
  intros bs.
  pose proof (bytes_le_to_Z_to_le_bytes (length bs) (bytes_le_to_Z bs) (bytes_le_to_Z_nonneg bs)) as E.
  rewrite Z_to_le_bytes_bytes_le_to_Z in E. rewrite E at 1.
  apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma le8_le_bytes_to_word : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs L. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (bytes_le_to_Z_bound bs) as B. rewrite L in B. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. rewrite Z.mod_small by (cbn in B |- *; lia).
  rewrite <- L. apply Z_to_le_bytes_bytes_le_to_Z.
Qed.
End LeRoundtrip.

(** the canary word: the 8 draw bytes with byte 1 zeroed ([((char * )&__stack_chk_guard)[1] = 0]) *)
Definition canary_bytes (cr : word) : list byte := firstn 1 (le8 cr) ++ [Z_to_bv 8 0] ++ skipn 2 (le8 cr).
Definition canary_of (cr : word) : word := le_bytes_to_word (canary_bytes cr).
Lemma canary_bytes_length : forall cr, length (canary_bytes cr) = 8%nat.
Proof. intros cr. unfold canary_bytes. rewrite !length_app, length_firstn, length_skipn, length_le8. reflexivity. Qed.
Lemma canary_recast_bytes : forall cr,
  cells_bytes [C8 (canary_of cr)] = cells_bytes [CB 1 (firstn 1 (le8 cr)); C1 (Z_to_bv 8 0); CB 6 (skipn 2 (le8 cr))].
Proof.
  intros cr. cbn [cells_bytes cbytes app]. unfold canary_of. rewrite le8_le_bytes_to_word by apply canary_bytes_length.
  unfold canary_bytes. rewrite !app_nil_r, <- ?app_assoc. reflexivity.
Qed.

Definition rinit_ssp_post (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo R : Z) (cr : word) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp (Z_to_bv 64 RTP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (RGUARD, AddrU.d___sysinfo); ((addr! (AddrU.d_builtin_tls + 0xb8)), (addr! (AddrU.d_builtin_tls + 0xc0)))]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' RGUARD [C8 (canary_of cr)]
    /\ rw_cells rsegs m' RGOT_SSP [C8 (Z_to_bv 64 RGUARD)]
    /\ rw_cells rsegs m' RTD (rtd_cells x0 x1 x2 x3 x4 x5 x6 x7 x8 (canary_of cr) x10 x11)
    /\ bytes_at rsegs m' R (le8 cr).

Lemma rinit_ssp_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo R : Z) (cr : word) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 : word) (junk : list byte),
  stk rsegs m lo (bv_unsigned sp) ->
  bytes_at rsegs m R (le8 cr) ->
  rw_cells rsegs m RGUARD [CB 8 junk] ->
  rw_cells rsegs m RGOT_SSP [C8 (Z_to_bv 64 RGUARD)] ->
  rw_cells rsegs m RTD (td_cells x0 x1 x2 x3 x4 x5 x6 x7 x8 x10 x11) ->
  mem_inv rsegs m ->
  tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 R ->
  (lo <= bv_unsigned sp - 16)%Z -> (AddrU.img_hi <= lo)%Z -> (bv_unsigned sp <= R)%Z ->
  evt rsegs (rinit_ssp_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo R cr x0 x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f___init_ssp) fc None m (seg_rom rsegs)).
Proof.
  intros until junk. intros ST RND GU GG TDC MI -> -> LO LOLO SPR.
  unfold td_cells in TDC.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (RGUARD, AddrU.d___sysinfo); ((addr! (AddrU.d_builtin_tls + 0xb8)), (addr! (AddrU.d_builtin_tls + 0xc0)))]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (bytes_at_bound _ _ _ _ RND) as RB. rewrite length_le8 in RB.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. if_cases K; zify_cond K; [exfalso; lia|]. clear K.
  do 4 lstep.
  lstep. call (rmemcpy_specZ RGUARD R 8); [exact RND | rewrite length_le8; reflexivity | exact GU | lia | exact MI | reflexivity | reflexivity | reflexivity | lia | lia | lia |].
  rename PC into GU. clear RND. rename POST into RND. change (Z.to_nat 8) with 8%nat in GU. try rename MI0 into MI.
  lstep. lstep. lstep. lstep.
  (* guard byte 1 := 0; reload the guard word *)
  apply (rw_cells_recast rsegs _ _ _ [C8 (canary_of cr)]) in GU;
    [| cbn; repeat split; exact I | apply canary_recast_bytes | reflexivity].
  lstep. lstep. lstep.
  do 2 lstep. release_frame FR ST (bv_unsigned sp). lstep.
  unfold rinit_ssp_post, rtd_cells. sys_finish.
Qed.

(* ================================================================= *)
(** ** __init_libc (       ) *)
(* ================================================================= *)


(** the 20 auxv words of the 2026-09 entry stack for our images (10 program headers of 56 bytes at        ;
    AT_HWCAP 4th; AT_PAGESZ 4096; AT_UID = AT_EUID = [uid]; AT_SECURE 0; AT_RANDOM; AT_NULL) = [InitMem.auxv_words pph ..] *)
Definition pauxv (la : LaunchAuxv) (hw ent uid gid rnd efn : word) : list word :=
  [Z_to_bv 64 33; la_sysinfo_ehdr la;
   Z_to_bv 64 40; cw_l1i_size (la_cache la); Z_to_bv 64 41; cw_l1i_geom (la_cache la);
   Z_to_bv 64 42; cw_l1d_size (la_cache la); Z_to_bv 64 43; cw_l1d_geom (la_cache la);
   Z_to_bv 64 44; cw_l2_size (la_cache la); Z_to_bv 64 45; cw_l2_geom (la_cache la);
   Z_to_bv 64 46; cw_l3_size (la_cache la); Z_to_bv 64 47; cw_l3_geom (la_cache la);
   Z_to_bv 64 51; la_minsigstksz la;
   Z_to_bv 64 16; hw; Z_to_bv 64 6; Z_to_bv 64 4096; Z_to_bv 64 17; Z_to_bv 64 100;
   Z_to_bv 64 3; Z_to_bv 64 AddrU.phdr_addr; Z_to_bv 64 4; Z_to_bv 64 56; Z_to_bv 64 5; Z_to_bv 64 10;  (*              phdr_addr = the literal it replaces (same term) *)
   Z_to_bv 64 7; z64; Z_to_bv 64 8; z64; Z_to_bv 64 9; ent;
   Z_to_bv 64 11; uid; Z_to_bv 64 12; uid; Z_to_bv 64 13; gid; Z_to_bv 64 14; gid;
   Z_to_bv 64 23; z64; Z_to_bv 64 25; rnd; Z_to_bv 64 31; efn]
  ++ (if la_rseq la then [Z_to_bv 64 27; Z_to_bv 64 28; Z_to_bv 64 28; Z_to_bv 64 32] else [])
  ++ [z64; z64].

Lemma pauxv_length : forall la hw ent uid gid rnd efn,
  length (pauxv la hw ent uid gid rnd efn) = (2 * auxv_count (la_rseq la))%nat.
Proof. intros. unfold pauxv. destruct (la_rseq la); reflexivity. Qed.

Lemma pauxv_auxv_words : forall la ent sp top argv envp execfn uid gid hw,
  auxv_words la DUImg.p_phdrs ent sp top argv envp execfn uid gid hw
  = pauxv la hw ent uid gid (Z_to_bv 64 (rnd_addr (la_rseq la) sp argv envp)) (Z_to_bv 64 (xfn_base top argv envp execfn)).
Proof. intros. unfold auxv_words, auxv_entries, pauxv. destruct (la_rseq la); reflexivity. Qed.

Notation RENVIRON := AddrU.d_environ%Z (only parsing).
Notation RPROGNAME := AddrU.d_program_invocation_short_name%Z (only parsing).   (* __progname @       , __progname_full @        *)
Notation RHWCAP := AddrU.d___hwcap%Z (only parsing).
Notation RGOT3 := AddrU.a___init_libc_1%Z (only parsing).       (* GOT: &__environ, &__progname_full, &__progname *)

(*                                                             *)
Lemma renvp_count_loop : forall (ws : list word) (Q : machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (A : Z) (rest : list byte),
  Forall (fun w : word => bv_unsigned w <> 0%Z) ws ->
  bytes_at rsegs m A (u64s ws ++ le8 z64 ++ rest) ->
  evt rsegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (A + 8 * (Z.of_nat (length ws) + 1))) z64 a1 a2 a3 a4 a5
                    a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x44))) fc None m (seg_rom rsegs)) ->
  evt rsegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5
                    a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x38))) fc None m (seg_rom rsegs)).
Proof.
  induction ws as [|w ws IH]; intros until rest; intros NZ B HQ.
  - cbn [u64s app] in B.
    pose proof (bytes_at_bound _ _ _ _ B) as BB. rewrite app_length, length_le8 in BB.
    pose proof (rd_u64 rsegs m A z64 rest (Z_to_bv 64 A) B eq_refl) as RD.
    zstep. clear RD. zstep. zstep.
    cbn [length Z.of_nat] in HQ. exact_evt HQ.
  - cbn [u64s app] in B. rewrite <- app_assoc in B.
    pose proof (bytes_at_bound _ _ _ _ B) as BB. rewrite !app_length, !length_le8 in BB.
    apply Forall_cons_iff in NZ. destruct NZ as [NZw NZ].
    pose proof (rd_u64 rsegs m A w _ (Z_to_bv 64 A) B eq_refl) as RD.
    zstep. clear RD. zstep. zstep. if_true.
    apply bytes_at_app in B. destruct B as [_ B]. rewrite length_le8 in B.
    eapply (IH Q); [exact NZ | exact B |].
    cbn [length] in HQ. exact_evt HQ.
Qed.





Section RInitLibc.
  Variables (ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (E : Z) (eps : list word) (R : Z) (P : Z) (s : list byte)
            (pn0 pnf0 hw0 env0 uid hw cr : word) (gjunk : list byte)
            (la : LaunchAuxv) (ent gid efn : word).
  Notation W := [(bv_unsigned sp - 448, bv_unsigned sp); (RENVIRON, AddrU.d___thread_list_lock); (AddrU.d_main_tls, AddrU.d_exit__exit_lock);
                 (RGUARD, AddrU.d___sysinfo); (RPROGNAME, AddrU.d___libc); (RLIBC, AddrU.d___malloc_lock)]%Z.
  Notation AUXV := (E + 8 * (Z.of_nat (length eps) + 1))%Z.

  Definition rinit_libc_post : Z -> machine_state -> Prop :=
    fun t ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' pg m',
    ms' = MS (mkR ra sp gp (Z_to_bv 64 RTP) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch W m m' /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' RTD (rtd_cells (Z_to_bv 64 RTD) (Z_to_bv 64 RTD) (Z_to_bv 64 RTD) z64 (Z_to_bv 64 t) z64 (Z_to_bv 64 2)
                                (Z_to_bv 64 (addr! (AddrU.d_builtin_tls + 0x78))) (Z_to_bv 64 (addr! (AddrU.d___libc + 0x38))) (canary_of cr) (Z_to_bv 64 (addr! (AddrU.d_builtin_tls + 0xd8))) z64)
    /\ rw_cells rsegs m' RLIBC (libc_cells (Z_to_bv 8 1) (Z_to_bv 64 AUXV) (Z_to_bv 64 224) (Z_to_bv 64 8) (Z_to_bv 64 4096))
    /\ rw_cells rsegs m' RTLL [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 8); C8 z64]
    /\ rw_cells rsegs m' RSYSINFO [C8 z64]
    /\ rw_cells rsegs m' RPROGNAME [C8 pg; C8 (Z_to_bv 64 P)]
    /\ rw_cells rsegs m' RHWCAP [C8 hw]
    /\ rw_cells rsegs m' RENVIRON [C8 (Z_to_bv 64 E)]
    /\ rw_cells rsegs m' RDEFSTACK [C4 (Z_to_bv 64 0x20000)]
    /\ rw_cells rsegs m' RGUARD [C8 (canary_of cr)]
    /\ rw_cells rsegs m' RGOT3 [C8 (Z_to_bv 64 RENVIRON); C8 (Z_to_bv 64 AddrU.d_program_invocation_name); C8 (Z_to_bv 64 RPROGNAME)]
    /\ rw_cells rsegs m' RGOT_SSP [C8 (Z_to_bv 64 RGUARD)]
    /\ rw_cells rsegs m' RGOT_DYNAMIC [C8 z64]
    /\ bytes_at rsegs m' E (u64s eps ++ le8 z64 ++ u64s (pauxv la hw ent uid gid (Z_to_bv 64 R) efn))
    /\ bytes_at rsegs m' P (s ++ [Z_to_bv 8 0])
    /\ bytes_at rsegs m' R (le8 cr)
    /\ (0 < t < 4194304)%Z.

  Hypothesis EPS : Forall (fun w : word => bv_unsigned w <> 0%Z) eps.
  Hypothesis NONUL : Forall (fun b : byte => bv_unsigned b <> 0%Z) s.
  Hypothesis LO : (lo <= bv_unsigned sp - 448)%Z.
  Hypothesis LOLO : (AddrU.img_hi <= lo)%Z.
  Hypothesis SPE : (bv_unsigned sp <= E)%Z.
  Hypothesis SPP : (bv_unsigned sp <= P)%Z.
  Hypothesis SPR : (bv_unsigned sp <= R)%Z.

  (** *** the '/' scan over progname: head        , exit         *)
  (*                                                                                               *)
  Definition rpn_post (x5 x6 x7 x9 x11 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m0 : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists pg m',
    ms' = MS (mkR (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x2c))) (Z_to_bv 64 (bv_unsigned sp + -384)) gp x11 (*tp*) x5 x6 x7
                  (Z_to_bv 64 P) x9 (Z_to_bv 64 RPROGNAME) (Z_to_bv 64 (P + Z.of_nat (length s) + 1)) (Z_to_bv 64 47) z64 x14 x15 x16 x17
                  (Z_to_bv 64 RLIBC) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
             F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x108))) fc None m' (seg_rom rsegs)
    /\ munch [(RPROGNAME, AddrU.d_program_invocation_name)]%Z m0 m' /\ wmono rsegs m0 m' /\ mem_inv rsegs m'
    /\ rw_cells rsegs m' RPROGNAME [C8 pg; C8 (Z_to_bv 64 P)].

  Lemma rpn_loop : forall (k : nat) (j : Z) (m0 mm : word -> option byte) x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x28 x29 x30 x31 pg,
    (Z.of_nat k = Z.of_nat (length s) + 1 - j)%Z -> (1 <= j)%Z ->
    munch [(RPROGNAME, AddrU.d_program_invocation_name)]%Z m0 mm -> wmono rsegs m0 mm -> mem_inv rsegs mm ->
    bytes_at rsegs mm P (s ++ [Z_to_bv 8 0]) ->
    rw_cells rsegs mm RPROGNAME [C8 pg; C8 (Z_to_bv 64 P)] ->
    evt rsegs (rpn_post x5 x6 x7 x9 x11 x14 x15 x16 x17 x28 x29 x30 x31 m0)
      (MS (mkR (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x2c))) (Z_to_bv 64 (bv_unsigned sp + -384)) gp x11 x5 x6 x7
               (Z_to_bv 64 P) x9 (Z_to_bv 64 RPROGNAME) (Z_to_bv 64 (P + j)) (Z_to_bv 64 47) x13 x14 x15 x16 x17
               (Z_to_bv 64 RLIBC) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0xfc))) fc None mm (seg_rom rsegs)).
  Proof.
    induction k as [|k IH]; intros j m0 mm x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x28 x29 x30 x31 pg Hk Hj MU WM MI STR G2.
    - pose proof (bytes_at_bound _ _ _ _ STR) as BB. rewrite app_length in BB. cbn [length] in BB.
      assert (Hn : nth_error (s ++ [Z_to_bv 8 0]) (Z.to_nat (j - 1)) = Some (Z_to_bv 8 0)).
      { rewrite nth_error_app2 by lia. replace (Z.to_nat (j - 1) - length s)%nat with 0%nat by lia. reflexivity. }
      pose proof (u8ro_read rsegs mm P _ (j - 1) _ (Z_to_bv 64 (P + j + -1)) STR Hn ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
      zstep. clear RD. zstep. if_false. zstep. if_false.
      replace (Z_to_bv 64 (P + j)) with (Z_to_bv 64 (P + Z.of_nat (length s) + 1)) by (f_equal; lia).
      unfold rpn_post. finish2. all: eassumption.
    - pose proof (bytes_at_bound _ _ _ _ STR) as BB. rewrite app_length in BB. cbn [length] in BB.
      destruct (nth_error s (Z.to_nat (j - 1))) as [b|] eqn:Hb; [| apply nth_error_None in Hb; lia].
      assert (Hn : nth_error (s ++ [Z_to_bv 8 0]) (Z.to_nat (j - 1)) = Some b) by (rewrite nth_error_app1 by lia; exact Hb).
      pose proof (proj1 (Forall_forall _ _) NONUL b (nth_error_In _ _ Hb)) as NZb. cbn in NZb.
      pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. cbn in Rb.
      pose proof (u8ro_read rsegs mm P _ (j - 1) _ (Z_to_bv 64 (P + j + -1)) STR Hn ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
      zstep. clear RD. zstep. if_cases K.
      + (* '/' : __progname := a1 *) lstep. zstep.
        replace (P + j + 1)%Z with (P + (j + 1))%Z by lia.
        eapply (IH (j + 1)%Z); try eassumption; lia.
      + zstep. if_cases K0; zify_cond K0; [| exfalso; lia]. zstep.
        replace (P + j + 1)%Z with (P + (j + 1))%Z by lia.
        eapply (IH (j + 1)%Z); try eassumption; lia.
  Qed.

  (** one iteration of the auxv scan at         with the key already loaded in a1 and s1 past the pair:
      bltu (not taken); ld val,-8(s1); slli; add; (normalise); sd;        ; ld next key; addi s1,16; beqz *)
  Ltac rscan_it AUXB vi ki :=
    lstep; if_false; ldaux AUXB vi; lstep; lstep;
    (try lazymatch goal with |- context [Z_to_bv 64 (bv_unsigned ?spv + -336 + ?c)] =>
      let off := eval vm_compute in (-336 + c)%Z in
      replace (Z_to_bv 64 (bv_unsigned spv + -336 + c)) with (Z_to_bv 64 (bv_unsigned spv + off)) by (f_equal; lia)
    end);
    (try lazymatch goal with |- context [Z_to_bv 64 (?c + (bv_unsigned ?spv + -336))] =>
      let off := eval vm_compute in (c + -336)%Z in
      replace (Z_to_bv 64 (c + (bv_unsigned spv + -336))) with (Z_to_bv 64 (bv_unsigned spv + off)) by (f_equal; lia)
    end);
    lstep; lstep; ldaux AUXB ki; lstep; astep.

  (* A key at or above AUX_CNT (the cache words, AT_MINSIGSTKSZ): [bgeu] skips
     the store and the loop loads the next key. *)
  Ltac skip_it AUXB ki :=
    lstep; if_true; ldaux AUXB ki; lstep; astep.

  (*             (     Qed split of rinit_libc_spec, branch la_rseq la = true): the walk from line 483 of the original proof on; statement = the goal there over every context entry (Show dump) *)
  Lemma rinit_libc_rs_d :
    forall (RS : la_rseq la = true),
    forall (tp : word),
    forall (m0 : word → option byte),
    forall (ENV : bytes_at rsegs m0 E (u64s eps ++ le8 z64 ++ u64s (pauxv la hw ent uid gid (Z_to_bv 64 R) efn))),
    forall (STR : bytes_at rsegs m0 P (s ++ [Z_to_bv 8 0])),
    forall (RND : bytes_at rsegs m0 R (le8 cr)),
    forall (G2 : rw_cells rsegs m0 AddrU.d___progname [C8 pn0; C8 pnf0]),
    forall (HW : rw_cells rsegs m0 AddrU.d___hwcap [C8 hw0]),
    forall (SI : rw_cells rsegs m0 AddrU.d___sysinfo [C8 z64]),
    forall (TDC : rw_cells rsegs m0 AddrU.d_builtin_tls [C8 z64; C8 z64; C8 z64; C8 z64; C4 z64; C4 z64; C4 z64; CB 76 (repeat (Z_to_bv 8 0) 76); C8 z64; CB 24 (repeat (Z_to_bv 8 0) 24); C8 z64; CB 32 (repeat (Z_to_bv 8 0) 32); C8 z64; CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]),
    forall (MT : rw_cells rsegs m0 AddrU.d___thread_list_lock [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]),
    forall (DS : rw_cells rsegs m0 AddrU.d___default_stacksize [C4 (Z_to_bv 64 131072)]),
    forall (GU : rw_cells rsegs m0 AddrU.d___stack_chk_guard [CB 8 gjunk]),
    forall (GOT3 : rw_cells rsegs m0 AddrU.a___init_libc_1 [C8 (Z_to_bv 64 AddrU.d____environ); C8 (Z_to_bv 64 AddrU.d___progname_full); C8 (Z_to_bv 64 AddrU.d___progname)]),
    forall (GG : rw_cells rsegs m0 AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)]),
    forall (GD : rw_cells rsegs m0 AddrU.a___init_tls_1 [C8 z64]),
    forall (MU : munch W m m0),
    forall (WM : wmono rsegs m m0),
    forall (RSP : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (EB : 0 <= E ∧ E + Z.of_nat (8 * length eps + (8 + 8 * (2 * 29))) <= 2 ^ 64),
    forall (PB : 0 <= P ∧ P + Z.of_nat (length s + 1) <= 2 ^ 64),
    forall (RB : 0 <= R ∧ R + Z.of_nat 8 <= 2 ^ 64),
    forall (RHW : 0 <= bv_unsigned hw < 2 ^ 64),
    forall (ST : stk rsegs m0 lo (bv_unsigned sp + -384)),
    forall (junk : list byte),
    forall (FRlo : rw_cells rsegs m0 (bv_unsigned sp + -384) [CB 48 (firstn 48 (firstn 352 (firstn 360 (firstn 368 (firstn 376 junk)))))]),
    forall (FRhi : rw_cells rsegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI : mem_inv rsegs m0),
    forall (ENVC : rw_cells rsegs m0 AddrU.d____environ [C8 (Z_to_bv 64 E)]),
    forall (LC : rw_cells rsegs m0 AddrU.d___libc [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64; C8 (Z_to_bv 64 AUXV); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (AUXB : bytes_at rsegs m0 AUXV (u64s [Z_to_bv 64 33; la_sysinfo_ehdr la; Z_to_bv 64 40; cw_l1i_size (la_cache la); Z_to_bv 64 41; cw_l1i_geom (la_cache la); Z_to_bv 64 42; cw_l1d_size (la_cache la); Z_to_bv 64 43; cw_l1d_geom (la_cache la); Z_to_bv 64 44; cw_l2_size (la_cache la); Z_to_bv 64 45; cw_l2_geom (la_cache la); Z_to_bv 64 46; cw_l3_size (la_cache la); Z_to_bv 64 47; cw_l3_geom (la_cache la); Z_to_bv 64 51; la_minsigstksz la; Z_to_bv 64 16; hw; Z_to_bv 64 6; Z_to_bv 64 4096; Z_to_bv 64 17; Z_to_bv 64 100; Z_to_bv 64 3; Z_to_bv 64 AddrU.phdr_addr; Z_to_bv 64 4; Z_to_bv 64 56; Z_to_bv 64 5; Z_to_bv 64 10; Z_to_bv 64 7; z64; Z_to_bv 64 8; z64; Z_to_bv 64 9; ent; Z_to_bv 64 11; uid; Z_to_bv 64 12; uid; Z_to_bv 64 13; gid; Z_to_bv 64 14; gid; Z_to_bv 64 23; z64; Z_to_bv 64 25; Z_to_bv 64 R; Z_to_bv 64 31; efn; Z_to_bv 64 27; Z_to_bv 64 28; Z_to_bv 64 28; Z_to_bv 64 32; z64; z64])),
    forall (AUX : rw_cells rsegs m0 (bv_unsigned sp + -336) [C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 AddrU.phdr_addr); C8 (Z_to_bv 64 56); C8 (Z_to_bv 64 10); C8 (Z_to_bv 64 4096); C8 z64; C8 z64; C8 ent; C8 z64; C8 uid; C8 uid; C8 gid; C8 gid; C8 z64; C8 hw; C8 (Z_to_bv 64 100); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 R); C8 z64; C8 (Z_to_bv 64 28); C8 (Z_to_bv 64 32); C8 z64; C8 z64; C8 efn; C8 z64; C8 (la_sysinfo_ehdr la); C8 z64; C8 z64; C8 z64; C8 z64]),
    evt rsegs (λ ms' : machine_state, impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid) (epost rinit_libc_post) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some x6) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some z64) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x2c)))) (TNode (TNode (TNode TEmpty (Some x8) TEmpty) (Some (Z_to_bv 64 (AUXV + 464))) (TNode TEmpty (Some s9) TEmpty)) (Some x) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 32)) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x7) TEmpty) (Some (Z_to_bv 64 P)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (bv_unsigned sp + -336))) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -384))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AddrU.d___libc)) TEmpty) (Some (Z_to_bv 64 37)) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some x5) (TNode TEmpty (Some x11) TEmpty))))) F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x8c))) fc None m0 (seg_rom rsegs)).
  Proof.
    intros RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX.
      steps_to (addr! (AddrU.f___init_libc + 0xbc))%Z.
      astep. if_cases K; zify_cond K; [|exfalso; lia]. clear K.
      astep. if_cases K; zify_cond K; [|exfalso; lia]. clear K.
      (* [comment removed for export] *)
      steps_to (addr! (AddrU.f___init_libc + 0xfc))%Z.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (rpn_loop (length s) 1 mm mm); [lia | lia | apply munch_refl | apply wmono_refl | exact MI | exact STR | exact G2 | ] end.
      rename POST into G2. try rename MI0 into MI.
      (* [comment removed for export] *)
      apply (proj1 (rw_cells_app _ _ _ [_;_;_] _)) in AUX. destruct AUX as [AUXa AUX].
      apply (proj1 (rw_cells_app _ _ _ [_;_;_] _)) in AUX. destruct AUX as [AUX3 AUXb].
      cbn [cells_size csize Nat.add] in AUX3, AUXb. change (Z.of_nat 24) with 24%Z in *.
      replace (bv_unsigned sp + -336 + 24)%Z with (bv_unsigned sp + -312)%Z in AUX3 by lia.
      replace (bv_unsigned sp + -336 + 24 + 24)%Z with (bv_unsigned sp + -288)%Z in AUXb by lia.
      lstep. lstep.
      name_sp sp (-384)%Z. name_sp sp (-336)%Z.
      icallk (rinit_tls_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 lo z64 (Z_to_bv 64 4096) (Z_to_bv 64 AUXV)).
      all: lazymatch goal with
           | |- forall _, _ => ipost rsegs; unname_sp; unname_sp
           | |- _ => unname_sp; unname_sp;
                     first [ hyp_by_addr | reflexivity | lia
                           | lazymatch goal with |- rw_cells _ _ (?b + -336 + 24)%Z _ =>
                               replace (b + -336 + 24)%Z with (b + -312)%Z by lia; hyp_by_addr end ]
           end.
      rename PC into ST. unfold td_cells, libc_cells in *.
      (* [comment removed for export] *)
      lstep. lstep.
      call_sp (rinit_ssp_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lo R cr).
      all: lazymatch goal with
           | |- evt _ _ _ => idtac
           | |- ?g => first [ hyp_by_addr | reflexivity | lia ]
           end.
      match goal with H : stk _ _ _ _ |- _ => rename H into ST end.
      (* [comment removed for export] *)
      do 3 lstep. if_false. lstep. lstep. lstep. if_false. lstep. lstep. if_true.
      do 5 lstep.
      join2 FRlo AUXa. join2 FRlo AUX3. join2 FRlo AUXb. join2 FRlo FRhi.
      release_frame FRlo ST (bv_unsigned sp).
      lstep.
      unfold rinit_libc_post, td_cells, rtd_cells, libc_cells in *. sys_finish; try lia.
      all: hyp_by_addr.
  Qed.

  (*             (     Qed split of rinit_libc_spec, branch la_rseq la = true): the walk from line 478 of the original proof on; statement = the goal there over every context entry (Show dump) *)
  Lemma rinit_libc_rs_c :
    forall (RS : la_rseq la = true),
    forall (tp : word),
    forall (m0 : word → option byte),
    forall (ENV : bytes_at rsegs m0 E (u64s eps ++ le8 z64 ++ u64s (pauxv la hw ent uid gid (Z_to_bv 64 R) efn))),
    forall (STR : bytes_at rsegs m0 P (s ++ [Z_to_bv 8 0])),
    forall (RND : bytes_at rsegs m0 R (le8 cr)),
    forall (G2 : rw_cells rsegs m0 AddrU.d___progname [C8 pn0; C8 pnf0]),
    forall (HW : rw_cells rsegs m0 AddrU.d___hwcap [C8 hw0]),
    forall (SI : rw_cells rsegs m0 AddrU.d___sysinfo [C8 z64]),
    forall (TDC : rw_cells rsegs m0 AddrU.d_builtin_tls [C8 z64; C8 z64; C8 z64; C8 z64; C4 z64; C4 z64; C4 z64; CB 76 (repeat (Z_to_bv 8 0) 76); C8 z64; CB 24 (repeat (Z_to_bv 8 0) 24); C8 z64; CB 32 (repeat (Z_to_bv 8 0) 32); C8 z64; CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]),
    forall (MT : rw_cells rsegs m0 AddrU.d___thread_list_lock [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]),
    forall (DS : rw_cells rsegs m0 AddrU.d___default_stacksize [C4 (Z_to_bv 64 131072)]),
    forall (GU : rw_cells rsegs m0 AddrU.d___stack_chk_guard [CB 8 gjunk]),
    forall (GOT3 : rw_cells rsegs m0 AddrU.a___init_libc_1 [C8 (Z_to_bv 64 AddrU.d____environ); C8 (Z_to_bv 64 AddrU.d___progname_full); C8 (Z_to_bv 64 AddrU.d___progname)]),
    forall (GG : rw_cells rsegs m0 AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)]),
    forall (GD : rw_cells rsegs m0 AddrU.a___init_tls_1 [C8 z64]),
    forall (MU : munch W m m0),
    forall (WM : wmono rsegs m m0),
    forall (RSP : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (EB : 0 <= E ∧ E + Z.of_nat (8 * length eps + (8 + 8 * (2 * 29))) <= 2 ^ 64),
    forall (PB : 0 <= P ∧ P + Z.of_nat (length s + 1) <= 2 ^ 64),
    forall (RB : 0 <= R ∧ R + Z.of_nat 8 <= 2 ^ 64),
    forall (RHW : 0 <= bv_unsigned hw < 2 ^ 64),
    forall (ST : stk rsegs m0 lo (bv_unsigned sp + -384)),
    forall (junk : list byte),
    forall (FRlo : rw_cells rsegs m0 (bv_unsigned sp + -384) [CB 48 (firstn 48 (firstn 352 (firstn 360 (firstn 368 (firstn 376 junk)))))]),
    forall (FRhi : rw_cells rsegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI : mem_inv rsegs m0),
    forall (ENVC : rw_cells rsegs m0 AddrU.d____environ [C8 (Z_to_bv 64 E)]),
    forall (LC : rw_cells rsegs m0 AddrU.d___libc [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64; C8 (Z_to_bv 64 AUXV); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (AUXB : bytes_at rsegs m0 AUXV (u64s [Z_to_bv 64 33; la_sysinfo_ehdr la; Z_to_bv 64 40; cw_l1i_size (la_cache la); Z_to_bv 64 41; cw_l1i_geom (la_cache la); Z_to_bv 64 42; cw_l1d_size (la_cache la); Z_to_bv 64 43; cw_l1d_geom (la_cache la); Z_to_bv 64 44; cw_l2_size (la_cache la); Z_to_bv 64 45; cw_l2_geom (la_cache la); Z_to_bv 64 46; cw_l3_size (la_cache la); Z_to_bv 64 47; cw_l3_geom (la_cache la); Z_to_bv 64 51; la_minsigstksz la; Z_to_bv 64 16; hw; Z_to_bv 64 6; Z_to_bv 64 4096; Z_to_bv 64 17; Z_to_bv 64 100; Z_to_bv 64 3; Z_to_bv 64 AddrU.phdr_addr; Z_to_bv 64 4; Z_to_bv 64 56; Z_to_bv 64 5; Z_to_bv 64 10; Z_to_bv 64 7; z64; Z_to_bv 64 8; z64; Z_to_bv 64 9; ent; Z_to_bv 64 11; uid; Z_to_bv 64 12; uid; Z_to_bv 64 13; gid; Z_to_bv 64 14; gid; Z_to_bv 64 23; z64; Z_to_bv 64 25; Z_to_bv 64 R; Z_to_bv 64 31; efn; Z_to_bv 64 27; Z_to_bv 64 28; Z_to_bv 64 28; Z_to_bv 64 32; z64; z64])),
    forall (AUX : rw_cells rsegs m0 (bv_unsigned sp + -336) [C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 AddrU.phdr_addr); C8 (Z_to_bv 64 56); C8 (Z_to_bv 64 10); C8 (Z_to_bv 64 4096); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 hw; C8 (Z_to_bv 64 100); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (la_sysinfo_ehdr la); C8 z64; C8 z64; C8 z64; C8 z64]),
    evt rsegs (λ ms' : machine_state, impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid) (epost rinit_libc_post) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some x6) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 9)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x2c)))) (TNode (TNode (TNode TEmpty (Some x8) TEmpty) (Some (Z_to_bv 64 (AUXV + 304))) (TNode TEmpty (Some s9) TEmpty)) (Some x) (TNode (TNode TEmpty (Some s5) TEmpty) (Some z64) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x7) TEmpty) (Some (Z_to_bv 64 P)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (bv_unsigned sp + -336))) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -384))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AddrU.d___libc)) TEmpty) (Some (Z_to_bv 64 37)) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some x5) (TNode TEmpty (Some x11) TEmpty))))) F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x74))) fc None m0 (seg_rom rsegs)).
  Proof.
    intros RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX.
      rscan_it AUXB 37%nat 38%nat. rscan_it AUXB 39%nat 40%nat. rscan_it AUXB 41%nat 42%nat. rscan_it AUXB 43%nat 44%nat.
      rscan_it AUXB 45%nat 46%nat. rscan_it AUXB 47%nat 48%nat. rscan_it AUXB 49%nat 50%nat. rscan_it AUXB 51%nat 52%nat.
      (* The CONFIG_RSEQ pair: AT_RSEQ_FEATURE_SIZE and AT_RSEQ_ALIGN are below AUX_CNT. *)
      rscan_it AUXB 53%nat 54%nat. rscan_it AUXB 55%nat 56%nat.
      (* [comment removed for export] *)
      exact (rinit_libc_rs_d RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX).
  Qed.

  (*             (     Qed split of rinit_libc_spec, branch la_rseq la = true): the walk from line 476 of the original proof on; statement = the goal there over every context entry (Show dump) *)
  Lemma rinit_libc_rs_b :
    forall (RS : la_rseq la = true),
    forall (tp : word),
    forall (m0 : word → option byte),
    forall (ENV : bytes_at rsegs m0 E (u64s eps ++ le8 z64 ++ u64s (pauxv la hw ent uid gid (Z_to_bv 64 R) efn))),
    forall (STR : bytes_at rsegs m0 P (s ++ [Z_to_bv 8 0])),
    forall (RND : bytes_at rsegs m0 R (le8 cr)),
    forall (G2 : rw_cells rsegs m0 AddrU.d___progname [C8 pn0; C8 pnf0]),
    forall (HW : rw_cells rsegs m0 AddrU.d___hwcap [C8 hw0]),
    forall (SI : rw_cells rsegs m0 AddrU.d___sysinfo [C8 z64]),
    forall (TDC : rw_cells rsegs m0 AddrU.d_builtin_tls [C8 z64; C8 z64; C8 z64; C8 z64; C4 z64; C4 z64; C4 z64; CB 76 (repeat (Z_to_bv 8 0) 76); C8 z64; CB 24 (repeat (Z_to_bv 8 0) 24); C8 z64; CB 32 (repeat (Z_to_bv 8 0) 32); C8 z64; CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]),
    forall (MT : rw_cells rsegs m0 AddrU.d___thread_list_lock [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]),
    forall (DS : rw_cells rsegs m0 AddrU.d___default_stacksize [C4 (Z_to_bv 64 131072)]),
    forall (GU : rw_cells rsegs m0 AddrU.d___stack_chk_guard [CB 8 gjunk]),
    forall (GOT3 : rw_cells rsegs m0 AddrU.a___init_libc_1 [C8 (Z_to_bv 64 AddrU.d____environ); C8 (Z_to_bv 64 AddrU.d___progname_full); C8 (Z_to_bv 64 AddrU.d___progname)]),
    forall (GG : rw_cells rsegs m0 AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)]),
    forall (GD : rw_cells rsegs m0 AddrU.a___init_tls_1 [C8 z64]),
    forall (MU : munch W m m0),
    forall (WM : wmono rsegs m m0),
    forall (RSP : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (EB : 0 <= E ∧ E + Z.of_nat (8 * length eps + (8 + 8 * (2 * 29))) <= 2 ^ 64),
    forall (PB : 0 <= P ∧ P + Z.of_nat (length s + 1) <= 2 ^ 64),
    forall (RB : 0 <= R ∧ R + Z.of_nat 8 <= 2 ^ 64),
    forall (RHW : 0 <= bv_unsigned hw < 2 ^ 64),
    forall (ST : stk rsegs m0 lo (bv_unsigned sp + -384)),
    forall (junk : list byte),
    forall (FRlo : rw_cells rsegs m0 (bv_unsigned sp + -384) [CB 48 (firstn 48 (firstn 352 (firstn 360 (firstn 368 (firstn 376 junk)))))]),
    forall (FRhi : rw_cells rsegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI : mem_inv rsegs m0),
    forall (ENVC : rw_cells rsegs m0 AddrU.d____environ [C8 (Z_to_bv 64 E)]),
    forall (LC : rw_cells rsegs m0 AddrU.d___libc [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64; C8 (Z_to_bv 64 AUXV); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (AUXB : bytes_at rsegs m0 AUXV (u64s [Z_to_bv 64 33; la_sysinfo_ehdr la; Z_to_bv 64 40; cw_l1i_size (la_cache la); Z_to_bv 64 41; cw_l1i_geom (la_cache la); Z_to_bv 64 42; cw_l1d_size (la_cache la); Z_to_bv 64 43; cw_l1d_geom (la_cache la); Z_to_bv 64 44; cw_l2_size (la_cache la); Z_to_bv 64 45; cw_l2_geom (la_cache la); Z_to_bv 64 46; cw_l3_size (la_cache la); Z_to_bv 64 47; cw_l3_geom (la_cache la); Z_to_bv 64 51; la_minsigstksz la; Z_to_bv 64 16; hw; Z_to_bv 64 6; Z_to_bv 64 4096; Z_to_bv 64 17; Z_to_bv 64 100; Z_to_bv 64 3; Z_to_bv 64 AddrU.phdr_addr; Z_to_bv 64 4; Z_to_bv 64 56; Z_to_bv 64 5; Z_to_bv 64 10; Z_to_bv 64 7; z64; Z_to_bv 64 8; z64; Z_to_bv 64 9; ent; Z_to_bv 64 11; uid; Z_to_bv 64 12; uid; Z_to_bv 64 13; gid; Z_to_bv 64 14; gid; Z_to_bv 64 23; z64; Z_to_bv 64 25; Z_to_bv 64 R; Z_to_bv 64 31; efn; Z_to_bv 64 27; Z_to_bv 64 28; Z_to_bv 64 28; Z_to_bv 64 32; z64; z64])),
    forall (AUX : rw_cells rsegs m0 (bv_unsigned sp + -336) [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (la_sysinfo_ehdr la); C8 z64; C8 z64; C8 z64; C8 z64]),
    evt rsegs (λ ms' : machine_state, impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid) (epost rinit_libc_post) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some x6) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 16)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x2c)))) (TNode (TNode (TNode TEmpty (Some x8) TEmpty) (Some (Z_to_bv 64 (AUXV + 176))) (TNode TEmpty (Some s9) TEmpty)) (Some x) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (la_sysinfo_ehdr la)) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x7) TEmpty) (Some (Z_to_bv 64 P)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (bv_unsigned sp + -336))) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -384))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AddrU.d___libc)) TEmpty) (Some (Z_to_bv 64 37)) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some x5) (TNode TEmpty (Some x11) TEmpty))))) F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x74))) fc None m0 (seg_rom rsegs)).
  Proof.
    intros RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX.
      rscan_it AUXB 21%nat 22%nat. rscan_it AUXB 23%nat 24%nat. rscan_it AUXB 25%nat 26%nat. rscan_it AUXB 27%nat 28%nat.
      rscan_it AUXB 29%nat 30%nat. rscan_it AUXB 31%nat 32%nat. rscan_it AUXB 33%nat 34%nat. rscan_it AUXB 35%nat 36%nat.
      exact (rinit_libc_rs_c RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX).
  Qed.

  (*             (     Qed split of rinit_libc_spec, branch la_rseq la = true): the walk from line 473 of the original proof on; statement = the goal there over every context entry (Show dump) *)
  Lemma rinit_libc_rs_a :
    forall (RS : la_rseq la = true),
    forall (tp : word),
    forall (m1 : word → option byte),
    forall (ENV : bytes_at rsegs m1 E (u64s eps ++ le8 z64 ++ u64s (pauxv la hw ent uid gid (Z_to_bv 64 R) efn))),
    forall (STR : bytes_at rsegs m1 P (s ++ [Z_to_bv 8 0])),
    forall (RND : bytes_at rsegs m1 R (le8 cr)),
    forall (G2 : rw_cells rsegs m1 AddrU.d___progname [C8 pn0; C8 pnf0]),
    forall (HW : rw_cells rsegs m1 AddrU.d___hwcap [C8 hw0]),
    forall (SI : rw_cells rsegs m1 AddrU.d___sysinfo [C8 z64]),
    forall (TDC : rw_cells rsegs m1 AddrU.d_builtin_tls [C8 z64; C8 z64; C8 z64; C8 z64; C4 z64; C4 z64; C4 z64; CB 76 (repeat (Z_to_bv 8 0) 76); C8 z64; CB 24 (repeat (Z_to_bv 8 0) 24); C8 z64; CB 32 (repeat (Z_to_bv 8 0) 32); C8 z64; CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]),
    forall (MT : rw_cells rsegs m1 AddrU.d___thread_list_lock [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]),
    forall (DS : rw_cells rsegs m1 AddrU.d___default_stacksize [C4 (Z_to_bv 64 131072)]),
    forall (GU : rw_cells rsegs m1 AddrU.d___stack_chk_guard [CB 8 gjunk]),
    forall (GOT3 : rw_cells rsegs m1 AddrU.a___init_libc_1 [C8 (Z_to_bv 64 AddrU.d____environ); C8 (Z_to_bv 64 AddrU.d___progname_full); C8 (Z_to_bv 64 AddrU.d___progname)]),
    forall (GG : rw_cells rsegs m1 AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)]),
    forall (GD : rw_cells rsegs m1 AddrU.a___init_tls_1 [C8 z64]),
    forall (MU : munch W m m1),
    forall (WM : wmono rsegs m m1),
    forall (RSP : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (EB : 0 <= E ∧ E + Z.of_nat (8 * length eps + (8 + 8 * (2 * 29))) <= 2 ^ 64),
    forall (PB : 0 <= P ∧ P + Z.of_nat (length s + 1) <= 2 ^ 64),
    forall (RB : 0 <= R ∧ R + Z.of_nat 8 <= 2 ^ 64),
    forall (RHW : 0 <= bv_unsigned hw < 2 ^ 64),
    forall (ST : stk rsegs m1 lo (bv_unsigned sp + -384)),
    forall (junk : list byte),
    forall (FRlo : rw_cells rsegs m1 (bv_unsigned sp + -384) [CB 48 (firstn 48 (firstn 352 (firstn 360 (firstn 368 (firstn 376 junk)))))]),
    forall (FRhi : rw_cells rsegs m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI : mem_inv rsegs m1),
    forall (AUX : rw_cells rsegs m1 (bv_unsigned sp + -336) [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]),
    forall (ENVC : rw_cells rsegs m1 AddrU.d____environ [C8 (Z_to_bv 64 E)]),
    forall (LC : rw_cells rsegs m1 AddrU.d___libc [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64; C8 (Z_to_bv 64 AUXV); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (AUXB : bytes_at rsegs m1 AUXV (u64s [Z_to_bv 64 33; la_sysinfo_ehdr la; Z_to_bv 64 40; cw_l1i_size (la_cache la); Z_to_bv 64 41; cw_l1i_geom (la_cache la); Z_to_bv 64 42; cw_l1d_size (la_cache la); Z_to_bv 64 43; cw_l1d_geom (la_cache la); Z_to_bv 64 44; cw_l2_size (la_cache la); Z_to_bv 64 45; cw_l2_geom (la_cache la); Z_to_bv 64 46; cw_l3_size (la_cache la); Z_to_bv 64 47; cw_l3_geom (la_cache la); Z_to_bv 64 51; la_minsigstksz la; Z_to_bv 64 16; hw; Z_to_bv 64 6; Z_to_bv 64 4096; Z_to_bv 64 17; Z_to_bv 64 100; Z_to_bv 64 3; Z_to_bv 64 AddrU.phdr_addr; Z_to_bv 64 4; Z_to_bv 64 56; Z_to_bv 64 5; Z_to_bv 64 10; Z_to_bv 64 7; z64; Z_to_bv 64 8; z64; Z_to_bv 64 9; ent; Z_to_bv 64 11; uid; Z_to_bv 64 12; uid; Z_to_bv 64 13; gid; Z_to_bv 64 14; gid; Z_to_bv 64 23; z64; Z_to_bv 64 25; Z_to_bv 64 R; Z_to_bv 64 31; efn; Z_to_bv 64 27; Z_to_bv 64 28; Z_to_bv 64 28; Z_to_bv 64 32; z64; z64])),
    evt rsegs (λ ms' : machine_state, impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid) (epost rinit_libc_post) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some x6) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 33)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x2c)))) (TNode (TNode (TNode TEmpty (Some x8) TEmpty) (Some (Z_to_bv 64 (AUXV + 16))) (TNode TEmpty (Some s9) TEmpty)) (Some x) (TNode (TNode TEmpty (Some s5) TEmpty) (Some x4) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x7) TEmpty) (Some (Z_to_bv 64 P)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (bv_unsigned sp + -336))) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -384))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AddrU.d___libc)) TEmpty) (Some (Z_to_bv 64 37)) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some x5) (TNode TEmpty (Some x11) TEmpty))))) F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x74))) fc None m1 (seg_rom rsegs)).
  Proof.
    intros RS tp m1 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI AUX ENVC LC AUXB.
    rscan_it AUXB 1%nat 2%nat.
      skip_it AUXB 4%nat. skip_it AUXB 6%nat. skip_it AUXB 8%nat. skip_it AUXB 10%nat. skip_it AUXB 12%nat.
      skip_it AUXB 14%nat. skip_it AUXB 16%nat. skip_it AUXB 18%nat. skip_it AUXB 20%nat.
      exact (rinit_libc_rs_b RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX).
  Qed.

  (*             (     Qed split of rinit_libc_spec, branch la_rseq la = false): the walk from line 566 of the original proof on; statement = the goal there over every context entry (Show dump) *)
  Lemma rinit_libc_nrs_d :
    forall (RS : la_rseq la = false),
    forall (tp : word),
    forall (m0 : word → option byte),
    forall (ENV : bytes_at rsegs m0 E (u64s eps ++ le8 z64 ++ u64s (pauxv la hw ent uid gid (Z_to_bv 64 R) efn))),
    forall (STR : bytes_at rsegs m0 P (s ++ [Z_to_bv 8 0])),
    forall (RND : bytes_at rsegs m0 R (le8 cr)),
    forall (G2 : rw_cells rsegs m0 AddrU.d___progname [C8 pn0; C8 pnf0]),
    forall (HW : rw_cells rsegs m0 AddrU.d___hwcap [C8 hw0]),
    forall (SI : rw_cells rsegs m0 AddrU.d___sysinfo [C8 z64]),
    forall (TDC : rw_cells rsegs m0 AddrU.d_builtin_tls [C8 z64; C8 z64; C8 z64; C8 z64; C4 z64; C4 z64; C4 z64; CB 76 (repeat (Z_to_bv 8 0) 76); C8 z64; CB 24 (repeat (Z_to_bv 8 0) 24); C8 z64; CB 32 (repeat (Z_to_bv 8 0) 32); C8 z64; CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]),
    forall (MT : rw_cells rsegs m0 AddrU.d___thread_list_lock [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]),
    forall (DS : rw_cells rsegs m0 AddrU.d___default_stacksize [C4 (Z_to_bv 64 131072)]),
    forall (GU : rw_cells rsegs m0 AddrU.d___stack_chk_guard [CB 8 gjunk]),
    forall (GOT3 : rw_cells rsegs m0 AddrU.a___init_libc_1 [C8 (Z_to_bv 64 AddrU.d____environ); C8 (Z_to_bv 64 AddrU.d___progname_full); C8 (Z_to_bv 64 AddrU.d___progname)]),
    forall (GG : rw_cells rsegs m0 AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)]),
    forall (GD : rw_cells rsegs m0 AddrU.a___init_tls_1 [C8 z64]),
    forall (MU : munch W m m0),
    forall (WM : wmono rsegs m m0),
    forall (RSP : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (EB : 0 <= E ∧ E + Z.of_nat (8 * length eps + (8 + 8 * (2 * 27))) <= 2 ^ 64),
    forall (PB : 0 <= P ∧ P + Z.of_nat (length s + 1) <= 2 ^ 64),
    forall (RB : 0 <= R ∧ R + Z.of_nat 8 <= 2 ^ 64),
    forall (RHW : 0 <= bv_unsigned hw < 2 ^ 64),
    forall (ST : stk rsegs m0 lo (bv_unsigned sp + -384)),
    forall (junk : list byte),
    forall (FRlo : rw_cells rsegs m0 (bv_unsigned sp + -384) [CB 48 (firstn 48 (firstn 352 (firstn 360 (firstn 368 (firstn 376 junk)))))]),
    forall (FRhi : rw_cells rsegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI : mem_inv rsegs m0),
    forall (ENVC : rw_cells rsegs m0 AddrU.d____environ [C8 (Z_to_bv 64 E)]),
    forall (LC : rw_cells rsegs m0 AddrU.d___libc [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64; C8 (Z_to_bv 64 AUXV); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (AUXB : bytes_at rsegs m0 AUXV (u64s [Z_to_bv 64 33; la_sysinfo_ehdr la; Z_to_bv 64 40; cw_l1i_size (la_cache la); Z_to_bv 64 41; cw_l1i_geom (la_cache la); Z_to_bv 64 42; cw_l1d_size (la_cache la); Z_to_bv 64 43; cw_l1d_geom (la_cache la); Z_to_bv 64 44; cw_l2_size (la_cache la); Z_to_bv 64 45; cw_l2_geom (la_cache la); Z_to_bv 64 46; cw_l3_size (la_cache la); Z_to_bv 64 47; cw_l3_geom (la_cache la); Z_to_bv 64 51; la_minsigstksz la; Z_to_bv 64 16; hw; Z_to_bv 64 6; Z_to_bv 64 4096; Z_to_bv 64 17; Z_to_bv 64 100; Z_to_bv 64 3; Z_to_bv 64 AddrU.phdr_addr; Z_to_bv 64 4; Z_to_bv 64 56; Z_to_bv 64 5; Z_to_bv 64 10; Z_to_bv 64 7; z64; Z_to_bv 64 8; z64; Z_to_bv 64 9; ent; Z_to_bv 64 11; uid; Z_to_bv 64 12; uid; Z_to_bv 64 13; gid; Z_to_bv 64 14; gid; Z_to_bv 64 23; z64; Z_to_bv 64 25; Z_to_bv 64 R; Z_to_bv 64 31; efn; z64; z64])),
    forall (AUX : rw_cells rsegs m0 (bv_unsigned sp + -336) [C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 AddrU.phdr_addr); C8 (Z_to_bv 64 56); C8 (Z_to_bv 64 10); C8 (Z_to_bv 64 4096); C8 z64; C8 z64; C8 ent; C8 z64; C8 uid; C8 uid; C8 gid; C8 gid; C8 z64; C8 hw; C8 (Z_to_bv 64 100); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 R); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 efn; C8 z64; C8 (la_sysinfo_ehdr la); C8 z64; C8 z64; C8 z64; C8 z64]),
    evt rsegs (λ ms' : machine_state, impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid) (epost rinit_libc_post) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some x6) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some z64) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x2c)))) (TNode (TNode (TNode TEmpty (Some x8) TEmpty) (Some (Z_to_bv 64 (AUXV + 432))) (TNode TEmpty (Some s9) TEmpty)) (Some x) (TNode (TNode TEmpty (Some s5) TEmpty) (Some efn) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x7) TEmpty) (Some (Z_to_bv 64 P)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (bv_unsigned sp + -336))) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -384))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AddrU.d___libc)) TEmpty) (Some (Z_to_bv 64 37)) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some x5) (TNode TEmpty (Some x11) TEmpty))))) F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x8c))) fc None m0 (seg_rom rsegs)).
  Proof.
    intros RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX.
    steps_to (addr! (AddrU.f___init_libc + 0xbc))%Z.
      astep. if_cases K; zify_cond K; [|exfalso; lia]. clear K.
      astep. if_cases K; zify_cond K; [|exfalso; lia]. clear K.
    (* __progname_full, __progname through the GOT; the '/' scan *)
    steps_to (addr! (AddrU.f___init_libc + 0xfc))%Z.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (rpn_loop (length s) 1 mm mm); [lia | lia | apply munch_refl | apply wmono_refl | exact MI | exact STR | exact G2 | ] end.
      rename POST into G2. try rename MI0 into MI.
    (* __init_tls(aux) *)
    apply (proj1 (rw_cells_app _ _ _ [_;_;_] _)) in AUX. destruct AUX as [AUXa AUX].
      apply (proj1 (rw_cells_app _ _ _ [_;_;_] _)) in AUX. destruct AUX as [AUX3 AUXb].
      cbn [cells_size csize Nat.add] in AUX3, AUXb. change (Z.of_nat 24) with 24%Z in *.
      replace (bv_unsigned sp + -336 + 24)%Z with (bv_unsigned sp + -312)%Z in AUX3 by lia.
      replace (bv_unsigned sp + -336 + 24 + 24)%Z with (bv_unsigned sp + -288)%Z in AUXb by lia.
      lstep. lstep.
      name_sp sp (-384)%Z. name_sp sp (-336)%Z.
      icallk (rinit_tls_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 lo z64 (Z_to_bv 64 4096) (Z_to_bv 64 AUXV)).
      all: lazymatch goal with
           | |- forall _, _ => ipost rsegs; unname_sp; unname_sp
           | |- _ => unname_sp; unname_sp;
                     first [ hyp_by_addr | reflexivity | lia
                           | lazymatch goal with |- rw_cells _ _ (?b + -336 + 24)%Z _ =>
                               replace (b + -336 + 24)%Z with (b + -312)%Z by lia; hyp_by_addr end ]
           end.
      rename PC into ST. unfold td_cells, libc_cells in *.
    (* __init_ssp(aux[AT_RANDOM]) *)
    lstep. lstep.
      call_sp (rinit_ssp_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lo R cr).
      all: lazymatch goal with
           | |- evt _ _ _ => idtac
           | |- ?g => first [ hyp_by_addr | reflexivity | lia ]
           end.
      match goal with H : stk _ _ _ _ |- _ => rename H into ST end.
    (* the secure-mode test is false; epilogue *)
    do 3 lstep. if_false. lstep. lstep. lstep. if_false. lstep. lstep. if_true.
      do 5 lstep.
      join2 FRlo AUXa. join2 FRlo AUX3. join2 FRlo AUXb. join2 FRlo FRhi.
      release_frame FRlo ST (bv_unsigned sp).
      lstep.
      unfold rinit_libc_post, td_cells, rtd_cells, libc_cells in *. sys_finish; try lia.
      all: hyp_by_addr.
  Qed.

  (*             (     Qed split of rinit_libc_spec, branch la_rseq la = false): the walk from line 563 of the original proof on; statement = the goal there over every context entry (Show dump) *)
  Lemma rinit_libc_nrs_c :
    forall (RS : la_rseq la = false),
    forall (tp : word),
    forall (m0 : word → option byte),
    forall (ENV : bytes_at rsegs m0 E (u64s eps ++ le8 z64 ++ u64s (pauxv la hw ent uid gid (Z_to_bv 64 R) efn))),
    forall (STR : bytes_at rsegs m0 P (s ++ [Z_to_bv 8 0])),
    forall (RND : bytes_at rsegs m0 R (le8 cr)),
    forall (G2 : rw_cells rsegs m0 AddrU.d___progname [C8 pn0; C8 pnf0]),
    forall (HW : rw_cells rsegs m0 AddrU.d___hwcap [C8 hw0]),
    forall (SI : rw_cells rsegs m0 AddrU.d___sysinfo [C8 z64]),
    forall (TDC : rw_cells rsegs m0 AddrU.d_builtin_tls [C8 z64; C8 z64; C8 z64; C8 z64; C4 z64; C4 z64; C4 z64; CB 76 (repeat (Z_to_bv 8 0) 76); C8 z64; CB 24 (repeat (Z_to_bv 8 0) 24); C8 z64; CB 32 (repeat (Z_to_bv 8 0) 32); C8 z64; CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]),
    forall (MT : rw_cells rsegs m0 AddrU.d___thread_list_lock [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]),
    forall (DS : rw_cells rsegs m0 AddrU.d___default_stacksize [C4 (Z_to_bv 64 131072)]),
    forall (GU : rw_cells rsegs m0 AddrU.d___stack_chk_guard [CB 8 gjunk]),
    forall (GOT3 : rw_cells rsegs m0 AddrU.a___init_libc_1 [C8 (Z_to_bv 64 AddrU.d____environ); C8 (Z_to_bv 64 AddrU.d___progname_full); C8 (Z_to_bv 64 AddrU.d___progname)]),
    forall (GG : rw_cells rsegs m0 AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)]),
    forall (GD : rw_cells rsegs m0 AddrU.a___init_tls_1 [C8 z64]),
    forall (MU : munch W m m0),
    forall (WM : wmono rsegs m m0),
    forall (RSP : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (EB : 0 <= E ∧ E + Z.of_nat (8 * length eps + (8 + 8 * (2 * 27))) <= 2 ^ 64),
    forall (PB : 0 <= P ∧ P + Z.of_nat (length s + 1) <= 2 ^ 64),
    forall (RB : 0 <= R ∧ R + Z.of_nat 8 <= 2 ^ 64),
    forall (RHW : 0 <= bv_unsigned hw < 2 ^ 64),
    forall (ST : stk rsegs m0 lo (bv_unsigned sp + -384)),
    forall (junk : list byte),
    forall (FRlo : rw_cells rsegs m0 (bv_unsigned sp + -384) [CB 48 (firstn 48 (firstn 352 (firstn 360 (firstn 368 (firstn 376 junk)))))]),
    forall (FRhi : rw_cells rsegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI : mem_inv rsegs m0),
    forall (ENVC : rw_cells rsegs m0 AddrU.d____environ [C8 (Z_to_bv 64 E)]),
    forall (LC : rw_cells rsegs m0 AddrU.d___libc [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64; C8 (Z_to_bv 64 AUXV); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (AUXB : bytes_at rsegs m0 AUXV (u64s [Z_to_bv 64 33; la_sysinfo_ehdr la; Z_to_bv 64 40; cw_l1i_size (la_cache la); Z_to_bv 64 41; cw_l1i_geom (la_cache la); Z_to_bv 64 42; cw_l1d_size (la_cache la); Z_to_bv 64 43; cw_l1d_geom (la_cache la); Z_to_bv 64 44; cw_l2_size (la_cache la); Z_to_bv 64 45; cw_l2_geom (la_cache la); Z_to_bv 64 46; cw_l3_size (la_cache la); Z_to_bv 64 47; cw_l3_geom (la_cache la); Z_to_bv 64 51; la_minsigstksz la; Z_to_bv 64 16; hw; Z_to_bv 64 6; Z_to_bv 64 4096; Z_to_bv 64 17; Z_to_bv 64 100; Z_to_bv 64 3; Z_to_bv 64 AddrU.phdr_addr; Z_to_bv 64 4; Z_to_bv 64 56; Z_to_bv 64 5; Z_to_bv 64 10; Z_to_bv 64 7; z64; Z_to_bv 64 8; z64; Z_to_bv 64 9; ent; Z_to_bv 64 11; uid; Z_to_bv 64 12; uid; Z_to_bv 64 13; gid; Z_to_bv 64 14; gid; Z_to_bv 64 23; z64; Z_to_bv 64 25; Z_to_bv 64 R; Z_to_bv 64 31; efn; z64; z64])),
    forall (AUX : rw_cells rsegs m0 (bv_unsigned sp + -336) [C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 AddrU.phdr_addr); C8 (Z_to_bv 64 56); C8 (Z_to_bv 64 10); C8 (Z_to_bv 64 4096); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 hw; C8 (Z_to_bv 64 100); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (la_sysinfo_ehdr la); C8 z64; C8 z64; C8 z64; C8 z64]),
    evt rsegs (λ ms' : machine_state, impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid) (epost rinit_libc_post) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some x6) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 9)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x2c)))) (TNode (TNode (TNode TEmpty (Some x8) TEmpty) (Some (Z_to_bv 64 (AUXV + 304))) (TNode TEmpty (Some s9) TEmpty)) (Some x) (TNode (TNode TEmpty (Some s5) TEmpty) (Some z64) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x7) TEmpty) (Some (Z_to_bv 64 P)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (bv_unsigned sp + -336))) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -384))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AddrU.d___libc)) TEmpty) (Some (Z_to_bv 64 37)) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some x5) (TNode TEmpty (Some x11) TEmpty))))) F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x74))) fc None m0 (seg_rom rsegs)).
  Proof.
    intros RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX.
      rscan_it AUXB 37%nat 38%nat. rscan_it AUXB 39%nat 40%nat. rscan_it AUXB 41%nat 42%nat. rscan_it AUXB 43%nat 44%nat.
      rscan_it AUXB 45%nat 46%nat. rscan_it AUXB 47%nat 48%nat. rscan_it AUXB 49%nat 50%nat. rscan_it AUXB 51%nat 52%nat.
    (* __hwcap, __sysinfo (absent), libc.page_size; pn = argv[0] != 0 *)
      exact (rinit_libc_nrs_d RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX).
  Qed.

  (*             (     Qed split of rinit_libc_spec, branch la_rseq la = false): the walk from line 561 of the original proof on; statement = the goal there over every context entry (Show dump) *)
  Lemma rinit_libc_nrs_b :
    forall (RS : la_rseq la = false),
    forall (tp : word),
    forall (m0 : word → option byte),
    forall (ENV : bytes_at rsegs m0 E (u64s eps ++ le8 z64 ++ u64s (pauxv la hw ent uid gid (Z_to_bv 64 R) efn))),
    forall (STR : bytes_at rsegs m0 P (s ++ [Z_to_bv 8 0])),
    forall (RND : bytes_at rsegs m0 R (le8 cr)),
    forall (G2 : rw_cells rsegs m0 AddrU.d___progname [C8 pn0; C8 pnf0]),
    forall (HW : rw_cells rsegs m0 AddrU.d___hwcap [C8 hw0]),
    forall (SI : rw_cells rsegs m0 AddrU.d___sysinfo [C8 z64]),
    forall (TDC : rw_cells rsegs m0 AddrU.d_builtin_tls [C8 z64; C8 z64; C8 z64; C8 z64; C4 z64; C4 z64; C4 z64; CB 76 (repeat (Z_to_bv 8 0) 76); C8 z64; CB 24 (repeat (Z_to_bv 8 0) 24); C8 z64; CB 32 (repeat (Z_to_bv 8 0) 32); C8 z64; CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]),
    forall (MT : rw_cells rsegs m0 AddrU.d___thread_list_lock [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]),
    forall (DS : rw_cells rsegs m0 AddrU.d___default_stacksize [C4 (Z_to_bv 64 131072)]),
    forall (GU : rw_cells rsegs m0 AddrU.d___stack_chk_guard [CB 8 gjunk]),
    forall (GOT3 : rw_cells rsegs m0 AddrU.a___init_libc_1 [C8 (Z_to_bv 64 AddrU.d____environ); C8 (Z_to_bv 64 AddrU.d___progname_full); C8 (Z_to_bv 64 AddrU.d___progname)]),
    forall (GG : rw_cells rsegs m0 AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)]),
    forall (GD : rw_cells rsegs m0 AddrU.a___init_tls_1 [C8 z64]),
    forall (MU : munch W m m0),
    forall (WM : wmono rsegs m m0),
    forall (RSP : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (EB : 0 <= E ∧ E + Z.of_nat (8 * length eps + (8 + 8 * (2 * 27))) <= 2 ^ 64),
    forall (PB : 0 <= P ∧ P + Z.of_nat (length s + 1) <= 2 ^ 64),
    forall (RB : 0 <= R ∧ R + Z.of_nat 8 <= 2 ^ 64),
    forall (RHW : 0 <= bv_unsigned hw < 2 ^ 64),
    forall (ST : stk rsegs m0 lo (bv_unsigned sp + -384)),
    forall (junk : list byte),
    forall (FRlo : rw_cells rsegs m0 (bv_unsigned sp + -384) [CB 48 (firstn 48 (firstn 352 (firstn 360 (firstn 368 (firstn 376 junk)))))]),
    forall (FRhi : rw_cells rsegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI : mem_inv rsegs m0),
    forall (ENVC : rw_cells rsegs m0 AddrU.d____environ [C8 (Z_to_bv 64 E)]),
    forall (LC : rw_cells rsegs m0 AddrU.d___libc [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64; C8 (Z_to_bv 64 AUXV); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (AUXB : bytes_at rsegs m0 AUXV (u64s [Z_to_bv 64 33; la_sysinfo_ehdr la; Z_to_bv 64 40; cw_l1i_size (la_cache la); Z_to_bv 64 41; cw_l1i_geom (la_cache la); Z_to_bv 64 42; cw_l1d_size (la_cache la); Z_to_bv 64 43; cw_l1d_geom (la_cache la); Z_to_bv 64 44; cw_l2_size (la_cache la); Z_to_bv 64 45; cw_l2_geom (la_cache la); Z_to_bv 64 46; cw_l3_size (la_cache la); Z_to_bv 64 47; cw_l3_geom (la_cache la); Z_to_bv 64 51; la_minsigstksz la; Z_to_bv 64 16; hw; Z_to_bv 64 6; Z_to_bv 64 4096; Z_to_bv 64 17; Z_to_bv 64 100; Z_to_bv 64 3; Z_to_bv 64 AddrU.phdr_addr; Z_to_bv 64 4; Z_to_bv 64 56; Z_to_bv 64 5; Z_to_bv 64 10; Z_to_bv 64 7; z64; Z_to_bv 64 8; z64; Z_to_bv 64 9; ent; Z_to_bv 64 11; uid; Z_to_bv 64 12; uid; Z_to_bv 64 13; gid; Z_to_bv 64 14; gid; Z_to_bv 64 23; z64; Z_to_bv 64 25; Z_to_bv 64 R; Z_to_bv 64 31; efn; z64; z64])),
    forall (AUX : rw_cells rsegs m0 (bv_unsigned sp + -336) [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (la_sysinfo_ehdr la); C8 z64; C8 z64; C8 z64; C8 z64]),
    evt rsegs (λ ms' : machine_state, impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid) (epost rinit_libc_post) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some x6) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 16)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x2c)))) (TNode (TNode (TNode TEmpty (Some x8) TEmpty) (Some (Z_to_bv 64 (AUXV + 176))) (TNode TEmpty (Some s9) TEmpty)) (Some x) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (la_sysinfo_ehdr la)) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x7) TEmpty) (Some (Z_to_bv 64 P)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (bv_unsigned sp + -336))) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -384))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AddrU.d___libc)) TEmpty) (Some (Z_to_bv 64 37)) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some x5) (TNode TEmpty (Some x11) TEmpty))))) F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x74))) fc None m0 (seg_rom rsegs)).
  Proof.
    intros RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX.
      rscan_it AUXB 21%nat 22%nat. rscan_it AUXB 23%nat 24%nat. rscan_it AUXB 25%nat 26%nat. rscan_it AUXB 27%nat 28%nat.
      rscan_it AUXB 29%nat 30%nat. rscan_it AUXB 31%nat 32%nat. rscan_it AUXB 33%nat 34%nat. rscan_it AUXB 35%nat 36%nat.
      exact (rinit_libc_nrs_c RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX).
  Qed.

  (*             (     Qed split of rinit_libc_spec, branch la_rseq la = false): the walk from line 558 of the original proof on; statement = the goal there over every context entry (Show dump) *)
  Lemma rinit_libc_nrs_a :
    forall (RS : la_rseq la = false),
    forall (tp : word),
    forall (m1 : word → option byte),
    forall (ENV : bytes_at rsegs m1 E (u64s eps ++ le8 z64 ++ u64s (pauxv la hw ent uid gid (Z_to_bv 64 R) efn))),
    forall (STR : bytes_at rsegs m1 P (s ++ [Z_to_bv 8 0])),
    forall (RND : bytes_at rsegs m1 R (le8 cr)),
    forall (G2 : rw_cells rsegs m1 AddrU.d___progname [C8 pn0; C8 pnf0]),
    forall (HW : rw_cells rsegs m1 AddrU.d___hwcap [C8 hw0]),
    forall (SI : rw_cells rsegs m1 AddrU.d___sysinfo [C8 z64]),
    forall (TDC : rw_cells rsegs m1 AddrU.d_builtin_tls [C8 z64; C8 z64; C8 z64; C8 z64; C4 z64; C4 z64; C4 z64; CB 76 (repeat (Z_to_bv 8 0) 76); C8 z64; CB 24 (repeat (Z_to_bv 8 0) 24); C8 z64; CB 32 (repeat (Z_to_bv 8 0) 32); C8 z64; CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]),
    forall (MT : rw_cells rsegs m1 AddrU.d___thread_list_lock [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]),
    forall (DS : rw_cells rsegs m1 AddrU.d___default_stacksize [C4 (Z_to_bv 64 131072)]),
    forall (GU : rw_cells rsegs m1 AddrU.d___stack_chk_guard [CB 8 gjunk]),
    forall (GOT3 : rw_cells rsegs m1 AddrU.a___init_libc_1 [C8 (Z_to_bv 64 AddrU.d____environ); C8 (Z_to_bv 64 AddrU.d___progname_full); C8 (Z_to_bv 64 AddrU.d___progname)]),
    forall (GG : rw_cells rsegs m1 AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)]),
    forall (GD : rw_cells rsegs m1 AddrU.a___init_tls_1 [C8 z64]),
    forall (MU : munch W m m1),
    forall (WM : wmono rsegs m m1),
    forall (RSP : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (EB : 0 <= E ∧ E + Z.of_nat (8 * length eps + (8 + 8 * (2 * 27))) <= 2 ^ 64),
    forall (PB : 0 <= P ∧ P + Z.of_nat (length s + 1) <= 2 ^ 64),
    forall (RB : 0 <= R ∧ R + Z.of_nat 8 <= 2 ^ 64),
    forall (RHW : 0 <= bv_unsigned hw < 2 ^ 64),
    forall (ST : stk rsegs m1 lo (bv_unsigned sp + -384)),
    forall (junk : list byte),
    forall (FRlo : rw_cells rsegs m1 (bv_unsigned sp + -384) [CB 48 (firstn 48 (firstn 352 (firstn 360 (firstn 368 (firstn 376 junk)))))]),
    forall (FRhi : rw_cells rsegs m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI : mem_inv rsegs m1),
    forall (AUX : rw_cells rsegs m1 (bv_unsigned sp + -336) [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]),
    forall (ENVC : rw_cells rsegs m1 AddrU.d____environ [C8 (Z_to_bv 64 E)]),
    forall (LC : rw_cells rsegs m1 AddrU.d___libc [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64; C8 (Z_to_bv 64 AUXV); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (AUXB : bytes_at rsegs m1 AUXV (u64s [Z_to_bv 64 33; la_sysinfo_ehdr la; Z_to_bv 64 40; cw_l1i_size (la_cache la); Z_to_bv 64 41; cw_l1i_geom (la_cache la); Z_to_bv 64 42; cw_l1d_size (la_cache la); Z_to_bv 64 43; cw_l1d_geom (la_cache la); Z_to_bv 64 44; cw_l2_size (la_cache la); Z_to_bv 64 45; cw_l2_geom (la_cache la); Z_to_bv 64 46; cw_l3_size (la_cache la); Z_to_bv 64 47; cw_l3_geom (la_cache la); Z_to_bv 64 51; la_minsigstksz la; Z_to_bv 64 16; hw; Z_to_bv 64 6; Z_to_bv 64 4096; Z_to_bv 64 17; Z_to_bv 64 100; Z_to_bv 64 3; Z_to_bv 64 AddrU.phdr_addr; Z_to_bv 64 4; Z_to_bv 64 56; Z_to_bv 64 5; Z_to_bv 64 10; Z_to_bv 64 7; z64; Z_to_bv 64 8; z64; Z_to_bv 64 9; ent; Z_to_bv 64 11; uid; Z_to_bv 64 12; uid; Z_to_bv 64 13; gid; Z_to_bv 64 14; gid; Z_to_bv 64 23; z64; Z_to_bv 64 25; Z_to_bv 64 R; Z_to_bv 64 31; efn; z64; z64])),
    evt rsegs (λ ms' : machine_state, impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid) (epost rinit_libc_post) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some x6) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 33)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x2c)))) (TNode (TNode (TNode TEmpty (Some x8) TEmpty) (Some (Z_to_bv 64 (AUXV + 16))) (TNode TEmpty (Some s9) TEmpty)) (Some x) (TNode (TNode TEmpty (Some s5) TEmpty) (Some x4) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x7) TEmpty) (Some (Z_to_bv 64 P)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (bv_unsigned sp + -336))) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -384))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AddrU.d___libc)) TEmpty) (Some (Z_to_bv 64 37)) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some x5) (TNode TEmpty (Some x11) TEmpty))))) F (Z_to_bv 64 (addr! (AddrU.f___init_libc + 0x74))) fc None m1 (seg_rom rsegs)).
  Proof.
    intros RS tp m1 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI AUX ENVC LC AUXB.
      rscan_it AUXB 1%nat 2%nat.
      skip_it AUXB 4%nat. skip_it AUXB 6%nat. skip_it AUXB 8%nat. skip_it AUXB 10%nat. skip_it AUXB 12%nat.
      skip_it AUXB 14%nat. skip_it AUXB 16%nat. skip_it AUXB 18%nat. skip_it AUXB 20%nat.
      exact (rinit_libc_nrs_b RS tp m0 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI ENVC LC AUXB AUX).
  Qed.

  Lemma rinit_libc_spec : forall tp a0 a1,
    stk rsegs m lo (bv_unsigned sp) ->
    bytes_at rsegs m E (u64s eps ++ le8 z64 ++ u64s (pauxv la hw ent uid gid (Z_to_bv 64 R) efn)) ->
    bytes_at rsegs m P (s ++ [Z_to_bv 8 0]) ->
    bytes_at rsegs m R (le8 cr) ->
    rw_cells rsegs m RPROGNAME [C8 pn0; C8 pnf0] ->
    rw_cells rsegs m RHWCAP [C8 hw0] ->
    rw_cells rsegs m RENVIRON [C8 env0] ->
    rw_cells rsegs m RSYSINFO [C8 z64] ->
    rw_cells rsegs m RLIBC (libc_cells (Z_to_bv 8 0) z64 z64 z64 z64) ->
    rw_cells rsegs m RTD (td_cells z64 z64 z64 z64 z64 z64 z64 z64 z64 z64 z64) ->
    rw_cells rsegs m RTLL [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64] ->
    rw_cells rsegs m RDEFSTACK [C4 (Z_to_bv 64 0x20000)] ->
    rw_cells rsegs m RGUARD [CB 8 gjunk] ->
    rw_cells rsegs m RGOT3 [C8 (Z_to_bv 64 RENVIRON); C8 (Z_to_bv 64 AddrU.d_program_invocation_name); C8 (Z_to_bv 64 RPROGNAME)] ->
    rw_cells rsegs m RGOT_SSP [C8 (Z_to_bv 64 RGUARD)] ->
    rw_cells rsegs m RGOT_DYNAMIC [C8 z64] ->
    mem_inv rsegs m ->
    a0 = Z_to_bv 64 E -> a1 = Z_to_bv 64 P ->
    impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid) (epost rinit_libc_post)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrU.f___init_libc) fc None m (seg_rom rsegs)).
  Proof.
    (* The walk is the same for both kernels up to the CONFIG_RSEQ pair, which
       only a CONFIG_RSEQ kernel lays; the two cases are walked separately. *)
    destruct (la_rseq la) eqn:RS.
    - intros tp a0 a1 ST ENV STR RND G2 HW ENVC SI LC TDC MT DS GU GOT3 GG GD MI -> ->.
      unfold td_cells, libc_cells in *.
      pose proof (munch_refl W m) as MU. pose proof (wmono_refl rsegs m) as WM.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      pose proof (bytes_at_bound _ _ _ _ ENV) as EB. rewrite !app_length, !u64s_length, length_le8 in EB. rewrite pauxv_length, RS in EB. cbn [auxv_count] in EB.
      pose proof (bytes_at_bound _ _ _ _ STR) as PB. rewrite app_length in PB. cbn [length] in PB.
      pose proof (bytes_at_bound _ _ _ _ RND) as RB. rewrite length_le8 in RB.
      pose proof (bv_unsigned_in_range 64 hw) as RHW. unfold bv_modulus in RHW. cbn in RHW.
      iprefix.
      carve_frame 384%nat ST.
      do 10 lstep.
    (* memset(aux, 0, 304) *)
    apply (rw_cells_split_CB rsegs _ _ [] 352 _ _ [48; 304]%nat) in FR; [|reflexivity]. cbn [mk_CB_cells app] in FR.
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in FR. destruct FR as [FRlo FR]. cbn [cells_size csize Nat.add] in FR.
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in FR. destruct FR as [AUX FRhi]. cbn [cells_size csize Nat.add] in FRhi.
      change (Z.of_nat 48) with 48%Z in *. change (Z.of_nat 304) with 304%Z in *.
      replace (bv_unsigned sp + -384 + 48)%Z with (bv_unsigned sp + -336)%Z in AUX by lia.
      replace (bv_unsigned sp + -384 + 48 + 304)%Z with (bv_unsigned sp + -32)%Z in FRhi by lia.
      lstep. call (rmemset_specZ (bv_unsigned sp + -336) 304 0); [exact AUX | exact MI | reflexivity | reflexivity | reflexivity | lia | lia | lia |].
      rename POST into AUX. change (Z.to_nat 304) with 304%nat in AUX. try rename MI0 into MI.
      apply (rw_cells_recast rsegs _ _ _ (repeat (C8 z64) 38)) in AUX;
        [| cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity]. cbn [repeat] in AUX.
    (* __environ (through the GOT); envp count *)
    lstep. lstep. lstep.
      eapply (renvp_count_loop eps); [exact EPS | exact ENV |].
    (* libc.auxv; first key *)
    lstep. lstep. lstep.
      pose proof ENV as AUXB. apply bytes_at_app in AUXB. destruct AUXB as [_ AUXB].
      apply bytes_at_app in AUXB. destruct AUXB as [_ AUXB]. rewrite u64s_length, length_le8 in AUXB.
      replace (E + Z.of_nat (8 * length eps) + Z.of_nat 8)%Z with AUXV in AUXB by lia.
      unfold pauxv in AUXB. rewrite RS in AUXB. cbn [app] in AUXB.
      ldaux AUXB 0%nat. lstep. if_false. lstep. lstep. lstep. lstep.
    (* the auxv scan: 9 (key,value) pairs then AT_NULL *)
      exact (rinit_libc_rs_a RS tp m1 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI AUX ENVC LC AUXB).
    - intros tp a0 a1 ST ENV STR RND G2 HW ENVC SI LC TDC MT DS GU GOT3 GG GD MI -> ->.
      unfold td_cells, libc_cells in *.
      pose proof (munch_refl W m) as MU. pose proof (wmono_refl rsegs m) as WM.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      pose proof (bytes_at_bound _ _ _ _ ENV) as EB. rewrite !app_length, !u64s_length, length_le8 in EB. rewrite pauxv_length, RS in EB. cbn [auxv_count] in EB.
      pose proof (bytes_at_bound _ _ _ _ STR) as PB. rewrite app_length in PB. cbn [length] in PB.
      pose proof (bytes_at_bound _ _ _ _ RND) as RB. rewrite length_le8 in RB.
      pose proof (bv_unsigned_in_range 64 hw) as RHW. unfold bv_modulus in RHW. cbn in RHW.
      iprefix.
      carve_frame 384%nat ST.
      do 10 lstep.
      (* [comment removed for export] *)
      apply (rw_cells_split_CB rsegs _ _ [] 352 _ _ [48; 304]%nat) in FR; [|reflexivity]. cbn [mk_CB_cells app] in FR.
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in FR. destruct FR as [FRlo FR]. cbn [cells_size csize Nat.add] in FR.
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in FR. destruct FR as [AUX FRhi]. cbn [cells_size csize Nat.add] in FRhi.
      change (Z.of_nat 48) with 48%Z in *. change (Z.of_nat 304) with 304%Z in *.
      replace (bv_unsigned sp + -384 + 48)%Z with (bv_unsigned sp + -336)%Z in AUX by lia.
      replace (bv_unsigned sp + -384 + 48 + 304)%Z with (bv_unsigned sp + -32)%Z in FRhi by lia.
      lstep. call (rmemset_specZ (bv_unsigned sp + -336) 304 0); [exact AUX | exact MI | reflexivity | reflexivity | reflexivity | lia | lia | lia |].
      rename POST into AUX. change (Z.to_nat 304) with 304%nat in AUX. try rename MI0 into MI.
      apply (rw_cells_recast rsegs _ _ _ (repeat (C8 z64) 38)) in AUX;
        [| cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity]. cbn [repeat] in AUX.
      (* [comment removed for export] *)
      lstep. lstep. lstep.
      eapply (renvp_count_loop eps); [exact EPS | exact ENV |].
      (* [comment removed for export] *)
      lstep. lstep. lstep.
      pose proof ENV as AUXB. apply bytes_at_app in AUXB. destruct AUXB as [_ AUXB].
      apply bytes_at_app in AUXB. destruct AUXB as [_ AUXB]. rewrite u64s_length, length_le8 in AUXB.
      replace (E + Z.of_nat (8 * length eps) + Z.of_nat 8)%Z with AUXV in AUXB by lia.
      unfold pauxv in AUXB. rewrite RS in AUXB. cbn [app] in AUXB.
      ldaux AUXB 0%nat. lstep. if_false. lstep. lstep. lstep. lstep.
      (* [comment removed for export] *)
      exact (rinit_libc_nrs_a RS tp m1 ENV STR RND G2 HW SI TDC MT DS GU GOT3 GG GD MU WM RSP EB PB RB RHW ST junk FRlo FRhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI AUX ENVC LC AUXB).
  Qed.
End RInitLibc.

