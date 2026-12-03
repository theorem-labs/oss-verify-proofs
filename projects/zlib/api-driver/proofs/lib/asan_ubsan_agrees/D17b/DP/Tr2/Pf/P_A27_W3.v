(*                       arm 27 (mutate) on r2 PLAIN, walk part 3.                                       (w2 source)
   memcpy_postZ / memcpy_specZ (l.437-459), zero_block_split' (l.462), tr_M34 (l.480), and P_libwrap.v memset_postZ /
   memset_specZ (l.20-41) (     thin Z-register wrappers of the BUILT r2 D17b/DP/F_memset.memset_spec and F_memcpy.memcpy_spec).
   r2 offsets: malloc's return target_run+0x298c (bnez A), memset call +0x29b4 (ra +0x29b8), header / arena / live
   +0x29b8..+0x29d0, memcpy call +0x29e4 (ra +0x29e8). V's arena word @SPF+696, live @SPF+704 (V+176 / V+184). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_memset F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_mut_lib P_tr_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A27_W1 P_A27_W2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_MEMSET : Z := AddrP.f_memset.
Definition P_MEMCPY : Z := AddrP.f_memcpy.
Definition P27_RA_MEMCPY : Z := (addr! (AddrP.f_target_run + 0x29e8)).

Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_VH_OFF, P_VH_END, P27_SKIP, P27_RA_MALLOC, P27_RA_MEMCPY, P_MEMSET, P_MEMCPY in *.

(** P_libwrap.v l.20 *)
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].

(** P_libwrap.v l.28 *)
Lemma memset_specZ : forall (dst c len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  0 <= dst < 2^64 -> 0 <= len < 2^64 -> dst + len <= 2^64 -> 0 <= c < 2^64 ->
  rw_cells psegs m dst [CB (Z.to_nat len) junk] -> mem_inv psegs m ->
  evt psegs (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 P_MEMSET) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

(** P_tr_M.v l.437 *)
Definition memcpy_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst src len : Z) (bs : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' dst [CB (Z.to_nat len) bs] /\ bytes_at psegs m' src bs.

(** P_tr_M.v l.445 *)
Lemma memcpy_specZ : forall (dst src len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (bs junk : list byte),
  0 <= dst -> dst + len < 2^64 -> 0 <= src -> src + len < 2^64 -> 0 <= len ->
  bytes_at psegs m src bs -> length bs = Z.to_nat len -> rw_cells psegs m dst [CB (Z.to_nat len) junk] ->
  (src + len <= dst \/ dst + len <= src) -> mem_inv psegs m ->
  evt psegs (memcpy_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst src len bs m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 P_MEMCPY) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 DL S0 SL L0 SRC LEN DST SEP MI. unfold P_MEMCPY.
  pose proof (memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m bs junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit src) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]|].
  cbv beta. intros ms' PO. unfold memcpy_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit src) in PO by lia. exact PO.
Qed.

(** zero_block_split' (P_tr_M.v l.462):          's       Tr2/Sp/P_tr_M (   ) *)

(* ====================================================================== *)
(** ** M34: back from malloc (a0 = the block A): len ; memset(A, 0, total) ; header + arena/live ; memcpy(A+16, src, newn) *)
(* ====================================================================== *)
Lemma tr_M34_r2 : forall (Q : machine_state -> Prop) (SPF kf kind p sn mode b2 b3 mask off newn A : Z) (v : vmc) (junk srcb : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  rw_cells psegs m (SPF + 56) [C8 (Z_to_bv 64 b2); C8 (Z_to_bv 64 mask); C8 (Z_to_bv 64 mode)] ->
  rw_cells psegs m A [CB (Z.to_nat (newn + 16)) junk] -> 0 < A -> A + (newn + 16) <= SPF ->
  bytes_at psegs m p srcb -> Z.of_nat (length srcb) = newn -> (p + newn <= A \/ A + (newn + 16) <= p) -> p + newn <= SPF ->
  0 <= kf < 256 -> 0 <= kind < 256 -> 0 <= p -> p + newn < 2^64 -> 0 < sn < 2^64 -> 0 <= mode < 256 ->
  0 <= b2 < 256 -> 0 <= b3 < 256 -> 0 <= mask <= 256 -> 0 <= off < sn -> 0 <= newn <= 65536 -> mv_live v + (newn + 16) <= 4194304 ->
  let len := (b2 + 256 * b3) mod sn + 1 in
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     VAT psegs m' (SPF + 520) (set_arena v A (mv_live v + (newn + 16))) ->
     rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (newn + 16)); CB (Z.to_nat newn) srcb] ->
     rw_cells psegs m' (SPF + 56) [C8 (Z_to_bv 64 b2); C8 (Z_to_bv 64 mask); C8 (Z_to_bv 64 mode)] -> bytes_at psegs m' p srcb ->
     munch [(A, A + (newn + 16)); (SPF + 520 + 176, SPF + 520 + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_MEMCPY) (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 kf) (Z_to_bv 64 (len - 1)) (Z_to_bv 64 (A + 16)) y11 y12 y13 y14 y15 y16 y17
                          (Z_to_bv 64 newn) (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 off) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 A) (Z_to_bv 64 P_FNV_BASIS)
                          (Z_to_bv 64 p) (Z_to_bv 64 len) y28 y29 y30 y31)
                    F (Z_to_bv 64 P27_RA_MEMCPY) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_MALLOC) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 newn) (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 (newn + 16)) (Z_to_bv 64 off) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 mode) (Z_to_bv 64 P_FNV_BASIS)
                       (Z_to_bv 64 p) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_RA_MALLOC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI SV BLK A0 AR SRC SL SEP PSP KFR KIR P0 PN SNR MR B2 B3 MK OFR NR LIVE. cbv zeta. intros K. unf.
  pose proof (wf_live v WF) as RL. pose proof (wf_arena v WF) as RA. unfold zu64 in RL, RA.
  pose proof (munch_refl [(A, A + (newn + 16)); (SPF + 520 + 176, SPF + 520 + 192)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* bnez A (taken) ; mv s8,a0 ; ld a0,56 ; or a0,s1,a0 ; remu s1 ; addi s11 = len ; mv a0,s8 ; li a1,0 ; mv a2,s5 ; jal memset *)
  zstep. br_t Br. clear Br. zstep. zstep. zstep.
  rewrite (Z.mul_comm 256 b3). change 256 with (2 ^ 8) at 1. rewrite ?(lor_pow2 8 b2 b3) by lia. rewrite ?(Z.lor_comm (b3 * 2 ^ 8) b2), ?(lor_pow2 8 b2 b3) by lia.
  replace (b2 + b3 * 2 ^ 8) with (b2 + 256 * b3) by lia.
  zstep. rewrite remu_lit by lia.
  pose proof (Z.mod_pos_bound (b2 + 256 * b3) sn ltac:(lia)) as LR.
  zstep. zstep. zstep. zstep. zstep.
  vat_open V.
  call (memset_specZ A 0 (newn + 16)); [lia| lia| lia| lia| exact BLK| exact MI|].
  rename MI0 into MI.
  change (0 mod 256) with 0 in POST.
  pose proof (zero_block_split' _ A newn ltac:(lia) POST) as [BH BP]. clear POST.
  (* ld arena ; sd size,8(A) ; sd next,0(A) ; ld live ; add ; sd arena ; sd live ; addi s5 = A+16 ; mv a0 ; mv a1 ; mv a2 ; jal memcpy *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  call (memcpy_specZ (A + 16) p newn); [lia| lia| lia| lia| lia| exact SRC| rewrite <- SL, Nat2Z.id; reflexivity| exact BP| lia| exact MI|].
  rename MI0 into MI.
  replace (Z_to_bv 64 ((b2 + 256 * b3) mod sn) : word) with (Z_to_bv 64 ((b2 + 256 * b3) mod sn + 1 - 1) : word) by (f_equal; lia).
  eapply K; [unfold set_arena; vat_close; exact V| | exact SV| | exact MU| exact WM| exact MI].
  - apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (newn + 16))] [CB (Z.to_nat newn) srcb])).
    split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. assumption.
  - assumption.
Qed.
