(*                     (api r2          PLAIN, lps         ): ARM 18 (OP_INF_HEADER) on r2, the machine pieces of THE
   HEADER's GRANT: the arm's own inlined copy of dsl_zalloc(sizeof(gz_header)) = 80 + 16 = 96 bytes.                
   11-15 text D17b/DP/Sp/P_infhdrO_grant.v (              ) with the r2 offsets, frame and registers:
     +0xddc li s11,2 ; bnez a0 ; [j +0x3acc] ; mv s0,a0 ; ld a0,704(sp) (live) ; lui a1,        ;
            ld a2,200(sp) (the band's ZCAP_80) ; add a0,a2,a0 ; add a0,a0,-32 ; addw a1,a1,-1 (ZCAP_CMP) ;
            bgeu a0,a1 ; [j +0x3acc : the cap refuses] ; li a0,96 ; li s2,96 ; jal tramp_alloc_raw_malloc       (oih_s1)
     +0xe18 bnez a0 ; [j +0x3acc] ; mv s1,a0 ; li a2,96 ; li a1,0 ; jal memset ;
     +0xe30 ld a0,696(sp) ; sd s2,8(s1) ; sd a0,0(s1) ; ld a0,704(sp) ; ld a3,536(sp) (pc) ; ld a2,552(sp) (fe) ;
            add a0,a0,96 ; sd s1,696(sp) ; sd a0,704(sp)                                                   (oih_s2)
     +0xe54 the first operand byte's test (A18_rd.v).
   Every way out goes straight to +0x3acc (P_ACCT) with s11 = 2; s4 .. s10 are untouched on these ways.
   r2 changes against 11-15: the block in s1 (11-15: s4), the size 96 in s2 (11-15: s1), V at SPF+520, ZCAP_80 at SPF+200,
   the tail P_ACCT = +0x3acc (11-15: P_T84 = +0x3c84).
   memset: the built r2 contract D17b/DP/F_memset.memset_spec (w2, .vo md5         ), through the 11-15 wrapper
   P_libwrap.memset_specZ (P_libwrap is not built for r2: its 6-line wrapper is restated here with its proof).
   RAW MACHINE LEVEL: no model, no invariant, no Section. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A18_head.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** P_libwrap.memset_specZ (11-15), restated over the built r2 F_memset.memset_spec, same statement, same proof *)
Definition P_MEMSET : Z := AddrP.f_memset.

Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].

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

(** +0xddc: back from want_inf (a0 = the stream word pv): s11 := 2 ; the NULL test ; the live-cap compare of the
    inlined dsl_zalloc (96 = 80 + 16) ; a0 := 96 ; s2 := 96 ; the call of tramp_alloc_raw_malloc. No memory is written. *)
Lemma oih_s1 : forall (Q : machine_state -> Prop) (SP pv af rep : Z) (k : pconst) (v : vmc) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> PCONSTS m SP k af rep -> mv_live v <= 4194304 ->
  (* exit N: no stream: s11 = 2, on to +0x3acc *)
  (pv = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
         F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit R: the live cap refuses: s11 = 2, on to +0x3acc *)
  (forall (y10 y11 y12 : word), pv <> 0 -> 4194304 < mv_live v + 96 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit M: at tramp_alloc_raw_malloc's entry with a0 = 96, s0 = the stream, s2 = 96 *)
  (forall (y11 y12 : word), pv <> 0 -> mv_live v + 96 <= 4194304 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 96)
                      y11 y12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 96) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR V WF BD LIVE KN KR KM.
  unfold P_IH_RET_WI, P_IH_RET_MAL0, P_ACCT in *.
  unfold PCONSTS, const_cells, ZCAP_80, ZCAP_CMP, PDSL_STATICS, P_BAND_OFF, P_PRIME_OFF in BD.
  destruct BD as [BD BDP].
  pose proof (wf_live v WF) as RL. unfold zu64 in RL.
  (* li s11,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B1. clear B1.
    (* j +0x3acc *)
    zstep.
    apply KN. reflexivity.
  - br_t B1. clear B1.
    (* mv s0,a0 ; ld a0,704(sp) ; lui a1 ; ld a2,200(sp) ; add a0,a2,a0 ; add a0,a0,-32 ; addw a1,a1,-1 ; bgeu a0,a1 *)
    zstep. vat_open V. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* the compare is on (live + ZCAP_80 - 32) mod 2^64 against ZCAP_CMP: taken <-> live + 96 <= 4 MiB *)
    if_cases B2; zify_cond B2; change 18446744073709551615 with (Z.ones 64) in B2; rewrite ?Z.land_ones in B2 by lia.
    + assert (C : mv_live v + 96 <= 4194304) by (clear -B2 RL LIVE; Z.div_mod_to_equations; lia).
      (* li a0,96 ; li s2,96 ; jal tramp_alloc_raw_malloc *)
      zstep. zstep. zstep.
      eapply KM; [exact PNZ| exact C].
    + assert (C : 4194304 < mv_live v + 96) by (clear -B2 RL LIVE; Z.div_mod_to_equations; lia).
      (* j +0x3acc *)
      zstep.
      eapply KR; [exact PNZ| exact C].
Qed.

(** +0xe18: back from malloc (a0 = the block A, or 0): the NULL test ; memset(A, 0, 96) ; the block's two header words
    and V's arena / live ; a3 := pc, a2 := fe (the first reader's operands). The NULL way out goes to +0x3acc. *)
Lemma oih_s2 : forall (Q : machine_state -> Prop) (SP A : Z) (v : vmc) (junk : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= A < 2^64 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  (A <> 0 -> rw_cells psegs m A [CB 96 junk] /\ A + 96 <= SP) ->
  (* exit G: no grant: on to +0x3acc, every register as it came *)
  (A = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13
                      x14 x15 x16 x17 (Z_to_bv 64 96) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit H: at the first reader: s1 = the block A (the header is A + 16, zeroed), a0 = the new live, a2 = fe, a3 = pc *)
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y14 y15 y16 y17 y28 y29 y30 y31 : word), A <> 0 ->
     VAT psegs m' (SP + 520) (set_arena v A (mv_live v + 96)) ->
     rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 96); CB 80 (repeat (Z_to_bv 8 0) 80)] ->
     munch [(A, A + 96); (SP + 520 + 176, SP + 520 + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MS0) (Z_to_bv 64 SP) x3 x4 y5 y6 y7 x8 (Z_to_bv 64 A)
                      (Z_to_bv 64 (mv_live v + 96)) y11 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) y14 y15 y16 y17
                      (Z_to_bv 64 96) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 P_IH_RD0) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13
                   x14 x15 x16 x17 (Z_to_bv 64 96) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_RET_MAL0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB AR V WF MI BLK KG KH.
  unfold P_IH_RET_MAL0, P_IH_RET_MS0, P_IH_RD0, P_ACCT, P_MEMSET in *.
  pose proof (wf_live v WF) as RL. pose proof (wf_arena v WF) as RA. unfold zu64 in RL, RA.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec A 0) as [AZ|ANZ].
  { subst A. br_f B0. clear B0. zstep. apply KG. reflexivity. }
  br_t B0. clear B0.
  destruct (BLK ANZ) as [BK ASP]. clear BLK.
  pose proof (munch_refl [(A, A + 96); (SP + 520 + 176, SP + 520 + 192)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s1,a0 ; li a2,96 ; li a1,0 ; jal memset *)
  zstep. zstep. zstep. zstep.
  vat_open V.
  call (memset_specZ A 0 96); [lia| lia| lia| lia| exact BK| exact MI|].
  rename MI0 into MI.
  change (0 mod 256) with 0 in POST.
  pose proof (zero_block_splitIH _ A 80 ltac:(lia) POST) as [BH BP]. clear POST.
  (* ld a0,696(sp) ; sd s2,8(s1) ; sd a0,0(s1) ; ld a0,704(sp) ; ld a3,536(sp) ; ld a2,552(sp) ; add a0,a0,96 ;
     sd s1,696(sp) ; sd a0,704(sp) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply KH; [exact ANZ| unfold set_arena; vat_close; exact V| | exact MU| exact WM| exact MI].
  apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 96)] [CB 80 (repeat (Z_to_bv 8 0) 80)])).
  split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia.
  first [exact BP| assumption].
Qed.
