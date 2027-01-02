(*                       r2 PLAIN ARM 8, the machine pieces of THE EXTRA FIELD, THE NAME, THE COMMENT, THE LIBRARY CALL
   AND THE NOTE,                 11-15 texts                          (dh_x0 .. dh_x3, dh_xj) and P_dhdrO_nm.v (dh_n0,
   dh_n1, dh_c0, dh_c1, dh_i0, dh_j0, dh_j1;       ) to the r2 pin, symbol plus offset only.
   r2 listing (                            ):
     +0x3684 mv s11,s10 ; mv s10,s3 ; add a0,sp,520 ; li a1,256 ; add a2,sp,1168 ; jal dsl_take                   (dh_x0)
     +0x369c ld s2,1168(sp) ; lui a1,0x10 ; bltu a1,s2 -> +0x3718 ; mv s3,a0 ; ld a0,704(sp) ; add s5,s2,16 ;
             add a0,a0,s5 ; lui a1,0x400 ; bltu a1,a0 -> +0x3718 ; mv a0,s5 ; jal tramp_alloc_raw_malloc           (dh_x1)
     +0x36c8 beqz a0 -> +0x3718 ; mv s6,a0 ; li a1,0 ; mv a2,s5 ; jal memset ;
     +0x36dc ld a0,696(sp) ; sd s5,8(s6) ; sd a0,0(s6) ; ld a0,704(sp) ; add a0,a0,s5 ; sd s6,696(sp) ;
             sd a0,704(sp) ; add s6,s6,16 ; beqz s2 -> +0x3710 ; mv a0,s6 ; mv a1,s3 ; mv a2,s2 ; jal memcpy     (dh_x2)
     +0x3710 sd s6,40(s0) ; sw s2,48(s0)                                                                         (dh_x3)
     +0x3718 lw a0,1100(sp) ; ld s6,208(sp) (the band's cfg) ; li s5,1 ; mv s3,s10 ; mv s10,s11 ; +0x372c           (dh_xj)
     +0x372c beqz a0 ; lw a1,1096(sp) ; addw a0,a0,-1 ; j +0x3760 ; and a2,a1,1 ; srlw a1,a1,1 ; sw a1,1096(sp) ;
             sw a0,1100(sp) ; beqz a2 -> +0x3784 ; add a0,sp,520 ; jal dsl_cstr                                  (dh_n0)
     +0x377c sd a0,56(s0) ; lw a0,1100(sp)                                                                       (dh_n1)
     +0x3784 bnez a0 -> +0x3a50 ; lw a1,1096(sp) ; add a0,a0,-1 ; and a2,a1,1 ; srlw a1,a1,1 ; sw a1,1096(sp) ;
             sw a0,1100(sp) ; beqz a2 -> +0x3a78 ; add a0,sp,520 ; jal dsl_cstr                                  (dh_c0)
     +0x3a74 sd a0,72(s0)                                                                                        (dh_c1)
     +0x3a78 mv a0,s4 ; mv a1,s1 ; jal deflateSetHeader                                                          (dh_i0)
     +0x3a84 mv s1,a0 ; lbu a0,280(sp) ; lw a3,48(s0) ; ld a1,56(s0) ; ld a5,72(s0) ; lw a6,84(s0) ; add a2,a0,-64 ;
             snez a4,a1 ; snez a5,a5 ; auipc ; add a1 = the format ; add a0,sp,520 ; sd s1,0(sp) ; mv a7,s8 ;
             jal dsl_note                                                                                        (dh_j0)
     +0x3ac0 snez s11,s1 ; +0x3ac4 = the landing (A8M_head.dh_land)                                              (dh_j1)
   r2 register roles [11-15]: len s2 [s1], the slice s3 [s2], len + 16 s5 [s3], the copy s6 [s6], the block s0 [s8],
   the struct s1 [s0], rc s1 [s0], the stream s4 [s5], rewound s8 [s4]. r2 also saves s10 (cfg_len) in s11 and s3 (the
   op index) in s10 around dsl_take and restores s3, s10, s5 := 1 and s6 := the band's cfg at the join [11-15: s3 only,
   s6 := the band's statics]. The format's address is AddrP's name for the string (a_target_run_90).
   RAW MACHINE LEVEL: no model, no invariant, no Section. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8_pure A8M_head A8M_rd A8M_mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P8_RET_TK : Z := (addr! (AddrP.f_target_run + 0x369c)).     (** ra of the jal dsl_take *)
Definition P8_RET_XM : Z := (addr! (AddrP.f_target_run + 0x36c8)).     (** ra of the dup's jal tramp_alloc_raw_malloc *)
Definition P8_RET_XS : Z := (addr! (AddrP.f_target_run + 0x36dc)).     (** ra of the dup's jal memset *)
Definition P8_XST : Z := (addr! (AddrP.f_target_run + 0x3710)).        (** ra of the jal memcpy: the two stores *)
Definition P8_XJ : Z := (addr! (AddrP.f_target_run + 0x3718)).         (** the extra field's join *)
Definition P8_RET_C1 : Z := (addr! (AddrP.f_target_run + 0x377c)).     (** ra of the name's jal dsl_cstr *)
Definition P8_CMF : Z := (addr! (AddrP.f_target_run + 0x3784)).        (** the comment flag *)
Definition P8_RET_C2 : Z := (addr! (AddrP.f_target_run + 0x3a74)).     (** ra of the comment's jal dsl_cstr *)
Definition P8_SETH : Z := (addr! (AddrP.f_target_run + 0x3a78)).       (** the call of deflateSetHeader *)
Definition P8_RET_SH : Z := (addr! (AddrP.f_target_run + 0x3a84)).     (** ra of the jal deflateSetHeader *)
Definition P8_RET_NT : Z := (addr! (AddrP.f_target_run + 0x3ac0)).     (** ra of the jal dsl_note *)
Definition P8_FMT : Z := AddrP.a_target_run_90.                         (** "def_header wb=%d xlen=%u name=%d comm..." *)

(** a branch whose side lia decides *)
Local Ltac auto_br := let B := fresh "B" in first [br_t B; clear B | br_f B; clear B].

(* ===================================================================== *)
(** ** the extra field                                                   *)
(* ===================================================================== *)
(** +0x3684: s11 := s10 ; s10 := s3 ; dsl_take(V, 256, sp + 1168) *)
Lemma dh_x0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_TK) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 256)
                   (Z_to_bv 64 (SP + 1168)) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x19 x26 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_take) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_XTR) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P8_XTR, P8_RET_TK in *.
  do 6 zstep. exact K.
Qed.

(** +0x369c: back from dsl_take (a0 = the slice's address, the length in the word at sp + 1168): the two cap tests of
    the inlined dup ; a0 := len + 16 ; the call of tramp_alloc_raw_malloc. The cap's refusal goes to the join. *)
Lemma dh_x1 : forall (Q : machine_state -> Prop) (SP pa len : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= len <= 256 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> mv_live v <= 4194304 ->
  rw_cells psegs m (SP + 1168) [C8 (Z_to_bv 64 len)] ->
  (* exit R: the live cap refuses: the join *)
  (forall (y10 y11 : word), 4194304 < mv_live v + (16 + len) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 len) (Z_to_bv 64 pa) x20 (Z_to_bv 64 (len + 16)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_XJ) fc None m (seg_rom psegs))) ->
  (* exit M: at tramp_alloc_raw_malloc's entry with a0 = len + 16 *)
  (forall (y11 : word), mv_live v + (16 + len) <= 4194304 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_XM) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (len + 16)) y11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 len) (Z_to_bv 64 pa) x20 (Z_to_bv 64 (len + 16)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pa) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RET_TK) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB LR V WF LIVE LC KR KM.
  unfold P8_RET_TK, P8_RET_XM, P8_XJ in *.
  pose proof (wf_live v WF) as RL. unfold zu64 in RL.
  vat_open V.
  (* ld s2,1168(sp) ; lui a1,0x10 ; bltu a1,s2 (len <= 65536: no) *)
  zstep. zstep. zstep. br_f B0. clear B0.
  (* mv s3,a0 ; ld a0,704(sp) ; add s5,s2,16 ; add a0,a0,s5 ; lui a1,0x400 ; bltu a1,a0 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z_le_gt_dec (mv_live v + (16 + len)) 4194304) as [OK|BIG].
  - br_f B1. clear B1.
    (* mv a0,s5 ; jal tramp_alloc_raw_malloc *)
    zstep. zstep. eapply KM. exact OK.
  - br_t B1. clear B1. eapply KR. clear - BIG. lia.
Qed.

(** +0x36c8: back from malloc (a0 = the block A2, or 0): the NULL test ; memset(A2, 0, len + 16) ; the block's two
    header words and V's arena / live ; s6 := A2 + 16 ; then memcpy(A2 + 16, the slice, len) unless len = 0 *)
Lemma dh_x2 : forall (Q : machine_state -> Prop) (SP pa len A2 : Z) (v : vmc) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= A2 < 2^64 -> 0 <= len <= 256 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  (A2 <> 0 -> rw_cells psegs m A2 [CB (Z.to_nat (16 + len)) junk] /\ A2 + (16 + len) <= SP) ->
  (* exit G: no grant: the join, every register as it came *)
  (A2 = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_XM) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A2) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 len) (Z_to_bv 64 pa) x20 (Z_to_bv 64 (len + 16)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_XJ) fc None m (seg_rom psegs))) ->
  (* exit Z: granted, the slice is empty: at the two stores *)
  (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word), A2 <> 0 -> len = 0 ->
     VAT psegs m' (SP + 520) (set_arena v A2 (mv_live v + (16 + len))) ->
     rw_cells psegs m' A2 [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + len))] ->
     rw_cells psegs m' (A2 + 16) [CB (Z.to_nat len) (repeat (Z_to_bv 8 0) (Z.to_nat len))] ->
     munch [(A2, A2 + (16 + len)); (SP + 520 + 176, SP + 520 + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_XS) (Z_to_bv 64 SP) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 len) (Z_to_bv 64 pa) x20 (Z_to_bv 64 (16 + len)) (Z_to_bv 64 (A2 + 16)) x23 x24 x25 x26 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 P8_XST) fc None m' (seg_rom psegs))) ->
  (* exit C: granted, at memcpy's entry: a0 = A2 + 16, a1 = the slice, a2 = len *)
  (forall (m' : word -> option byte) (y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word), A2 <> 0 -> len <> 0 ->
     VAT psegs m' (SP + 520) (set_arena v A2 (mv_live v + (16 + len))) ->
     rw_cells psegs m' A2 [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + len))] ->
     rw_cells psegs m' (A2 + 16) [CB (Z.to_nat len) (repeat (Z_to_bv 8 0) (Z.to_nat len))] ->
     munch [(A2, A2 + (16 + len)); (SP + 520 + 176, SP + 520 + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_XST) (Z_to_bv 64 SP) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 pa)
                      (Z_to_bv 64 len) y13 y14 y15 y16 y17
                      (Z_to_bv 64 len) (Z_to_bv 64 pa) x20 (Z_to_bv 64 (16 + len)) (Z_to_bv 64 (A2 + 16)) x23 x24 x25 x26 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 AddrP.f_memcpy) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_XM) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A2) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 len) (Z_to_bv 64 pa) x20 (Z_to_bv 64 (len + 16)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RET_XM) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB AR LR V WF MI BLK KG KZ KC.
  unfold P8_RET_XM, P8_RET_XS, P8_XST, P8_XJ, P_MEMSET in *.
  pose proof (wf_live v WF) as RL. pose proof (wf_arena v WF) as RA. unfold zu64 in RL, RA.
  (* beqz a0 *)
  zstep.
  destruct (Z.eq_dec A2 0) as [AZ|ANZ].
  { subst A2. br_t B0. clear B0. apply KG. reflexivity. }
  br_f B0. clear B0.
  destruct (BLK ANZ) as [BK ASP]. clear BLK.
  pose proof (munch_refl [(A2, A2 + (16 + len)); (SP + 520 + 176, SP + 520 + 192)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s6,a0 ; li a1,0 ; mv a2,s5 ; jal memset *)
  zstep. zstep. zstep. zstep.
  vat_open V.
  replace (len + 16) with (16 + len) by lia.
  call (memset_specZ A2 0 (16 + len)); [lia| lia| lia| lia| exact BK| exact MI|].
  rename MI0 into MI.
  apply zero_block_splitO in POST; [| lia]. destruct POST as [BH BP].
  (* ld a0,696(sp) ; sd s5,8(s6) ; sd a0,0(s6) ; ld a0,704(sp) ; add a0,a0,s5 ; sd s6,696(sp) ; sd a0,704(sp) ; add s6,s6,16 ; beqz s2 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec len 0) as [L0|LN].
  - br_t B1. clear B1.
    eapply KZ; [exact ANZ| exact L0| unfold set_arena; vat_close; exact V| exact BH| exact BP| exact MU| exact WM| exact MI].
  - br_f B1. clear B1.
    (* mv a0,s6 ; mv a1,s3 ; mv a2,s2 ; jal memcpy *)
    zstep. zstep. zstep. zstep.
    eapply KC; [exact ANZ| exact LN| unfold set_arena; vat_close; exact V| exact BH| exact BP| exact MU| exact WM| exact MI].
Qed.

(** +0x3710: the extra pointer and its length into the struct *)
Lemma dh_x3 : forall (Q : machine_state -> Prop) (SP A q len ex xl nm cm : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP -> mem_inv psegs m ->
  VAT psegs m (SP + 520) v ->
  rw_cells psegs m (A + 40) (midT ex xl nm cm) ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) v ->
     rw_cells psegs m' (A + 40) (midT q len nm cm) ->
     munch [(A + 40, A + 52)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 len) x19 x20 x21 (Z_to_bv 64 q) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_XJ) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 len) x19 x20 x21 (Z_to_bv 64 q) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_XST) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP MI V HC K.
  unfold P8_XST, P8_XJ, midT in *.
  pose proof (munch_refl [(A + 40, A + 52)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* sd s6,40(s0) ; sw s2,48(s0) *)
  zstep. zstep.
  eapply K; [vat_close; eassumption| exact HC| exact MU| exact WM| eassumption].
Qed.

(** +0x3718: the join: a0 := nbits ; s6 := the band's cfg ; s5 := 1 ; s3 := s10 ; s10 := s11 ; on to the name flag *)
Lemma dh_xj : forall (Q : machine_state -> Prop) (SP af rep : Z) (k : pconst) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  VAT psegs m (SP + 520) v -> flag_ok v -> PCONSTS m SP k af rep ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_nbits v)) x11 x12 x13 x14 x15 x16 x17
                   x18 x26 x20 (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) x23 x24 x25 x27 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_NMF) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_XJ) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V FOK BD K.
  unfold P8_XJ, P8_NMF in *.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in BD. destruct BD as [BD BP].
  destruct FOK as [Rb Rn].
  vat_open V.
  (* lw a0,1100(sp) ; ld s6,208(sp) ; li s5,1 ; mv s3,s10 ; mv s10,s11 *)
  zstep. rewrite (sx32_small (mv_nbits v)) by lia. zstep. zstep. zstep. zstep.
  exact K.
Qed.

(* ===================================================================== *)
(** ** pure facts (P_dhdrO_nm.v, same names)                             *)
(* ===================================================================== *)
Lemma land1_rangeO : forall b, 0 <= b < 256 -> 0 <= Z.land b 1 <= 1.
Proof.
  intros b Hb.
  pose proof (byte_cases (fun c => ((0 <=? Z.land c 1) && (Z.land c 1 <=? 1))%bool) ltac:(vm_compute; reflexivity) b Hb) as E.
  apply andb_prop in E. destruct E as [E1 E2]. apply Z.leb_le in E1, E2. split; assumption.
Qed.

Lemma wb_of_lbu64 : forall hnv, bv_unsigned (Z_to_bv 8 hnv) + -64 = DslZlib.WB_OF hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  lia.
Qed.

Lemma snez_ptrO : forall q, 0 <= q < 2^64 -> Z.b2z (0 <? Z.land q 18446744073709551615) = (if q =? 0 then 0 else 1).
Proof.
  intros q Hq. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
  destruct (Z.eqb_spec q 0) as [->|NE]; [reflexivity|]. destruct (Z.ltb_spec 0 q); [reflexivity| lia].
Qed.
Lemma snez_ptrO2 : forall q, 0 <= q < 2^64 -> Z.b2z (0 <? q) = (if q =? 0 then 0 else 1).
Proof.
  intros q Hq. destruct (Z.eqb_spec q 0) as [->|NE]; [reflexivity|]. destruct (Z.ltb_spec 0 q); [reflexivity| lia].
Qed.

(* ===================================================================== *)
(** ** the name                                                          *)
(* ===================================================================== *)
(** +0x372c: the name flag out of the reservoir (a0 = nbits <> 0) ; flag = 0 -> the comment flag ; else dsl_cstr(V) *)
Lemma dh_n0 : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  VAT psegs m (SP + 520) v -> flag_ok v -> mv_nbits v <> 0 -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y11 y12 : word), Z.land (mv_bits v) 1 = 0 ->
     VAT psegs m' (SP + 520) (set_bits v (Z.shiftr (mv_bits v) 1) (mv_nbits v + -1)) ->
     mem_inv psegs m' -> munch [(SP + 520 + 576, SP + 520 + 584)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_nbits v + -1)) y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_CMF) fc None m' (seg_rom psegs))) ->
  (forall (m' : word -> option byte) (y11 y12 : word), Z.land (mv_bits v) 1 <> 0 ->
     VAT psegs m' (SP + 520) (set_bits v (Z.shiftr (mv_bits v) 1) (mv_nbits v + -1)) ->
     mem_inv psegs m' -> munch [(SP + 520 + 576, SP + 520 + 584)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_C1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_cstr) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_nbits v)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_NMF) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V FOK NZ MI KZ KC.
  unfold P8_NMF, P8_CMF, P8_RET_C1 in *.
  destruct FOK as [Rb Rn].
  pose proof (land1_rangeO (mv_bits v) Rb) as RF.
  assert (E1 : bv_swrap 32 (mv_nbits v + -1) = mv_nbits v + -1) by (apply swrap32_id; lia).
  assert (E2 : bv_swrap 32 (Z.shiftr (bv_wrap 32 (mv_bits v)) 1) = Z.shiftr (mv_bits v) 1) by (apply srliw1_small; lia).
  pose proof (munch_refl [(SP + 520 + 576, SP + 520 + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* beqz a0 (no) *)
  zstep. br_f B0. clear B0.
  (* lw a1,1096(sp) ; addw a0,a0,-1 ; j ; and a2,a1,1 ; srlw a1,a1,1 ; sw a1,1096(sp) ; sw a0,1100(sp) ; beqz a2 *)
  zstep. rewrite (sx32_small (mv_bits v)) by lia. zstep. rewrite ?E1. zstep. zstep. zstep. rewrite ?E2. zstep. zstep. zstep.
  rewrite ?E1, ?E2 in V |- *.
  destruct (Z.eq_dec (Z.land (mv_bits v) 1) 0) as [FZ|FNZ].
  - rewrite FZ. auto_br.
    eapply KZ; [exact FZ| vat_close; eassumption| eassumption| exact MU| exact WM].
  - auto_br.
    (* add a0,sp,520 ; jal dsl_cstr *)
    zstep. zstep.
    eapply KC; [exact FNZ| vat_close; eassumption| eassumption| exact MU| exact WM].
Qed.

(** +0x377c: back from dsl_cstr (a0 = the string, or 0): the name pointer into the struct ; a0 := nbits *)
Lemma dh_n1 : forall (Q : machine_state -> Prop) (SP A q ex xl nm cm : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP ->
  VAT psegs m (SP + 520) v -> flag_ok v -> mem_inv psegs m ->
  rw_cells psegs m (A + 40) (midT ex xl nm cm) ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) v -> rw_cells psegs m' (A + 40) (midT ex xl q cm) -> mem_inv psegs m' ->
     munch [(A + 56, A + 64)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (mv_nbits v)) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_CMF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RET_C1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP V FOK MI HC K.
  unfold P8_RET_C1, P8_CMF, midT in *.
  destruct FOK as [Rb Rn].
  pose proof (munch_refl [(A + 56, A + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* sd a0,56(s0) ; lw a0,1100(sp) *)
  zstep. zstep. rewrite (sx32_small (mv_nbits v)) by lia.
  eapply K; [vat_close; eassumption| exact HC| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** the comment                                                       *)
(* ===================================================================== *)
(** +0x3784: the comment flag out of the reservoir (a0 = nbits <> 0) ; flag = 0 -> the library call ; else dsl_cstr(V) *)
Lemma dh_c0 : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  VAT psegs m (SP + 520) v -> flag_ok v -> mv_nbits v <> 0 -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word), Z.land (mv_bits v) 1 = 0 ->
     VAT psegs m' (SP + 520) (set_bits v (Z.shiftr (mv_bits v) 1) (mv_nbits v + -1)) ->
     mem_inv psegs m' -> munch [(SP + 520 + 576, SP + 520 + 584)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_SETH) fc None m' (seg_rom psegs))) ->
  (forall (m' : word -> option byte) (y11 y12 : word), Z.land (mv_bits v) 1 <> 0 ->
     VAT psegs m' (SP + 520) (set_bits v (Z.shiftr (mv_bits v) 1) (mv_nbits v + -1)) ->
     mem_inv psegs m' -> munch [(SP + 520 + 576, SP + 520 + 584)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_cstr) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_nbits v)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_CMF) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V FOK NZ MI KZ KC.
  unfold P8_CMF, P8_SETH, P8_RET_C2 in *.
  destruct FOK as [Rb Rn].
  pose proof (land1_rangeO (mv_bits v) Rb) as RF.
  assert (E2 : bv_swrap 32 (Z.shiftr (bv_wrap 32 (mv_bits v)) 1) = Z.shiftr (mv_bits v) 1) by (apply srliw1_small; lia).
  pose proof (munch_refl [(SP + 520 + 576, SP + 520 + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* bnez a0 (yes) *)
  zstep. br_t B0. clear B0.
  (* +0x3a50: lw a1,1096(sp) ; add a0,a0,-1 ; and a2,a1,1 ; srlw a1,a1,1 ; sw a1,1096(sp) ; sw a0,1100(sp) ; beqz a2 *)
  zstep. rewrite (sx32_small (mv_bits v)) by lia. zstep. zstep. zstep. rewrite ?E2. zstep. zstep. zstep.
  rewrite ?E2 in V |- *.
  destruct (Z.eq_dec (Z.land (mv_bits v) 1) 0) as [FZ|FNZ].
  - rewrite FZ. auto_br.
    eapply KZ; [exact FZ| vat_close; eassumption| eassumption| exact MU| exact WM].
  - auto_br.
    (* add a0,sp,520 ; jal dsl_cstr *)
    zstep. zstep.
    eapply KC; [exact FNZ| vat_close; eassumption| eassumption| exact MU| exact WM].
Qed.

(** +0x3a74: back from dsl_cstr (a0 = the string, or 0): the comment pointer into the struct *)
Lemma dh_c1 : forall (Q : machine_state -> Prop) (SP A q ex xl nm cm : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP ->
  VAT psegs m (SP + 520) v -> mem_inv psegs m ->
  rw_cells psegs m (A + 40) (midT ex xl nm cm) ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) v -> rw_cells psegs m' (A + 40) (midT ex xl nm q) -> mem_inv psegs m' ->
     munch [(A + 72, A + 80)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_SETH) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RET_C2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP V MI HC K.
  unfold P8_RET_C2, P8_SETH, midT in *.
  pose proof (munch_refl [(A + 72, A + 80)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* sd a0,72(s0) *)
  zstep.
  eapply K; [vat_close; eassumption| exact HC| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** the library call and the note                                     *)
(* ===================================================================== *)
(** +0x3a78: deflateSetHeader(strm = s4, head = s1) *)
Lemma dh_i0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_SH) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x20 x9 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_SETH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P8_SETH, P8_RET_SH in *.
  do 3 zstep. exact K.
Qed.

(** +0x3a84: back from deflateSetHeader (a0 = rc): s1 := rc ; the note's arguments: wb (from the hn byte at sp + 280),
    extra_len, name <> 0, comment <> 0, hcrc, rewound (s8), and rc as the one stack word at 0(sp) *)
Lemma dh_j0 : forall (Q : machine_state -> Prop) (SP A rcz hnv ex xl nm cm hc : Z) (w0 : word) (v : vmc) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP ->
  -2^31 <= rcz < 2^31 -> 0 <= xl < 2^31 -> 0 <= hc < 2^31 -> 0 <= nm < 2^64 -> 0 <= cm < 2^64 ->
  VAT psegs m (SP + 520) v -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegs m SP [C8 w0] ->
  rw_cells psegs m (A + 40) (midT ex xl nm cm) -> rw_cells psegs m (A + 84) [C4 (Z_to_bv 64 hc)] ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) v -> rw_cells psegs m' SP [C8 (Z_to_bv 64 rcz)] ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
     rw_cells psegs m' (A + 40) (midT ex xl nm cm) -> rw_cells psegs m' (A + 84) [C4 (Z_to_bv 64 hc)] ->
     mem_inv psegs m' -> munch [(SP, SP + 8)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_NT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 rcz)
                      (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P8_FMT) (Z_to_bv 64 (DslZlib.WB_OF hnv)) (Z_to_bv 64 xl)
                      (Z_to_bv 64 (if nm =? 0 then 0 else 1)) (Z_to_bv 64 (if cm =? 0 then 0 else 1)) (Z_to_bv 64 hc) x24
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_note) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RET_SH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP RC XLR HCR NMR CMR V MI HN W0 HC HH K.
  unfold P8_RET_SH, P8_RET_NT, P8_FMT, midT in *.
  pose proof (munch_refl [(SP, SP + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* mv s1,a0 ; lbu a0,280(sp) *)
  zstep.
  pose proof (rw_cells_C8_lo _ _ _ HN) as HN1.
  zstep. clear HN1.
  (* lw a3,48(s0) ; ld a1,56(s0) ; ld a5,72(s0) ; lw a6,84(s0) *)
  zstep. rewrite (sx32_small xl) by lia. zstep. zstep. zstep. rewrite (sx32_small hc) by lia.
  (* add a2,a0,-64 ; snez a4,a1 ; snez a5,a5 *)
  zstep. rewrite ?wb_of_lbu64. zstep. zstep.
  rewrite ?(snez_ptrO nm NMR), ?(snez_ptrO cm CMR), ?(snez_ptrO2 nm NMR), ?(snez_ptrO2 cm CMR).
  (* auipc a0 ; add a1 = the format ; add a0,sp,520 ; sd s1,0(sp) ; mv a7,s8 ; jal dsl_note *)
  do 6 zstep.
  eapply K; [vat_close; eassumption| exact W0| exact HN| exact HC| exact HH| eassumption| exact MU| exact WM].
Qed.

(** +0x3ac0: back from the note: s11 := (rc <> 0) ; the arm's landing *)
Lemma dh_j1 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P8_LAND) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RET_NT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P8_RET_NT, P8_LAND in *.
  (* snez s11,s1 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz8 rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.
