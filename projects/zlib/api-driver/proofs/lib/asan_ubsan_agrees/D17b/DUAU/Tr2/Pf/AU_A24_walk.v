(*           (               ),            (             ,     ): the r2 MACHINE WALK of ARM 24 (OP_INF_BACK) inlined in
   target_run on the r2 ASAN+UBSAN pin (            api-driver.asan-ubsan, api r2         , lps         ), in the footprint
   model (LibA.ExecF.evtF), over the AU vocabulary (           AddrAU, DAUImg,            ,             ).                
   11-15 Both/DUA/Sp/A_tr_24A.v (tr_IB0A, tr_IB1A, tr_IBXA) and A_tr_24B.v (tr_IB2A .. tr_IB10A) (                     ,
   RULING     ) by symbol plus offset. WALK FIRST: the proof of AU_A24 waits on the AU proof library (    ). Each piece ends
   at a callee's entry (the callee contracts are sites, composed in the proof) or at the re-poison / the accounting tail.
   The r2 AU listing (            dis/target_run.rel.dis; target_run+0x1010 .. +0x1144, +0x2a78 .. +0x2ab4, +0x34f8 .. +0x35e4):
     +0x1010 20 x sb zero (st.i's 14 and c.i's 6 shadow bytes, s7 + 32 .. 45, 50 .. 55) ; mv a0,s10 ; jal dsl_u8     (au24_s0)
     +0x1068 mv s3,a0 ; mv a0,s10 ; jal dsl_flag                                                                    (au24_s1)
     +0x1074 mv s2,a0 ; ld a0,440(s1) ; ld a1,1192(a0) ; li s4,2 ; bnez a1 | j +0x3590 ;
             +0x108c ld a0,408(s1) ; ld a0,1264(a0) ; bnez a0 | j +0x3590 ;
             +0x109c mv s9,s6 ; and s4,s3,7 ; add s4,s4,8 ; lui a2 (8192) ; li a3,2 ; mv a0,s10 ; jal stage_bytes   (au24_s2)
     +0x10b8 mv s3,a0 ; li a2,112 ; ld s6,72(s1) ; mv a0,s6 ; li a1,0 ; jal __asan_memset                          (au24_s3)
     +0x10d0 ld a0,64(s1) ; lbu a0,1384(a0) (fa_ready) ; the two hooks (auipc+add) ; ld a2,408(s1) ; ld a2,1264(a2) ;
             neg ; and ; and ; sd a1,64(s6) ; sd a0,72(s6) ; auipc+add a3 = "1.4" ; li a4,112 ; mv a0,s6 ; mv a1,s4 ;
             jal inflateBackInit_                                                                                   (au24_s4)
     +0x111c bnez a0 -> +0x1124 mv a3,a0 ; auipc+add a1 = fmt ; mv a0,s10 ; mv a2,s4 ; jal dsl_note
             | j +0x2a78 li a2,32 ; ld a0,16(s1) ; li a1,0 ; jal __asan_memset                                      (au24_s5)
     +0x113c li s4,1 ; j +0x358c ; mv s6,s9                                                                         (au24_s5f)
     +0x2a88 ld a0,440(s1) ; ld a0,1192(a0) ; ld s6,24(s1) ; sd a0,0(s6) ; sw s3,8(s6) ; ld a1,472(s1) ; sd a1,40(s6) ;
             beqz s2 -> +0x34f8 li a0,0 ; li a1,0 | li a1,1 ; sw a1,12(s6) ; mv a1,s3 ; j +0x3500 ;
             +0x3500 ld s8,72(s1) ; sd a0,0(s8) ; sw a1,8(s8) ; ib_in / ib_out (auipc+add) ; mv a0,s8 ; mv a2,s6 ;
             mv a4,s6 ; jal inflateBack                                                                             (au24_s6)
     +0x352c mv s5,a0 ; mv a0,s8 ; jal inflateBackEnd                                                               (au24_s7)
     +0x3538 mv a6,a0 ; auipc+add a1 = fmt ; mv a0,s10 ; mv a2,s4 ; mv a3,s3 ; mv a4,s2 ; mv a5,s5 ; jal dsl_note    (au24_s8)
     +0x355c ld a2,16(s6) ; ld a3,24(s6) ; lw a4,32(s6) ; ld a5,40(s6) ; auipc+add a1 = fmt ; mv a0,s10 ; jal dsl_note (au24_s9)
     +0x357c add s5,s5,-1 ; snez s4,s5 ; ld s5,368(s1) ; li s8,1 ; mv s6,s9                                       (au24_s10)
     +0x3590 li a0,-8 ; 20 x sb a0 (the same 20 shadow bytes back to f8) ; falls into +0x35e4 (the accounting tail)  (au24_x)
   Registers (D17b/DUAU/Tr2/ArmStmtA.arm_regsA: s1 = sp = the slot base SP, s7 = shadow_of F (F = ac_fr, the fake frame B
   here), s10 = V, s5 = B + 160, s8 = 1, s6 = op 24 at the entry): s3 = the choice byte b, then in_n; s2 = the flag (pre);
   s4 = wb = (b & 7) + 8, then the code (2 skip, 1 init failure, rc != Z_STREAM_END); s9 = the op word kept across the
   calls; s6 = &st.i = B + 256, then &c.i = B + 400; s8 = &st.i; s5 = inflateBack's rc. Slots (ASpFrame.trslotsA): 16 = B + 408
   (ta_c8), 24 = B + 400 (ta_c), 64 = A_FAR_BASE (+ 1384 = fa_ready), 72 = B + 256 (ta_st), 368 = B + 160, 408 = A_SCW_BASE
   (+ 1264 = sc_win), 440 = A_SCI_BASE (+ 1192 = sc_in), 472 = the FNV basis (ta_fnvb, the ctx's h).
   Strings by content (    ,                over          's              ): "1.4" = AddrAU.d___str__43,
   "inf_back init wb=%d rc=%d\n" = d___str__68, "inf_back wb=%d in=%lu pre=%d rc=%d end=%d\n" = d___str__69,
   "  outn=%lu calls=%lu stopped=%d h=%016llx\n" = d___str__70. Symbol plus offset only. Every proof ends in Qed; nothing is
   assumed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.   (* le1_Z (           's AU port of the 11-15 kit) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** the r2 AU labels of arm 24                                        *)
(* ===================================================================== *)
Definition AU_IB_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x1010)).       (** = ArmStmtA.A_ARM_ENTRY 24 (checked in the proof) *)
Definition AU_IB_RET_U8 : Z := (addr! (AddrAU.f_target_run + 0x1068)).      (** ra of the jal dsl_u8 *)
Definition AU_IB_RET_FLAG : Z := (addr! (AddrAU.f_target_run + 0x1074)).    (** ra of the jal dsl_flag *)
Definition AU_IB_RET_STAGE : Z := (addr! (AddrAU.f_target_run + 0x10b8)).   (** ra of the jal stage_bytes *)
Definition AU_IB_RET_MSET : Z := (addr! (AddrAU.f_target_run + 0x10d0)).    (** ra of __asan_memset(st, 0, 112) *)
Definition AU_IB_RET_INIT : Z := (addr! (AddrAU.f_target_run + 0x111c)).    (** ra of the jal inflateBackInit_ *)
Definition AU_IB_RET_NOTE0 : Z := (addr! (AddrAU.f_target_run + 0x113c)).   (** ra of the init failure's dsl_note *)
Definition AU_IB_RET_MSET2 : Z := (addr! (AddrAU.f_target_run + 0x2a88)).   (** ra of __asan_memset(c + 8, 0, 32) *)
Definition AU_IB_RET_BACK : Z := (addr! (AddrAU.f_target_run + 0x352c)).    (** ra of the jal inflateBack *)
Definition AU_IB_RET_END : Z := (addr! (AddrAU.f_target_run + 0x3538)).     (** ra of the jal inflateBackEnd *)
Definition AU_IB_RET_NOTE1 : Z := (addr! (AddrAU.f_target_run + 0x355c)).   (** ra of the first jal dsl_note *)
Definition AU_IB_RET_NOTE2 : Z := (addr! (AddrAU.f_target_run + 0x357c)).   (** ra of the second jal dsl_note *)
Definition AU_IB_POISON : Z := (addr! (AddrAU.f_target_run + 0x3590)).      (** st.i's / c.i's shadow back to f8 *)
Definition AU_ACCT : Z := (addr! (AddrAU.f_target_run + 0x35e4)).           (** the shared accounting tail *)
Definition AU_IB_VERSION : Z := AddrAU.d___str__43.    (** "1.4" *)
Definition AU_FMT_IB_INIT : Z := AddrAU.d___str__68.   (** "inf_back init wb=%d rc=%d\n" *)
Definition AU_FMT_IB_WB : Z := AddrAU.d___str__69.     (** "inf_back wb=%d in=%lu pre=%d rc=%d end=%d\n" *)
Definition AU_FMT_IB_OUTN : Z := AddrAU.d___str__70.   (** "  outn=%lu calls=%lu stopped=%d h=%016llx\n" *)

(** the 24 shadow bytes [shadow_of B + 32, shadow_of B + 56) of st.i (14), the redzone between (4) and c.i (6): closed as
    ASpFrame.fkband_sh has them (out of scope), open inside the arm *)
Definition ib_sh_closed : list Z := repeat 0xf8 14 ++ repeat 0xf2 4 ++ repeat 0xf8 6.
Definition ib_sh_open : list Z := repeat 0 14 ++ repeat 0xf2 4 ++ repeat 0 6.
Definition ib_cells (l : list Z) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell := map (fun v => C1 (Z_to_bv 8 v)) l.

Lemma ib_sh_closed_band : ib_sh_closed = firstn 24 (skipn 28 ASpFrame.fkband_sh).
Proof. reflexivity. Qed.

(** (11-15 P_ibackO_head.ib_land64_nzO, unchanged) *)
Lemma land64_nzA : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP vA B : Z).
  Let SB : Z := shadow_of B.

  (* =================================================================== *)
  (** [au24_s0] + 0x1010: st.i's and c.i's 20 shadow bytes f8 -> 00 ; a0 = V ; jal dsl_u8 *)
  (* =================================================================== *)
  Lemma au24_s0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 56 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 32) (ib_cells ib_sh_closed) -> LibA.ExecF.rng RNG (SB + 32) 24 ->
    (forall m', munch [(SB + 32, SB + 56)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 32) (ib_cells ib_sh_open) ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_IB_RET_U8) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C RC K. unfold AU_IB_ENTRY, AU_IB_RET_U8 in *.
    pose proof (munch_refl [(SB + 32, SB + 56)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold ib_cells, ib_sh_closed in C. cbn [map repeat app] in C.
    (* 20 x sb zero,k(s7), in two sentences (      shorter runs) *)
    do 10 zstep.
    do 10 zstep.
    (* mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep.
    eapply K; [exact MU| exact WM| assumption|].
    unfold ib_cells, ib_sh_open. cbn [map repeat app].
    eapply (Stdio_pure.rw_cells_recast psegs); [exact C| cbn; repeat split; reflexivity| vm_compute; reflexivity| reflexivity].
  Qed.

  (* =================================================================== *)
  (** [au24_s1] + 0x1068, back from dsl_u8 (a0 = the byte b): s3 = b ; a0 = V ; jal dsl_flag *)
  (* =================================================================== *)
  Lemma au24_s1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (b : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_IB_RET_FLAG) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz b) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_flag) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz b) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_RET_U8) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros BR K. unfold AU_IB_RET_U8, AU_IB_RET_FLAG in *.
    (* mv s3,a0 ; mv a0,s10 ; jal dsl_flag *)
    zstep. zstep. zstep. exact K.
  Qed.

  (* =================================================================== *)
  (** [au24_s2] + 0x1074, back from dsl_flag (a0 = the flag fl): s2 = fl ; s4 = 2 ; sc_in NULL or sc_win NULL -> the
      re-poison (SKIP) ; else s9 = s6 (the op word) ; s4 = wb = (b & 7) + 8 ; stage_bytes(V, sc_in, 8192, K_ZBUF) *)
  (* =================================================================== *)
  Lemma au24_s2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (fl b SCI SCW Din Dwin : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= fl < 2^64 -> 0 <= b < 256 -> 0 <= SP -> SP + 480 <= 2^64 ->
    0 <= SCI -> SCI + 1200 <= 2^64 -> 0 <= SCW -> SCW + 1272 <= 2^64 -> 0 <= Din < 2^64 -> 0 <= Dwin < 2^64 ->
    mem_inv psegs m ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz Din)] ->
    rw_cells psegs m (SP + 408) [C8 (wz SCW)] -> rw_cells psegs m (SCW + 1264) [C8 (wz Dwin)] ->
    LibA.ExecF.rng RNG (SP + 440) 8 -> LibA.ExecF.rng RNG (SCI + 1192) 8 ->
    LibA.ExecF.rng RNG (SP + 408) 8 -> LibA.ExecF.rng RNG (SCW + 1264) 8 ->
    (* a buffer missing: SKIP (s4 = 2) *)
    ((Din = 0 \/ Dwin = 0) -> forall y10 y11 : word,
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz fl) (wz b) (wz 2) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AU_IB_POISON) fc None m (seg_rom psegs))) ->
    (* both there: stage_bytes(V, sc_in, 8192, 2) *)
    (Din <> 0 -> Dwin <> 0 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_IB_RET_STAGE) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz Din) (wz 8192) (wz 2)
                                 x14 x15 x16 x17 (wz fl) (wz b) (wz (Z.land b 7 + 8)) x21 x22 (wz SB) x24 x22 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_stage_bytes) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz fl) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz b) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_RET_FLAG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros FLR BR SP0 SPB SCI0 SCIB SCW0 SCWB DINR DWR MI S440 SIN S408 SWIN R440 RIN R408 RWIN KS KG.
    unfold AU_IB_RET_FLAG, AU_IB_RET_STAGE, AU_IB_POISON in *.
    (* mv s2,a0 ; ld a0,440(s1) ; ld a1,1192(a0) ; li s4,2 ; bnez a1 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec Din 0) as [D0|DN].
    - (* sc_in NULL: j + 0x3590 *)
      subst Din. brF_f B0. try clear B0. zstep.
      exact (KS (or_introl eq_refl) _ _).
    - brF_t B0. try clear B0.
      (* ld a0,408(s1) ; ld a0,1264(a0) ; bnez a0 *)
      zstep. zstep. zstep.
      destruct (Z.eq_dec Dwin 0) as [W0|WN].
      + subst Dwin. brF_f B1. try clear B1. zstep.
        exact (KS (or_intror eq_refl) _ _).
      + brF_t B1. try clear B1.
        (* mv s9,s6 ; and s4,s3,7 ; add s4,s4,8 ; lui a2,0x2 ; li a3,2 ; mv a0,s10 ; jal stage_bytes *)
        do 7 zstep.
        exact (KG DN WN).
  Qed.

  (* =================================================================== *)
  (** [au24_s3] + 0x10b8, back from stage_bytes (a0 = in_n): s3 = in_n ; s6 = &st.i = B + 256 ;
      __asan_memset(st, 0, 112) *)
  (* =================================================================== *)
  Lemma au24_s3 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (inn : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= inn < 2^64 -> 0 <= SP -> SP + 480 <= 2^64 -> 0 <= B -> B + 2048 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 72) [C8 (wz (B + 256))] -> LibA.ExecF.rng RNG (SP + 72) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_IB_RET_MSET) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz (B + 256)) (wz 0) (wz 112) x13 x14
                              x15 x16 x17 x18 (wz inn) x20 x21 (wz (B + 256)) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f___asan_memset) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz inn) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_RET_STAGE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros INR SP0 SPB B0 BB MI S72 R72 K. unfold AU_IB_RET_STAGE, AU_IB_RET_MSET in *.
    (* mv s3,a0 ; li a2,112 ; ld s6,72(s1) ; mv a0,s6 ; li a1,0 ; jal __asan_memset *)
    do 6 zstep. exact K.
  Qed.

  (* =================================================================== *)
  (** [au24_s4] + 0x10d0, back from __asan_memset(st, 0, 112): zalloc / zfree = the hooks (masked by fa_ready = 1) into
      st ; inflateBackInit_(st, wb, sc_win, "1.4", 112) *)
  (* =================================================================== *)
  Lemma au24_s4 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (wb FAR SCW Dwin : Z) (w0 w1 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= wb < 2^64 -> 0 <= SP -> SP + 480 <= 2^64 -> 0 <= B -> B + 2048 <= 2^64 ->
    0 <= FAR -> FAR + 1392 <= 2^64 -> 0 <= SCW -> SCW + 1272 <= 2^64 -> 0 <= Dwin < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 64) [C8 (wz FAR)] -> rw_cells psegs m (FAR + 1384) [C1 (Z_to_bv 8 1)] ->
    rw_cells psegs m (SP + 408) [C8 (wz SCW)] -> rw_cells psegs m (SCW + 1264) [C8 (wz Dwin)] ->
    rw_cells psegs m (B + 320) [C8 w0; C8 w1] ->
    LibA.ExecF.rng RNG (SP + 64) 8 -> LibA.ExecF.rng RNG (FAR + 1384) 1 ->
    LibA.ExecF.rng RNG (SP + 408) 8 -> LibA.ExecF.rng RNG (SCW + 1264) 8 -> LibA.ExecF.rng RNG (B + 320) 16 ->
    (forall m', munch [(B + 320, B + 336)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (B + 320) [C8 (wz AddrAU.f_fa_zalloc_hook); C8 (wz AddrAU.f_fa_zfree_hook)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_IB_RET_INIT) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz (B + 256)) (wz wb) (wz Dwin)
                                 (wz AU_IB_VERSION) (wz 112) x15 x16 x17 x18 x19 (wz wb) x21 (wz (B + 256)) (wz SB) x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_inflateBackInit_) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz wb) x21 (wz (B + 256)) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_RET_MSET) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WBR SP0 SPB B0 BB FAR0 FARB SCW0 SCWB DWR MI S64 FA S408 SWIN ZH R64 RFA R408 RWIN RZH K.
    unfold AU_IB_RET_MSET, AU_IB_RET_INIT, AU_IB_VERSION in *.
    pose proof (munch_refl [(B + 320, B + 336)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a0,64(s1) ; lbu a0,1384(a0) ; auipc a1 ; auipc a3 ; ld a2,408(s1) ; ld a2,1264(a2) ; add a1 ; add a3 ; neg a0 ;
       and a1 ; and a0 ; sd a1,64(s6) ; sd a0,72(s6) *)
    do 13 zstep.
    (* auipc a0 ; add a3 ("1.4") ; li a4,112 ; mv a0,s6 ; mv a1,s4 ; jal inflateBackInit_ *)
    do 6 zstep.
    eapply K; [exact MU| exact WM| assumption|].
    eapply (Stdio_pure.rw_cells_recast psegs); [eassumption| cbn; repeat split; reflexivity| vm_compute; reflexivity| reflexivity].
  Qed.

  (* =================================================================== *)
  (** [au24_s5] + 0x111c, back from inflateBackInit_ (a0 = rc): rc != 0 -> dsl_note(V, "inf_back init wb=%d rc=%d\n",
      wb, rc) | rc = 0 (+ 0x2a78) -> __asan_memset(c + 8, 0, 32) *)
  (* =================================================================== *)
  Lemma au24_s5 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (wb rcz : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= wb < 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= SP -> SP + 480 <= 2^64 -> 0 <= B -> B + 2048 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 16) [C8 (wz (B + 408))] -> LibA.ExecF.rng RNG (SP + 16) 8 ->
    (rcz <> 0 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_IB_RET_NOTE0) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU_FMT_IB_INIT) (wz wb)
                                 (wz rcz) x14 x15 x16 x17 x18 x19 (wz wb) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs))) ->
    (rcz = 0 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_IB_RET_MSET2) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz (B + 408)) (wz 0) (wz 32)
                                 x13 x14 x15 x16 x17 x18 x19 (wz wb) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f___asan_memset) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz rcz) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz wb) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_RET_INIT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WBR RC SP0 SPB B0 BB MI S16 R16 KF KS.
    unfold AU_IB_RET_INIT, AU_IB_RET_NOTE0, AU_IB_RET_MSET2, AU_FMT_IB_INIT in *.
    zstep.   (* bnez a0 *)
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz. brF_f B1. try clear B1.
      (* j + 0x2a78 ; li a2,32 ; ld a0,16(s1) ; li a1,0 ; jal __asan_memset *)
      do 5 zstep. exact (KS eq_refl).
    - brF_t_by B1 ltac:(first [ apply (land64_nzA rcz); [lia| exact RNZ| exact B1]
                              | (clear - B1 RC RNZ; Z.div_mod_to_equations; lia) ]). all: try clear B1.
      (* mv a3,a0 ; auipc a0 ; add a1 (fmt) ; mv a0,s10 ; mv a2,s4 ; jal dsl_note *)
      do 6 zstep. exact (KF RNZ).
  Qed.

  (* =================================================================== *)
  (** [au24_s5f] + 0x113c, back from the init note: s4 = 1 (DSL_LIBERR) ; j + 0x358c ; s6 = s9 (the op word) ;
      the re-poison *)
  (* =================================================================== *)
  Lemma au24_s5f : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz 1) x21 x25 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_POISON) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_RET_NOTE0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU_IB_RET_NOTE0, AU_IB_POISON in *.
    (* li s4,1 ; j + 0x358c ; mv s6,s9 *)
    zstep. zstep. zstep. exact K.
  Qed.

  (* =================================================================== *)
  (** [au24_s6] + 0x2a88, back from __asan_memset(c + 8, 0, 32): c.in = sc_in's buffer, c.in_n = in_n, c.h = the FNV
      basis ; pre = 1: c.served = 1 and st's next_in / avail_in = (sc_in's buffer, in_n) | pre = 0: (NULL, 0) ;
      inflateBack(st, ib_in, c, ib_out, c) *)
  (* =================================================================== *)
  Lemma au24_s6 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pre inn SCI Din hb : Z)
      (c0 c8 c40 n0 n8 : word) (cj : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    (pre = 0 \/ pre = 1) -> 0 <= inn < 2^32 -> 0 <= SP -> SP + 480 <= 2^64 -> 0 <= B -> B + 2048 <= 2^64 ->
    (* the fake frame apart from the real frame's slots (slot loads follow the ctx / z_stream stores) *)
    (B + 2048 <= SP \/ SP + 480 <= B) ->
    0 <= SCI -> SCI + 1200 <= 2^64 -> 0 <= Din < 2^64 -> 0 <= hb < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz Din)] ->
    rw_cells psegs m (SP + 24) [C8 (wz (B + 400))] -> rw_cells psegs m (SP + 472) [C8 (wz hb)] ->
    rw_cells psegs m (SP + 72) [C8 (wz (B + 256))] ->
    rw_cells psegs m (B + 400) [C8 c0; C4 c8; C4 (wz 0); CB 24 cj; C8 c40] ->
    rw_cells psegs m (B + 256) [C8 n0; C4 n8] ->
    LibA.ExecF.rng RNG (SP + 440) 8 -> LibA.ExecF.rng RNG (SCI + 1192) 8 -> LibA.ExecF.rng RNG (SP + 24) 8 ->
    LibA.ExecF.rng RNG (SP + 472) 8 -> LibA.ExecF.rng RNG (SP + 72) 8 ->
    LibA.ExecF.rng RNG (B + 400) 48 -> LibA.ExecF.rng RNG (B + 256) 12 ->
    (forall m', munch [(B + 256, B + 268); (B + 400, B + 448)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (B + 400) [C8 (wz Din); C4 (wz inn); C4 (wz pre); CB 24 cj; C8 (wz hb)] ->
       rw_cells psegs m' (B + 256) [C8 (wz (if pre =? 1 then Din else 0)); C4 (wz (if pre =? 1 then inn else 0))] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_IB_RET_BACK) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz (B + 256)) (wz AddrAU.f_ib_in)
                                 (wz (B + 400)) (wz AddrAU.f_ib_out) (wz (B + 400)) x15 x16 x17 (wz pre) (wz inn) x20 x21
                                 (wz (B + 400)) (wz SB) (wz (B + 256)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_inflateBack) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pre) (wz inn) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_RET_MSET2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE INR SP0 SPB B0 BB DSB SCI0 SCIB DINR HBR MI S440 SIN S24 S472 S72 CC ZS
      R440 RIN R24 R472 R72 RC RZ K.
    unfold AU_IB_RET_MSET2, AU_IB_RET_BACK in *.
    pose proof (munch_refl [(B + 256, B + 268); (B + 400, B + 448)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a0,440(s1) ; ld a0,1192(a0) ; ld s6,24(s1) ; sd a0,0(s6) ; sw s3,8(s6) ; ld a1,472(s1) ; sd a1,40(s6) ; beqz s2 *)
    do 8 zstep.
    destruct PRE as [-> | ->].
    - (* pre = 0 (+ 0x34f8): li a0,0 ; li a1,0 *)
      brF_t B1. try clear B1.
      zstep. zstep.
      (* + 0x3500: ld s8,72(s1) ; sd a0,0(s8) ; sw a1,8(s8) ; auipc a0 ; auipc a2 ; add a1 ; add a3 ; mv a0,s8 ; mv a2,s6 ;
         mv a4,s6 ; jal inflateBack *)
      do 11 zstep.
      eapply K; [exact MU| exact WM| assumption| eassumption| eassumption].
    - (* pre = 1: li a1,1 ; sw a1,12(s6) ; mv a1,s3 ; j + 0x3500 *)
      brF_f B1. try clear B1.
      do 4 zstep.
      do 11 zstep.
      eapply K; [exact MU| exact WM| assumption| eassumption| eassumption].
  Qed.

  (* =================================================================== *)
  (** [au24_s7] + 0x352c, back from inflateBack (a0 = rc): s5 = rc ; inflateBackEnd(st) *)
  (* =================================================================== *)
  Lemma au24_s7 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (rcb : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcb < 2^31 -> 0 <= B -> B + 2048 <= 2^64 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_IB_RET_END) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz (B + 256)) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz rcb) x22 (wz SB) (wz (B + 256)) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_inflateBackEnd) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz rcb) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) (wz (B + 256)) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_RET_BACK) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC B0 BB K. unfold AU_IB_RET_BACK, AU_IB_RET_END in *.
    (* mv s5,a0 ; mv a0,s8 ; jal inflateBackEnd *)
    zstep. zstep. zstep. exact K.
  Qed.

  (* =================================================================== *)
  (** [au24_s8] + 0x3538, back from inflateBackEnd (a0 = its rc): dsl_note(V, "inf_back wb=%d in=%lu pre=%d rc=%d
      end=%d\n", wb, in_n, pre, rc, end) *)
  (* =================================================================== *)
  Lemma au24_s8 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_IB_RET_NOTE1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU_FMT_IB_WB) x20 x19 x18
                              x21 x10 x17 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_RET_END) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU_IB_RET_END, AU_IB_RET_NOTE1, AU_FMT_IB_WB in *.
    (* mv a6,a0 ; auipc a0 ; add a1 (fmt) ; mv a0,s10 ; mv a2,s4 ; mv a3,s3 ; mv a4,s2 ; mv a5,s5 ; jal dsl_note *)
    do 9 zstep. exact K.
  Qed.

  (* =================================================================== *)
  (** [au24_s9] + 0x355c, back from the first note: c's total / calls / stopped / h ->
      dsl_note(V, "  outn=%lu calls=%lu stopped=%d h=%016llx\n", ..) *)
  (* =================================================================== *)
  Lemma au24_s9 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (tot cal sto h : Z) (c0 c1 c2 pad : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= sto < 2^31 -> 0 <= B -> B + 2048 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (B + 400) [C8 c0; C4 c1; C4 c2; C8 (wz tot); C8 (wz cal); C4 (wz sto); C4 pad; C8 (wz h)] ->
    LibA.ExecF.rng RNG (B + 400) 48 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_IB_RET_NOTE2) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU_FMT_IB_OUTN) (wz tot)
                              (wz cal) (wz sto) (wz h) x16 x17 x18 x19 x20 x21 (wz (B + 400)) (wz SB) x24 x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz (B + 400)) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_RET_NOTE1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros STO B0 BB MI CC RC K. unfold AU_IB_RET_NOTE1, AU_IB_RET_NOTE2, AU_FMT_IB_OUTN in *.
    (* ld a2,16(s6) ; ld a3,24(s6) ; lw a4,32(s6) ; ld a5,40(s6) ; auipc a0 ; add a1 (fmt) ; mv a0,s10 ; jal dsl_note *)
    do 8 zstep.
    rewrite (sx32_small sto) by exact STO.
    exact K.
  Qed.

  (* =================================================================== *)
  (** [au24_s10] + 0x357c, back from the second note: s4 = (rc != Z_STREAM_END) ; s5 = B + 160 (slot 368) ; s8 = 1 ;
      s6 = s9 (the op word) ; the re-poison *)
  (* =================================================================== *)
  Lemma au24_s10 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (rcb : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcb < 2^31 -> 0 <= SP -> SP + 480 <= 2^64 -> 0 <= B -> B + 2048 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 368) [C8 (wz (B + 160))] -> LibA.ExecF.rng RNG (SP + 368) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz (if rcb =? 1 then 0 else 1)) (wz (B + 160)) x25 (wz SB) (wz 1) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AU_IB_POISON) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz rcb) x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_RET_NOTE2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC SP0 SPB B0 BB MI S368 R368 K. unfold AU_IB_RET_NOTE2, AU_IB_POISON in *.
    (* add s5,s5,-1 ; snez s4,s5 *)
    zstep. zstep.
    (* the snez value, whichever zified form the kit left *)
    lazymatch goal with |- context [Z.b2z ?c] =>
      replace (Z.b2z c) with (if rcb =? 1 then 0 else 1);
      [| destruct (Z.eqb_spec rcb 1) as [->|NE]; [reflexivity|];
         replace c with true; [reflexivity| symmetry; apply Z.ltb_lt;
           first [ (pose proof (land64_nzA (rcb + -1) ltac:(lia) ltac:(lia));
                    pose proof (Z.land_nonneg (rcb + -1) 18446744073709551615); lia)
                 | (clear - RC NE; Z.div_mod_to_equations; lia) ]]]
    end.
    (* ld s5,368(s1) ; li s8,1 ; mv s6,s9 *)
    zstep. zstep. zstep. exact K.
  Qed.

  (* =================================================================== *)
  (** [au24_x] + 0x3590: st.i's and c.i's 20 shadow bytes back to f8 (li a0,-8 ; 20 x sb a0) ; on into + 0x35e4 (the
      accounting tail) *)
  (* =================================================================== *)
  Lemma au24_x : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 56 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 32) (ib_cells ib_sh_open) -> LibA.ExecF.rng RNG (SB + 32) 24 ->
    (forall m', munch [(SB + 32, SB + 56)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 32) (ib_cells ib_sh_closed) ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AU_ACCT) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_IB_POISON) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C RC K. unfold AU_IB_POISON, AU_ACCT in *.
    pose proof (munch_refl [(SB + 32, SB + 56)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold ib_cells, ib_sh_open in C. cbn [map repeat app] in C.
    (* li a0,-8 ; 20 x sb a0,k(s7) (tr_IBXA's normalisation of the stored byte: ShadowKitA.le1_Z, mem_after_store) *)
    zstep.
    do 10 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    do 10 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    (* the stored byte as ASpFrame.fkband_sh writes it (0xf8); the two bytes carry different bound proofs, so by bv_eq *)
    replace (Z_to_bv 8 (-8)) with (Z_to_bv 8 248) in C by (apply bv_eq; vm_compute; reflexivity).
    eapply K; [exact MU| exact WM| assumption|].
    unfold ib_cells, ib_sh_closed. cbn [map repeat app]. exact C.
  Qed.
End Seg.
