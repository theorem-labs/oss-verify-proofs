(*                     (row A_A06, claim                     ;                    restate the walk in the evtF form, keep the
   11-15 a6A_* names): the machine segments of ARM 6 (dsl.c OP_DEF_SETDICT) INLINED in target_run on the r2 ASan pin
   (                           ,         ), in the footprint form (evtF over RNG, DUA/Sp/FpKitA), symbol plus offset only.
   ROUTE: 11-15 Orig/DUA/Sp/A6_segA.v (       r1; a6A_s1 .. a6A_x) for the names and the form;           's relabel
   relabel/e7/D17b/DUA/Tr2/Sp/A6_segA.v is NOT usable as is: the r2 arm's code differs (below), and 6 of its offsets were
   UNMAPPED. The r2 steps are those of my plain walk asan/A_A06_head.v (        ; built rc 0 on       l0r), restated over a
   footprint: one rng premise per cell each segment reads.
   r2 ASan listing (target_run +; 37 instructions of the arm's own code):
     a6A_s1 +0x1464 mv a0,s10 ; li a1,0 ; jal want_def                                              (ra +0x1470)
     a6A_s2 +0x1470 bnez a0 ; [j +0x2ba0] ; mv s2,a0 ; ld a0,464(s1) ; ld a1,52(a0) ; bnez a1 ; [j +0x2ba0] ;
                    lui a2,0x8 ; li a3,1 ; mv a0,s10 ; jal stage_bytes                               (ra +0x149c)
     a6A_s3 +0x149c ld a1,464(s1) ; ld a1,52(a1) ; mv s3,a0 ; sext.w a2,a0 ; mv a0,s2 ; jal deflateSetDictionary
                                                                                                    (ra +0x14b4)
     a6A_s4 +0x14b4 add a1,s2,96 ; srl a2,a1,3 ; ld s6,456(s1) ; add a2,a2,s6 ; lbu a2,0(a2) ; beqz a2 ;
                    [j +0x63e0 report: not walked, the check passes] ; mv s2,a0 ; ld a4,0(a1) ; auipc+add a1 = fmt ;
                    mv a0,s10 ; mv a2,s3 ; mv a3,s2 ; jal dsl_note                                  (ra +0x14f0)
     a6A_x  +0x14f0 snez s8,s2 ; j +0x566c (the shared tail)
   WHAT DIFFERS FROM THE 11-15 ASAN ARM: no op-index store at the entry and no reload at the end; V in s10 (11-15: s11);
   sc_dict read as [[s1 + 464] + 52] (11-15: through the auipc slot 440(s1)); the shadow base reloaded from 456(s1) into s6
   (11-15: 512(s1) into s8); the rc flag in s8 (11-15: s6); s == NULL and sc_dict == NULL exit to +0x2ba0 (11-15 +0x2fa8);
   the end jumps to +0x566c (11-15: +0x2fa0, then +0x58f4).
   The format string "def_setdict n=%lu rc=%d adler=%08lx\n" is r2's .str.46 (11-15's .str.47;                     ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A6_ENTRY : Z := (addr! (AddrA.f_target_run + 0x1464)).     (** = A_ARM_ENTRY 6, op-table word 6 *)
Definition A6_RET_WD : Z := (addr! (AddrA.f_target_run + 0x1470)).    (** ra of [jal want_def] *)
Definition A6_RET_STAGE : Z := (addr! (AddrA.f_target_run + 0x149c)). (** ra of [jal stage_bytes] *)
Definition A6_RET_SD : Z := (addr! (AddrA.f_target_run + 0x14b4)).    (** ra of [jal deflateSetDictionary] *)
Definition A6_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x14f0)).  (** ra of [jal dsl_note] *)
Definition A6_RC2 : Z := (addr! (AddrA.f_target_run + 0x2ba0)).       (** the rc 2 tail (s == NULL or sc_dict == NULL) *)
Definition A6_TAIL : Z := (addr! (AddrA.f_target_run + 0x566c)).      (** the shared tail after the note *)
Definition A_FMT_def_setdictA : Z := AddrA.d___str__46.               (** "def_setdict n=%lu rc=%d adler=%08lx\n" *)

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (* registers in mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 (x1 .. x31); s1 = S1 (target_run's
     frame base), s10 = V *)

  (** [a6A_s1] +0x1464: a0 = V ; a1 = NULL ; jal want_def *)
  Lemma a6A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A6_RET_WD) x2 x3 x4 x5 x6 x7 x8 x9 x26 (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrA.f_want_def) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A6_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A6_ENTRY, A6_RET_WD in *.
    (* mv a0,s10 ; li a1,0 ; jal want_def *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a6A_s2] +0x1470: back from want_def (a0 = s): s == NULL -> the rc 2 tail | s2 = s ; a1 = sc_dict = [[S1 + 464] + 52]
      (sc_dict == NULL -> the rc 2 tail) ; a2 = 32768 ; a3 = K_RAW ; a0 = V ; jal stage_bytes *)
  Lemma a6A_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (S1 P pv sdict : Z)
      (y1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 472 <= 2^64 -> 0 <= P -> P + 60 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 464) [C8 (wz P)] -> rw_cells psegs m (P + 52) [C8 (wz sdict)] ->
    rng RNG (S1 + 464) 8 -> rng RNG (P + 52) 8 ->
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A6_RC2) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> sdict = 0 ->
       evtF psegs RNG Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz P) (wz sdict) x12 x13 x14 x15 x16 x17
                                 (wz pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A6_RC2) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> sdict <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A6_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 (wz S1) x26 (wz sdict) (wz 32768) (wz 1)
                                 x14 x15 x16 x17 (wz pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AddrA.f_stage_bytes) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A6_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SB P0 PB PVR SDR MI SP SD RSP RSD KS0 KS1 KC.
    unfold A6_RET_WD, A6_RET_STAGE, A6_RC2 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1470))) by (cbn; lia).
    (* bnez a0 *)
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0. (* j +0x2ba0 *) zstep. exact (KS0 eq_refl).
    - brF_t B0. try clear B0.
      (* mv s2,a0 ; ld a0,464(s1) ; ld a1,52(a0) ; bnez a1 *)
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec sdict 0) as [DZ|DNZ].
      + subst sdict. brF_f B1. try clear B1. (* j +0x2ba0 *) zstep. exact (KS1 PNZ eq_refl).
      + brF_t B1. try clear B1.
        (* lui a2,0x8 ; li a3,1 ; mv a0,s10 ; jal stage_bytes *)
        zstep. zstep. zstep. zstep. exact (KC PNZ DNZ).
  Qed.

  (** [a6A_s3] +0x149c: back from stage_bytes (a0 = n): a1 = sc_dict again ; s3 = n ; a2 = (int) n ; a0 = s ;
      jal deflateSetDictionary *)
  Lemma a6A_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (S1 P pv sdict n : Z)
      (y1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 472 <= 2^64 -> 0 <= P -> P + 60 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> 0 <= n <= 32768 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 464) [C8 (wz P)] -> rw_cells psegs m (P + 52) [C8 (wz sdict)] ->
    rng RNG (S1 + 464) 8 -> rng RNG (P + 52) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A6_RET_SD) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz sdict) (wz n) x13 x14 x15 x16 x17
                              (wz pv) (wz n) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrA.f_deflateSetDictionary) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz n) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A6_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SB P0 PB PVR SDR NR MI SP SD RSP RSD K.
    unfold A6_RET_STAGE, A6_RET_SD in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x149c))) by (cbn; lia).
    (* ld a1,464(s1) ; ld a1,52(a1) ; mv s3,a0 ; sext.w a2,a0 ; mv a0,s2 ; jal deflateSetDictionary *)
    zstep. zstep. zstep. zstep.
    replace (bv_swrap 32 (n + 0)) with n
      by (rewrite Z.add_0_r; symmetry; apply bv_swrap_small; change (bv_half_modulus 32) with (2^31)%Z; lia).
    zstep. zstep. exact K.
  Qed.

  (** [a6A_s4] +0x14b4: back from deflateSetDictionary (a0 = rc): the shadow check of strm->adler (s6 = [S1 + 456], the
      shadow byte of pv + 96 is 0) ; s2 = rc ; a4 = strm->adler ; a1 = the format ; a0 = V ; a2 = n ; a3 = rc ; jal dsl_note *)
  Lemma a6A_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (S1 shb pv : Z) (n rcw aw : word)
      (y1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 464 <= 2^64 -> 0 <= shb < 2^64 -> 0 <= pv -> pv + 104 <= 2^64 -> Z.shiftr (pv + 96) 3 + shb < 2^64 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 456) [C8 (wz shb)] ->
    u8ro psegs m (Z.shiftr (pv + 96) 3 + shb) [Z_to_bv 8 0] ->
    rw_cells psegs m (pv + 96) [C8 aw] ->
    rng RNG (S1 + 456) 8 -> rng RNG (Z.shiftr (pv + 96) 3 + shb) 1 -> rng RNG (pv + 96) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A6_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 (wz S1) x26 (wz A_FMT_def_setdictA) n rcw aw x15 x16 x17
                              rcw n x20 x21 (wz shb) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              (wz pv) n x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A6_RET_SD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SB SHR P0 PB SHA MI SH SZ ADL RSH RSZ RAD K.
    unfold A6_RET_SD, A6_RET_NOTE, A_FMT_def_setdictA in *.
    pose proof (shr3_leA (pv + 96) ltac:(lia)) as Q1.
    sh1 SZ.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x14b4))) by (cbn; lia).
    (* add a1,s2,96 ; srl a2,a1,3 ; ld s6,456(s1) ; add a2,a2,s6 ; lbu a2,0(a2) ; beqz a2 *)
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 B1.
    (* mv s2,a0 ; ld a4,0(a1) ; auipc a0 ; add a1 = fmt ; mv a0,s10 ; mv a2,s3 ; mv a3,s2 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a6A_x] +0x14f0: back from the note: s8 = (rc != 0), rc in s2 ; j the shared tail +0x566c *)
  Lemma a6A_x : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z)
      (y1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 ->
    evtF psegs RNG Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz r) x19 x20 x21 x22 x23
                              (wz (if r =? 0 then 0 else 1)) x25 x26 x27 x28 x29 x30 x31)
                         F (wz A6_TAIL) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz r) x19 x20 x21 x22 x23
                              x24 x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A6_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR K. unfold A6_RET_NOTE, A6_TAIL in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x14f0))) by (cbn; lia).
    (* snez s8,s2 *)
    zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K. (* j +0x566c *) zstep. exact K.
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K. zstep. exact K.
  Qed.
End Seg.
