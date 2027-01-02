(*                      (          , row A_A24,             ; api r2         , ASan pin          =                            ,
   lps         ): D17b/DUA/Tr2/Pf/A_A24_walk.v = THE MACHINE SEGMENTS OF ARM 24 (dsl.c OP_INF_BACK), inlined in target_run on
   the r2 ASan pin, in the footprint form (evtF over RNG), except the three that store into the fake frame's shadow (they
   are A_A24_sh.v, as in 11-15). Symbol plus offset only. WALK FIRST (   ): these lemmas name no contract and no callee
   statement; the arm top (A_A24_proof.v) waits for the ASan proof library.
   ROUTE: the 11-15 D17b/DUA/Sp/A24_segA.v (       , replay-free by grep -c;            relabel e5), its lemmas a24A_s1 ..
   a24A_s10 under their 11-15 names, at the r2 instructions (                        asan target_run = asan/tr.dis; tools/
            from + 0xebc to the join + 0x56cc: 219 instructions; the 2 report sites + 0x6574, + 0x65b0 lie behind the
   partial-granule stubs + 0x58d8, + 0x5968 of the two inlined reads):
     a24A_s1  + 0xf0c : the FIRST inlined byte read: s2 = 8 + (the byte & 7), or 8 ; a1 = the program's end ; + 0x1f80
     a24A_s2  + 0x1f80: s3 = s4 (the op index, kept) ; THE FLAG from an empty reservoir: the SECOND inlined byte read into
                        s4 (or 0) ; a0 = 7 ; a1 = sc_in = [[S1 + 488] + 4] ; bits := the byte >> 1 ; count := 7 ; + 0x1fd8
     a24A_s3  + 0x1fd8: s8 = 2 ; sc_in and the window [[S1 + 448] + 76] nonzero ; stage_bytes(V, sc_in, 8192, 2)
                                                                                                      (ra + 0x2004)
     a24A_s4  + 0x2004: s8 = n ; s5 = [S1 + 80] = &st ; __asan_memset(&st, 0, 112)                     (ra + 0x201c)
     a24A_s5  + 0x201c: the two hooks into st (zalloc at + 64, zfree at + 72, masked by fa_ready = [[S1 + 184] + 260] = 1) ;
                        inflateBackInit_(&st, wbits (s2), the window, ZLIB_VERSION, 112)               (ra + 0x2068)
     a24A_s6  + 0x2068: rc != 0 -> dsl_note(V, .str.67, wbits, rc) (ra + 0x2084; then A_A24_sh.a24A_fail) | rc = 0 ->
                        s4 = the flag (the low bit of the flag's byte) ; __asan_memset([S1 + 32] = c + 8, 0, 32)
                                                                                                      (ra + 0x2e18)
     a24A_s7  + 0x2e18: THE DESCRIPTOR c = [S1 + 64]: c[0] := sc_in ; c[8] := n (4 bytes) ; c[40] := [S1 + 536] (the FNV
                        basis) ; 248(s1) := the flag ; 176(s1) := n ; the flag set: c[12] := 1 (4 bytes), st.next_in :=
                        sc_in, st.avail_in := n | clear: st.next_in := 0, st.avail_in := 0 ;
                        inflateBack(&st, ib_in, &c, ib_out, &c)                                        (ra + 0x3ec8)
     a24A_s8  + 0x3ec8: s5 = rc ; inflateBackEnd(&st)                                                  (ra + 0x3ed4)
     a24A_s9  + 0x3ed4: dsl_note(V, .str.68, wbits, n = [S1 + 176], the flag = [S1 + 248], rc, the end's result)
                                                                                                      (ra + 0x3ef8)
     a24A_s10 + 0x3ef8: dsl_note(V, .str.69, c[16], c[24], (int) c[32], c[40])                         (ra + 0x3f18)
   WHAT DIFFERS FROM THE 11-15 ARM: V in s10 (11-15: s11) and the shadow base in s6 (11-15: s8), as ArmStmtA.arm_regsA; the
   op index in s4, kept in s3 from the second read on (11-15: s5, parked in the frame slot 496); the result in s8 (11-15:
   s6); n in s8, then in the slot 176 (11-15: s3); sc_in = [[S1 + 488] + 4] (ArmStmtA.aflo_cells: slot 488 = AddrA.
   p_target_run__514, + 4 = AddrA.d_sc_in; 11-15: [[S1 + 464] - 2020]); the window = [[S1 + 448] + 76] (slot 448 =
   p_target_run__52c, + 76 = d_sc_win); fa_ready = [[S1 + 184] + 260] (slot 184 = p_target_run__394, + 260 = d_fa_ready);
   &st, &c, c + 8 in the slots 80, 64, 32 (11-15: 72, 32, 24); the flag in the slot 248 (11-15: 240); the FNV basis from 536
   (11-15: 504); the strings are r2's .str.42 (ZLIB_VERSION), .str.67, .str.68, .str.69 (11-15: .str.43, .str.68, .str.69,
   .str.70;                      ). Every auipc + add was checked with                               over      's AddrA:
   p_target_run__2050 - 1624 = d___str__42, __2070 + 232 = d___str__67, __3ed8 + 704 = d___str__68, __3f08 + 752 =
   d___str__69, __2024 + 1364 = f_fa_zalloc_hook, __2028 + 1508 = f_fa_zfree_hook, __3ea8 + 812 = f_ib_in,
   __3eac + 1036 = f_ib_out; and __514 + 4 = d_sc_in, __52c + 76 = d_sc_win, __394 + 260 = d_fa_ready.
   The scratch cells sc_in and sc_win are taken as rw_cells (MemInvAc's scratch_okA has them so), and fa_ready too.
   The close (+ 0x3f20: 20 shadow stores of f8, s4 := s3, j the clamp + 0x5660 = A_tr_tailA.A_T_CLAMP) is in A_A24_sh.v;
   the accounting tail is A_tr_tailA's (A_tr_clamp, A_tr_tail). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
(* the 11-15 import of D17b/DU/Sp U_u8 H_flag is         's D17b/DUA/Tr2/Sp/H_flagP (          's        update) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A24_ENTRY     : Z := (addr! (AddrA.f_target_run + 0xebc)).    (** = ArmStmtA.A_ARM_ENTRY 24 *)
Definition A24_K0        : Z := (addr! (AddrA.f_target_run + 0xf0c)).    (** after the 20 shadow stores *)
Definition A24_K1        : Z := (addr! (AddrA.f_target_run + 0x1f80)).   (** after the first inlined byte read *)
Definition A24_K3        : Z := (addr! (AddrA.f_target_run + 0x1fd8)).   (** after the flag *)
Definition A24_RET_STAGE : Z := (addr! (AddrA.f_target_run + 0x2004)).   (** ra of [jal stage_bytes] *)
Definition A24_RET_MSET  : Z := (addr! (AddrA.f_target_run + 0x201c)).   (** ra of [jal __asan_memset] (st) *)
Definition A24_RET_INIT  : Z := (addr! (AddrA.f_target_run + 0x2068)).   (** ra of [jal inflateBackInit_] *)
Definition A24_RET_NOTE0 : Z := (addr! (AddrA.f_target_run + 0x2084)).   (** ra of the init-failure [jal dsl_note] *)
Definition A24_RET_MSET2 : Z := (addr! (AddrA.f_target_run + 0x2e18)).   (** ra of [jal __asan_memset] (c + 8) *)
Definition A24_RET_BACK  : Z := (addr! (AddrA.f_target_run + 0x3ec8)).   (** ra of [jal inflateBack] *)
Definition A24_RET_END   : Z := (addr! (AddrA.f_target_run + 0x3ed4)).   (** ra of [jal inflateBackEnd] *)
Definition A24_RET_NOTE1 : Z := (addr! (AddrA.f_target_run + 0x3ef8)).   (** ra of the first [jal dsl_note] *)
Definition A24_RET_NOTE2 : Z := (addr! (AddrA.f_target_run + 0x3f18)).   (** ra of the last [jal dsl_note] *)
Definition A24_P514      : Z := AddrA.p_target_run__514.                 (** the frame's slot 488: sc_in = [it + 4] *)
Definition A24_P52C      : Z := AddrA.p_target_run__52c.                 (** the frame's slot 448: the window = [it + 76] *)
Definition A24_P394      : Z := AddrA.p_target_run__394.                 (** the frame's slot 184: fa_ready = [it + 260] *)
Definition A24_VERSION   : Z := AddrA.d___str__42.                       (** ZLIB_VERSION (11-15 .str.43) *)
Definition A24_FMT67     : Z := AddrA.d___str__67.                       (** the init-failure note (11-15 .str.68) *)
Definition A24_FMT68     : Z := AddrA.d___str__68.                       (** the first note (11-15 .str.69) *)
Definition A24_FMT69     : Z := AddrA.d___str__69.                       (** the second note (11-15 .str.70) *)

Section Seg24.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).            (* target_run's frame base (sp = s1) and V (s10) *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6; s6 = the shadow base (SHB) where a segment reads
     through a shadow check *)

  (** [a24A_s1]: + 0xf0c: the FIRST inlined byte read: s2 = 8 + (the byte & 7) (8 when the program is exhausted) ;
      a1 = the program's end ; + 0x1f80 *)
  Lemma a24A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y12 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) y12 y13 x14 x15 x16 x17
                                 (wz (Z.land (u8_val v P) 7 + 8)) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27
                                 x28 x29 x30 x31)
                            F (wz A24_K1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A24_K0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A24_K0, A24_K1 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; ld a1,32(s10) the end ; bltu a0,a1 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; and a0,a0,7 ; add s2,a0,8 ; j + 0x1f80 *)
        zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bltu not taken ; j + 0x1f7c ; li s2,8 *)
      brF_f K2. clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a24A_s2]: + 0x1f80 (a1 = the program's end): s3 = s4 (the op index) ; THE FLAG from an empty reservoir: the SECOND
      inlined byte read into s4 (or 0) ; a0 = 7 ; a1 = sc_in = [[S1 + 488] + 4] ; bits := the byte >> 1 ; count := 7 ;
      + 0x1fd8. The frame is apart from V, and V lies above the image (sc_in's cell is kept across V's stores) *)
  Lemma a24A_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (DI : Z)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 < DI < 2^64 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    AddrA.img_hi <= vA ->
    rw_cells psegs m (S1 + 488) [C8 (wz A24_P514)] -> rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] ->
    rng RNG (S1 + 488) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (m' : mem) (y12 : word),
       VAT psegs m' vA (set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7) ->
       u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz 7) (wz DI) y12 x13 x14 x15 x16 x17
                                 x18 x20 (wz (u8_val v P)) x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A24_K3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A24_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS DIR S0 SH VFR VIM C488 CI R488 RIMG K.
    unfold A24_K1, A24_K3, A24_P514 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      (* mv s3,s4 *)
      zstep.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu s4,0(a0) ; j + 0x1fc0 ; li a0,7 ; ld a1,488(s1) ; ld a1,4(a1) ; srl a2,s4,1 ; sw a2,576(s10) ;
           sw a0,580(s10) *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken ; mv s3,s4 ; li s4,0 ; then the same six *)
      brF_t K2. clear K2.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a24A_s3]: + 0x1fd8 (a1 = sc_in, nonzero): s8 = 2 ; the window [[S1 + 448] + 76] (nonzero) ;
      stage_bytes(V, sc_in, 8192, K_ZBUF = 2) *)
  Lemma a24A_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (DI DW : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < DI < 2^64 -> 0 < DW < 2^64 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 448) [C8 (wz A24_P52C)] -> rw_cells psegs m AddrA.d_sc_win [C8 (wz DW)] ->
    rng RNG (S1 + 448) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A24_RET_STAGE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz DI) (wz 8192) (wz 2)
                              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_stage_bytes) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz DI) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A24_K3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DIR DWR S0 SH C448 CW R448 RIMG K.
    unfold A24_K3, A24_RET_STAGE, A24_P52C in *.
    (* li s8,2 ; bnez a1 *)
    zstep. zstep. brF_t B0. try clear B0.
    (* ld a0,448(s1) ; ld a0,76(a0) ; bnez a0 *)
    zstep. zstep. zstep. brF_t B1. try clear B1.
    (* lui a2,0x2 ; li a3,2 ; mv a0,s10 ; jal stage_bytes *)
    zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a24A_s4]: back from stage_bytes (a0 = nw): s8 = n ; s5 = [S1 + 80] = &st ; __asan_memset(&st, 0, 112) *)
  Lemma a24A_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nw stw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 80) [C8 stw] -> rng RNG (S1 + 80) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A24_RET_MSET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) stw (wz 0) (wz 112) x13 x14 x15 x16 x17
                              x18 x19 x20 stw x22 x23 nw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) nw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A24_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH C80 R80 K. unfold A24_RET_STAGE, A24_RET_MSET in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x2004))) by (cbn; lia).
    (* mv s8,a0 ; li a2,112 ; ld s5,80(s1) ; mv a0,s5 ; li a1,0 ; jal __asan_memset *)
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a24A_s5]: back from __asan_memset(&st): the two hooks into st (zalloc at + 64, zfree at + 72: the hook addresses
      masked by fa_ready = 1, so the hooks themselves) ; inflateBackInit_(&st, wbits (s2), the window, ZLIB_VERSION, 112).
      st is a local of the fake frame: no shadow check *)
  Lemma a24A_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (st pw : Z) (wbw z64 z72 z80 : word)
      (j0 j1 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> 0 <= pw < 2 ^ 64 -> AddrA.img_hi <= st -> st + 112 <= 2 ^ 47 ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (st + 112 <= S1 \/ S1 + 704 <= st) ->
    rw_cells psegs m (S1 + 184) [C8 (wz A24_P394)] -> rw_cells psegs m (S1 + 448) [C8 (wz A24_P52C)] ->
    rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)] -> rw_cells psegs m AddrA.d_sc_win [C8 (wz pw)] ->
    rw_cells psegs m st [CB 64 j0; C8 z64; C8 z72; C8 z80; CB 24 j1] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG st 112 -> rng RNG (S1 + 184) 8 ->
    rng RNG (S1 + 448) 8 ->
    (forall (m' : mem),
       munch [(st + 64, st + 80)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' st [CB 64 j0; C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook); C8 z80; CB 24 j1] ->
       evtF psegs RNG Q (MS (mkR (wz A24_RET_INIT) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz st) wbw (wz pw) (wz A24_VERSION)
                                 (wz 112) x15 x16 x17 wbw x19 x20 (wz st) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateBackInit_) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              wbw x19 x20 (wz st) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A24_RET_MSET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI PWR ST0 ST1 S0 SH SFS C184 C448 FAR SCW CST RIMG RST R184 R448 K.
    unfold A24_RET_MSET, A24_RET_INIT, A24_VERSION, A24_P394, A24_P52C in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x201c))) by (cbn; lia).
    pose proof (munch_refl [(st + 64, st + 80)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a0,184(s1) ; lbu a0,260(a0) fa_ready ; auipc a1 ; auipc a3 ; ld a2,448(s1) ; ld a2,76(a2) the window ;
       add a1 (the zalloc hook) ; add a3 (the zfree hook) ; neg a0 ; and a1,a0,a1 ; and a0,a0,a3 ; sd a1,64(s5) ;
       sd a0,72(s5) *)
    do 13 zstep.
    (* auipc a0 ; add a3 (the version) ; li a4,112 ; mv a0,s5 ; mv a1,s2 ; jal inflateBackInit_ *)
    do 6 zstep.
    eapply K; [exact MU| exact WM| assumption| exact CST].
  Qed.

  (** [a24A_s6]: back from inflateBackInit_ (a0 = rc): rc != 0 -> dsl_note(V, .str.67, wbits, rc) (then a24A_fail) |
      rc = 0 -> s4 = the flag (the low bit of the flag's byte b2) ; __asan_memset([S1 + 32] = c + 8, 0, 32) *)
  Lemma a24A_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv b2 : Z) (wbw c8w : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcv < 2^31 -> 0 <= b2 < 256 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 32) [C8 c8w] -> rng RNG (S1 + 32) 8 ->
    (rcv <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A24_RET_NOTE0) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A24_FMT67) wbw (wz rcv)
                                 x14 x15 x16 x17 wbw x19 (wz b2) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs))) ->
    (rcv = 0 ->
       evtF psegs RNG Q (MS (mkR (wz A24_RET_MSET2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) c8w (wz 0) (wz 32) x13
                                 x14 x15 x16 x17 wbw x19 (wz (Z.land b2 1)) x21 x22 x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcv) x11 x12 x13 x14 x15 x16 x17
                              wbw x19 (wz b2) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A24_RET_INIT)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR B2R S0 SH C32 R32 KF KZ.
    unfold A24_RET_INIT, A24_RET_NOTE0, A24_RET_MSET2, A24_FMT67 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x2068))) by (cbn; lia).
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_t0 B0.
      (* + 0x2e04: and s4,s4,1 ; li a2,32 ; ld a0,32(s1) ; li a1,0 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. zstep. exact (KZ eq_refl).
    - brF_f B0. try clear B0.
      (* mv a3,a0 ; auipc a0 ; add a1 (.str.67) ; mv a0,s10 ; mv a2,s2 ; jal dsl_note *)
      zstep. zstep. zstep. zstep. zstep. zstep. exact (KF R1).
  Qed.

  (** [a24A_s7]: back from __asan_memset(c + 8): THE DESCRIPTOR c (the fake frame's local at cA = [S1 + 64]):
      c[0] := sc_in ; c[8] := n (4 bytes) ; c[40] := [S1 + 536] (the FNV basis) ; 248(s1) := the flag ; 176(s1) := n ;
      the flag set: c[12] := 1 (4 bytes), st.next_in := sc_in, st.avail_in := n | clear: st.next_in := 0,
      st.avail_in := 0 ; inflateBack(&st, ib_in, &c, ib_out, &c). No shadow check (locals in scope) *)
  Lemma a24A_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (cA stA DI fl : Z)
      (nw fbw w0 w8 w12 w40 s0 s8 : word) (j16 jr j248 j176 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> 0 < DI < 2^64 -> 0 <= fl <= 1 ->
    AddrA.img_hi <= cA -> cA + 48 <= 2 ^ 47 -> AddrA.img_hi <= stA -> stA + 112 <= 2 ^ 47 ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    (cA + 48 <= S1 \/ S1 + 704 <= cA) -> (stA + 112 <= S1 \/ S1 + 704 <= stA) -> (cA + 48 <= stA \/ stA + 112 <= cA) ->
    rw_cells psegs m (S1 + 488) [C8 (wz A24_P514)] -> rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] ->
    rw_cells psegs m (S1 + 64) [C8 (wz cA)] -> rw_cells psegs m (S1 + 80) [C8 (wz stA)] ->
    rw_cells psegs m (S1 + 536) [C8 fbw] -> rw_cells psegs m (S1 + 248) [CB 8 j248] ->
    rw_cells psegs m (S1 + 176) [CB 8 j176] ->
    rw_cells psegs m cA [C8 w0; C4 w8; C4 w12; CB 24 j16; C8 w40] ->
    rw_cells psegs m stA [C8 s0; C4 s8; CB 100 jr] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG cA 48 -> rng RNG stA 112 ->
    rng RNG (S1 + 488) 8 -> rng RNG (S1 + 64) 8 -> rng RNG (S1 + 80) 8 -> rng RNG (S1 + 536) 8 ->
    rng RNG (S1 + 248) 8 -> rng RNG (S1 + 176) 8 ->
    (forall (m' : mem),
       munch [(cA, cA + 16); (cA + 40, cA + 48); (S1 + 248, S1 + 256); (S1 + 176, S1 + 184); (stA, stA + 12)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' cA [C8 (wz DI); C4 nw; C4 (if fl =? 0 then w12 else wz 1); CB 24 j16; C8 fbw] ->
       rw_cells psegs m' stA [C8 (wz (if fl =? 0 then 0 else DI)); C4 (if fl =? 0 then wz 0 else nw); CB 100 jr] ->
       rw_cells psegs m' (S1 + 248) [C8 (wz fl)] -> rw_cells psegs m' (S1 + 176) [C8 nw] ->
       evtF psegs RNG Q (MS (mkR (wz A24_RET_BACK) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz stA) (wz AddrA.f_ib_in) (wz cA)
                                 (wz AddrA.f_ib_out) (wz cA) x15 x16 x17 x18 x19 (wz stA) x21 x22 x23 (wz cA) x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateBack) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz fl) x21 x22 x23 nw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A24_RET_MSET2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI DIR FLR CI0 CI1 SI0 SI1 S0 SH CFS SFS CSS C488 CDI C64 C80 C536 C248 C176 CC CST
      RIMG RC RST R488 R64 R80 R536 R248 R176 K.
    unfold A24_RET_MSET2, A24_RET_BACK, A24_P514 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x2e18))) by (cbn; lia).
    pose proof (munch_refl [(cA, cA + 16); (cA + 40, cA + 48); (S1 + 248, S1 + 256); (S1 + 176, S1 + 184); (stA, stA + 12)] m)
      as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* ld a0,488(s1) ; ld a0,4(a0) sc_in ; mv a2,s8 n ; ld s8,64(s1) &c ; sd a0,0(s8) ; sw a2,8(s8) ; ld a1,536(s1) ;
       sd a1,40(s8) ; sd s4,248(s1) ; sd a2,176(s1) ; beqz s4 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec fl 0) as [FZ|FN].
    - subst fl. cbn [Z.eqb] in K. brF_t0 B0.
      (* li a0,0 ; li a1,0 ; j + 0x3e9c *)
      zstep. zstep. zstep.
      (* ld s4,80(s1) &st ; sd a0,0(s4) ; sw a1,8(s4) ; auipc a0 ; auipc a2 ; add a1 (ib_in) ; add a3 (ib_out) ;
         mv a0,s4 ; mv a2,s8 ; mv a4,s8 ; jal inflateBack *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K; eassumption.
    - assert (F1 : fl = 1) by lia. subst fl. cbn [Z.eqb] in K. brF_f B0. try clear B0.
      (* j + 0x3e90 ; li a1,1 ; sw a1,12(s8) ; mv a1,a2 *)
      zstep. zstep. zstep. zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K; eassumption.
  Qed.

  (** [a24A_s8]: back from inflateBack (a0 = rcw): s5 = rc ; inflateBackEnd(&st) *)
  Lemma a24A_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw stw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A24_RET_END) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) stw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 stw rcw x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_inflateBackEnd) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 stw x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A24_RET_BACK)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A24_RET_BACK, A24_RET_END in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3ec8))) by (cbn; lia).
    (* mv s5,a0 ; mv a0,s4 ; jal inflateBackEnd *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a24A_s9]: back from inflateBackEnd (a0 = rew): dsl_note(V, .str.68, wbits (s2), n ([S1 + 176]), the flag
      ([S1 + 248]), rc (s5), the end's result) *)
  Lemma a24A_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rew wbw nw rcw flw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 176) [C8 nw] -> rw_cells psegs m (S1 + 248) [C8 flw] ->
    rng RNG (S1 + 176) 8 -> rng RNG (S1 + 248) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A24_RET_NOTE1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A24_FMT68) wbw nw flw rcw
                              rew x17 wbw x19 x20 rcw x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rew x11 x12 x13 x14 x15 x16 x17
                              wbw x19 x20 rcw x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A24_RET_END)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH C176 C248 R176 R248 K. unfold A24_RET_END, A24_RET_NOTE1, A24_FMT68 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3ed4))) by (cbn; lia).
    (* mv a6,a0 ; auipc a0 ; add a1 (.str.68) ; mv a0,s10 ; mv a2,s2 ; ld a3,176(s1) ; ld a4,248(s1) ; mv a5,s5 ;
       jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a24A_s10]: back from the first note (s8 = &c): dsl_note(V, .str.69, c[16], c[24], (int) c[32], c[40]) *)
  Lemma a24A_s10 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (cA n32 : Z) (w16 w24 w40 : word)
      (pad : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= n32 < 2^31 -> AddrA.img_hi <= cA -> cA + 48 <= 2 ^ 47 ->
    rw_cells psegs m (cA + 16) [C8 w16; C8 w24; C4 (wz n32); CB 4 pad; C8 w40] -> rng RNG cA 48 ->
    evtF psegs RNG Q (MS (mkR (wz A24_RET_NOTE2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A24_FMT69) w16 w24
                              (wz n32) w40 x16 x17 x18 x19 x20 x21 x22 x23 (wz cA) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz cA) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A24_RET_NOTE1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR CI0 CI1 CC RC K. unfold A24_RET_NOTE1, A24_RET_NOTE2, A24_FMT69 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3ef8))) by (cbn; lia).
    (* ld a2,16(s8) ; ld a3,24(s8) ; lw a4,32(s8) *)
    zstep. zstep. zstep. rewrite (sx32_small n32) by lia.
    (* ld a5,40(s8) ; auipc a0 ; add a1 (.str.69) ; mv a0,s10 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.
End Seg24.
