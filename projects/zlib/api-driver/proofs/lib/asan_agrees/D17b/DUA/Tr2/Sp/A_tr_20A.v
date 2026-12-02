(*                      (          , row A_A20,             ; api r2         , ASan pin          =                            ,
   lps         ;                      ): D17b/DUA/Tr2/Sp/A_tr_20A.v (            's r2 path) = THE MACHINE SEGMENTS OF
   ARM 20 (dsl.c OP_INF_PUSH), inlined in target_run on the r2 ASan pin, in the footprint form (evtF over RNG). Symbol plus
   offset only. WALK FIRST (   ): these lemmas name no contract and no callee statement; the arm top waits for the ASan
   proof library.
   ROUTE: the 11-15 D17b/DUA/Sp/A_tr_20A.v (       , replay-free;            relabel/e7): its segment names a20A_s1 ..
   a20A_s13, at the r2 instructions (                       asan target_run;                from + 0x12b4 to the join:
   423 instructions; the shared tail D17b/DUA/Tr2/Sp/A_tr_tailA from + 0x5660). r2 cut table (           ):
     a20A_s1   + 0x12b4: 568(s1) := 0 (the out slot hn) ; a1 = s1 + 568 ; a0 = V ; jal want_inf          (ra + 0x12c4)
     a20A_s2   + 0x12c4: s8 = 2 ; s == NULL -> + 0x5660 ; s5 = s ; sc_in = [[S1 + 488] + 4] == 0 -> + 0x5660 ;
                         sc_out = [[S1 + 472] + 28] == 0 -> + 0x5660 ; a2 = 0x2000 ; a3 = 2 ; a0 = V ;
                         jal stage_bytes                                                                  (ra + 0x1304)
     (s3 .. s13: next rounds)
   WHAT DIFFERS FROM THE 11-15 ARM: V in s10 (11-15: s11); the result flag in s8 (11-15: s6); the stream in s5 (11-15: s2);
   sc_in = [[S1 + 488] + 4] (the slot 488 holds AddrA.p_target_run__514; + 4 = AddrA.d_sc_in,                   ) and
   sc_out = [[S1 + 472] + 28] (AddrA.p_target_run__51c; + 28 = AddrA.d_sc_out) (11-15: [[s1 + 464] - 2020] / [[s1 + 448] - 1996]). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.   (* the model's byte read: u8_val / u8_pc / u8_pre (     ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* a high byte: sll x,x,8 of the byte b, as the stepper renders it, put as b * 256 (              's shl8_5, the same
   three rewrites; 11-15 A_tr_20A.v did them inline in a20A_s3b) *)
Ltac shl8_20 b :=
  rewrite ?Z.shiftl_mul_pow2 by lia; change (2 ^ 8) with 256;
  rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.

(* clang's "v % 16385" for the u16 v = b1 << 8 | b0 (sll 48 ; mulhu by 0xfffd << 16 ; srl 30 ; q << 14 | q ; sub), as the
   stepper leaves it in a1 after the sub, put as v mod 16385 (the 11-15 replace block of a20A_s3d, stated once, so that the
   following `and` and `sw` carry a small term;    ) *)
Lemma clamp20_sub : forall b0 b1, 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.lor (b1 * 256) b0 -
  Z.lor ((Z.shiftl (Z.shiftr ((Z.shiftr ((Z.shiftl (Z.lor (b1 * 256) b0) 48) mod 18446744073709551616 * 4294770688) 64)
                              mod 18446744073709551616) 30) 14) mod 18446744073709551616)
        (Z.shiftr ((Z.shiftr ((Z.shiftl (Z.lor (b1 * 256) b0) 48) mod 18446744073709551616 * 4294770688) 64)
                   mod 18446744073709551616) 30)
  = (b1 * 256 + b0) mod 16385.
Proof.
  intros b0 b1 B0R B1R. rewrite (lor_shl8S b1 b0) by lia.
  assert (VR : 0 <= b1 * 256 + b0 < 65536) by lia.
  set (v := b1 * 256 + b0) in *; clearbody v; clear - VR.
  rewrite !Z.shiftl_mul_pow2 by lia; rewrite !Z.shiftr_div_pow2 by lia.
  assert (Q : (v * 2 ^ 48) mod 18446744073709551616 * 4294770688 / 2 ^ 64 mod 18446744073709551616 / 2 ^ 30
              = v / 16385) by (Z.div_mod_to_equations; lia).
  rewrite !Q.
  assert (C : v / 16385 = 0 \/ v / 16385 = 1 \/ v / 16385 = 2 \/ v / 16385 = 3) by (Z.div_mod_to_equations; lia).
  destruct C as [C|[C|[C|C]]]; rewrite C;
    (lazymatch goal with |- context [Z.lor ?a ?b] =>
       let r := eval cbv in (Z.lor a b) in change (Z.lor a b) with r end);
    Z.div_mod_to_equations; lia.
Qed.
Lemma land65535_mod16385 : forall v, 0 <= v -> Z.land (v mod 16385) 65535 = v mod 16385.
Proof.
  intros v H. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small.
  pose proof (Z.mod_pos_bound v 16385 ltac:(lia)). lia.
Qed.

Definition A20_ENTRY : Z := (addr! (AddrA.f_target_run + 0x12b4)).       (** = ArmStmtA.A_ARM_ENTRY 20 *)
Definition A20_RET_WI : Z := (addr! (AddrA.f_target_run + 0x12c4)).      (** ra of [jal want_inf] *)
Definition A20_RET_STAGE : Z := (addr! (AddrA.f_target_run + 0x1304)).   (** ra of [jal stage_bytes] *)
Definition A20_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).        (** the shared tail's clamp, A_tr_tailA.A_T_CLAMP *)
Definition A20_R2 : Z := (addr! (AddrA.f_target_run + 0x3210)).          (** the second inlined byte read *)
Definition A20_R3 : Z := (addr! (AddrA.f_target_run + 0x324c)).          (** the third (the byte % 5) *)
Definition A20_ZS : Z := (addr! (AddrA.f_target_run + 0x32a0)).          (** the stream cursors, the clamp, jal inflate *)
Definition A20_RET_INF : Z := (addr! (AddrA.f_target_run + 0x33a0)).     (** ra of [jal inflate] *)
Definition A_FLUSHES20 : Z := AddrA.d_dsl_step__flushes__61.             (** the static flushes[5] (auipc + 0x3350, add -888) *)
Definition A20_RET_N1 : Z := (addr! (AddrA.f_target_run + 0x3408)).      (** ra of the push line's [jal dsl_note] *)
Definition A20_RET_R1 : Z := (addr! (AddrA.f_target_run + 0x3428)).      (** ra of [jal dsl_report] *)
Definition A_FMT63 : Z := AddrA.d___str__62.                             (** the push line's format (auipc + 0x33e4, -972) *)
Definition A_FMT104 : Z := AddrA.d___str__103.                           (** the report's label (auipc + 0x3410, + 392) *)
Definition A20_RET_N2 : Z := (addr! (AddrA.f_target_run + 0x34b0)).      (** ra of the counters line's [jal dsl_note] *)
Definition A20_RET_NM : Z := (addr! (AddrA.f_target_run + 0x34bc)).      (** ra of [jal note_msg]: report_ihdr inline *)
Definition A_FMT113 : Z := AddrA.d___str__112.                           (** the counters line's format (auipc + 0x34a0, + 280) *)
Definition A20_RET_N3 : Z := (addr! (AddrA.f_target_run + 0x35ac)).      (** ra of the inlined report_ihdr's dsl_note *)
Definition A20_KEEP : Z := (addr! (AddrA.f_target_run + 0x3620)).        (** keep(V, K_RAW, sc_out, produced) *)
Definition A_FMT115 : Z := AddrA.d___str__114.                           (** report_ihdr's header format (auipc + 0x358c, + 204) *)
Definition A_FMT64 : Z := AddrA.d___str__63.                             (** its what argument (auipc + 0x3590, - 1304) *)
Definition A_IHDR : Z := AddrA.d_ihdr.                                   (** the frame's slot 376 holds it *)
Definition A20_RET_R2 : Z := (addr! (AddrA.f_target_run + 0x35d4)).      (** ra of the extra report: reload &ihdr *)
Definition A20_H2 : Z := (addr! (AddrA.f_target_run + 0x35d8)).          (** the name test (a0 = &ihdr) *)
Definition A20_RET_R3 : Z := (addr! (AddrA.f_target_run + 0x35f8)).      (** ra of the name report: reload &ihdr *)
Definition A20_H3 : Z := (addr! (AddrA.f_target_run + 0x35fc)).          (** the comment test (a0 = &ihdr) *)
Definition A20_RET_KEEP : Z := (addr! (AddrA.f_target_run + 0x3638)).    (** ra of [jal keep] *)
Definition A_FMT116 : Z := AddrA.d___str__115.                           (** "  hdr_extra" (auipc + 0x35c0, + 248) *)
Definition A_FMT117 : Z := AddrA.d___str__116.                           (** "  hdr_name" (auipc + 0x35e4, + 244) *)
Definition A_FMT118 : Z := AddrA.d___str__117.                           (** "  hdr_comm" (auipc + 0x360c, + 236; by value) *)
Definition A20_P514 : Z := AddrA.p_target_run__514.                      (** the frame's slot 488: sc_in = [it + 4] *)
Definition A20_P51C : Z := AddrA.p_target_run__51c.                      (** the frame's slot 472: sc_out = [it + 28] *)

Section Seg20.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB : Z).                 (* target_run's frame base, V, the fake frame's base *)
  Let SB : Z := Z.shiftr FB 3 + SHB.        (* = shadow_of FB: s7 *)

  (* the register file between the arm's segments (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11
     t3 .. t6): sp = s1 = S1, s7 = SB, s10 = V; the others are variables or what the segment sets *)

  (** [a20A_s1]: + 0x12b4: 568(s1) := 0 (the out slot hn) ; a1 = s1 + 568 ; a0 = V ; jal want_inf *)
  Lemma a20A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w568 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> mem_inv psegs m -> rw_cells psegs m (S1 + 568) [C8 w568] -> rng RNG (S1 + 568) 8 ->
    (forall m', munch [(S1 + 568, S1 + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_WI) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13 x14 x15
                                 x16 x17 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_inf) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H MI C568 R568 K. unfold A20_ENTRY, A20_RET_WI in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_inf *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [a20A_s2]: + 0x12c4, back from want_inf (a0 = s): s8 = 2 ; s == NULL -> + 0x5660 ; s5 = s ;
      sc_in = [[S1 + 488] + 4] == 0 -> + 0x5660 ; sc_out = [[S1 + 472] + 28] == 0 -> + 0x5660 ;
      a2 = 0x2000 ; a3 = 2 ; a0 = V ; jal stage_bytes *)
  Lemma a20A_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv sin sout : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 488) [C8 (wz A20_P514)] -> rw_cells psegs m (S1 + 472) [C8 (wz A20_P51C)] ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz sin)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rng RNG (S1 + 488) 8 -> rng RNG (S1 + 472) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_EXIT) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> sin = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A20_P514) (wz sin) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz pv) x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_EXIT) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> sin <> 0 -> sout = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz sout) (wz sin) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz pv) x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_EXIT) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> sin <> 0 -> sout <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_STAGE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz sin) (wz 8192) (wz 2)
                                 x14 x15 x16 x17 x18 x19 x20 (wz pv) x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_stage_bytes) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR SIR SOR S0 S1H CP4 CP2 CI CO RP4 RP2 RIMG K0 KI KO KC.
    unfold A20_RET_WI, A20_EXIT, A20_RET_STAGE, A20_P514, A20_P51C in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x12c4))) by (cbn; lia).
    (* li s8,2 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_f B0. try clear B0.
      (* j + 0x5660 *)
      zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      (* mv s5,a0 ; ld a0,488(s1) ; ld a1,4(a0) ; bnez a1 *)
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec sin 0) as [I0|I1].
      + subst sin. brF_f B1. try clear B1.
        zstep. exact (KI P1 eq_refl).
      + brF_t B1. try clear B1.
        (* ld a0,472(s1) ; ld a0,28(a0) ; bnez a0 *)
        zstep. zstep. zstep.
        destruct (Z.eq_dec sout 0) as [O0|O1].
        * subst sout. brF_f B2. try clear B2.
          zstep. exact (KO P1 I1 eq_refl).
        * brF_t B2. try clear B2.
          (* lui a2,0x2 ; li a3,2 ; mv a0,s10 ; jal stage_bytes *)
          zstep. zstep. zstep. zstep. exact (KC P1 I1 O1).
  Qed.

  (* THE THREE INLINED BYTE READS of the program (V.prog at V + 0, V.pc at V + 16, V.frame_end at V + 32), as 11-15:
     pc < frame_end -> pc := pc + 1 and the byte behind its shadow check (a partial granule goes through a slow path that
     comes back or reports) ; else no read and the value 0. The model's words are U_u8's u8_val / u8_pc. The tactics are
     ASegKitA's rd_preS / rd_hitS / rd_slowS / rd_missS / rd_rwS / rd_shzS (11-15 A_tr_20A.v did the same steps inline). *)

  (** [a20A_s3a]: + 0x1304, back from stage_bytes (a0 = n_in): a1 = V.pc ; a3 = V.frame_end (kept for the two next
      reads) ; t0 = n_in ; the FIRST read: a1 = the byte (dsl_u16's low byte) ; + 0x3210 *)
  Lemma a20A_s3a : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (niw : word) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y12 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 niw x6 x7 x8 (wz S1) y10 (wz (u8_val v P)) y12 (wz (mv_frame_end v))
                                 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_R2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) niw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A20_RET_STAGE, A20_R2 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1304))) by (cbn; lia).
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; ld a3,32(s10) frame_end ; mv t0,a0 ; bltu a1,a3 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a1,0(a0) ; j + 0x3210 *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bltu not taken ; j + 0x320c ; li a1,0 *)
      brF_f K2. try clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a20A_s3b]: + 0x3210: the SECOND read (a3 = V.frame_end from s3a): a2 = the byte << 8 (dsl_u16's high byte) ;
      a1 kept ; + 0x324c *)
  Lemma a20A_s3b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (niw b0w : word) (v : vmc) (P : list byte)
      (y1 x3 x4 x6 x7 x8 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 niw x6 x7 x8 (wz S1) y10 b0w (wz (u8_val v P * 256)) (wz (mv_frame_end v))
                                 y14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_R3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 niw x6 x7 x8 (wz S1) x10 b0w x12 (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_R2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A20_R2, A20_R3 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a3 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a2,0(a0) ; sll a2,a2,8 ; j + 0x324c *)
        zstep. zstep. zstep. shl8_20 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. shl8_20 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a2,0 *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a20A_s3c]: + 0x324c: the THIRD read (dsl_u8 with % 5: the flush index): a5 = the byte % 5 ; a1, a2 kept ;
      + 0x32a0 *)
  Lemma a20A_s3c : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (niw b0w b1w : word) (v : vmc)
      (P : list byte)
      (y1 x3 x4 x6 x7 x8 x10 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y13 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 niw x6 x7 x8 (wz S1) y10 b0w b1w y13 y14 (wz (u8_val v P mod 5)) x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_ZS) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 niw x6 x7 x8 (wz S1) x10 b0w b1w (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_R3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A20_R3, A20_ZS in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a3 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; li a3,205 ; mul a3,a0,a3 ; srl a3,a3,10 ; sll a4,a3,2 ; subw a0,a0,a3 ; subw a0,a0,a4 ;
           zext.b a5,a0 ; j + 0x32a0 *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        modk_fix20 b BR 5.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        modk_fix20 b BR 5.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a5,0 *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 mod 5) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a20A_s3d]: + 0x32a0: the four cursors, each behind its shadow check (next_in = sc_in, avail_in = n_in,
      next_out = sc_out, avail_out = cap); six frame scratch slots are written (248 = the shadow address of s + 8,
      176 = that of s + 32, 128 = that of s + 24, 136 = that of s, 144 = s + 24, 160 = s + 8); s2 := s4 (the op index,
      PARKED); s3 := n_in; cap = (b1 * 256 + b0) mod 16385 into s4; s8 := s + 32; the flush = flushes[fl] behind its
      shadow check (the array's last granule is partial) into s6; inflate(s, flush) (11-15 a20A_s3d, r2 slots/regs) *)
  Lemma a20A_s3d : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (pv ni b0 b1 fl sin sout kf : Z) (opw : word)
      (w0 w8 w24 w32 : word) (j128 j136 j144 j160 j176 j248 : list byte)
      (y1 x3 x4 x6 x7 x8 x10 x13 x14 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= ni < 2 ^ 32 -> 0 <= b0 < 256 -> 0 <= b1 < 256 ->
    0 <= fl < 5 -> 0 < sin < 2^64 -> 0 < sout < 2^64 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 488) [C8 (wz A20_P514)] -> rw_cells psegs m (S1 + 472) [C8 (wz A20_P51C)] ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz sin)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    u8ro psegs m (Z.shiftr (A_FLUSHES20 + 4 * fl) 3 + SHB) [Z_to_bv 8 kf] ->
    (kf = 0 \/ (1 <= kf <= 7 /\ (A_FLUSHES20 + 4 * fl) mod 8 + 3 < kf)) ->
    rw_cells psegs m pv [C8 w0; C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    u8ro psegs m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 128) [CB 8 j128; CB 8 j136; CB 8 j144] ->
    rw_cells psegs m (S1 + 160) [CB 8 j160] -> rw_cells psegs m (S1 + 176) [CB 8 j176] ->
    rw_cells psegs m (S1 + 248) [CB 8 j248] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG pv 40 -> rng RNG (Z.shiftr pv 3 + SHB) 14 ->
    rng RNG (S1 + 128) 24 -> rng RNG (S1 + 160) 8 -> rng RNG (S1 + 176) 8 -> rng RNG (S1 + 248) 8 ->
    rng RNG (S1 + 472) 24 ->
    rng RNG (Z.shiftr (A_FLUSHES20 + 4 * fl) 3 + SHB) 1 ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 36); (S1 + 128, S1 + 152); (S1 + 160, S1 + 168);
                       (S1 + 176, S1 + 184); (S1 + 248, S1 + 256)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz sin); C4 (wz ni)] ->
       rw_cells psegs m' (pv + 24) [C8 (wz sout); C4 (wz ((b1 * 256 + b0) mod 16385))] ->
       rw_cells psegs m' (S1 + 128) [C8 (wz (Z.shiftr (pv + 24) 3 + SHB)); C8 (wz (Z.shiftr pv 3 + SHB)); C8 (wz (pv + 24))] ->
       rw_cells psegs m' (S1 + 160) [C8 (wz (pv + 8))] ->
       rw_cells psegs m' (S1 + 176) [C8 (wz (Z.shiftr (pv + 32) 3 + SHB))] ->
       rw_cells psegs m' (S1 + 248) [C8 (wz (Z.shiftr (pv + 8) 3 + SHB))] ->
       forall (y12 y13 y14 : word),
       evtF psegs RNG Q (MS (mkR (wz A20_RET_INF) (wz S1) x3 x4 (wz ni) x6 x7 x8 (wz S1) (wz pv) (wz (inf_flushA fl))
                                 y12 y13 y14 (wz fl) (wz (pv + 24)) (wz (Z.shiftr pv 3 + SHB)) opw (wz ni)
                                 (wz ((b1 * 256 + b0) mod 16385)) (wz pv) (wz (inf_flushA fl)) x23 (wz (pv + 32)) x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflate) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 (wz ni) x6 x7 x8 (wz S1) x10 (wz b0) (wz (b1 * 256)) x13 x14 (wz fl) x16 x17
                              x18 x19 opw (wz pv) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_ZS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH NIR B0R B1R FLR SIR SOR MI C488 C472 CI CO SHF KF C0 C24 SH0 SH8 SH24 SH32
      CS128 CS160 CS176 CS248 RIMG R0 RS0 RS128 RS160 RS176 RS248 RS472 RSF K.
    unfold A20_ZS, A20_RET_INF, A_FLUSHES20, A20_P514, A20_P51C in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 24 ltac:(lia) ltac:(lia)) as G24. pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (shr3_leA (AddrA.d_dsl_step__flushes__61 + 4 * fl) ltac:(lia)) as QF.
    pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36); (S1 + 128, S1 + 152); (S1 + 160, S1 + 168);
                            (S1 + 176, S1 + 184); (S1 + 248, S1 + 256)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    sh1 SH0.
    (* srl a3,s5,3 ; add a7,a3,s6 ; lbu a3 shadow(s) ; beqz *)
    zstep. zstep. zstep. zstep. brF_t0 G0. clear SH0. try clear RD.
    (* ld a3,488(s1) ; ld a3,4(a3) sc_in ; add a0,s5,8 ; srl a4,a0,3 ; sd a3,0(s5) ; add a4,a4,s6 ; sd a4,248(s1)
       (     one sentence per step; each fact cleared once its use is past, so the stores carry fewer facts) *)
    zstep. zstep. clear CI C488. zstep. zstep. zstep. zstep. zstep.
    sh1 SH8.
    (* lb a3 shadow(s + 8) ; beqz ; sw t0,8(s5) *)
    zstep. zstep. brF_t0 G1. clear SH8. try clear RD0. zstep.
    (* add a6,s5,24 ; srl s3,a6,3 ; add s3,s3,s6 ; lbu a3,0(s3) ; beqz *)
    sh1 SH24.
    zstep. zstep. zstep. zstep. zstep. brF_t0 G2. clear SH24. try clear RD1.
    (* mv s2,s4 ; ld a3,472(s1) ; ld a3,28(a3) sc_out ; add s8,s5,32 ; srl a4,s8,3 ; sd a3,24(s5) ; add a4,a4,s6 ;
       sd a4,176(s1) *)
    zstep. zstep. zstep. clear CO C472. zstep. zstep. zstep. zstep. zstep.
    sh1 SH32.
    (* lb a3 shadow(s + 32) ; beqz *)
    zstep. zstep. brF_t0 G3. clear SH32. try clear RD2.
    (* sd s3,128(s1) ; mv s3,t0 ; sd a7,136(s1) ; sd a6,144(s1) ; sd a0,160(s1) ; or a1,a2,a1 ; the clamp and
       &flushes[fl] ; and s4,a1,a3 ; sw s4,0(s8) ; add a2,a2,s6 (24 steps, one sentence each) *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep.
    (* after `sub a1,a1,a2`: a1 = the clamp's raw term; put it as (b1 * 256 + b0) mod 16385 (clamp20_sub) before
       `and s4,a1,a3` and `sw s4,0(s8)` carry it (     the raw term cost 2-3 s per step) *)
    rewrite (clamp20_sub b0 b1 B0R B1R).
    (* srl a2,a0,3 ; and s4,a1,a3 (a3 = 65535) *)
    zstep. zstep.
    rewrite (land65535_mod16385 (b1 * 256 + b0)) by lia.
    (* sw s4,0(s8) avail_out := cap ; add a2,a2,s6 *)
    zstep. zstep.
    replace (Z.shiftl fl 2) with (4 * fl) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    rewrite ?(Z.mod_small (AddrA.d_dsl_step__flushes__61 + 4 * fl) 18446744073709551616) by lia.
    set (FS := Z.shiftr (AddrA.d_dsl_step__flushes__61 + 4 * fl) 3 + SHB) in *.
    assert (FSR : 0 <= FS < 2 ^ 32) by (subst FS; lia).
    sh1 SHF.
    (* lb a1 shadow(flushes[fl]) ; beqz *)
    zstep. zstep.
    destruct KF as [K0|(K1 & K2)].
    - subst kf. brF_t0 G4.
      (* lw s6,0(a0) (rodata, a literal address per flush) ; mv a0,s5 ; mv a1,s6 ; jal inflate *)
      assert (C5 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
      destruct C5 as [E|[E|[E|[E|E]]]]; subst fl;
        (zstep; zstep; zstep; zstep; eapply K; eassumption).
    - rewrite (sxb_small kf) by lia.
      brF_f G4. try clear G4.
      (* j ; and a2,a0,7 ; add a2,a2,3 ; bge a2,a1 (not taken) ; j back *)
      zstep. zstep. zstep. zstep.
      rewrite (lts_land7p3_20 (AddrA.d_dsl_step__flushes__61 + 4 * fl) kf) by lia. cbn [negb]. zstep.
      assert (C5 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
      destruct C5 as [E|[E|[E|[E|E]]]]; subst fl;
        (zstep; zstep; zstep; zstep; eapply K; eassumption).
  Qed.

  (* THE TAIL, s4 .. s13 (11-15 A_tr_20A.v l.693-1067 at r2's registers and slots). [sh x] = the shadow address of x *)
  Let sh (x : Z) : Z := Z.shiftr x 3 + SHB.

  (** [a20A_s4]: + 0x33a0, back from inflate (a0 = rc): the slot 168 := rc ; avail_out through the slot 176 (its
      shadow) and s8 = s + 32 ; the slot 152 := s + 32 ; the shadow of s + 8 through the slot 248 ; the out slot's low
      byte hb ; s8 := produced = (cap - avail_out) as a u32 ; a7 = avail_in ; s4 := rc (from the slot 168) ;
      dsl_note(V, .str.62, hb - 64, flush, n_in, cap, rc, avail_in) (11-15: rc in s6, no slot stores) *)
  Lemma a20A_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (pv ni cap ao ai hn : Z) (rcw fw : word) (j152 j168 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x23 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= ni < 2 ^ 32 ->
    0 <= ao <= cap -> cap <= 16384 -> 0 <= ai < 2 ^ 32 -> 0 <= hn < 2 ^ 64 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 176) [C8 (wz (sh (pv + 32)))] -> rw_cells psegs m (S1 + 248) [C8 (wz (sh (pv + 8)))] ->
    rw_cells psegs m (S1 + 568) [C8 (wz hn)] -> rw_cells psegs m (S1 + 152) [CB 8 j152] ->
    rw_cells psegs m (S1 + 168) [CB 8 j168] ->
    rw_cells psegs m (pv + 8) [C4 (wz ai)] -> rw_cells psegs m (pv + 32) [C4 (wz ao)] ->
    u8ro psegs m (sh (pv + 8)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 32)) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (sh pv) 14 -> rng RNG (S1 + 152) 8 -> rng RNG (S1 + 168) 16 -> rng RNG (S1 + 248) 8 ->
    rng RNG (S1 + 568) 8 ->
    (forall m', munch [(S1 + 152, S1 + 160); (S1 + 168, S1 + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 152) [C8 (wz (pv + 32))] -> rw_cells psegs m' (S1 + 168) [C8 rcw] ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_N1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT63)
                                 (wz (DslZlib.WB_OF hn)) fw (wz ni) (wz cap) rcw (wz ai) x18 (wz ni) rcw (wz pv) fw x23
                                 (wz (cap - ao)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 (wz ni) (wz cap) (wz pv) fw x23 (wz (pv + 32)) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_INF)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH NIR AOR CAPR AIR HR MI C176 C248 C568 C152 C168 C8' C32 SH8 SH32
      R0 RS0 R152 R168 R248 R568 K.
    unfold A20_RET_INF, A20_RET_N1, A_FMT63, sh in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x33a0))) by (cbn; lia).
    pose proof (c8_split1A psegs m (S1 + 568) _ C568) as NB. rewrite Z_to_bv_unsigned in NB. clear C568.
    pose proof (munch_refl [(S1 + 152, S1 + 160); (S1 + 168, S1 + 176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a1,176(s1) ; lb a1 shadow(s + 32) ; sd a0,168(s1) ; beqz *)
    zstep. sh1 SH32. zstep. zstep. zstep. brF_t0 G0.
    (* sd s8,152(s1) ; lw a1,0(s8) avail_out *)
    zstep. zstep. rewrite (sx32_small ao) by lia.
    (* ld a0,248(s1) ; lb a2 shadow(s + 8) ; lbu a0,568(s1) ; beqz *)
    zstep. sh1 SH8. zstep. zstep. zstep. brF_t0 G1.
    (* subw a1,s4,a1 ; lwu a7,8(s5) ; sll a1,a1,32 ; srl s8,a1,32 ; add a2,a0,-64 ; auipc ; add a1 (.str.62) ;
       mv a0,s10 ; mv a3,s6 ; mv a4,s3 ; mv a5,s4 ; ld s4,168(s1) ; mv a6,s4 ; jal dsl_note *)
    do 14 zstep.
    rewrite (bv_swrap_small 32 (cap - ao)) by (change (bv_half_modulus 32) with (2^31)%Z; lia).
    rewrite (Z.mod_small (cap - ao) 18446744073709551616) by lia. rewrite (Z.mod_small (cap - ao) 4294967296) by lia.
    rewrite (wb_of_byteA hn HR).
    replace (zx32 (wz ai)) with (wz ai) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
    eapply K; eassumption.
  Qed.

  (** [a20A_s5]: + 0x3408, back from the note: a3 = sc_out = [[S1 + 472] + 28] ;
      dsl_report(V, .str.103, rc (s4), sc_out, produced (s8)) *)
  Lemma a20A_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (sout : Z) (rcw pw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 < sout < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 472) [C8 (wz A20_P51C)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rng RNG (S1 + 472) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A20_RET_R1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT104) rcw (wz sout) pw
                              x15 x16 x17 x18 x19 rcw x21 x22 x23 pw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 rcw x21 x22 x23 pw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_N1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SOR S0 SH C472 CO R472 RIMG K.
    unfold A20_RET_N1, A20_RET_R1, A_FMT104, A20_P51C in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3408))) by (cbn; lia).
    (* ld a0,472(s1) ; ld a3,28(a0) sc_out ; auipc ; add a1 (.str.103) ; mv a0,s10 ; mv a2,s4 ; mv a4,s8 ;
       jal dsl_report *)
    do 8 zstep. exact K.
  Qed.

  (** [a20A_s6]: + 0x3428, back from the report: s6 = [S1 + 456] = SHB (reloaded) ; the shadow checks of s + 16, s + 40,
      s + 96 (8 bytes each, a report path) and s + 88 (4 bytes, a slow path) ; s4 := s2 (the parked op index) ;
      dsl_note(V, .str.112, [s + 16], [s + 40], [s + 96], (int) [s + 88]) (11-15: SHB from the slot 512 into a2,
      s3 := &ihdr here) *)
  Lemma a20A_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv n88 : Z) (opw w16 w40 w96 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> -2^31 <= n88 < 2^31 ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    ro_cells psegs m (pv + 16) [C8 w16] -> ro_cells psegs m (pv + 40) [C8 w40] ->
    ro_cells psegs m (pv + 88) [C4 (wz n88)] -> ro_cells psegs m (pv + 96) [C8 w96] ->
    u8ro psegs m (sh (pv + 16)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 40)) [Z_to_bv 8 0] ->
    u8ro psegs m (sh (pv + 96)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 88)) [Z_to_bv 8 0] ->
    rng RNG pv 112 -> rng RNG (sh pv) 14 -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A20_RET_N2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT113) w16 w40 w96
                              (wz n88) x16 x17 opw x19 opw (wz pv) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              opw x19 x20 (wz pv) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_R1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH DTR C456 C16 C40 C88 C96 SH16 SH40 SH96 SH88 R0 RS0 R456 K.
    unfold A20_RET_R1, A20_RET_N2, A_FMT113, sh in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0.
    pose proof (shr3_rng14_20 pv 16 ltac:(lia) ltac:(lia)) as G16. pose proof (shr3_rng14_20 pv 40 ltac:(lia) ltac:(lia)) as G40.
    pose proof (shr3_rng14_20 pv 88 ltac:(lia) ltac:(lia)) as G88. pose proof (shr3_rng14_20 pv 96 ltac:(lia) ltac:(lia)) as G96.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3428))) by (cbn; lia).
    sh1 SH16. sh1 SH40. sh1 SH88. sh1 SH96.
    (* add a0,s5,16 ; srl a1,a0,3 ; ld s6,456(s1) the shadow base ; add a1,a1,s6 ; lbu ; beqz *)
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 G0.
    (* add a0,s5,40 ; srl ; add ; lbu ; beqz *)
    zstep. zstep. zstep. zstep. zstep. brF_t0 G1.
    (* add a0,s5,96 ; srl ; add ; lbu ; beqz *)
    zstep. zstep. zstep. zstep. zstep. brF_t0 G2.
    (* mv s4,s2 ; add a0,s5,88 ; srl ; add ; lb ; ld a2,16(s5) ; ld a3,40(s5) ; ld a4,96(s5) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 G3.
    (* lw a5,88(s5) ; auipc ; add a1 (.str.112) ; mv a0,s10 ; jal dsl_note *)
    zstep. rewrite (sx32_small n88) by lia. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  (** [a20A_s7]: + 0x34b0, back from the note: note_msg(V, s) *)
  Lemma a20A_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A20_RET_NM) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz pv) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_note_msg) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz pv) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_N2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A20_RET_N2, A20_RET_NM in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x34b0))) by (cbn; lia).
    (* mv a0,s10 ; mv a1,s5 ; jal note_msg *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** the gz_header block the global ihdr points to (80 bytes read here) and its shadow, apart from each other and
      from target_run's frame and the two words below it (11-15 hblk20; its two ASan layout literals written by name:
      0x7fff7000 = SHB - 0x1000 and 0x10007fff8000 = LayoutA.HIGHMEM_LO, the same values) *)
  Definition hblk20 (hp : Z) : Prop :=
    ((AddrA.img_hi <= hp /\ hp + 80 <= SHB - 0x1000) \/ (HIGHMEM_LO <= hp /\ hp + 80 <= 2 ^ 47))
    /\ (Z.shiftr hp 3 + SHB + 10 <= hp \/ hp + 80 <= Z.shiftr hp 3 + SHB)
    /\ (hp + 80 <= S1 - 16 \/ S1 + 704 <= hp)
    /\ (Z.shiftr hp 3 + SHB + 10 <= S1 - 16 \/ S1 + 704 <= Z.shiftr hp 3 + SHB).

  (** [a20A_s8]: + 0x34bc, back from note_msg: THE INLINED report_ihdr. a0 = [[S1 + 376]] = hp (the slot 376 holds
      &ihdr) ; NULL -> + 0x3620 (keep) ; seven fields of the header behind their shadow checks (s6 = SHB; the 4-byte
      ones with slow paths) ; sp := S1 - 16 ; the two stack arguments [hp + 32] and [hp + 68] stored at 0(sp) and 8(sp) ;
      dsl_note(V, .str.114, .str.63, [hp + 72], [hp + 0], [hp + 8], [hp + 16], [hp + 20], <stack> [hp + 32], [hp + 68])
      (11-15: s3 held &ihdr, t1 := [S1 + 512] = SHB) *)
  Lemma a20A_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (hp n0 n16 n20 n32 n68 n72 : Z) (w8 : word) (k0 k8 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= hp < 2^64 -> (hp <> 0 -> hblk20 hp) -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    -2^31 <= n0 < 2^31 -> -2^31 <= n16 < 2^31 -> -2^31 <= n20 < 2^31 -> -2^31 <= n32 < 2^31 ->
    -2^31 <= n68 < 2^31 -> -2^31 <= n72 < 2^31 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 376) [C8 (wz A_IHDR)] -> rw_cells psegs m A_IHDR [C8 (wz hp)] ->
    rw_cells psegs m (S1 - 16) [CB 8 k0; CB 8 k8] ->
    (hp <> 0 -> rw_cells psegs m hp [C4 (wz n0)] /\ rw_cells psegs m (hp + 8) [C8 w8]
                /\ rw_cells psegs m (hp + 16) [C4 (wz n16); C4 (wz n20)] /\ rw_cells psegs m (hp + 32) [C4 (wz n32)]
                /\ rw_cells psegs m (hp + 68) [C4 (wz n68); C4 (wz n72)]
                /\ u8ro psegs m (sh hp) [Z_to_bv 8 0] /\ u8ro psegs m (sh (hp + 8)) [Z_to_bv 8 0]
                /\ u8ro psegs m (sh (hp + 16)) [Z_to_bv 8 0] /\ u8ro psegs m (sh (hp + 20)) [Z_to_bv 8 0]
                /\ u8ro psegs m (sh (hp + 32)) [Z_to_bv 8 0]
                /\ u8ro psegs m (sh (hp + 68)) [Z_to_bv 8 0] /\ u8ro psegs m (sh (hp + 72)) [Z_to_bv 8 0]
                /\ rng RNG hp 80 /\ rng RNG (sh hp) 10) ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 + 376) 8 -> rng RNG (S1 - 16) 16 ->
    (hp = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_KEEP) fc None m (seg_rom psegs))) ->
    (forall m', hp <> 0 -> munch [(S1 - 16, S1)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 - 16) [C8 (wz n32); C8 (wz n68)] ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_N3) (wz (S1 - 16)) x3 x4 (wz n68) x6 x7 x8 (wz S1) (wz vA)
                                 (wz A_FMT115) (wz A_FMT64) (wz n72) (wz n0) w8 (wz n16) (wz n20)
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_NM)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros HPR HB S0 SH N0R N16R N20R N32R N68R N72R MI C376 CIH CSP CH RIMG R376 RSP K0 K.
    unfold A20_RET_NM, A20_RET_N3, A20_KEEP, A_FMT115, A_FMT64, A_IHDR, sh in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x34bc))) by (cbn; lia).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    (* ld a0,376(s1) &ihdr ; ld a0,0(a0) hp ; beqz a0 *)
    zstep. zstep. zstep.
    destruct (Z.eq_dec hp 0) as [HZ|HN].
    - subst hp. brF_t0 B0. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      destruct (HB HN) as (PR & PS & PF & PFS). unfold HIGHMEM_LO in PR.
      destruct (CH HN) as (C0 & C8' & C16 & C32 & C68 & SH0 & SH8 & SH16 & SH20 & SH32 & SH68 & SH72 & RH & RSH).
      clear HB CH.
      assert (P0 : 0 <= hp) by lia. assert (PH : hp + 80 <= 2 ^ 47) by lia.
      pose proof (shr3_leA hp ltac:(lia)) as Q0. pose proof (shr3_rngA hp 8 ltac:(lia) ltac:(lia)) as G8.
      pose proof (shr3_rngA hp 16 ltac:(lia) ltac:(lia)) as G16. pose proof (shr3_rngA hp 20 ltac:(lia) ltac:(lia)) as G20.
      pose proof (shr3_rngA hp 32 ltac:(lia) ltac:(lia)) as G32. pose proof (shr3_rngA hp 68 ltac:(lia) ltac:(lia)) as G68.
      pose proof (shr3_rngA hp 72 ltac:(lia) ltac:(lia)) as G72.
      pose proof (munch_refl [(S1 - 16, S1)] m) as MU. pose proof (wmono_refl psegs m) as WM.
      sh1 SH0. sh1 SH8. sh1 SH16. sh1 SH20. sh1 SH32. sh1 SH68. sh1 SH72.
      (* add a1,a0,72 ; srl a2,a1,3 ; add a2,a2,s6 ; lb a2 ; beqz *)
      zstep. zstep. zstep. zstep. zstep. brF_t0 G0.
      (* srl a1,a0,3 ; add a1,a1,s6 ; lb a1 ; lw a3,72(a0) ; beqz *)
      zstep. zstep. zstep. zstep. rewrite (sx32_small n72) by lia. zstep. brF_t0 G1.
      (* add a1,a0,8 ; srl ; add ; lbu a2 ; beqz *)
      zstep. zstep. zstep. zstep. zstep. brF_t0 G2.
      (* add a1,a0,16 ; srl ; add ; lb a2 ; lw a4,0(a0) ; ld a5,8(a0) ; beqz *)
      zstep. zstep. zstep. zstep. zstep. rewrite (sx32_small n0) by lia. zstep. zstep. brF_t0 G3.
      (* add a1,a0,20 ; srl ; add ; lb a2 ; lw a6,16(a0) ; beqz *)
      zstep. zstep. zstep. zstep. zstep. rewrite (sx32_small n16) by lia. zstep. brF_t0 G4.
      (* add a1,a0,32 ; srl ; add ; lb a2 ; lw a7,20(a0) ; beqz *)
      zstep. zstep. zstep. zstep. zstep. rewrite (sx32_small n20) by lia. zstep. brF_t0 G5.
      (* add a1,a0,68 ; srl ; add ; lb a2 ; lw a0,32(a0) ; beqz *)
      zstep. zstep. zstep. zstep. zstep. rewrite (sx32_small n32) by lia. zstep. brF_t0 G6.
      (* lw t0,0(a1) ; add sp,sp,-16 ; auipc a1 ; auipc a2 ; add a1 (.str.114) ; add a2 (.str.63) ; sd a0,0(sp) ;
         sd t0,8(sp) ; mv a0,s10 ; jal dsl_note *)
      zstep. rewrite (sx32_small n68) by lia.
      zstep. replace (S1 + -16) with (S1 - 16) by lia.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K; eassumption.
  Qed.

  (* a cell fact at [&ihdr + o]: the address as one literal, the form the stepper looks a read up by (11-15 ihdr_lit20) *)
  Local Ltac ihdr_lit20 :=
    repeat match goal with H : rw_cells _ _ (AddrA.d_ihdr + ?o) _ |- _ =>
      let a := eval cbv in (AddrA.d_ihdr + o) in change (AddrA.d_ihdr + o) with a in H end.

  (** [a20A_s9]: + 0x35ac, back from that note (sp = S1 - 16): sp := S1 ; a0 = [S1 + 376] = &ihdr ; a3 = [&ihdr + 8] ;
      NULL -> + 0x35d8 (the name test) ; else dsl_report(V, .str.115, 0, [&ihdr + 8], (u32) [&ihdr + 32]) *)
  Lemma a20A_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (e1 l1 : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= e1 < 2^64 -> 0 <= l1 < 2 ^ 32 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 376) [C8 (wz A_IHDR)] ->
    rw_cells psegs m (A_IHDR + 8) [C8 (wz e1)] -> rw_cells psegs m (A_IHDR + 32) [C4 (wz l1)] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 + 376) 8 ->
    (e1 = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 (wz 0) x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_H2) fc None m (seg_rom psegs))) ->
    (e1 <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_R2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT116) (wz 0) (wz e1)
                                 (wz l1) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz (S1 - 16)) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_N3)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros E1R L1R S0 SH C376 CE CL RIMG R376 K0 K1.
    unfold A20_RET_N3, A20_RET_R2, A20_H2, A_FMT116, A_IHDR in *. ihdr_lit20.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x35ac))) by (cbn; lia).
    (* add sp,sp,16 ; ld a0,376(s1) ; ld a3,8(a0) ; beqz a3 *)
    zstep.
    try (replace (S1 - 16 + 16) with S1 by lia).
    zstep. zstep. zstep.
    destruct (Z.eq_dec e1 0) as [EZ|EN].
    - subst e1. brF_t0 B0. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      (* lwu a4,32(a0) ; auipc ; add a1 (.str.115) ; mv a0,s10 ; li a2,0 ; jal dsl_report *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      replace (zx32 (wz l1)) with (wz l1) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
      exact (K1 EN).
  Qed.

  (** [a20A_s9r]: + 0x35d4, back from the extra report: a0 = [S1 + 376] = &ihdr ; + 0x35d8 *)
  Lemma a20A_s9r : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> rw_cells psegs m (S1 + 376) [C8 (wz A_IHDR)] -> rng RNG (S1 + 376) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_H2) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_R2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH C376 R376 K. unfold A20_RET_R2, A20_H2, A_IHDR in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x35d4))) by (cbn; lia).
    (* ld a0,376(s1) *)
    zstep. exact K.
  Qed.

  (** [a20A_s10]: + 0x35d8 (a0 = &ihdr): a3 = [&ihdr + 16] ; NULL -> + 0x35fc (the comment test) ;
      else dsl_report(V, .str.116, 0, [&ihdr + 16], (u32) [&ihdr + 36]) *)
  Lemma a20A_s10 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (e l : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= e < 2^64 -> 0 <= l < 2 ^ 32 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (A_IHDR + 16) [C8 (wz e)] -> rw_cells psegs m (A_IHDR + 36) [C4 (wz l)] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (e = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 (wz 0) x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_H3) fc None m (seg_rom psegs))) ->
    (e <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A20_RET_R3) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT117) (wz 0) (wz e)
                                 (wz l) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_H2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ER LR S0 SH CE CL RIMG K0 K1.
    unfold A20_H2, A20_H3, A20_RET_R3, A_FMT117, A_IHDR in *. ihdr_lit20.
    (* ld a3,16(a0) ; beqz a3 *)
    zstep. zstep.
    destruct (Z.eq_dec e 0) as [EZ|EN].
    - subst e. brF_t0 B0. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      (* lwu a4,36(a0) ; auipc ; add a1 (.str.116) ; mv a0,s10 ; li a2,0 ; jal dsl_report *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      replace (zx32 (wz l)) with (wz l) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
      exact (K1 EN).
  Qed.

  (** [a20A_s10r]: + 0x35f8, back from the name report: a0 = [S1 + 376] = &ihdr ; + 0x35fc *)
  Lemma a20A_s10r : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> rw_cells psegs m (S1 + 376) [C8 (wz A_IHDR)] -> rng RNG (S1 + 376) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_H3) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_R3)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH C376 R376 K. unfold A20_RET_R3, A20_H3, A_IHDR in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x35f8))) by (cbn; lia).
    (* ld a0,376(s1) *)
    zstep. exact K.
  Qed.

  (** [a20A_s11]: + 0x35fc (a0 = &ihdr): a3 = [&ihdr + 24] ; NULL -> + 0x3620 (keep) ;
      else a0 = [S1 + 376] ; dsl_report(V, .str.117, 0, [&ihdr + 24], (u32) [&ihdr + 40]) (back at + 0x3620) *)
  Lemma a20A_s11 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (e l : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= e < 2^64 -> 0 <= l < 2 ^ 32 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 376) [C8 (wz A_IHDR)] ->
    rw_cells psegs m (A_IHDR + 24) [C8 (wz e)] -> rw_cells psegs m (A_IHDR + 40) [C4 (wz l)] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 + 376) 8 ->
    (e = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 (wz 0) x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_KEEP) fc None m (seg_rom psegs))) ->
    (e <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A20_KEEP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT118) (wz 0) (wz e)
                                 (wz l) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IHDR) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_H3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ER LR S0 SH C376 CE CL RIMG R376 K0 K1.
    unfold A20_H3, A20_KEEP, A_FMT118, A_IHDR in *. ihdr_lit20.
    (* ld a3,24(a0) ; beqz a3 *)
    zstep. zstep.
    destruct (Z.eq_dec e 0) as [EZ|EN].
    - subst e. brF_t0 B0. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      (* ld a0,376(s1) ; lwu a4,40(a0) ; auipc ; add a1 (.str.117) ; mv a0,s10 ; li a2,0 ; jal dsl_report *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      replace (zx32 (wz l)) with (wz l) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
      exact (K1 EN).
  Qed.

  (** [a20A_s12]: + 0x3620 (a jump target and a return address): keep(V, K_RAW = 1, sc_out, produced (s8)) *)
  Lemma a20A_s12 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (sout : Z) (pw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 < sout < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 472) [C8 (wz A20_P51C)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rng RNG (S1 + 472) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A20_RET_KEEP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 1) (wz sout) pw
                              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 pw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_keep) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 pw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A20_KEEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SOR S0 SH C472 CO R472 RIMG K.
    unfold A20_KEEP, A20_RET_KEEP, A20_P51C in *.
    (* ld a0,472(s1) ; ld a2,28(a0) sc_out ; li a1,1 ; mv a0,s10 ; mv a3,s8 ; jal keep *)
    do 6 zstep. exact K.
  Qed.

  (** [a20A_s13]: + 0x3638, back from keep: THE END. The four cursors are zeroed, each behind its shadow check,
      through the frame slots s3d / s4 wrote (136, 248, 160, 152, 144, 128, 176) ; s8 := (rc <u 2) ^ 1 with rc from the
      slot 168 ; j the shared tail + 0x5660 (A_tr_tailA.A_T_CLAMP; it reloads s8 from 520(s1) at + 0x56c8). (11-15: the
      slots 136 / 224 / 152 / 240 / 144 / 160, rc in s6, s8 / s9 set back here) *)
  Lemma a20A_s13 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv rcv : Z)
      (w0 w8 w24 w32 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> -2^31 <= rcv < 2^31 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 128) [C8 (wz (sh (pv + 24))); C8 (wz (sh pv)); C8 (wz (pv + 24))] ->
    rw_cells psegs m (S1 + 152) [C8 (wz (pv + 32)); C8 (wz (pv + 8)); C8 (wz rcv); C8 (wz (sh (pv + 32)))] ->
    rw_cells psegs m (S1 + 248) [C8 (wz (sh (pv + 8)))] ->
    rw_cells psegs m pv [C8 w0; C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    u8ro psegs m (sh pv) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 8)) [Z_to_bv 8 0] ->
    u8ro psegs m (sh (pv + 24)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 32)) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (sh pv) 14 -> rng RNG (S1 + 128) 56 -> rng RNG (S1 + 248) 8 ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m' (pv + 24) [C8 (wz 0); C4 (wz 0)] ->
       forall (y10 y11 y12 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 (wz (pv + 32)) (wz (pv + 24))
                                 (wz (sh (pv + 24))) x16 x17 x18 x19 x20 (wz pv) x22 x23 (wz (push_res20 rcv)) x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A20_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz pv) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A20_RET_KEEP)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH RR MI C128 C152 C248 C0 C24 SH0 SH8 SH24 SH32 R0 RS0 R128 R248 K.
    unfold A20_RET_KEEP, A20_EXIT, sh in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 24 ltac:(lia) ltac:(lia)) as G24. pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3638))) by (cbn; lia).
    pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    sh1 SH0.
    (* ld a0,136(s1) ; lbu shadow(s) ; beqz ; sd zero,0(s5) *)
    zstep. zstep. zstep. brF_t0 G0. zstep.
    sh1 SH8.
    (* ld a0,248(s1) ; lb a2 shadow(s + 8) ; ld a0,160(s1) ; ld a3,152(s1) ; ld a4,144(s1) ; ld a5,128(s1) ; beqz ;
       sw zero,0(a0) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 G1. zstep.
    sh1 SH24.
    (* lbu shadow(s + 24) through a5 ; beqz ; sd zero,0(a4) *)
    zstep. zstep. brF_t0 G2. zstep.
    sh1 SH32.
    (* ld a0,176(s1) ; lb shadow(s + 32) ; beqz ; sw zero,0(a3) ; ld a0,168(s1) ; sltiu a0,a0,2 ; xor s8,a0,1 ;
       j + 0x5660 *)
    zstep. zstep. zstep. brF_t0 G3. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(push_res20_eq rcv RR).
    eapply K; eassumption.
  Qed.
End Seg20.
