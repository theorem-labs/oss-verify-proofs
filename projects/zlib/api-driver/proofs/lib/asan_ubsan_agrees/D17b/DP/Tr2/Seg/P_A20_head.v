(*                       the machine pieces of ARM 20 (OP_INF_PUSH) INLINED in target_run on the r2 PLAIN pin (           ,
   api         , lps         ), entry P_ARM_ENTRY 20 = target_run+0xbbc, exit through the accounting tail target_run+0x3acc.
   PORT by symbol plus offset of the 11-15 walk D17b/DP/Sp/P_infpushO_head.v (w2 plain-tactic source, the graded         text
   decoded): the same lemmas, same names, with the r2 offsets, the r2 frame (D17b/DP/Tr2/PSpFrame: V = SPF+520, hn = SPF+280,
   frame 1328) and the r2 registers (statics in s8 = x24, not s6; staged count in s3, cap in s4, flush in s5, rc in s1,
   produced in s2; s6/s10/s3 parked in s11/s6/s10 across the calls and restored from registers at target_run+0x225c).
   Read off my disassembly dis/target_run.dis (             over the r2 plain pin, symbol+offset form).
     +0xbbc  sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_inf                                  (oip_s0)
     +0xbcc  li s11,2 ; three NULL tests (s, sc_in, sc_out) -> +0x3acc ; mv s11,s6 ; mv s6,s10 ; mv s10,s3 ;
             add a0,sp,520 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes                                         (oip_s1)
     +0xc10  the inline dsl_bounded (u16) and dsl_choice(5) reads, four paths, join at +0x2160            (oip_s2)
     +0x2164 the clamp v mod 16385 ; sin ; a1 = 4 * fl                                                       (oip_s2c)
     +0x2198 the four stream cursors ; flushes[fl] ; jal inflate                                             (oip_s3)
     +0x21c8 produced ; the push line's note                                                                 (oip_s4)
     +0x2208 / +0x2224 / +0x2244   report ; the counters note ; note_msg                          (oip_s5 / s6 / s7)
     +0x2250 .. +0x2308 report_ihdr inline: register restore, the ihdr test, the header line, three reports (oip_r0 .. r4)
     +0x2308 / +0x231c  keep(V, K_RAW, sc_out, produced) ; the cursors cleared, s11, j +0x3acc         (oip_s8 / s9)
   No [ld s6,208(sp)] on this walk (          does not apply to arm 20). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
(*     /      the built Tr2 retargets of the 11-15 read helpers (     ): obyte, u16_fun (P_u16_u64), u8_val, u8_pc, u8_pre
   (P_aflag), u16_of_bytes64 (P_frame_hdr) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag P_frame_hdr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_mut.   (* u16_val / u16_pc by name, not imported *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep VmCells.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** the r2 cut points of arm 20 (symbol plus offset)                  *)
(* ===================================================================== *)
Definition P_IP_ENTRY : Z := (addr! (AddrP.f_target_run + 0xbbc)).       (** = P_ARM_ENTRY 20 *)
Definition P_IP_RET_WI : Z := (addr! (AddrP.f_target_run + 0xbcc)).      (** ra of the jal want_inf *)
Definition P_IP_RET_STAGE : Z := (addr! (AddrP.f_target_run + 0xc10)).   (** ra of the jal stage_bytes *)
Definition P_IP_CLAMP : Z := (addr! (AddrP.f_target_run + 0x2164)).      (** after or a0,a3,a0 : a0 = the u16, a1 = the byte % 5 *)
Definition P_IP_ZS : Z := (addr! (AddrP.f_target_run + 0x2198)).         (** the stream stores before jal inflate *)
Definition P_IP_RET_INF : Z := (addr! (AddrP.f_target_run + 0x21c8)).    (** ra of the jal inflate *)
Definition P_IP_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x2208)).   (** ra of the jal dsl_note (the push line) *)
Definition P_IP_FMT : Z := (addr! (AddrP.p_target_run__21e8 + -1529)).   (** the push line's format (auipc +0x21e8, add -1529) *)
Definition P_IP_RET_REPORT : Z := (addr! (AddrP.f_target_run + 0x2224)). (** ra of the jal dsl_report *)
Definition P_IP_RFMT : Z := (addr! (AddrP.p_target_run__220c + -1510)).  (** the report's tag "inf_push" (auipc +0x220c) *)
Definition P_IP_RET_CNT : Z := (addr! (AddrP.f_target_run + 0x2244)).    (** ra of the counters line's jal dsl_note *)
Definition P_IP_CFMT : Z := (addr! (AddrP.p_target_run__2234 + -1206)).  (** the counters line's format (auipc +0x2234) *)
Definition P_IP_RET_MSG : Z := (addr! (AddrP.f_target_run + 0x2250)).    (** ra of the jal note_msg: report_ihdr inline *)
Definition P_IP_RIH1 : Z := (addr! (AddrP.f_target_run + 0x226c)).       (** report_ihdr: the header line's loads *)
Definition P_IP_RET_RIH : Z := (addr! (AddrP.f_target_run + 0x22a8)).    (** ra of the header line's jal dsl_note *)
Definition P_IP_RIH_NAME : Z := (addr! (AddrP.f_target_run + 0x22c8)).   (** the name report (and the extra report's ra) *)
Definition P_IP_RIH_COMM : Z := (addr! (AddrP.f_target_run + 0x22e8)).   (** the comment report (and the name report's ra) *)
Definition P_IP_KEEP : Z := (addr! (AddrP.f_target_run + 0x2308)).       (** keep(V, K_RAW, sc_out, produced) (the comment report's ra) *)
Definition P_IP_RET_KEEP : Z := (addr! (AddrP.f_target_run + 0x231c)).   (** ra of the jal keep: the cursors cleared, s11 *)
Definition P_IP_HFMT : Z := (addr! (AddrP.p_target_run__2288 + -495)).   (** the header line's format (auipc +0x2288) *)
Definition P_IP_HWHAT : Z := (addr! (AddrP.p_target_run__228c + -1973)). (** the header line's what string "hdr" (auipc +0x228c) *)
Definition P_IP_XTAG : Z := (addr! (AddrP.p_target_run__22b4 + -1293)).  (** the extra report's tag (auipc +0x22b4) *)
Definition P_IP_NTAG : Z := (addr! (AddrP.p_target_run__22d4 + 737)).    (** the name report's tag (auipc +0x22d4) *)
Definition P_IP_CTAG : Z := (addr! (AddrP.p_target_run__22f4 + 590)).    (** the comment report's tag (auipc +0x22f4) *)
(** the ihdr statics after d_ihdr (PDSL_STATICS + 48 .. + 80): the three buffer pointers and their 32-bit lengths *)
Notation IP_XPTR := (addr! (PDSL_STATICS + 48)) (only parsing).
Notation IP_NPTR := (addr! (PDSL_STATICS + 56)) (only parsing).
Notation IP_CPTR := (addr! (PDSL_STATICS + 64)) (only parsing).
Notation IP_XLEN := (addr! (PDSL_STATICS + 72)) (only parsing).
Notation IP_NLEN := (addr! (PDSL_STATICS + 76)) (only parsing).
Notation IP_CLEN := (addr! (PDSL_STATICS + 80)) (only parsing).
(** the five flush values of the r2 rodata table (dsl.c: Z_NO_FLUSH, Z_SYNC_FLUSH, Z_FINISH, Z_BLOCK, Z_TREES) *)
Definition ip_flush (i : Z) : Z := nth (Z.to_nat i) [0; 2; 4; 5; 6] 0.

Lemma P_IP_ENTRY_arm : P_IP_ENTRY = P_ARM_ENTRY 20.
Proof. vm_compute. reflexivity. Qed.
Lemma P_IP_ACCT : P_ACCT = (addr! (AddrP.f_target_run + 0x3acc)).
Proof. reflexivity. Qed.

(* ===================================================================== *)
(** ** u16_val / u16_pc:    , the built Tr2 retarget D17b/DP/Tr2/Sp/PA_mut.v l.59-60 (11-15 PA_mut l.56-57), by name  *)
(* ===================================================================== *)
Notation u16_val := PA_mut.u16_val (only parsing).
Notation u16_pc := PA_mut.u16_pc (only parsing).

Lemma le8_Z_to_bvIP : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Z_to_le_bytes_mod 8 v 64). lia.
Qed.

(* ===================================================================== *)
(** ** the walk                                                          *)
(* ===================================================================== *)

(** +0xbbc: hn := 0 at sp + 280 ; want_inf(V, &hn) *)
Lemma oip_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 280) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 0)] -> munch [(SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520))
                      (Z_to_bv 64 (SP + 280)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_want_inf) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI OPC K. unfold P_IP_ENTRY, P_IP_RET_WI in *.
  pose proof (munch_refl [(SP + 280, SP + 288)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_inf *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0xbcc: back from want_inf (a0 = the stream word): s11 := 2 ; the three NULL tests (s, sc_in, sc_out) each to the
    accounting tail +0x3acc ; then s11 := s6, s6 := s10, s10 := s3 (parked) ; stage_bytes(V, 8192, K_ZBUF = 2) *)
Lemma oip_s1 : forall (Q : machine_state -> Prop) (SP pv sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m AddrP.d_sc_in [C8 (Z_to_bv 64 sin)] ->
  rw_cells psegs m AddrP.d_sc_out [C8 (Z_to_bv 64 sout)] ->
  (* s = NULL: the accounting tail with s11 = 2 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_in = NULL *)
  (pv <> 0 -> sin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_out = NULL *)
  (pv <> 0 -> sin <> 0 -> sout = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 sout) (Z_to_bv 64 sin) x12 x13 x14
                      x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* all live: at stage_bytes's entry, s6 / s10 / s3 parked in s11 / s6 / s10 *)
  (pv <> 0 -> sin <> 0 -> sout <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520))
                      (Z_to_bv 64 sin) (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17
                      x18 x19 x20 x21 x26 x23 (Z_to_bv 64 PDSL_STATICS) x25 x19 x22 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SIR SOR MI CI CO KS0 KS1 KS2 KC.
  unfold P_IP_RET_WI, P_IP_RET_STAGE, P_ACCT, PDSL_STATICS in *.
  (* li s11,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
    (* ld a1,8(s8) ; bnez a1 *)
    zstep. zstep.
    destruct (Z.eq_dec sin 0) as [IZ|INZ].
    + subst sin. br_f B1. try clear B1. zstep. exact (KS1 PNZ eq_refl).
    + br_t B1. try clear B1.
      (* mv s0,a0 ; ld a0,16(s8) ; bnez a0 *)
      zstep. zstep. zstep.
      destruct (Z.eq_dec sout 0) as [OZ|ONZ].
      * subst sout. br_f B2. try clear B2. zstep. exact (KS2 PNZ INZ eq_refl).
      * br_t B2. try clear B2.
        (* mv s11,s6 ; mv s6,s10 ; mv s10,s3 ; add a0,sp,520 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact (KC PNZ INZ ONZ).
Qed.

(** the inline operand reads (11-15 P_infpushO_head's ofunIP, verbatim) *)
Ltac ofunIP1 :=
  repeat match goal with
  | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
                                   | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
  end; cbn [fst snd mv_pc mv_frame_end set_pc].
Ltac ofunIP := unfold u16_val, u16_pc, u16_fun, obyte, u8_pc, u8_val;
  ofunIP1; ofunIP1; ofunIP1; ofunIP1; rewrite ?Z.add_0_r, ?Z.mul_0_r, ?Z.add_0_r;
  repeat match goal with |- context [?a + ?b + ?c] => is_Zlit b; is_Zlit c; let e := eval vm_compute in (b + c) in
                           replace (a + b + c) with (a + e) by lia end.

(** zstep leaves `or a0,a3,a0` as a land with the all-ones mask, not a mod *)
Lemma u16_of_bytes64IP : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (Z.shiftl hi 8) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply u16_of_bytes64; assumption.
Qed.

Lemma land_ones64_IP : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx.
Qed.

(** clang's quotient by 16385 of a u16, in zstep's all-ones-mask form: (v << 48) mulhu 0xfffd0000, then >> 30 *)
Lemma clamp_q_IP : forall vv, 0 <= vv < 65536 ->
  Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl vv 48) 18446744073709551615 * 4294770688) 64) 18446744073709551615) 30
  = vv / 16385.
Proof.
  intros vv VR.
  rewrite (land_ones64_IP (Z.shiftl vv 48)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite (land_ones64_IP (Z.shiftr (vv * 2 ^ 48 * 4294770688) 64))
    by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite !Z.shiftr_div_pow2 by lia. rewrite Z.div_div by lia.
  change (2 ^ 48) with 281474976710656. change (2 ^ 64 * 2 ^ 30) with 19807040628566084398385987584.
  Z.div_mod_to_equations; lia.
Qed.

(** the clamp as zstep leaves it: s4 = (v - (q << 14 | q)) & 0xffff with q = v / 16385, i.e. v mod 16385 *)
Lemma clamp16385_IP : forall vv, 0 <= vv < 65536 ->
  Z.land
    (Z.land
       (vv + - Z.lor
          (Z.land
             (Z.shiftl (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl vv 48) 18446744073709551615 * 4294770688) 64)
                                         18446744073709551615) 30) 14)
             18446744073709551615)
          (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl vv 48) 18446744073709551615 * 4294770688) 64)
                            18446744073709551615) 30))
       18446744073709551615)
    65535 = vv mod 16385.
Proof.
  intros vv VR. rewrite (clamp_q_IP vv VR).
  assert (C : vv / 16385 = 0 \/ vv / 16385 = 1 \/ vv / 16385 = 2 \/ vv / 16385 = 3) by (Z.div_mod_to_equations; lia).
  change 65535 with (Z.ones 16). change 18446744073709551615 with (Z.ones 64).
  destruct C as [C|[C|[C|C]]]; rewrite C;
    (lazymatch goal with |- context [Z.lor ?a ?b] =>
       let r := eval cbv in (Z.lor a b) in change (Z.lor a b) with r end);
    rewrite !Z.land_ones by lia; try change (2 ^ 64) with 18446744073709551616; try change (2 ^ 16) with 65536;
    Z.div_mod_to_equations; lia.
Qed.

(** +0x2164: the clamp (clang: v - (v / 16385) * 16385 by sll 48 ; mulhu by         << 4 ; srl 30, then q << 14 | q) into s4,
    sin = 8(s8), a1 = 4 * fl (the flush table index), the 0xffff mask *)
Lemma oip_s2c : forall (Q : machine_state -> Prop) (SP vv ch sin : Z) (w10 w11 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= vv < 65536 -> 0 <= ch < 5 -> 0 <= sin < 2^64 -> w10 = Z_to_bv 64 vv -> w11 = Z_to_bv 64 ch ->
  rw_cells psegs m AddrP.d_sc_in [C8 (Z_to_bv 64 sin)] ->
  (forall z10 z13 : word,
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 (Z_to_bv 64 (4 * ch)) (Z_to_bv 64 sin) z13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 (vv mod 16385)) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_ZS) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 w10 w11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_CLAMP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VR CR SIR E10 E11 CI K. subst w10 w11.
  unfold P_IP_CLAMP, P_IP_ZS, PDSL_STATICS in *.
  (* lui ; sll ; sll ; mulhu ; srl ; sll ; or ; lui ; sub ; ld a2,8(s8) ; sll a1,a1,2 ; addw ; and s4 *)
  do 13 zstep.
  try (replace (Z.shiftl ch 2) with (4 * ch) by (rewrite Z.shiftl_mul_pow2 by lia; lia)).
  try (rewrite (land_ones64_IP (4 * ch)) by lia).
  rewrite (clamp16385_IP vv VR).
  eapply K.
Qed.

(** +0xc10: back from stage_bytes (a0 = the staged count): s3 := a0 ; the inline dsl_bounded(V, SC_OUT) (a u16 read, kept
    mod 16385 below) and dsl_choice(V, 5) (one byte, % 5 by clang's multiply by 205), the cursor at sp + 536 advanced per
    byte read; the four paths (no byte / one / two / three bytes left) join at +0x2160 (or a0,a3,a0) and run the clamp *)
Lemma oip_s2 : forall (Q : machine_state -> Prop) (SP sin : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= sin < 2^64 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  rw_cells psegs m AddrP.d_sc_in [C8 (Z_to_bv 64 sin)] ->
  (forall (m' : word -> option byte) (z10 z13 z14 : word),
     VAT psegs m' (SP + 520) (set_pc (set_pc v (u16_pc v P)) (u8_pc (set_pc v (u16_pc v P)))) ->
     u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10
                      (Z_to_bv 64 (4 * (u8_val (set_pc v (u16_pc v P)) P mod 5))) (Z_to_bv 64 sin) z13 z14 x15 x16 x17
                      x18 x10 (Z_to_bv 64 (u16_val v P mod 16385)) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_ZS) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SIR V PB MI PRE PLO CI K.
  unfold P_IP_RET_STAGE, PDSL_STATICS in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (zbyte_at_range P (mv_pc v)) as BR0. pose proof (zbyte_at_range P (mv_pc v + 1)) as BR1.
  pose proof (zbyte_at_range P (mv_pc v + 2)) as BR2.
  vat_open V.
  (* ld a2 = pc ; ld a1 = fe ; mv s3,a0 ; bltu pc, fe *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: { (* ===== no byte at all: the u16 0, the choice 0, the cursor unchanged ===== *)
    br_f B1. clear B1.
    (* j +0x2104 ; li a0,0 ; bltu (not taken) *)
    zstep. zstep. zstep. br_f B2. clear B2.
    (* j +0xc40 ; li a3,0 ; bgeu (taken) *)
    zstep. zstep. zstep. br_t B3. clear B3.
    (* +0xc4c: li a1,0 ; j +0x2160 ; or a0,a3,a0 *)
    zstep. zstep. zstep. rewrite ?Z.lor_0_l.
    eapply (oip_s2c _ SP (u16_val v P) (u8_val (set_pc v (u16_pc v P)) P mod 5) sin);
      [ofunIP; lia| apply Z.mod_pos_bound; lia| exact SIR| f_equal; ofunIP; lia| f_equal; ofunIP; first [reflexivity| lia]|
       eassumption|].
    intros z10 z13. eapply K; [ofunIP; vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
  (* ===== the low byte, inline ===== *)
  br_t B1. clear B1.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  (* +0xc24: ld a0 = prog ; add ; add a2 = pc+1 ; sd pc *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  (* lbu a0 ; bgeu pc+1, fe *)
  zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
  2: { (* ===== the low byte only: the u16 = the low byte, the choice 0, the cursor pc+1 ===== *)
    br_t B2. clear B2.
    (* +0xc40: li a3,0 ; bgeu (taken) *)
    zstep. zstep. br_t B3. clear B3.
    (* +0xc4c: li a1,0 ; j +0x2160 ; or a0,a3,a0 *)
    zstep. zstep. zstep. rewrite ?Z.lor_0_l.
    eapply (oip_s2c _ SP (u16_val v P) (u8_val (set_pc v (u16_pc v P)) P mod 5) sin);
      [ofunIP; lia| apply Z.mod_pos_bound; lia| exact SIR| f_equal; ofunIP; rewrite ?ZB0; lia|
       f_equal; ofunIP; first [reflexivity| lia]| eassumption|].
    intros z10 z13. eapply K; [ofunIP; vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
  (* ===== the high byte ===== *)
  br_f B2. clear B2.
  destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  (* j +0x2110 ; ld a3 = prog ; add ; add a2 = pc+2 ; sd pc *)
  zstep. zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  (* lbu a3 ; sll a3,a3,8 *)
  zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
  zstep.
  (* +0x2128: bltu pc+2, fe *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 2) (mv_frame_end v)) as [LT3|GE3].
  2: { (* ===== no choice byte: the choice 0, the cursor pc+2 ===== *)
    br_f B3. clear B3.
    (* j +0xc4c ; li a1,0 ; j +0x2160 ; or a0,a3,a0 *)
    zstep. zstep. zstep. zstep.
    eapply (oip_s2c _ SP (u16_val v P) (u8_val (set_pc v (u16_pc v P)) P mod 5) sin);
      [ofunIP; lia| apply Z.mod_pos_bound; lia| exact SIR|
       f_equal; first [rewrite (u16_of_bytes64IP (bv_unsigned b0) (bv_unsigned b1)) by lia| idtac]; ofunIP; rewrite ?ZB0, ?ZB1; lia|
       f_equal; ofunIP; first [reflexivity| lia]| eassumption|].
    intros z10 z13. eapply K; [ofunIP; vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
  (* ===== the choice byte ===== *)
  br_t B3. clear B3.
  destruct (nth_error_in P (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  (* +0x2130: ld a1 = prog ; add a4 = pc+3 ; sd pc ; add a1 *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
  (* lbu a1 ; li a2,205 ; mul ; srl 10 ; sll 2 ; subw ; subw ; zext.b *)
  zstep. do 7 zstep.
  rewrite <- ?ZB2.
  (* b mod 5: clang's reciprocal division of a byte by 5, checked on all 256 values *)
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    let Fb := (eval pattern (zbyte_at P (mv_pc v + 2)) in (Z.land e 255)) in
    lazymatch Fb with ?f _ =>
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 5)) ltac:(vm_compute; reflexivity) (zbyte_at P (mv_pc v + 2)) BR2) as E5;
      cbv beta in E5; apply Z.eqb_eq in E5; rewrite E5
    end
  end.
  (* +0x2160: or a0,a3,a0 *)
  zstep.
  eapply (oip_s2c _ SP (u16_val v P) (u8_val (set_pc v (u16_pc v P)) P mod 5) sin);
    [ofunIP; lia| apply Z.mod_pos_bound; lia| exact SIR|
     f_equal; first [rewrite (u16_of_bytes64IP (bv_unsigned b0) (bv_unsigned b1)) by lia| idtac]; ofunIP; rewrite ?ZB0, ?ZB1; lia|
     f_equal; ofunIP; first [reflexivity| lia]| eassumption|].
  intros z10 z13. eapply K; [ofunIP; vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
Qed.

(** +0x2198: the four stream cursors (next_in := sin, avail_in := the staged count, next_out := sout, avail_out := the
    clamp) ; flush := flushes[fl] (the r2 rodata table, five words, auipc +0x21a4) ; inflate(s, flush) *)
Lemma oip_s3 : forall (Q : machine_state -> Prop) (SP pv sin sout nin oc fl : Z) (wni wai wno wao : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x18 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> (pv + 36 <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> pv + 36 <= 2^64 ->
  0 <= sin < 2^64 -> 0 <= sout < 2^64 -> 0 <= nin < 2^64 -> 0 <= oc < 2^64 -> 0 <= fl < 5 ->
  mem_inv psegs m ->
  rw_cells psegs m AddrP.d_sc_out [C8 (Z_to_bv 64 sout)] ->
  rw_cells psegs m pv [C8 wni] -> rw_cells psegs m (pv + 8) [C4 wai] ->
  rw_cells psegs m (pv + 24) [C8 wno] -> rw_cells psegs m (pv + 32) [C4 wao] ->
  (forall (m' : word -> option byte) (z12 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 nin)] ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 sout)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 oc)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_INF) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 pv)
                      (Z_to_bv 64 (ip_flush fl)) z12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 nin) (Z_to_bv 64 oc) (Z_to_bv 64 (ip_flush fl))
                      x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_inflate) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 (Z_to_bv 64 (4 * fl)) (Z_to_bv 64 sin) x13
                   x14 x15 x16 x17 x18 (Z_to_bv 64 nin) (Z_to_bv 64 oc) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27
                   x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_ZS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVP PVI PVB SIR SOR NIR OCR FLR MI CO NI AI NO AO K.
  unfold P_IP_ZS, P_IP_RET_INF, PDSL_STATICS in *.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (C5 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
  (* the stream below or above the image: the sc_out cell is apart from the four cursor stores either way; one sentence per
     case (     no sentence over 2 s) *)
  Local Ltac fin_s3 K :=
    match type of K with context [ip_flush ?i] =>
      let v := eval vm_compute in (ip_flush i) in change (ip_flush i) with v in K end;
    eapply K; eassumption.
  destruct PVI as [PVI|PVI].
  - (* sd a2,0(s0) ; sw s3,8(s0) ; ld a0,16(s8) ; auipc a2 ; add a2 = &flushes ; sw s4,32(s0) ; sd a0,24(s0) *)
    do 7 zstep.
    (* add a1,a2,a1 ; lw s5,0(a1) (rodata: one literal per flush) ; mv a0,s0 ; mv a1,s5 ; jal inflate *)
    destruct C5 as [E|[E|[E|[E|E]]]]; subst fl.
    + do 5 zstep. fin_s3 K.
    + do 5 zstep. fin_s3 K.
    + do 5 zstep. fin_s3 K.
    + do 5 zstep. fin_s3 K.
    + do 5 zstep. fin_s3 K.
  - do 7 zstep.
    destruct C5 as [E|[E|[E|[E|E]]]]; subst fl.
    + do 5 zstep. fin_s3 K.
    + do 5 zstep. fin_s3 K.
    + do 5 zstep. fin_s3 K.
    + do 5 zstep. fin_s3 K.
    + do 5 zstep. fin_s3 K.
Qed.

(** lbu out of a C8 cell: its low byte as a C1 cell, the other seven as a CB 7 (11-15 rw_cells_C8_loIP) *)
Lemma rw_cells_C8_loIP : forall m A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (v ≫ 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite le8_Z_to_bvIP in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.

(** lbu ; add -64 (a 64-bit add: no wrap, the byte less 64 is small) = WB_OF hn *)
Lemma wb_of_add64IP : forall hnv, bv_unsigned (Z_to_bv 8 hnv) + -64 = DslZlib.WB_OF hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  lia.
Qed.

(** lwu of a C4 cell holding a 32-bit value *)
Lemma zx32_IP : forall ain, 0 <= ain < 2^32 -> zx32 (Z_to_bv 64 ain) = Z_to_bv 64 ain.
Proof.
  intros ain H. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite (Z.mod_small ain) by lia. rewrite Z.mod_small by lia.
  reflexivity.
Qed.

(** lw avail_out ; subw from cap ; sll 32 ; srl 32: produced = cap - avail_out (both small) *)
Lemma produced_IP : forall oc aout, 0 <= aout <= oc -> oc < 2^31 ->
  Z.land (Z.land (bv_swrap 32 (oc - bv_unsigned (sx32 (Z_to_bv 64 aout)))) 18446744073709551615) 4294967295 = oc - aout.
Proof.
  intros oc aout A O. rewrite sx32_small by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite (Z.mod_small aout) by lia. rewrite swrap32_id by lia.
  change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  rewrite Z.mod_small by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

(** +0x21c8: back from inflate (a0 = rc): s1 := rc ; s2 := produced = cap - avail_out (32-bit, zero-extended) ; the push
    line's arguments (a2 = WB_OF hn from the byte at sp + 280, a3 = flush, a4 = in, a5 = cap, a6 = rc, a7 = avail_in) *)
Lemma oip_s4 : forall (Q : machine_state -> Prop) (SP pv hnv nin oc ain aout flv : Z) (rc : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv -> pv + 36 <= 2^64 ->
  0 <= aout <= oc -> oc < 2^31 -> 0 <= ain < 2^32 -> 0 <= nin < 2^64 -> 0 <= flv < 2^64 ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
  rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 ain)] -> rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 aout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) rc
                   (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_IP_FMT) (Z_to_bv 64 (DslZlib.WB_OF hnv)) (Z_to_bv 64 flv)
                   (Z_to_bv 64 nin) (Z_to_bv 64 oc) rc (Z_to_bv 64 ain)
                   (Z_to_bv 64 (oc - aout)) (Z_to_bv 64 nin) (Z_to_bv 64 oc) (Z_to_bv 64 flv) x22 x23
                   (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 nin) (Z_to_bv 64 oc) (Z_to_bv 64 flv) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27
                   x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_INF) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PV0 PVB AOR OCR AIR NIR FLR HN AI AO K.
  unfold P_IP_RET_INF, P_IP_RET_NOTE, P_IP_FMT, PDSL_STATICS in *.
  (* mv s1,a0 ; lw a0,32(s0) ; lwu a7,8(s0) *)
  zstep. zstep. zstep.
  (* lbu a1,280(sp) *)
  pose proof (rw_cells_C8_loIP _ _ _ HN) as HN1. zstep. clear HN1.
  (* subw a0,s4,a0 ; sll 32 ; srl s2 32 ; add a2,a1,-64 ; auipc ; add a1 = fmt ; add a0,sp,520 ; mv a3..a6 ; jal dsl_note *)
  do 12 zstep.
  rewrite (zx32_IP ain) by lia. rewrite (produced_IP oc aout) by lia. rewrite wb_of_add64IP.
  exact K.
Qed.

(** +0x2208: back from the push line's note: report(V, "inf_push", rc, sc_out, produced) *)
Lemma oip_s5 : forall (Q : machine_state -> Prop) (SP sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sout < 2^64 ->
  rw_cells psegs m AddrP.d_sc_out [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520))
                   (Z_to_bv 64 P_IP_RFMT) x9 (Z_to_bv 64 sout) x18 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_report) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SOR CO K. unfold P_IP_RET_NOTE, P_IP_RET_REPORT, P_IP_RFMT, PDSL_STATICS in *.
  (* ld a3,16(s8) ; auipc ; add a1 = tag ; add a0,sp,520 ; mv a2,s1 ; mv a4,s2 ; jal dsl_report *)
  do 7 zstep.
  exact K.
Qed.

(** +0x2224: back from report: the counters line (a2 = total_in, a3 = total_out, a4 = adler, a5 = data_type) *)
Lemma oip_s6 : forall (Q : machine_state -> Prop) (SP pv dt : Z) (wti wto wad : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> pv + 104 <= 2^64 -> -2^31 <= dt < 2^31 ->
  rw_cells psegs m (pv + 16) [C8 wti] -> rw_cells psegs m (pv + 40) [C8 wto] ->
  rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 dt)] -> rw_cells psegs m (pv + 96) [C8 wad] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_CNT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520))
                   (Z_to_bv 64 P_IP_CFMT) wti wto wad (Z_to_bv 64 dt) x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PV0 PVB DTR TI TO DT AD K. unfold P_IP_RET_REPORT, P_IP_RET_CNT, P_IP_CFMT in *.
  (* ld a2,16(s0) ; ld a3,40(s0) ; lw a5,88(s0) ; ld a4,96(s0) ; auipc ; add a1 = fmt ; add a0,sp,520 ; jal dsl_note *)
  do 8 zstep.
  rewrite (sx32_small dt) by lia.
  exact K.
Qed.

(** +0x2244: back from the counters line: note_msg(V, s) *)
Lemma oip_s7 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) x8
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_note_msg) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_CNT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_IP_RET_CNT, P_IP_RET_MSG in *.
  (* add a0,sp,520 ; mv a1,s0 ; jal note_msg *)
  zstep. zstep. zstep.
  exact K.
Qed.

(** report_ihdr, inlined. +0x2250: back from note_msg: a0 := ihdr ; s5 := 1 ; s4 := sp + 712 ; the parked registers
    restored (s3 := s10, s10 := s6, s6 := s11) ; ihdr = 0: straight to keep *)
Lemma oip_r0 : forall (Q : machine_state -> Prop) (SP ih : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= ih < 2^64 ->
  rw_cells psegs m AddrP.d_ihdr [C8 (Z_to_bv 64 ih)] ->
  (ih = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ih) x11 x12 x13 x14 x15 x16 x17
                      x18 x26 (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x27 x23 (Z_to_bv 64 PDSL_STATICS) x25 x22 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_KEEP) fc None m (seg_rom psegs))) ->
  (ih <> 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ih) x11 x12 x13 x14 x15 x16 x17
                      x18 x26 (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x27 x23 (Z_to_bv 64 PDSL_STATICS) x25 x22 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_RIH1) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros IHR CH K0 K1. unfold P_IP_RET_MSG, P_IP_KEEP, P_IP_RIH1, PDSL_STATICS in *.
  (* ld a0,40(s8) ; li s5,1 ; add s4,sp,712 ; mv s3,s10 ; mv s10,s6 ; mv s6,s11 ; beqz a0 *)
  do 7 zstep.
  destruct (Z.eq_dec ih 0) as [IZ|INZ].
  - subst ih. br_t B0. try clear B0. exact (K0 eq_refl).
  - br_f B0. try clear B0. exact (K1 INZ).
Qed.

(** +0x226c: the header line: text, time, xflags, os, extra_len, hcrc, done out of the gz_header at ihdr; extra_len and
    hcrc go on the stack at 0(sp) / 8(sp); dsl_note(V, fmt, "hdr", done, text, time, xf, os, xlen, hcrc) *)
Lemma oip_r1 : forall (Q : machine_state -> Prop) (SP ih : Z) (wtx wtm wxf wos wxl whc wdn ws0 ws1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= ih -> ih + 76 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m ih [C4 wtx] -> rw_cells psegs m (ih + 8) [C8 wtm] -> rw_cells psegs m (ih + 16) [C4 wxf] ->
  rw_cells psegs m (ih + 20) [C4 wos] -> rw_cells psegs m (ih + 32) [C4 wxl] -> rw_cells psegs m (ih + 68) [C4 whc] ->
  rw_cells psegs m (ih + 72) [C4 wdn] ->
  rw_cells psegs m SP [C8 ws0; C8 ws1] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' SP [C8 (sx32 wxl); C8 (sx32 whc)] -> munch [(SP, SP + 16)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_RIH) (Z_to_bv 64 SP) x3 x4 (sx32 wxl) (sx32 whc) x7 x8 x9
                      (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_IP_HFMT) (Z_to_bv 64 P_IP_HWHAT) (sx32 wdn) (sx32 wtx) wtm
                      (sx32 wxf) (sx32 wos) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_note) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ih) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RIH1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB IH0 IHB MI TX TM XF OS XL HC DN SW K.
  unfold P_IP_RIH1, P_IP_RET_RIH, P_IP_HFMT, P_IP_HWHAT in *.
  pose proof (munch_refl [(SP, SP + 16)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lw t0,32 ; lw t1,68 ; lw a3,72 ; lw a4,0 ; ld a5,8 ; lw a6,16 ; lw a7,20 ; auipc a1 ; auipc a2 ; add a0,sp,520 ;
     add a1 ; add a2 ; sd t0,0(sp) ; sd t1,8(sp) ; jal dsl_note *)
  do 15 zstep.
  eapply K; eassumption.
Qed.

(** +0x22a8: back from the header line: report(V, "  hdr_extra", 0, extra, extra_n) when the extra buffer is live *)
Lemma oip_r2 : forall (Q : machine_state -> Prop) (SP pe ne : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pe < 2^64 -> (pe <> 0 -> 0 <= ne < 2^32) ->
  rw_cells psegs m IP_XPTR [C8 (Z_to_bv 64 pe)] -> rw_cells psegs m IP_XLEN [C4 (Z_to_bv 64 ne)] ->
  (pe = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 pe) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_RIH_NAME) fc None m (seg_rom psegs))) ->
  (pe <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RIH_NAME) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520))
                      (Z_to_bv 64 P_IP_XTAG) (Z_to_bv 64 0) (Z_to_bv 64 pe) (Z_to_bv 64 ne) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_report) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_RIH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PER NER CP CL K0 K1. unfold P_IP_RET_RIH, P_IP_RIH_NAME, P_IP_XTAG, PDSL_STATICS in *.
  (* ld a3,48(s8) ; beqz a3 *)
  zstep. zstep.
  destruct (Z.eq_dec pe 0) as [PZ|PNZ].
  - subst pe. br_t B0. try clear B0. exact (K0 eq_refl).
  - br_f B0. try clear B0.
    (* lwu a4,72(s8) ; auipc ; add a1 = tag ; add a0,sp,520 ; li a2,0 ; jal dsl_report *)
    do 6 zstep. rewrite (zx32_IP ne) by exact (NER PNZ). exact (K1 PNZ).
Qed.

(** +0x22c8: report(V, "  hdr_name", 0, name, name_n) when the name buffer is live *)
Lemma oip_r3 : forall (Q : machine_state -> Prop) (SP pe ne : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pe < 2^64 -> (pe <> 0 -> 0 <= ne < 2^32) ->
  rw_cells psegs m IP_NPTR [C8 (Z_to_bv 64 pe)] -> rw_cells psegs m IP_NLEN [C4 (Z_to_bv 64 ne)] ->
  (pe = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 pe) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_RIH_COMM) fc None m (seg_rom psegs))) ->
  (pe <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RIH_COMM) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520))
                      (Z_to_bv 64 P_IP_NTAG) (Z_to_bv 64 0) (Z_to_bv 64 pe) (Z_to_bv 64 ne) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_report) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RIH_NAME) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PER NER CP CL K0 K1. unfold P_IP_RIH_NAME, P_IP_RIH_COMM, P_IP_NTAG, PDSL_STATICS in *.
  (* ld a3,56(s8) ; beqz a3 *)
  zstep. zstep.
  destruct (Z.eq_dec pe 0) as [PZ|PNZ].
  - subst pe. br_t B0. try clear B0. exact (K0 eq_refl).
  - br_f B0. try clear B0.
    (* lwu a4,76(s8) ; auipc ; add a1 = tag ; add a0,sp,520 ; li a2,0 ; jal dsl_report *)
    do 6 zstep. rewrite (zx32_IP ne) by exact (NER PNZ). exact (K1 PNZ).
Qed.

(** +0x22e8: report(V, "  hdr_comm", 0, comment, comm_n) when the comment buffer is live *)
Lemma oip_r4 : forall (Q : machine_state -> Prop) (SP pe ne : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pe < 2^64 -> (pe <> 0 -> 0 <= ne < 2^32) ->
  rw_cells psegs m IP_CPTR [C8 (Z_to_bv 64 pe)] -> rw_cells psegs m IP_CLEN [C4 (Z_to_bv 64 ne)] ->
  (pe = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 pe) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_KEEP) fc None m (seg_rom psegs))) ->
  (pe <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520))
                      (Z_to_bv 64 P_IP_CTAG) (Z_to_bv 64 0) (Z_to_bv 64 pe) (Z_to_bv 64 ne) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_report) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RIH_COMM) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PER NER CP CL K0 K1. unfold P_IP_RIH_COMM, P_IP_KEEP, P_IP_CTAG, PDSL_STATICS in *.
  (* ld a3,64(s8) ; beqz a3 *)
  zstep. zstep.
  destruct (Z.eq_dec pe 0) as [PZ|PNZ].
  - subst pe. br_t B0. try clear B0. exact (K0 eq_refl).
  - br_f B0. try clear B0.
    (* lwu a4,80(s8) ; auipc ; add a1 = tag ; add a0,sp,520 ; li a2,0 ; jal dsl_report *)
    do 6 zstep. rewrite (zx32_IP ne) by exact (NER PNZ). exact (K1 PNZ).
Qed.

(** +0x2308: keep(V, K_RAW = 1, sc_out, produced) *)
Lemma oip_s8 : forall (Q : machine_state -> Prop) (SP sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sout < 2^64 ->
  rw_cells psegs m AddrP.d_sc_out [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520))
                   (Z_to_bv 64 1) (Z_to_bv 64 sout) x18 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_keep) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SOR CO K. unfold P_IP_KEEP, P_IP_RET_KEEP, PDSL_STATICS in *.
  (* ld a2,16(s8) ; add a0,sp,520 ; li a1,1 ; mv a3,s2 ; jal keep *)
  do 5 zstep.
  exact K.
Qed.

(** sltiu a0,s1,2 ; xor s11,a0,1 over the sign-extended rc *)
Lemma s11_rc_IP : forall rcv, -2^63 <= rcv < 2^63 ->
  Z.lxor (Z.b2z (Z.land rcv 18446744073709551615 <? 2)) 1 = (if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1).
Proof.
  intros rcv R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.eq_dec rcv 0) as [->|N0]; [reflexivity|].
  destruct (Z.eq_dec rcv 1) as [->|N1]; [reflexivity|].
  replace (rcv mod 2 ^ 64 <? 2) with false.
  - replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
    replace (rcv =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1). reflexivity.
  - symmetry. apply Z.ltb_ge. Z.div_mod_to_equations. lia.
Qed.

(** +0x231c: back from keep: the stream's four cursors cleared ; s11 := (rc is Z_OK or Z_STREAM_END ? 0 : 1) ; the
    accounting tail +0x3acc *)
Lemma oip_s9 : forall (Q : machine_state -> Prop) (SP pv rcv : Z) (wni wai wno wao : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> pv + 36 <= 2^64 -> -2^63 <= rcv < 2^63 -> mem_inv psegs m ->
  rw_cells psegs m pv [C8 wni] -> rw_cells psegs m (pv + 8) [C4 wai] ->
  rw_cells psegs m (pv + 24) [C8 wno] -> rw_cells psegs m (pv + 32) [C4 wao] ->
  (forall (m' : word -> option byte) (z10 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 rcv) z10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26
                      (Z_to_bv 64 (if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1)) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 rcv) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PV0 PVB RCR MI NI AI NO AO K. unfold P_IP_RET_KEEP, P_ACCT in *.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,0(s0) ; sw zero,8(s0) ; sd zero,24(s0) ; sw zero,32(s0) ; sltiu a0,s1,2 ; xor s11,a0,1 ; j +0x3acc *)
  do 7 zstep.
  rewrite (s11_rc_IP rcv) by lia.
  eapply K; eassumption.
Qed.
