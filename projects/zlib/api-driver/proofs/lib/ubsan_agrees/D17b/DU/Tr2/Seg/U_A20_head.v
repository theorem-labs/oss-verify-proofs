(*                       the machine pieces of ARM 20 (OP_INF_PUSH) INLINED in target_run on the r2 UBSAN pin (           ,
   api         , lps         ), entry P_ARM_ENTRY 20 = target_run+0xeb0, exit through the accounting tail target_run+0x2944.
   PORT by symbol plus offset of the 11-15 walk D17b/DP/Sp/P_infpushO_head.v (w2 plain-tactic source;        's UBSan
   section: in r2 dsl_step is inlined in the UBSan target_run, so the walk has the PLAIN shape) with the UBSan r2 values:
   frame D17b/DU/Tr2/PSpFrame (V = SPF+504, hn = SPF+264, frame 1312), loop registers (s3 = basis, s4 = 8, s6 = SPF+696,
   s7 = 255, s8 = statics, s9 = SPF+1080, s11 = 1; op index in s5; rc of the arm in s10). The r2 UBSan code differs from
   the plain walk in these named ways (read off my disassembly dis/target_run_ubsan.dis,              over the r2 UBSan pin):
   - dsl_bounded / dsl_choice are NOT inline: three calls of dsl_u8 (lo, hi, choice byte; the built r2 lemma
     D17b/DU/Sp/U_u8.dsl_u8_spec), then the clamp mod 16385 by mul 65533 / srl 30 and the byte mod 5 by mul 205 / srl 10;
   - UBSan checks shown not taken: the z_stream alignment (s & 7), the flush-table pointer-overflow check (twice), the
     gz_header alignment (ihdr.h & 7); each failing side is [j target_run+0x2c80] (unimp);
   - s8 is reloaded from SPF+136 (band A: PDSL_STATICS) before the cursor stores;
   - note_counters is a call (11-15 plain: inline);
   - after note_msg: s6 := SPF+696, s7 := 255, s3 := ld SPF+224 (band B: the FNV basis);
   - the result: s10 := (rc >=u 2), s4 := 8, s11 := 1, then [j +0x2944]; the three NULL exits: s10 := 2, s11 := 1.
     +0xeb0  sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_inf                                   (oip_s0)
     +0xec0  li s10,2 ; three NULL tests (s, sc_in, sc_out) -> +0x1118 [li s11,1 ; j +0x2944] ; mv s11,a0 ;
             add a0,sp,504 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes                                             (oip_s1)
     +0xeec  mv s1,a0 ; dsl_u8 -> s0 ; dsl_u8 -> s2 ; dsl_u8 -> a0                                               (oip_s2)
     +0xf10  the alignment check of s ; the clamp ; the choice mod 5 ; s8 reload ; the four cursors ; flushes[fl] ;
             the overflow check ; jal inflate                                                                    (oip_s3)
     +0xfb0  the overflow check's second half ; rc ; produced ; the push line's note                           (oip_s4)
     +0xff8 / +0x1014 / +0x1020   report ; note_counters ; note_msg                              (oip_s5 / s6 / s7)
     +0x102c .. +0x10e8  report_ihdr inline: register restore, the ihdr test, the header line, three reports (oip_r0 .. r4)
     +0x10e8 / +0x10fc  keep(V, K_RAW, sc_out, produced) ; the cursors cleared, s10, s4, s11, j +0x2944        (oip_s8 / s9)
   No [ld s6,208(sp)] on this walk (          does not apply to arm 20). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.   (* as 11-15 P_infpushO_head *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.   (*       PARTIAL-L0: d694b843 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** the r2 UBSan cut points of arm 20 (symbol plus offset)            *)
(* ===================================================================== *)
Definition P_IP_ENTRY : Z := (addr! (AddrU.f_target_run + 0xeb0)).       (** = P_ARM_ENTRY 20 *)
Definition P_IP_RET_WI : Z := (addr! (AddrU.f_target_run + 0xec0)).      (** ra of the jal want_inf *)
Definition P_IP_FAIL : Z := (addr! (AddrU.f_target_run + 0x1118)).       (** li s11,1 ; j +0x2944 (the DSL_SKIP exit, s10 = 2) *)
Definition P_IP_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0xeec)).   (** ra of the jal stage_bytes *)
Definition P_IP_RET_U8A : Z := (addr! (AddrU.f_target_run + 0xef8)).     (** ra of the 1st jal dsl_u8 (the u16's low byte) *)
Definition P_IP_RET_U8B : Z := (addr! (AddrU.f_target_run + 0xf04)).     (** ra of the 2nd jal dsl_u8 (the u16's high byte) *)
Definition P_IP_RET_U8C : Z := (addr! (AddrU.f_target_run + 0xf10)).     (** ra of the 3rd jal dsl_u8 (the choice byte) *)
Definition P_IP_RET_INF : Z := (addr! (AddrU.f_target_run + 0xfb0)).     (** ra of the jal inflate *)
Definition P_IP_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0xff8)).    (** ra of the jal dsl_note (the push line) *)
Definition P_IP_FMT : Z := (addr! (AddrU.p_target_run__fd8 + -1777)).    (** the push line's format (auipc +0xfd8, add -1777) *)
Definition P_IP_RET_REPORT : Z := (addr! (AddrU.f_target_run + 0x1014)). (** ra of the jal dsl_report *)
Definition P_IP_RFMT : Z := (addr! (AddrU.p_target_run__ffc + -1758)).   (** the report's tag "inf_push" (auipc +0xffc) *)
Definition P_IP_RET_CNT : Z := (addr! (AddrU.f_target_run + 0x1020)).    (** ra of the jal note_counters *)
Definition P_IP_RET_MSG : Z := (addr! (AddrU.f_target_run + 0x102c)).    (** ra of the jal note_msg: report_ihdr inline *)
Definition P_IP_RIH1 : Z := (addr! (AddrU.f_target_run + 0x104c)).       (** report_ihdr: the header line's loads *)
Definition P_IP_RET_RIH : Z := (addr! (AddrU.f_target_run + 0x1088)).    (** ra of the header line's jal dsl_note *)
Definition P_IP_RIH_NAME : Z := (addr! (AddrU.f_target_run + 0x10a8)).   (** the name report (and the extra report's ra) *)
Definition P_IP_RIH_COMM : Z := (addr! (AddrU.f_target_run + 0x10c8)).   (** the comment report (and the name report's ra) *)
Definition P_IP_KEEP : Z := (addr! (AddrU.f_target_run + 0x10e8)).       (** keep(V, K_RAW, sc_out, produced) (the comment report's ra) *)
Definition P_IP_RET_KEEP : Z := (addr! (AddrU.f_target_run + 0x10fc)).   (** ra of the jal keep: the cursors cleared, s10 *)
Definition P_IP_HFMT : Z := (addr! (AddrU.p_target_run__1068 + -727)).   (** the header line's format (auipc +0x1068) *)
Definition P_IP_HWHAT : Z := (addr! (AddrU.p_target_run__106c + 1891)).  (** the header line's what string "hdr" (auipc +0x106c) *)
Definition P_IP_XTAG : Z := (addr! (AddrU.p_target_run__1094 + -1525)).  (** the extra report's tag (auipc +0x1094) *)
Definition P_IP_NTAG : Z := (addr! (AddrU.p_target_run__10b4 + 505)).    (** the name report's tag (auipc +0x10b4) *)
Definition P_IP_CTAG : Z := (addr! (AddrU.p_target_run__10d4 + 358)).    (** the comment report's tag (auipc +0x10d4) *)
Definition P_IP_FTAB : Z := (addr! (AddrU.p_target_run__f68 + -800)).    (** rodata flushes[5] (auipc +0xf68, add -800) *)
(** the ihdr statics after d_ihdr (PDSL_STATICS + 48 .. + 80): the three buffer pointers and their 32-bit lengths *)
Notation IP_XPTR := (addr! (PDSL_STATICS + 48)) (only parsing).
Notation IP_NPTR := (addr! (PDSL_STATICS + 56)) (only parsing).
Notation IP_CPTR := (addr! (PDSL_STATICS + 64)) (only parsing).
Notation IP_XLEN := (addr! (PDSL_STATICS + 72)) (only parsing).
Notation IP_NLEN := (addr! (PDSL_STATICS + 76)) (only parsing).
Notation IP_CLEN := (addr! (PDSL_STATICS + 80)) (only parsing).
(* the five flush values of the r2 rodata table at P_IP_FTAB are the model's ZArmsGen.inf_flushes (RULING      no copy) *)

Lemma P_IP_ENTRY_arm : P_IP_ENTRY = P_ARM_ENTRY 20.
Proof. vm_compute. reflexivity. Qed.
Lemma P_IP_ACCT : P_ACCT = (addr! (AddrU.f_target_run + 0x2944)).
Proof. reflexivity. Qed.

(* ===================================================================== *)
(** ** the walk                                                          *)
(* ===================================================================== *)

(** +0xeb0: hn := 0 at sp + 264 ; want_inf(V, &hn) *)
Lemma oip_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_want_inf) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI OPC K. unfold P_IP_ENTRY, P_IP_RET_WI in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_inf *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0xec0: back from want_inf (a0 = the stream word): s10 := 2 ; the three NULL tests (s, sc_in, sc_out), each to +0x1118
    [li s11,1 ; j +0x2944] ; s11 := s ; stage_bytes(V, sc_in, 8192, K_ZBUF = 2) *)
Lemma oip_s1 : forall (Q : machine_state -> Prop) (SP pv sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m AddrU.d_sc_in [C8 (Z_to_bv 64 sin)] ->
  rw_cells psegs m AddrU.d_sc_out [C8 (Z_to_bv 64 sout)] ->
  (* s = NULL: the accounting tail with s10 = 2, s11 = 1 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_in = NULL *)
  (pv <> 0 -> sin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_out = NULL *)
  (pv <> 0 -> sin <> 0 -> sout = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout) (Z_to_bv 64 sin) x12 x13 x14
                      x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) (Z_to_bv 64 1)
                      x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* all live: at stage_bytes's entry, s11 = s *)
  (pv <> 0 -> sin <> 0 -> sout <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 sin) (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) (Z_to_bv 64 pv) x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SIR SOR MI CI CO KS0 KS1 KS2 KC.
  unfold P_IP_RET_WI, P_IP_RET_STAGE, P_ACCT, PDSL_STATICS in *.
  (* li s10,2 ; beqz a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t B0. try clear B0.
    (* +0x1118: li s11,1 ; j +0x2944 *)
    zstep. zstep. exact (KS0 eq_refl).
  - br_f B0. try clear B0.
    (* ld a1,8(s8) ; beqz a1 *)
    zstep. zstep.
    destruct (Z.eq_dec sin 0) as [IZ|INZ].
    + subst sin. br_t B1. try clear B1. zstep. zstep. exact (KS1 PNZ eq_refl).
    + br_f B1. try clear B1.
      (* mv s11,a0 ; ld a0,16(s8) ; beqz a0 *)
      zstep. zstep. zstep.
      destruct (Z.eq_dec sout 0) as [OZ|ONZ].
      * subst sout. br_t B2. try clear B2. zstep. zstep. exact (KS2 PNZ INZ eq_refl).
      * br_f B2. try clear B2.
        (* add a0,sp,504 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes *)
        zstep. zstep. zstep. zstep. exact (KC PNZ INZ ONZ).
Qed.

(** the three operand bytes: v1 / v2 / v3 = V after one / two / three dsl_u8 reads *)
Definition ip_v1 (v : vmc) : vmc := set_pc v (u8_pc v).
Definition ip_v2 (v : vmc) : vmc := set_pc (ip_v1 v) (u8_pc (ip_v1 v)).
Definition ip_v3 (v : vmc) : vmc := set_pc (ip_v2 v) (u8_pc (ip_v2 v)).

(** +0xeec: back from stage_bytes (a0 = the staged count): s1 := a0 ; s0 := dsl_u8(V) ; s2 := dsl_u8(V) ; a0 := dsl_u8(V)
    (dsl_bounded's u16 low and high byte, dsl_choice's byte), through the built r2 lemma U_u8.dsl_u8_spec *)
Lemma oip_s2 : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  (forall (m' : word -> option byte) (z11 z12 z13 : word),
     VAT psegs m' (SP + 504) (ip_v3 v) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_U8C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7
                      (Z_to_bv 64 (u8_val v P)) x10 (Z_to_bv 64 (u8_val (ip_v2 v) P)) z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 (u8_val (ip_v1 v) P)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_RET_U8C) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE K.
  unfold P_IP_RET_STAGE, P_IP_RET_U8C in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) v P m F fc); [exact V| exact PB| exact MI| exact PRE]|].
  intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0xef8))) by lia.
  pose proof (u8_pre_next _ _ _ PRE) as PRE1.
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (ip_v1 v) P m1 F fc); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  intros ms2 (u11 & u12 & u13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0xf04))) by lia.
  pose proof (u8_pre_next _ _ _ PRE1) as PRE2.
  (* mv s2,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (ip_v2 v) P m2 F fc); [exact V2| exact PB2| exact MI2| exact PRE2]|].
  intros ms3 (t11 & t12 & t13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0xf10))) by lia.
  eapply K; [exact V3| exact PB3| exact MI3| | ].
  - eapply munch_trans; [eapply munch_trans; [exact MU1| exact MU2]| exact MU3].
  - eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3].
Qed.

(* ===================================================================== *)
(** ** the clamp, the choice, the cursors, inflate                       *)
(* ===================================================================== *)
(** two-byte facts by enumeration (USpTac.byte_cases, twice) *)
Lemma bytes2_cases : forall (f : Z -> Z -> bool), zforallb 256 0 (fun h => zforallb 256 0 (fun l => f l h)) = true ->
  forall l h, 0 <= l < 256 -> 0 <= h < 256 -> f l h = true.
Proof.
  intros f H l h Hl Hh. pose proof (zforallb_spec 256 0 _ H h ltac:(lia)) as H1. cbv beta in H1.
  exact (zforallb_spec 256 0 _ H1 l ltac:(lia)).
Qed.

(** sllw a1,s2,8 ; or a1,a1,s0: the u16 of the two operand bytes (the plain 11-15 u16_of_bytes64IP, with the sllw's swrap) *)
Lemma u16_sw_IP : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (bv_swrap 32 (Z.shiftl hi 8) mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite swrap32_id by lia. rewrite Z.mod_small by lia. apply lor_bytes; lia.
Qed.

(** the clamp as zstep leaves it at +0xf74 (mul 65533 ; srlw 30 ; srl 30 ; sll 14 ; or ; subw ; sll 48 ; srl 48): clang's
    v - (v / 16385) * 16385 with v / 16385 = (v * 65533) >> 30 for a u16 v, i.e. dsl_bounded(V, SC_OUT = 16384) = v mod 16385 *)
Lemma clamp_UIP : forall vv, 0 <= vv < 65536 ->
  (bv_swrap 32
     (vv - Z.lor (Z.shiftl (Z.shiftr ((vv * 65533) mod 18446744073709551616) 30) 14 mod 18446744073709551616)
                 (bv_swrap 32 (Z.shiftr (bv_wrap 32 ((vv * 65533) mod 18446744073709551616)) 30) mod 18446744073709551616))
   mod 18446744073709551616) mod 65536 = vv mod 16385.
Proof.
  intros vv R.
  rewrite (Z.mod_small (vv * 65533) 18446744073709551616) by lia.
  replace (bv_wrap 32 (vv * 65533)) with (vv * 65533)
    by (unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 32) with 4294967296; rewrite Z.mod_small by lia; reflexivity).
  rewrite Z.shiftr_div_pow2 by lia.
  assert (QE : vv * 65533 / 2 ^ 30 = vv / 16385) by (change (2 ^ 30) with 1073741824; Z.div_mod_to_equations; lia).
  rewrite QE.
  assert (QR : 0 <= vv / 16385 < 4) by (Z.div_mod_to_equations; lia).
  rewrite (swrap32_id (vv / 16385)) by lia.
  rewrite (Z.mod_small (vv / 16385) 18446744073709551616) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 14) with 16384.
  rewrite (Z.mod_small (vv / 16385 * 16384) 18446744073709551616) by lia.
  replace (Z.lor (vv / 16385 * 16384) (vv / 16385)) with (16385 * (vv / 16385))
    by (assert (C : vv / 16385 = 0 \/ vv / 16385 = 1 \/ vv / 16385 = 2 \/ vv / 16385 = 3) by lia;
        destruct C as [C|[C|[C|C]]]; rewrite C; reflexivity).
  assert (MR : 0 <= vv - 16385 * (vv / 16385) < 16385) by (Z.div_mod_to_equations; lia).
  rewrite (swrap32_id (vv - 16385 * (vv / 16385))) by lia.
  rewrite (Z.mod_small (vv - 16385 * (vv / 16385)) 18446744073709551616) by lia.
  rewrite (Z.mod_small (vv - 16385 * (vv / 16385)) 65536) by lia.
  rewrite (Z.mod_eq vv 16385) by lia. reflexivity.
Qed.

Ltac ip_clamp lo hi LOR HIR :=
  rewrite (u16_sw_IP lo hi LOR HIR); rewrite (clamp_UIP (lo + 256 * hi)) by lia.
(** the choice byte mod 5 as zstep leaves it at +0xf84 (zext.b / mul 205 / srl 10 / subw / sll 2 / subw / zext.b) *)
Ltac ip_mod5 c CR :=
  match goal with |- context [Z.land ?e 255] =>
    let Fb := eval pattern c in (Z.land e 255) in
    lazymatch Fb with ?f _ =>
      let E5 := fresh "E5" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 5)) ltac:(vm_compute; reflexivity) c CR) as E5;
      cbv beta in E5; apply Z.eqb_eq in E5; rewrite E5; clear E5
    end
  end.

(** +0xf10: back from the third dsl_u8 (a0 = the choice byte c; s0 = lo, s2 = hi, s1 = the staged count, s11 = s): the
    z_stream alignment check (UBSan; the trap side not taken: s is 8-aligned) ; the clamp s2 := (lo + 256 hi) mod 16385 ;
    the choice c mod 5 ; s8 := ld SPF+136 (band A: statics) ; next_in := sc_in, avail_in := the staged count, next_out := sc_out,
    avail_out := the clamp ; s0 := &flushes[c mod 5] ; the pointer-overflow check (UBSan; not taken) ; s3 := flushes[c mod 5] ;
    inflate(s, flush) *)
Lemma oip_s3 : forall (Q : machine_state -> Prop) (SP pv lo hi c nin sin sout : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32) (wni wai wno wao : word)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  0 <= pv -> pv mod 8 = 0 -> (pv + 36 <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> pv + 36 <= 2^64 ->
  0 <= lo < 256 -> 0 <= hi < 256 -> 0 <= c < 256 -> 0 <= nin < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
  mem_inv psegs m ->
  rw_cells psegs m (SP + 136) [C8 (Z_to_bv 64 PDSL_STATICS)] ->
  rw_cells psegs m AddrU.d_sc_in [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m AddrU.d_sc_out [C8 (Z_to_bv 64 sout)] ->
  rw_cells psegs m pv [C8 wni] -> rw_cells psegs m (pv + 8) [C4 wai] ->
  rw_cells psegs m (pv + 24) [C8 wno] -> rw_cells psegs m (pv + 32) [C4 wao] ->
  (forall (m' : word -> option byte) (z8 z11 z12 z13 z18 z19 : word),
     z8 = Z_to_bv 64 (P_IP_FTAB + 4 * (c mod 5)) -> z11 = Z_to_bv 64 (ZArmsGen.inf_flushes (Z.to_N (c mod 5))) ->
     z18 = Z_to_bv 64 ((lo + 256 * hi) mod 16385) -> z19 = Z_to_bv 64 (ZArmsGen.inf_flushes (Z.to_N (c mod 5))) ->
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 nin)] ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 sout)] -> rw_cells psegs m' (pv + 32) [C4 z18] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_INF) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 z8 (Z_to_bv 64 nin) (Z_to_bv 64 pv)
                      z11 z12 z13 x14 x15 x16 x17 z18 z19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 pv)
                      x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_inflate) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lo) (Z_to_bv 64 nin) (Z_to_bv 64 c) x11 x12 x13
                   x14 x15 x16 x17 (Z_to_bv 64 hi) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 pv) x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_U8C) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PV0 PVA PVI PVB LOR HIR CR NIR SIR SOR MI S8 CI CO NI AI NO AO K.
  unfold P_IP_RET_U8C, PDSL_STATICS in *.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* and a1,s11,7 ; beqz a1 (else j +0x2c80, the UBSan trap) *)
  zstep. zstep. rewrite (land7_mod8 pv) by lia. br_t B0. clear B0.
  (* +0xf1c .. +0xf58: sllw ; zext.b ; or ; li ; mul ; lui ; addw ; mul ; srl ; subw ; sll ; subw ; srlw ; srl ; sll ; or *)
  do 16 zstep.
  (* ld s8,136(sp) ; ld a3,8(s8) ; subw ; auipc ; add s0 ; sll 48 ; srl 48 (no store yet: the clamp is checked once) *)
  do 7 zstep. ip_clamp lo hi LOR HIR.
  assert (C5 : c mod 5 = 0 \/ c mod 5 = 1 \/ c mod 5 = 2 \/ c mod 5 = 3 \/ c mod 5 = 4) by lia.
  destruct PVI as [PVI|PVI].
  - (* the stream below the image *)
    (* sd a3,0(s11) ; sw s1,8(s11) ; ld a1,16(s8) ; zext.b a0 *)
    do 4 zstep. ip_mod5 c CR.
    (* sll a0,a0,2 ; add s0,a0,s0 ; sd a1,24(s11) ; sw s2,32(s11) ; bgeu s0,a0 (else j +0x2c80) *)
    zstep.
    try (replace ((c mod 5) ≪ 2) with (4 * (c mod 5)) by (rewrite Z.shiftl_mul_pow2 by lia; lia)).
    do 4 zstep. br_t B1. clear B1.
    destruct C5 as [E|[E|[E|[E|E]]]]; rewrite E.
    (* lw s3,0(s0) (rodata: one literal per flush) ; mv a0,s11 ; mv a1,s3 ; jal inflate *)
    all: do 4 zstep.
    all: eapply K; [rewrite E; vm_compute; reflexivity| rewrite E; vm_compute; reflexivity| reflexivity
                   | rewrite E; vm_compute; reflexivity| eassumption ..].
  - (* the stream above the image *)
    do 4 zstep. ip_mod5 c CR.
    zstep.
    try (replace ((c mod 5) ≪ 2) with (4 * (c mod 5)) by (rewrite Z.shiftl_mul_pow2 by lia; lia)).
    do 4 zstep. br_t B1. clear B1.
    destruct C5 as [E|[E|[E|[E|E]]]]; rewrite E.
    all: do 4 zstep.
    all: eapply K; [rewrite E; vm_compute; reflexivity| rewrite E; vm_compute; reflexivity| reflexivity
                   | rewrite E; vm_compute; reflexivity| eassumption ..].
Qed.

(* ===================================================================== *)
(** ** after inflate: the note, the report, the counters, the message    *)
(* ===================================================================== *)
(** lbu out of a C8 cell: its low byte as a C1 cell, the other seven as a CB 7 (11-15 P_infpushO_head.rw_cells_C8_loIP,    ) *)
Lemma rw_cells_C8_loIP : forall m A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (v ≫ 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite CellBridge.le8_Z_to_bv in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.

(** lbu ; add -64 (a 64-bit add: no wrap, the byte less 64 is small) = WB_OF hn (11-15 P_infpushO_head.wb_of_add64IP,    ) *)
Lemma wb_of_add64IP : forall hnv, bv_unsigned (Z_to_bv 8 hnv) + -64 = DslZlib.WB_OF hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  lia.
Qed.

(** lwu of a C4 cell holding a 32-bit value (11-15 P_infpushO_head.zx32_IP,    ) *)
Lemma zx32_IP : forall ain, 0 <= ain < 2^32 -> zx32 (Z_to_bv 64 ain) = Z_to_bv 64 ain.
Proof.
  intros ain H. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite (Z.mod_small ain) by lia. rewrite Z.mod_small by lia.
  reflexivity.
Qed.

(** lw avail_out ; subw from cap ; sll 32 ; srl 32: produced = cap - avail_out (11-15 P_infpushO_head.produced_IP,    , in
    the normal form zstep leaves on this pin: sll 32 ; srl 32 as mod 2^32) *)
Lemma produced_UIP : forall oc aout, 0 <= aout <= oc -> oc < 2^31 ->
  (bv_swrap 32 (oc - bv_unsigned (sx32 (Z_to_bv 64 aout))) mod 18446744073709551616) mod 4294967296 = oc - aout.
Proof.
  intros oc aout A O. rewrite sx32_small by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite (Z.mod_small aout) by lia. rewrite swrap32_id by lia.
  rewrite Z.mod_small by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

(** +0xfb0: back from inflate (a0 = rc): the overflow check's second half (UBSan: s0 = &flushes[fl] is not NULL; the trap
    side not taken) ; s4 := rc ; s0 := produced = cap - avail_out (32-bit, zero-extended) ; the push line's arguments
    (a2 = WB_OF hn from the byte at sp + 264, a3 = flush, a4 = in, a5 = cap, a6 = rc, a7 = avail_in) *)
Lemma oip_s4 : forall (Q : machine_state -> Prop) (SP pv tp hnv nin oc ain aout flv : Z) (rc : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv -> pv + 36 <= 2^64 -> 0 < tp < 2^64 ->
  0 <= aout <= oc -> oc < 2^31 -> 0 <= ain < 2^32 -> 0 <= nin < 2^64 -> 0 <= flv < 2^64 ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
  rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 ain)] -> rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 aout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (oc - aout)) (Z_to_bv 64 nin)
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_IP_FMT) (Z_to_bv 64 (DslZlib.WB_OF hnv)) (Z_to_bv 64 flv)
                   (Z_to_bv 64 nin) (Z_to_bv 64 oc) rc (Z_to_bv 64 ain)
                   (Z_to_bv 64 oc) (Z_to_bv 64 flv) rc x21 x22 x23 x24 x25 x26 (Z_to_bv 64 pv) x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 tp) (Z_to_bv 64 nin) rc x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 oc) (Z_to_bv 64 flv) x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 pv) x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_INF) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PV0 PVB TPR AOR OCR AIR NIR FLR HN AI AO K.
  unfold P_IP_RET_INF, P_IP_RET_NOTE, P_IP_FMT in *.
  (* bnez s0 (else j +0x2c80, the UBSan trap) *)
  zstep. br_t B0. clear B0.
  (* mv s4,a0 ; lbu a0,264(sp) *)
  zstep.
  pose proof (rw_cells_C8_loIP _ _ _ HN) as HN1. zstep. clear HN1.
  (* lw a1,32(s11) ; lwu a7,8(s11) ; add a2,a0,-64 ; subw a0,s2,a1 ; sll 32 ; srl s0 32 ; auipc ; add a1 = fmt ;
     add a0,sp,504 ; mv a3,s3 ; mv a4,s1 ; mv a5,s2 ; mv a6,s4 ; jal dsl_note *)
  do 14 zstep.
  rewrite (zx32_IP ain) by lia. rewrite (produced_UIP oc aout) by lia. rewrite wb_of_add64IP.
  exact K.
Qed.

(** +0xff8: back from the push line's note: report(V, "inf_push", rc, sc_out, produced) *)
Lemma oip_s5 : forall (Q : machine_state -> Prop) (SP sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sout < 2^64 ->
  rw_cells psegs m AddrU.d_sc_out [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504))
                   (Z_to_bv 64 P_IP_RFMT) x20 (Z_to_bv 64 sout) x8 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_report) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SOR CO K. unfold P_IP_RET_NOTE, P_IP_RET_REPORT, P_IP_RFMT, PDSL_STATICS in *.
  (* ld a3,16(s8) ; auipc ; add a1 = tag ; add a0,sp,504 ; mv a2,s4 ; mv a4,s0 ; jal dsl_report *)
  do 7 zstep.
  exact K.
Qed.

(** +0x1014: back from report: note_counters(V, s) (a call on the r2 UBSan pin) *)
Lemma oip_s6 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_CNT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x27
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_note_counters) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_IP_RET_REPORT, P_IP_RET_CNT in *.
  (* add a0,sp,504 ; mv a1,s11 ; jal note_counters *)
  zstep. zstep. zstep.
  exact K.
Qed.

(** +0x1020: back from note_counters: note_msg(V, s) *)
Lemma oip_s7 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x27
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_note_msg) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_CNT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_IP_RET_CNT, P_IP_RET_MSG in *.
  (* add a0,sp,504 ; mv a1,s11 ; jal note_msg *)
  zstep. zstep. zstep.
  exact K.
Qed.

(* ===================================================================== *)
(** ** report_ihdr, inlined                                              *)
(* ===================================================================== *)
(** +0x102c: back from note_msg: a0 := ihdr.h ; s6 := sp + 696 ; s7 := 255 ; s3 := ld sp + 224 (band B: the FNV basis) ;
    ihdr.h = 0: straight to keep ; else its alignment check (UBSan; the trap side not taken) *)
Lemma oip_r0 : forall (Q : machine_state -> Prop) (SP ih : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= ih < 2^64 -> (ih <> 0 -> ih mod 8 = 0) ->
  rw_cells psegs m AddrU.d_ihdr [C8 (Z_to_bv 64 ih)] ->
  rw_cells psegs m (SP + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)] ->
  (ih = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ih) x11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 P_FNV_BASIS) x20 x21 (Z_to_bv 64 (SP + 696)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
                      x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_KEEP) fc None m (seg_rom psegs))) ->
  (ih <> 0 -> forall z11 : word,
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ih) z11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 P_FNV_BASIS) x20 x21 (Z_to_bv 64 (SP + 696)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
                      x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_RIH1) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros IHR IHA CH CB K0 K1. unfold P_IP_RET_MSG, P_IP_KEEP, P_IP_RIH1, PDSL_STATICS in *.
  (* ld a0,40(s8) ; add s6,sp,696 ; li s7,255 ; ld s3,224(sp) ; beqz a0 *)
  do 5 zstep.
  destruct (Z.eq_dec ih 0) as [IZ|INZ].
  - subst ih. br_t B0. try clear B0. exact (K0 eq_refl).
  - br_f B0. try clear B0.
    (* and a1,a0,7 ; beqz a1 (else j +0x2c80, the UBSan trap) *)
    zstep. zstep. rewrite (land7_mod8 ih) by (lia || exact (IHA INZ)). br_t B1. try clear B1.
    exact (K1 INZ _).
Qed.

(** +0x104c: the header line: text, time, xflags, os, extra_len, hcrc, done out of the gz_header at ihdr.h; extra_len and
    hcrc go on the stack at 0(sp) / 8(sp); dsl_note(V, fmt, "hdr", done, text, time, xf, os, xlen, hcrc) *)
Lemma oip_r1 : forall (Q : machine_state -> Prop) (SP ih : Z) (wtx wtm wxf wos wxl whc wdn ws0 ws1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= ih -> ih + 76 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m ih [C4 wtx] -> rw_cells psegs m (ih + 8) [C8 wtm] -> rw_cells psegs m (ih + 16) [C4 wxf] ->
  rw_cells psegs m (ih + 20) [C4 wos] -> rw_cells psegs m (ih + 32) [C4 wxl] -> rw_cells psegs m (ih + 68) [C4 whc] ->
  rw_cells psegs m (ih + 72) [C4 wdn] ->
  rw_cells psegs m SP [C8 ws0; C8 ws1] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' SP [C8 (sx32 wxl); C8 (sx32 whc)] -> munch [(SP, SP + 16)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_RIH) (Z_to_bv 64 SP) x3 x4 (sx32 wxl) (sx32 whc) x7 x8 x9
                      (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_IP_HFMT) (Z_to_bv 64 P_IP_HWHAT) (sx32 wdn) (sx32 wtx) wtm
                      (sx32 wxf) (sx32 wos) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_note) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ih) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RIH1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB IH0 IHB MI TX TM XF OS XL HC DN SW K.
  unfold P_IP_RIH1, P_IP_RET_RIH, P_IP_HFMT, P_IP_HWHAT in *.
  pose proof (munch_refl [(SP, SP + 16)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lw t0,32 ; lw t1,68 ; lw a3,72 ; lw a4,0 ; ld a5,8 ; lw a6,16 ; lw a7,20 ; auipc a1 ; auipc a2 ; add a0,sp,504 ;
     add a1 ; add a2 ; sd t0,0(sp) ; sd t1,8(sp) ; jal dsl_note *)
  do 15 zstep.
  eapply K; eassumption.
Qed.

(** +0x1088: back from the header line: report(V, "  hdr_extra", 0, extra, extra_n) when the extra buffer is live *)
Lemma oip_r2 : forall (Q : machine_state -> Prop) (SP pe ne : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pe < 2^64 -> (pe <> 0 -> 0 <= ne < 2^32) ->
  rw_cells psegs m IP_XPTR [C8 (Z_to_bv 64 pe)] -> rw_cells psegs m IP_XLEN [C4 (Z_to_bv 64 ne)] ->
  (pe = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 pe) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_RIH_NAME) fc None m (seg_rom psegs))) ->
  (pe <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RIH_NAME) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 P_IP_XTAG) (Z_to_bv 64 0) (Z_to_bv 64 pe) (Z_to_bv 64 ne) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_report) fc None m (seg_rom psegs))) ->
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
    (* lwu a4,72(s8) ; auipc ; add a1 = tag ; add a0,sp,504 ; li a2,0 ; jal dsl_report *)
    do 6 zstep. rewrite (zx32_IP ne) by exact (NER PNZ). exact (K1 PNZ).
Qed.

(** +0x10a8: report(V, "  hdr_name", 0, name, name_n) when the name buffer is live *)
Lemma oip_r3 : forall (Q : machine_state -> Prop) (SP pe ne : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pe < 2^64 -> (pe <> 0 -> 0 <= ne < 2^32) ->
  rw_cells psegs m IP_NPTR [C8 (Z_to_bv 64 pe)] -> rw_cells psegs m IP_NLEN [C4 (Z_to_bv 64 ne)] ->
  (pe = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 pe) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_RIH_COMM) fc None m (seg_rom psegs))) ->
  (pe <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RIH_COMM) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 P_IP_NTAG) (Z_to_bv 64 0) (Z_to_bv 64 pe) (Z_to_bv 64 ne) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_report) fc None m (seg_rom psegs))) ->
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
    (* lwu a4,76(s8) ; auipc ; add a1 = tag ; add a0,sp,504 ; li a2,0 ; jal dsl_report *)
    do 6 zstep. rewrite (zx32_IP ne) by exact (NER PNZ). exact (K1 PNZ).
Qed.

(** +0x10c8: report(V, "  hdr_comm", 0, comment, comm_n) when the comment buffer is live *)
Lemma oip_r4 : forall (Q : machine_state -> Prop) (SP pe ne : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pe < 2^64 -> (pe <> 0 -> 0 <= ne < 2^32) ->
  rw_cells psegs m IP_CPTR [C8 (Z_to_bv 64 pe)] -> rw_cells psegs m IP_CLEN [C4 (Z_to_bv 64 ne)] ->
  (pe = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 pe) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IP_KEEP) fc None m (seg_rom psegs))) ->
  (pe <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 P_IP_CTAG) (Z_to_bv 64 0) (Z_to_bv 64 pe) (Z_to_bv 64 ne) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_report) fc None m (seg_rom psegs))) ->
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
    (* lwu a4,80(s8) ; auipc ; add a1 = tag ; add a0,sp,504 ; li a2,0 ; jal dsl_report *)
    do 6 zstep. rewrite (zx32_IP ne) by exact (NER PNZ). exact (K1 PNZ).
Qed.

(* ===================================================================== *)
(** ** keep, the cursors cleared, the result                             *)
(* ===================================================================== *)
(** +0x10e8: keep(V, K_RAW = 1, sc_out, produced) *)
Lemma oip_s8 : forall (Q : machine_state -> Prop) (SP sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sout < 2^64 ->
  rw_cells psegs m AddrU.d_sc_out [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IP_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504))
                   (Z_to_bv 64 1) (Z_to_bv 64 sout) x8 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_keep) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SOR CO K. unfold P_IP_KEEP, P_IP_RET_KEEP, PDSL_STATICS in *.
  (* ld a2,16(s8) ; add a0,sp,504 ; li a1,1 ; mv a3,s0 ; jal keep *)
  do 5 zstep.
  exact K.
Qed.

(** sltiu a0,s4,2 ; xor s10,a0,1 over the sign-extended rc (11-15 P_infpushO_head's result,    ; named for the r2 plain
    seat's s11_rc_IP, the register is s10 here) *)
Lemma s10_rc_IP : forall rcv, -2^63 <= rcv < 2^63 ->
  Z.lxor (Z.b2z (rcv mod 18446744073709551616 <? 2)) 1 = (if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1).
Proof.
  intros rcv R. change 18446744073709551616 with (2 ^ 64).
  destruct (Z.eq_dec rcv 0) as [->|N0]; [reflexivity|].
  destruct (Z.eq_dec rcv 1) as [->|N1]; [reflexivity|].
  replace (rcv mod 2 ^ 64 <? 2) with false.
  - replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
    replace (rcv =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1). reflexivity.
  - symmetry. apply Z.ltb_ge. Z.div_mod_to_equations. lia.
Qed.

(** +0x10fc: back from keep: the stream's four cursors cleared ; s10 := (rc is Z_OK or Z_STREAM_END ? 0 : 1) ; s4 := 8 ;
    s11 := 1 ; the accounting tail +0x2944 *)
Lemma oip_s9 : forall (Q : machine_state -> Prop) (SP pv rcv : Z) (wni wai wno wao : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
  0 <= pv -> pv + 36 <= 2^64 -> -2^63 <= rcv < 2^63 -> mem_inv psegs m ->
  rw_cells psegs m pv [C8 wni] -> rw_cells psegs m (pv + 8) [C4 wai] ->
  rw_cells psegs m (pv + 24) [C8 wno] -> rw_cells psegs m (pv + 32) [C4 wao] ->
  (forall (m' : word -> option byte) (z10 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 8) x21 x22 x23 x24 x25
                      (Z_to_bv 64 (if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1)) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 rcv) x21 x22 x23 x24 x25 x26 (Z_to_bv 64 pv) x28 x29 x30 x31)
        F (Z_to_bv 64 P_IP_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PV0 PVB RCR MI NI AI NO AO K. unfold P_IP_RET_KEEP, P_ACCT in *.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,0(s11) ; sw zero,8(s11) ; sd zero,24(s11) ; sw zero,32(s11) ; sltiu a0,s4,2 ; xor s10,a0,1 ; li s4,8 ;
     li s11,1 ; j +0x2944 *)
  do 9 zstep.
  rewrite (s10_rc_IP rcv) by lia.
  eapply K; eassumption.
Qed.
