(*                       the MACHINE WALK of target_run segment U_A03 = ARM 3 (def_new) on the r2 UBSAN pin (api r2
           ,             ubsan         , lps         ). In r2 UBSan dsl_step is inlined in target_run (       , UBSan), so
   the arm has the plain shape; its callees are out of line as in the 11-15 UBSan dsl_step, so the walk follows the 11-15
   UBSan arm-3 head (        D17b/DU/Sp/A3_head.v: a3_ch, a3_fl, a3_ns_enter, a3_ns_null, a3_ns_fill) with the r2 offsets,
   the r2 frame (D17b/DU/Tr2/PSpFrame: V = SPF+504) and the r2 register roles. Symbol + offset only.
   The r2 code (read off the r2 UBSan listing,              +                ):
     +0xce0  sd s5,144(sp) ; dsl_u8 x5 (s3 = level byte, s5 = 171, s2 = ml byte, s7 = st byte, s1 = b4 & 7, s0 = s1 + 8),
             the wrap byte mod 3 (mul 171, srl 9), the switch (+0xd44 / +0xd54 / +0x1d4c), +0x1d50 jal dsl_flag     (ua3_ch)
     +0x1d58 s4 = plain ; jal new_stream                                                                               (ua3_fl)
     +0x1d64 beqz a0 -> +0x1e0c li s10,2 ; j +0x2934                                                                  (ua3_null)
             else the byte mods, plain -> jal deflateInit_ (+0x1dfc) / jal deflateInit2_ (+0x20d4)                   (ua3_args)
     ... the note, note_msg / dsl_hput, and the accounting tail +0x2930 .. P_ARM_EXIT (later sections). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** the arm's labels (symbol + offset) and its callees *)
Definition UA3_ENTRY : Z := (addr! (AddrU.f_target_run + 0xce0)).
Definition UA3_RET_FLAG : Z := (addr! (AddrU.f_target_run + 0x1d58)).   (** ra of [jal dsl_flag] (+0x1d54) *)
Definition UA3_RET_NS : Z := (addr! (AddrU.f_target_run + 0x1d64)).     (** ra of [jal new_stream] (+0x1d60) *)
Definition UA3_RET_INIT_ : Z := (addr! (AddrU.f_target_run + 0x1e00)).  (** ra of [jal deflateInit_] (+0x1dfc) *)
Definition UA3_RET_INIT2 : Z := (addr! (AddrU.f_target_run + 0x20d8)).  (** ra of [jal deflateInit2_] (+0x20d4) *)
Definition UA3_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x2104)).   (** ra of [jal dsl_note] (+0x2100) *)
Definition UA3_RET_NMSG : Z := (addr! (AddrU.f_target_run + 0x2114)).   (** ra of [jal note_msg] (+0x2110) *)
Definition UA3_RET_HPUT : Z := (addr! (AddrU.f_target_run + 0x2130)).   (** ra of [jal dsl_hput] (+0x212c) *)
Definition UA3_TAIL0 : Z := (addr! (AddrU.f_target_run + 0x2930)).      (** add s6,sp,696 (rc 0 / 1 come here) *)
Definition UA3_TAIL2 : Z := (addr! (AddrU.f_target_run + 0x2934)).      (** li s7,255 (rc 2 comes here) *)
Definition U_DSL_FLAG : Z := AddrU.f_dsl_flag.
Definition U_NEW_STREAM : Z := AddrU.f_new_stream.
Definition U_DEFLATEINIT_ : Z := AddrU.f_deflateInit_.
Definition U_DEFLATEINIT2 : Z := AddrU.f_deflateInit2_.
Definition U_DSL_NOTE : Z := AddrU.f_dsl_note.
Definition U_NOTE_MSG : Z := AddrU.f_note_msg.
Definition U_DSL_HPUT : Z := AddrU.f_dsl_hput.
Definition U_ZLIB_VERSION : Z := AddrU.a_target_run_24.   (** zlib's version string (deflateInit_ / deflateInit2_'s version) *)
Definition U_A3_FMT : Z := AddrU.a_target_run_66.         (** "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d\n" *)

Lemma UA3_ENTRY_arm : P_ARM_ENTRY 3 = UA3_ENTRY.
Proof. vm_compute. reflexivity. Qed.

(** rewrite the first register value [Z_to_bv 64 e] that is, as a function of the byte [b], equal to [f b] on all 256
    bytes (11-15 UBSan A3_head.v rw_byte, verbatim) *)
Ltac rw_byte b f :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    let Fb := (eval pattern b in e) in
    lazymatch Fb with (fun _ => ?c) _ => fail | _ => idtac end;
    lazymatch Fb with ?g _ =>
      let E := fresh "EB" in
      pose proof (byte_cases (fun r => Z.eqb (g r) (f r)) ltac:(vm_compute; reflexivity) b ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

(** one [jal dsl_u8] at V = [vA] over the record [v0] (pre [PRE0]): the call, then the closed V at the next record [v1]
    (= [set_pc v0 (u8_pc v0)]) and its pre [PRE1]; [b] = the byte read, folded *)
Ltac u8call vA v0 PRE0 v1 b PRE1 :=
  let V1 := fresh "V1" in
  lazymatch goal with
  | H : VAT psegs ?mx vA v0 |- _ => rename H into V1
  | |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v0) by (vat_close; assumption)
  end;
  call (dsl_u8_spec vA v0 _); [exact V1| eassumption| assumption| exact PRE0|];
  clear V1;
  match goal with H : VAT psegs _ vA (set_pc v0 (u8_pc v0)) |- _ => fold v1 in H end;
  try fold b;
  pose proof (u8_pre_next _ _ _ PRE0) as PRE1; fold v1 in PRE1.

(** the wrap: windowBits of base [b] and wrap [w] (dsl.c: wrap == 0 ? base : (wrap == 1 ? -base : base + 16)) *)
Definition wbZ (b w : Z) : Z := if w =? 0 then b else if w =? 1 then - b else b + 16.

Section Choices3.
  Variables (F : bvmap 5 word) (fc : bv 32) (SP : Z) (v : vmc) (payload : list byte).

  (** the V records and the operand bytes along the five reads (op_def_new: level / ml / st / bs / wrap) *)
  Definition ua3_v1 : vmc := set_pc v (u8_pc v).
  Definition ua3_v2 : vmc := set_pc ua3_v1 (u8_pc ua3_v1).
  Definition ua3_v3 : vmc := set_pc ua3_v2 (u8_pc ua3_v2).
  Definition ua3_v4 : vmc := set_pc ua3_v3 (u8_pc ua3_v3).
  Definition ua3_v5 : vmc := set_pc ua3_v4 (u8_pc ua3_v4).
  Definition ua3_b1 : Z := u8_val v payload.
  Definition ua3_b2 : Z := u8_val ua3_v1 payload.
  Definition ua3_b3 : Z := u8_val ua3_v2 payload.
  Definition ua3_b4 : Z := u8_val ua3_v3 payload.
  Definition ua3_b5 : Z := u8_val ua3_v4 payload.
  Definition ua3_bs : Z := ua3_b4 mod 8.
  Definition ua3_wrap : Z := ua3_b5 mod 3.
  Definition ua3_wb0 : Z := wbZ (8 + ua3_bs) ua3_wrap.

  (** [ua3_ch]: the arm's entry .. dsl_u8 x5, the wrap switch; ends having entered dsl_flag *)
  Lemma ua3_ch : forall (Q : machine_state -> Prop) (m : word -> option byte) (w144 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
    rw_cells psegs m (SP + 144) [C8 w144] ->
    VAT psegs m (SP + P_V_OFF) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre (SP + P_V_OFF) v payload ->
    mv_prog v + mv_prog_len v <= SP ->
    (forall (m' : word -> option byte) (z11 z12 z13 : word),
       munch [(SP + 144, SP + 152); (SP + P_V_OFF + 16, SP + P_V_OFF + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SP + 144) [C8 x21] ->
       VAT psegs m' (SP + P_V_OFF) ua3_v5 -> u8ro psegs m' (mv_prog v) payload ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 UA3_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 ua3_wb0) (Z_to_bv 64 ua3_bs)
                  (Z_to_bv 64 (SP + P_V_OFF)) z11 z12 z13 x14 x15 x16 x17
                  (Z_to_bv 64 ua3_b2) (Z_to_bv 64 ua3_b1) x20 (Z_to_bv 64 171) x22 (Z_to_bv 64 ua3_b3)
                  x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_DSL_FLAG) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB W144 V PB MI PRE PLO K.
    unfold UA3_ENTRY, UA3_RET_FLAG, U_DSL_FLAG, P_TR_FRAME, P_V_OFF in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (munch_refl [(SP + 144, SP + 152); (SP + 504 + 16, SP + 504 + 24)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* sd s5,144(sp) *)
    zstep.
    (* addi a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx (SP + 504) v) by (vat_close; exact V) end. clear V.
    u8call (SP + 504) v PRE ua3_v1 ua3_b1 PRE1.
    (* +0xcec mv s3,a0 ; li s5,171 ; addi a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep. zstep. zstep.
    u8call (SP + 504) ua3_v1 PRE1 ua3_v2 ua3_b2 PRE2.
    (* +0xcfc mv s2,a0 ; addi a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep. zstep.
    u8call (SP + 504) ua3_v2 PRE2 ua3_v3 ua3_b3 PRE3.
    (* +0xd08 mv s7,a0 ; addi a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep. zstep.
    u8call (SP + 504) ua3_v3 PRE3 ua3_v4 ua3_b4 PRE4.
    (* +0xd14 andi s1,a0,7 ; addi s0,s1,8 ; addi a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep. zstep. zstep.
    u8call (SP + 504) ua3_v4 PRE4 ua3_v5 ua3_b5 PRE5.
    (* +0xd24 zext.b ; mul ; srli ; slli ; subw ; subw ; zext.b *)
    do 7 zstep.
    pose proof (u8_val_range ua3_v4 payload) as B5. fold ua3_b5 in B5.
    pose proof (u8_val_range ua3_v3 payload) as B4. fold ua3_b4 in B4.
    rw_byte ua3_b5 (fun r => r mod 3).
    pose proof (Z.mod_pos_bound ua3_b5 3 ltac:(lia)) as W3.
    replace (Z.land (Z.land ua3_b4 18446744073709551615) 7) with ua3_bs
      by (unfold ua3_bs; change 18446744073709551615 with (Z.ones 64); rewrite (Z.land_ones ua3_b4 64) by lia;
          rewrite (Z.mod_small ua3_b4 (2^64)) by lia; change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound ua3_b4 8 ltac:(lia)) as BS. fold ua3_bs in BS.
    (* +0xd40 bnez a0 *)
    zstep.
    destruct (Z.eq_dec (ua3_b5 mod 3) 0) as [WR0|WR0].
    - (* wrap 0: +0xd44 j +0x1d50 ; addi a0,sp,504 ; jal dsl_flag *)
      rewrite WR0. br_f B0. clear B0.
      zstep. zstep. zstep.
      replace (ua3_bs + 8) with ua3_wb0 by (unfold ua3_wb0, wbZ; fold ua3_wrap; unfold ua3_wrap; rewrite WR0; cbn; lia).
      eapply K; eassumption.
    - br_t B0. clear B0.
      (* +0xd48 li a1,1 ; beq a0,a1 *)
      zstep. zstep.
      destruct (Z.eq_dec (ua3_b5 mod 3) 1) as [WR1|WR1].
      + (* wrap 1: +0xd54 neg s0,s0 ; j +0x1d50 ; addi a0,sp,504 ; jal dsl_flag *)
        rewrite WR1. br_t B1. clear B1.
        zstep. zstep. zstep. zstep.
        replace (0 + - (ua3_bs + 8)) with ua3_wb0 by (unfold ua3_wb0, wbZ; fold ua3_wrap; unfold ua3_wrap;
          replace (ua3_b5 mod 3 =? 0) with false by (symmetry; apply Z.eqb_neq; exact WR0); rewrite WR1; cbn; lia).
        eapply K; eassumption.
      + (* wrap 2: +0xd50 j +0x1d4c ; addi s0,s1,24 ; addi a0,sp,504 ; jal dsl_flag *)
        br_f B1. clear B1.
        zstep. zstep. zstep. zstep.
        replace (ua3_bs + 24) with ua3_wb0 by (unfold ua3_wb0, wbZ; fold ua3_wrap; unfold ua3_wrap;
          replace (ua3_b5 mod 3 =? 0) with false by (symmetry; apply Z.eqb_neq; exact WR0);
          replace (ua3_b5 mod 3 =? 1) with false by (symmetry; apply Z.eqb_neq; exact WR1); lia).
        eapply K; eassumption.
  Qed.
End Choices3.

Definition U_NS_RET_ZALLOC : Z := (addr! (AddrU.f_new_stream + 0x10)).   (** ra of new_stream's [jal dsl_zalloc] (+0xc) *)
Definition U_DSL_ZALLOC : Z := AddrU.f_dsl_zalloc.

Section Body3.
  Variables (F : bvmap 5 word) (fc : bv 32) (SP lo : Z).

  (** [ua3_fl]: back from dsl_flag (+0x1d58, a0 = the flag): s4 = the flag ; a0 = V ; jal new_stream (11-15 a3_fl's tail) *)
  Lemma ua3_fl : forall (Q : machine_state -> Prop) (m : word -> option byte) (fl : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 UA3_RET_NS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + P_V_OFF)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 fl) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_NEW_STREAM) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fl) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_FLAG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB K.
    unfold UA3_RET_FLAG, UA3_RET_NS, U_NEW_STREAM, P_TR_FRAME, P_V_OFF in *.
    (* mv s4,a0 ; addi a0,sp,504 ; jal new_stream *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [ua3_ns_enter]: new_stream's prologue (called from target_run's frame); dsl_zalloc(V, 112) (11-15 a3_ns_enter) *)
  Lemma ua3_ns_enter : forall (Q : machine_state -> Prop) (m : word -> option byte) (vA : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    lo + 16 <= SP -> SP + 8 <= 2^64 -> AddrU.img_hi <= lo ->
    stk psegs m lo SP -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (j8 : list byte),
       munch [(SP - 16, SP)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (SP + -16) ->
       rw_cells psegs m' (SP + -16) [CB 8 j8; C8 x1] ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_NS_RET_ZALLOC) (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 112) x12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_ZALLOC) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_NEW_STREAM) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LOSP SPB IMG ST MI K.
    unfold U_NEW_STREAM, U_NS_RET_ZALLOC, U_DSL_ZALLOC in *.
    pose proof (munch_refl [(SP - 16, SP)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 16%nat ST.
    (* addi sp,sp,-16 ; sd ra,8(sp) ; li a1,112 ; jal dsl_zalloc *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [ua3_ns_null]: dsl_zalloc refused (a0 = 0): new_stream's epilogue; back in target_run (+0x1d64): beqz -> +0x1e0c
      li s10,2 ; j +0x2934 (the accounting tail with rc = DSL_SKIP) (11-15 a3_ns_null, r2 continuation) *)
  Lemma ua3_ns_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (j8 : list byte)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    lo + 16 <= SP -> SP + 8 <= 2^64 ->
    stk psegs m lo (SP + -16) -> mem_inv psegs m -> rw_cells psegs m (SP + -16) [CB 8 j8; C8 (Z_to_bv 64 UA3_RET_NS)] ->
    (stk psegs m lo SP ->
     evt psegs Q (MS (mkR (Z_to_bv 64 UA3_RET_NS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31) F (Z_to_bv 64 UA3_TAIL2) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_NS_RET_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LOSP SPB ST MI FR K.
    unfold U_NS_RET_ZALLOC, UA3_RET_NS, UA3_TAIL2 in *.
    (* +0x10 beqz a0 -> +0x4c ld ra,8(sp) ; addi sp,sp,16 ; ret *)
    zstep. br_t B0. clear B0.
    zstep. zstep. zstep.
    release_frame FR ST SP.
    (* +0x1d64 beqz a0 -> +0x1e0c li s10,2 ; j +0x2934 *)
    zstep. br_t B1. clear B1.
    zstep. zstep.
    apply K. exact ST.
  Qed.

  (** [ua3_ns_fill]: dsl_zalloc granted q: the hooks, opaque = 0 (new_stream+0x14 .. +0x54); back in target_run (+0x1d64):
      s1 = q ; the three byte mods (s3 = level, s2 = ml, s6 = st) ; plain ? jal deflateInit_ (tail-calling deflateInit2_
      with 8 / 15 / 8 / 0) : jal deflateInit2_ ; ends at deflateInit2_'s entry (11-15 a3_ns_fill, r2 registers) *)
  Lemma ua3_ns_fill : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (q : Z) (j8 : list byte) (b1 b2 b3 wb0 bs pl : Z)
      (x3 x4 x5 x6 x7 x9 y11 y12 y13 y14 y15 y16 y17 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    lo + 16 <= SP -> SP + 8 <= 2^64 -> AddrU.img_hi <= lo ->
    1 <= q -> q + 112 <= 2^64 -> q mod 8 = 0 ->
    (q + 112 <= lo \/ SP <= q) -> (q + 112 <= AddrU.d_fa_ready \/ AddrU.d_fa_ready + 1 <= q) ->
    0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> (pl = 0 \/ pl = 1) ->
    stk psegs m lo (SP + -16) -> mem_inv psegs m ->
    rw_cells psegs m (SP + -16) [CB 8 j8; C8 (Z_to_bv 64 UA3_RET_NS)] ->
    rw_cells psegs m q [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                        CB 24 (repeat (Z_to_bv 8 0) 24)] ->
    rw_cells psegs m AddrU.d_fa_ready [CB 1 [Z_to_bv 8 1]] ->
    (* plain: deflateInit_ -> deflateInit2_(q, level, 8, 15, 8, 0, version, 112), ra = after [jal deflateInit_] *)
    (pl = 1 -> forall (m' : word -> option byte) (elv eml est : Z),
       elv = b1 mod 12 - 2 -> eml = b2 mod 11 -> est = b3 mod 6 ->
       munch [(q + 64, q + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SP ->
       rw_cells psegs m' q [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrU.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrU.f_fa_zfree_hook);
                            C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)] ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 UA3_RET_INIT_) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb0) (Z_to_bv 64 q)
                  (Z_to_bv 64 q) (Z_to_bv 64 elv) (Z_to_bv 64 8) (Z_to_bv 64 15) (Z_to_bv 64 8) (Z_to_bv 64 0) (Z_to_bv 64 U_ZLIB_VERSION) (Z_to_bv 64 112)
                  (Z_to_bv 64 eml) (Z_to_bv 64 elv) (Z_to_bv 64 pl) (Z_to_bv 64 171) (Z_to_bv 64 est) (Z_to_bv 64 b3)
                  x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_DEFLATEINIT2) fc None m' (seg_rom psegs))) ->
    (* otherwise: deflateInit2_(q, level, 8, wb0, ml, st, version, 112), ra = after [jal deflateInit2_] *)
    (pl = 0 -> forall (m' : word -> option byte) (elv eml est : Z),
       elv = b1 mod 12 - 2 -> eml = b2 mod 11 -> est = b3 mod 6 ->
       munch [(q + 64, q + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SP ->
       rw_cells psegs m' q [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrU.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrU.f_fa_zfree_hook);
                            C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)] ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 UA3_RET_INIT2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb0) (Z_to_bv 64 q)
                  (Z_to_bv 64 q) (Z_to_bv 64 elv) (Z_to_bv 64 8) (Z_to_bv 64 wb0) (Z_to_bv 64 eml) (Z_to_bv 64 est) (Z_to_bv 64 U_ZLIB_VERSION) (Z_to_bv 64 112)
                  (Z_to_bv 64 eml) (Z_to_bv 64 elv) (Z_to_bv 64 pl) (Z_to_bv 64 171) (Z_to_bv 64 est) (Z_to_bv 64 b3)
                  x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_DEFLATEINIT2) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 (Z_to_bv 64 wb0) (Z_to_bv 64 bs) (Z_to_bv 64 q) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 b2) (Z_to_bv 64 b1) (Z_to_bv 64 pl) (Z_to_bv 64 171) x22 (Z_to_bv 64 b3)
               x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_NS_RET_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LOSP SPB IMG Q1 Q2 Q8 QLO QFA B1 B2 B3 PL ST MI FR ZS FAR K1 K0.
    unfold U_NS_RET_ZALLOC, UA3_RET_NS, UA3_RET_INIT_, UA3_RET_INIT2, U_DEFLATEINIT2, U_ZLIB_VERSION in *.
    pose proof (munch_refl [(q + 64, q + 88)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* +0x10 beqz a0 ; +0x14 andi a1,a0,7 ; bnez a1 *)
    zstep. br_f B0. clear B0.
    zstep. rewrite (land7_mod8 q) by lia. zstep. br_f B0. clear B0.
    (* auipc ; auipc ; lbu fa_ready ; auipc ; addi ; addi ; neg ; and ; and ; sd ; sd ; sd *)
    do 12 zstep.
    (* the two hook words: a closed mask of a closed address, computed (no address literal in this text) *)
    repeat match goal with H : context [Z.land (Z.land (0 + - (1)) 18446744073709551615) ?h] |- _ =>
      replace (Z.land (Z.land (0 + - (1)) 18446744073709551615) h) with h in H by reflexivity end.
    repeat match goal with |- context [Z.land (Z.land (0 + - (1)) 18446744073709551615) ?h] =>
      replace (Z.land (Z.land (0 + - (1)) 18446744073709551615) h) with h by reflexivity end.
    (* +0x4c ld ra,8(sp) ; addi sp,sp,16 ; ret *)
    zstep. zstep. zstep.
    release_frame FR ST SP.
    (* +0x1d64 beqz a0 ; mv s1,a0 *)
    zstep. br_f B0. clear B0.
    zstep.
    (* +0x1d6c .. +0x1de0: the three byte mods (30 instructions) *)
    do 15 zstep. do 15 zstep.
    rw_byte b1 (fun r => r mod 12 - 2).
    rw_byte b2 (fun r => r mod 11).
    rw_byte b3 (fun r => r mod 6).
    pose proof (Z.mod_pos_bound b3 6 ltac:(lia)) as M6.
    replace (Z.land (Z.land (b3 mod 6) 18446744073709551615) 255) with (b3 mod 6)
      by (change 18446744073709551615 with (Z.ones 64); change 255 with (Z.ones 8); rewrite !Z.land_ones by lia;
          rewrite (Z.mod_small (b3 mod 6) (2^64)) by lia; rewrite (Z.mod_small (b3 mod 6) (2^8)) by lia; reflexivity).
    (* +0x1de4 beqz s4 *)
    zstep.
    destruct PL as [-> | ->].
    - br_t B0. clear B0.
      (* +0x20b0 auipc ; li a2,8 ; addi a6 ; li a7,112 ; mv a0,s1 ; mv a1,s3 ; mv a3,s0 ; mv a4,s2 ; mv a5,s6 ; jal deflateInit2_ *)
      do 10 zstep.
      eapply (K0 eq_refl _ (b1 mod 12 - 2) (b2 mod 11) (b3 mod 6) eq_refl eq_refl eq_refl); eassumption.
    - br_f B0. clear B0.
      (* +0x1de8 auipc ; addi a2 ; li a3,112 ; mv a0,s1 ; mv a1,s3 ; jal deflateInit_ ;
         deflateInit_: mv a7,a3 ; mv a6,a2 ; li a2,8 ; li a3,15 ; li a4,8 ; li a5,0 ; j deflateInit2_ *)
      do 13 zstep.
      eapply (K1 eq_refl _ (b1 mod 12 - 2) (b2 mod 11) (b3 mod 6) eq_refl eq_refl eq_refl); eassumption.
  Qed.

  (** [ua3_note_args]: +0x20dc, the note's arguments (fmt, V, level, wb, ml, st, plain, rc) ; jal dsl_note *)
  Lemma ua3_note_args : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb q ml elv pl est r0 : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 UA3_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 wb q (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 U_A3_FMT)
               elv wb ml est pl r0 ml elv pl x21 est r0 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_NOTE) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 wb q x10 x11 x12 x13 x14 x15 x16 x17
               ml elv pl x21 est r0 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x20dc))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB K.
    unfold UA3_RET_NOTE, U_A3_FMT, U_DSL_NOTE, P_TR_FRAME, P_V_OFF in *.
    (* auipc a0 ; addi a1,a0,.. ; addi a0,sp,504 ; mv a2,s3 ; mv a3,s0 ; mv a4,s2 ; mv a5,s6 ; mv a6,s4 ; mv a7,s7 ; jal dsl_note *)
    do 10 zstep. exact K.
  Qed.

  (** [ua3_ret_init_]: back from deflateInit_ / deflateInit2_ on the plain path (+0x1e00): s7 = rc ; s0 = 15 ; j +0x20dc *)
  Lemma ua3_ret_init_ : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb q ml elv pl est r0 : word)
      (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 UA3_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 15) q (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 U_A3_FMT)
               elv (Z_to_bv 64 15) ml est pl r0 ml elv pl x21 est r0 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_NOTE) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 wb q r0 x11 x12 x13 x14 x15 x16 x17
               ml elv pl x21 est x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_INIT_) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB K.
    unfold UA3_RET_INIT_ in *.
    (* mv s7,a0 ; li s0,15 ; j +0x20dc *)
    zstep. zstep. zstep.
    eapply ua3_note_args; [exact SP0| exact SPB| exact K].
  Qed.

  (** [ua3_ret_init2]: back from deflateInit2_ on the other path (+0x20d8): s7 = rc ; then +0x20dc *)
  Lemma ua3_ret_init2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb q ml elv pl est r0 : word)
      (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 UA3_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 wb q (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 U_A3_FMT)
               elv wb ml est pl r0 ml elv pl x21 est r0 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_NOTE) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 wb q r0 x11 x12 x13 x14 x15 x16 x17
               ml elv pl x21 est x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_INIT2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB K.
    unfold UA3_RET_INIT2 in *.
    (* mv s7,a0 *)
    zstep.
    eapply ua3_note_args; [exact SP0| exact SPB| exact K].
  Qed.

  (** [ua3_ret_note]: back from the note (+0x2104): rc = 0 -> dsl_hput(V, K_DEF, q, wb + 64) ; else note_msg(V, q) *)
  Lemma ua3_ret_note : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb rcv : Z) (q : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> -2^31 <= rcv < 2^31 -> -2^31 <= wb < 2^31 ->
    (rcv = 0 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 UA3_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) q (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 3)
                q (Z_to_bv 64 (wb + 64)) x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 rcv) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_DSL_HPUT) fc None m (seg_rom psegs))) ->
    (rcv <> 0 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 UA3_RET_NMSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) q (Z_to_bv 64 (SP + P_V_OFF)) q
                x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 rcv) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_NOTE_MSG) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) q x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 (Z_to_bv 64 rcv) x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB RR WR K0 K1.
    unfold UA3_RET_NOTE, UA3_RET_HPUT, UA3_RET_NMSG, U_DSL_HPUT, U_NOTE_MSG, P_TR_FRAME, P_V_OFF in *.
    (* beqz s7 *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R0].
    - subst rcv. br_t B0. clear B0.
      (* +0x211c addi a3,s0,64 ; addi a0,sp,504 ; li a1,3 ; mv a2,s1 ; jal dsl_hput *)
      do 5 zstep.
      exact (K0 eq_refl).
    - lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:B0 end.
      + exfalso. zify_cond B0. change 18446744073709551615 with (Z.ones 64) in B0.
        rewrite Z.land_ones in B0 by lia. change (2 ^ 64) with 18446744073709551616 in B0.
        apply R0. clear - B0 RR. Z.div_mod_to_equations. lia.
      + (* +0x2108 addi a0,sp,504 ; mv a1,s1 ; jal note_msg *)
        do 3 zstep.
        exact (K1 R0).
  Qed.

  (** [ua3_ret_rc]: back from note_msg (+0x2114: s10 = 1) or dsl_hput (+0x2130: s10 = 0) ; j +0x2930 *)
  Lemma ua3_ret_nmsg : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 1) x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_TAIL0) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_NMSG) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold UA3_RET_NMSG, UA3_TAIL0 in *. zstep. zstep. exact K. Qed.

  Lemma ua3_ret_hput : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_TAIL0) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_HPUT) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold UA3_RET_HPUT, UA3_TAIL0 in *. zstep. zstep. exact K. Qed.
End Body3.
