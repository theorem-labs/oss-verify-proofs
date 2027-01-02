(*                       the machine pieces of ARM 5 (OP_DEF_TUNE) on the r2 PLAIN pin (api         ,            ,
   lps         ), INLINED in target_run, entry target_run+0xc54 (P_ARM_ENTRY 5).                 11-15
   D17b/DP/Sp/A5PO_head.v (unit-d; the same steps, the same tactic lines) with the r2 offsets, the r2 frame
   (D17b/DP/Tr2/PSpFrame: V = SPF+520, the op spill word SPF+264, frame 1328) and the r2 register roles.
   Read off the r2 listing (          dis/target_run.dis, from target_run+0xc54; 171 instructions with the tails):
     +0xc54  add a0,sp,520 ; li a1,0 ; jal want_def                                                    (op5_s0)
     +0xc60  ld a4 = pc ; ld a2 = fe ; the six operand bytes inline, a LADDER: a byte column (+0xc6c, +0x19e8 ..
             +0x1a64: ld prog ; add ; pc + 1 ; sd pc ; lbu [; sll 8]) and a zero column (+0x19e0, +0xc84 .. +0xca8:
             li 0 ; the next test) ; into a1 / a3 / a5 / a6 / a7 / t0                                    (op5_ops)
     +0x1a68 sd s3,264(sp) ; the chain byte (lbu ; zext.b, or 0) into a2 ; bnez / beqz a0 -> +0x2470   (op5_chain)
     +0x1a98 the three u16 (or), each % 259 by the reciprocal, the chain 1 + c % 128 ; s0..s3 = good, lazy, nice,
             chain ; jal deflateTune                                                                   (op5_args)
     +0x1b58 mv s4,a0 ; fmt ; dsl_note(V, fmt, good, lazy, nice, chain, rc)                            (op5_note)
     +0x1b80 snez s11,s4 ; j +0x3960 ; +0x3960 ld s8,256(sp) ; li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ;
             j +0x3acc (P_ACCT, the shared accounting tail)                                             (op5_post)
     +0x2470 the SKIP digest (rc 2: ld digest ; ld op ; xor ; li 2 ; mul P ; xor 2 ; mul P ; sw last_rc ; sd digest) ;
             ld s8,256(sp) ; li s5,1 ; add s4,sp,712 ; j +0x3b08 (the shared tail's skip counter)      (op5_skip)
   The operand helpers t5_* are A5PO_head's (image free); u8_val / u8_pc / u8_pre are       's r2 D17b/DP/Tr2/Sp/P_aflag
   (RULING      no renamed copies). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag.   (*       's r2 P_aflag: u8_val / u8_pc / u8_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_P_A05_head () := KReplay.lz_vm "##'EK47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b2DP3Tr23Seg:P_A05_head:t5_G_chunk!tg,7Numbers7BinNums1Z01!sD@2!sD=8positive!sKI3!sKG1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_D5_ENTRY : Z := (addr! (AddrP.f_target_run + 0xc54)).       (** = P_ARM_ENTRY 5 *)
Definition P_D5_RET_WD : Z := (addr! (AddrP.f_target_run + 0xc60)).      (** ra of the jal want_def *)
Definition P_D5_OPS_END : Z := (addr! (AddrP.f_target_run + 0x1a68)).    (** the six bytes read: sd s3,264(sp) *)
Definition P_D5_ARGS : Z := (addr! (AddrP.f_target_run + 0x1a98)).       (** s live, the chain read: the arithmetic *)
Definition P_D5_RET_TUNE : Z := (addr! (AddrP.f_target_run + 0x1b58)).   (** ra of the jal deflateTune *)
Definition P_D5_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x1b80)).   (** ra of the jal dsl_note *)
Definition P_D5_SKIP : Z := (addr! (AddrP.f_target_run + 0x2470)).       (** want_def gave NULL: the SKIP digest *)
Definition P_D5_CNT_SKIP : Z := (addr! (AddrP.f_target_run + 0x3b08)).   (** the shared tail's skip counter (P_H1_ACCT's rc-2 entry) *)
Definition P_D5_FMT : Z := AddrP.a_target_run_31.                         (** "def_tune g=%d l=%d n=%d c=%d rc=%d\n" *)

Lemma P_D5_ENTRY_arm : P_D5_ENTRY = P_ARM_ENTRY 5.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** the operand bytes, as the ladder reads them                       *)
(* ===================================================================== *)
(** byte [i] after the cursor [pc] of the frame ending at [fe] (0 past the end), and the cursor after [i] reads *)
Definition t5_byte (fe : Z) (P : list byte) (pc i : Z) : Z := if pc + i <? fe then zbyte_at P (pc + i) else 0.
Definition t5_cur (fe pc i : Z) : Z := Z.min (pc + i) fe.
(** the values the arm passes to deflateTune *)
Definition t5_good (lo hi : Z) : Z := (lo + 256 * hi) mod 259.
Definition t5_chain (c : Z) : Z := 1 + c mod 128.

Lemma t5_byte_in : forall fe P pc i, pc + i < fe -> t5_byte fe P pc i = zbyte_at P (pc + i).
Proof. intros fe P pc i H. unfold t5_byte. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity. Qed.
Lemma t5_byte_out : forall fe P pc i, fe <= pc + i -> t5_byte fe P pc i = 0.
Proof. intros fe P pc i H. unfold t5_byte. rewrite (proj2 (Z.ltb_ge _ _) H). reflexivity. Qed.
Lemma t5_cur_at : forall fe pc i k, 0 <= k <= i -> pc + k <= fe -> (pc + k = fe \/ k = i) -> t5_cur fe pc i = pc + k.
Proof. intros fe pc i k H1 H2 H3. unfold t5_cur. lia. Qed.
Lemma t5_cur0 : forall fe pc, pc <= fe -> t5_cur fe pc 0 = pc.
Proof. intros fe pc H. unfold t5_cur. lia. Qed.
Lemma t5_byte_range : forall fe P pc i, 0 <= t5_byte fe P pc i < 256.
Proof. intros fe P pc i. unfold t5_byte. destruct (pc + i <? fe); [apply zbyte_at_range| lia]. Qed.

Lemma t5_shl8 : forall b, 0 <= b < 256 -> Z.land (Z.shiftl b 8) 18446744073709551615 = 256 * b.
Proof.
  intros b Hb. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. change (2 ^ 64) with 18446744073709551616.
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma t5_land255 : forall b, 0 <= b < 256 -> Z.land b 255 = b.
Proof. intros b Hb. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. apply Z.mod_small. lia. Qed.

(** two bytes' facts by enumeration (256 x 256) *)
Lemma t5_cases2 : forall (f : Z -> Z -> bool), zforallb 256 0 (fun a => zforallb 256 0 (fun b => f a b)) = true ->
  forall a b, 0 <= a < 256 -> 0 <= b < 256 -> f a b = true.
Proof.
  intros f H a b Ha Hb.
  pose proof (zforallb_spec 256 0 _ H a ltac:(lia)) as H1. cbv beta in H1.
  exact (zforallb_spec 256 0 _ H1 b ltac:(lia)).
Qed.

(** the register a3 / a6 / t0 after [lbu ; sll ..,0x8]: its value (a function of the byte [bv_unsigned b]) is [256 * ..],
    checked on all 256 *)
Ltac t5_hi b :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with bv_unsigned b => fail | _ => idtac end;
      lazymatch e with context [bv_unsigned b] => idtac end;
      let f := eval pattern (bv_unsigned b) in e in
      lazymatch f with ?g _ =>
        let H := fresh "H5" in
        pose proof (byte_cases (fun a => Z.eqb (g a) (256 * a)) ltac:(vm_compute; reflexivity) (bv_unsigned b) ltac:(lia)) as H;
        cbv beta in H; apply Z.eqb_eq in H; rewrite H; clear H
      end
    end
  end.
(** the r2 arithmetic of +0x1a98 for one u16 x = (hi << 8) | lo, as the walk leaves it in s0 / s1 / s2: clang's reciprocal
    division by 259 (mulhu of x << 48 by 0xfd09 << 16, >> 24, * 259), the remainder, masked to 16 bits. (     the 11-15
    t5_find2 checked all 65536 pairs inside ONE tactic sentence, and tried the clobbered registers' intermediate values
    first; here the check is four chunk lemmas of 16384 pairs each, and the search converts each candidate to t5_G.) *)
Definition t5_G (x : Z) : Z :=
  Z.land (Z.land (x + - Z.land (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl x 48) 18446744073709551615 * 4245225472) 64)
                                                  18446744073709551615) 24 * 259) 18446744073709551615)
                 18446744073709551615) 65535.
Definition t5_G_chunk (s : Z) : bool :=
  zforallb 64 s (fun h => zforallb 256 0 (fun l => Z.eqb (t5_G (Z.lor (256 * h) l)) (t5_good l h))).
Lemma t5_G_c0 : t5_G_chunk 0 = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A05_head ()) [] "###\p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003CO1Q11O3do").
Qed.
Lemma t5_G_c1 : t5_G_chunk 64 = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A05_head ()) [] "##$-p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003ag004?S12Q!s%1g004dO1!s$1Q11O3do").
Qed.
Lemma t5_G_c2 : t5_G_chunk 128 = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A05_head ()) [] "##$3p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003ag004?S12Q!s%4g004dO1!s$3Q11O3do").
Qed.
Lemma t5_G_c3 : t5_G_chunk 192 = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A05_head ()) [] "##$5p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003ag004?S12Q!s%1g005Ig004dO1!s$3Q11O3do").
Qed.
Lemma t5_G_good : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 -> t5_G (Z.lor (256 * hi) lo) = t5_good lo hi.
Proof.
  intros lo hi Hl Hh.
  assert (K : forall s, t5_G_chunk s = true -> s <= hi < s + 64 -> t5_G (Z.lor (256 * hi) lo) = t5_good lo hi).
  { intros s H R. unfold t5_G_chunk in H.
    pose proof (zforallb_spec 64 s _ H hi ltac:(lia)) as H1. cbv beta in H1.
    pose proof (zforallb_spec 256 0 _ H1 lo ltac:(lia)) as H2. cbv beta in H2. apply Z.eqb_eq. exact H2. }
  destruct (Z.lt_ge_cases hi 64); [apply (K 0 t5_G_c0); lia|].
  destruct (Z.lt_ge_cases hi 128); [apply (K 64 t5_G_c1); lia|].
  destruct (Z.lt_ge_cases hi 192); [apply (K 128 t5_G_c2); lia|].
  apply (K 192 t5_G_c3); lia.
Qed.
(** a register value (a function of the bytes [x], [y]) that IS t5_G of their u16: replaced by [t5_good x y] *)
Ltac t5_findG x y :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with t5_good _ _ => fail | _ => idtac end;
      lazymatch e with context [x] => idtac end;
      lazymatch e with context [y] => idtac end;
      let H := fresh "H5" in
      assert (H : e = t5_good x y) by (change e with (t5_G (Z.lor (256 * y) x)); apply t5_G_good; lia);
      rewrite H; clear H
    end
  end.
Ltac t5_find1 x :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with x => fail | _ => idtac end;
      lazymatch e with context [x] => idtac end;
      lazymatch e with t5_chain _ => fail | _ => idtac end;
      let f := eval pattern x in e in
      lazymatch f with ?g _ =>
        let H := fresh "H5" in
        pose proof (byte_cases (fun a => Z.eqb (g a) (t5_chain a)) ltac:(vm_compute; reflexivity) x ltac:(lia)) as H;
        cbv beta in H; apply Z.eqb_eq in H; rewrite H; clear H
      end
    end
  end.

(* ===================================================================== *)
(** ** the pieces                                                        *)
(* ===================================================================== *)
(** +0xc54: want_def(V, NULL) *)
Lemma op5_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_D5_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_want_def) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D5_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_D5_ENTRY, P_D5_RET_WD in *.
  (* add a0,sp,520 ; li a1,0 ; jal want_def *)
  zstep. zstep. zstep. exact K.
Qed.
(** +0xc60: back from want_def (a0 = the stream word): the six operand bytes (the ladder), to +0x1a68 *)
Lemma op5_ops : forall (Q : machine_state -> Prop) (SP pv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) (set_pc v (t5_cur (mv_frame_end v) (mv_pc v) 6)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 (Z_to_bv 64 (256 * t5_byte (mv_frame_end v) P (mv_pc v) 5)) x6 x7 x8 x9 (Z_to_bv 64 pv)
                      (Z_to_bv 64 (t5_byte (mv_frame_end v) P (mv_pc v) 0)) (Z_to_bv 64 (mv_frame_end v))
                      (Z_to_bv 64 (256 * t5_byte (mv_frame_end v) P (mv_pc v) 1)) (Z_to_bv 64 (t5_cur (mv_frame_end v) (mv_pc v) 6))
                      (Z_to_bv 64 (t5_byte (mv_frame_end v) P (mv_pc v) 2)) (Z_to_bv 64 (256 * t5_byte (mv_frame_end v) P (mv_pc v) 3))
                      (Z_to_bv 64 (t5_byte (mv_frame_end v) P (mv_pc v) 4))
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_D5_OPS_END) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D5_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR V PB MI PRE PLO K.
  unfold P_D5_RET_WD, P_D5_OPS_END in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  assert (KC : mv_frame_end v - mv_pc v = 0 \/ mv_frame_end v - mv_pc v = 1 \/ mv_frame_end v - mv_pc v = 2 \/
               mv_frame_end v - mv_pc v = 3 \/ mv_frame_end v - mv_pc v = 4 \/ mv_frame_end v - mv_pc v = 5 \/
               6 <= mv_frame_end v - mv_pc v) by lia.
  destruct KC as [KC|[KC|[KC|[KC|[KC|[KC|KC]]]]]].
  - (* k = 0 *)
    (* ld a4,536(sp) ; ld a2,552(sp) ; bgeu a4,a2 *)
    zstep. zstep. zstep.
    br_t B. try clear B.
    (* +0x19e0: li a1,0 ; bgeu a4,a2 (taken) *)
    zstep. zstep. br_t B. try clear B.
    (* the zero column from a3 *)
    zstep. zstep. br_f B. try clear B.
    zstep. zstep. br_f B. try clear B.
    zstep. zstep. br_f B. try clear B.
    zstep. zstep. br_f B. try clear B.
    zstep. zstep.
    rewrite (t5_cur_at (mv_frame_end v) (mv_pc v) 6 0) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 0) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 1) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 2) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 3) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 4) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 5) in K by lia.
    rewrite ?Z.mul_0_r, ?Z.add_0_r in K.
    eapply K; [vat_close; eassumption| exact PB| eassumption| eassumption| eassumption].
  - (* k = 1 *)
    (* ld a4,536(sp) ; ld a2,552(sp) ; bgeu a4,a2 *)
    zstep. zstep. zstep.
    br_f B. try clear B.
    (* byte 0 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    zstep.
    br_f B. try clear B.
    (* the zero column from byte 1 *)
    zstep. zstep. br_f B. try clear B.
    zstep. zstep. br_f B. try clear B.
    zstep. zstep. br_f B. try clear B.
    zstep. zstep. br_f B. try clear B.
    zstep. zstep.
    rewrite (t5_cur_at (mv_frame_end v) (mv_pc v) 6 1) in K by lia.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 0) in K by lia.
    rewrite Z.add_0_r in K.
    rewrite ZB0 in K.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 1) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 2) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 3) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 4) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 5) in K by lia.
    rewrite ?Z.mul_0_r, ?Z.add_0_r in K.
    eapply K; [vat_close; eassumption| exact PB| eassumption| eassumption| eassumption].
  - (* k = 2 *)
    (* ld a4,536(sp) ; ld a2,552(sp) ; bgeu a4,a2 *)
    zstep. zstep. zstep.
    br_f B. try clear B.
    (* byte 0 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    zstep.
    br_t B. try clear B.
    (* byte 1 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
    zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
    zstep. t5_hi b1.
    zstep.
    br_t B. try clear B.
    (* the zero column from byte 2 *)
    zstep. zstep. br_f B. try clear B.
    zstep. zstep. br_f B. try clear B.
    zstep. zstep. br_f B. try clear B.
    zstep. zstep.
    rewrite (t5_cur_at (mv_frame_end v) (mv_pc v) 6 2) in K by lia.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 0) in K by lia.
    rewrite Z.add_0_r in K.
    rewrite ZB0 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 1) in K by lia.
    rewrite ZB1 in K.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 2) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 3) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 4) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 5) in K by lia.
    rewrite ?Z.mul_0_r, ?Z.add_0_r in K.
    eapply K; [vat_close; eassumption| exact PB| eassumption| eassumption| eassumption].
  - (* k = 3 *)
    (* ld a4,536(sp) ; ld a2,552(sp) ; bgeu a4,a2 *)
    zstep. zstep. zstep.
    br_f B. try clear B.
    (* byte 0 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    zstep.
    br_t B. try clear B.
    (* byte 1 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
    zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
    zstep. t5_hi b1.
    zstep.
    br_f B. try clear B.
    (* byte 2 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
    zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
    zstep.
    br_t B. try clear B.
    (* the zero column from byte 3 *)
    zstep. zstep. br_f B. try clear B.
    zstep. zstep. br_f B. try clear B.
    zstep. zstep.
    rewrite (t5_cur_at (mv_frame_end v) (mv_pc v) 6 3) in K by lia.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 0) in K by lia.
    rewrite Z.add_0_r in K.
    rewrite ZB0 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 1) in K by lia.
    rewrite ZB1 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 2) in K by lia.
    rewrite ZB2 in K.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 3) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 4) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 5) in K by lia.
    rewrite ?Z.mul_0_r, ?Z.add_0_r in K.
    eapply K; [vat_close; eassumption| exact PB| eassumption| eassumption| eassumption].
  - (* k = 4 *)
    (* ld a4,536(sp) ; ld a2,552(sp) ; bgeu a4,a2 *)
    zstep. zstep. zstep.
    br_f B. try clear B.
    (* byte 0 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    zstep.
    br_t B. try clear B.
    (* byte 1 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
    zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
    zstep. t5_hi b1.
    zstep.
    br_f B. try clear B.
    (* byte 2 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
    zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
    zstep.
    br_f B. try clear B.
    (* byte 3 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 3) b3 (wa (mv_prog v + (mv_pc v + 3))) PB NB3 ltac:(lia) eq_refl) as RD3.
    zstep. pose proof (bv_unsigned_in_range 8 b3) as RB3. unfold bv_modulus in RB3. cbn in RB3.
    zstep. t5_hi b3.
    zstep.
    br_t B. try clear B.
    (* the zero column from byte 4 *)
    zstep. zstep. br_f B. try clear B.
    zstep. zstep.
    rewrite (t5_cur_at (mv_frame_end v) (mv_pc v) 6 4) in K by lia.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 0) in K by lia.
    rewrite Z.add_0_r in K.
    rewrite ZB0 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 1) in K by lia.
    rewrite ZB1 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 2) in K by lia.
    rewrite ZB2 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 3) in K by lia.
    rewrite ZB3 in K.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 4) in K by lia.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 5) in K by lia.
    rewrite ?Z.mul_0_r, ?Z.add_0_r in K.
    eapply K; [vat_close; eassumption| exact PB| eassumption| eassumption| eassumption].
  - (* k = 5 *)
    (* ld a4,536(sp) ; ld a2,552(sp) ; bgeu a4,a2 *)
    zstep. zstep. zstep.
    br_f B. try clear B.
    (* byte 0 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    zstep.
    br_t B. try clear B.
    (* byte 1 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
    zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
    zstep. t5_hi b1.
    zstep.
    br_f B. try clear B.
    (* byte 2 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
    zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
    zstep.
    br_f B. try clear B.
    (* byte 3 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 3) b3 (wa (mv_prog v + (mv_pc v + 3))) PB NB3 ltac:(lia) eq_refl) as RD3.
    zstep. pose proof (bv_unsigned_in_range 8 b3) as RB3. unfold bv_modulus in RB3. cbn in RB3.
    zstep. t5_hi b3.
    zstep.
    br_f B. try clear B.
    (* byte 4 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (b4 & NB4 & ZB4).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 4) b4 (wa (mv_prog v + (mv_pc v + 4))) PB NB4 ltac:(lia) eq_refl) as RD4.
    zstep. pose proof (bv_unsigned_in_range 8 b4) as RB4. unfold bv_modulus in RB4. cbn in RB4.
    zstep.
    br_t B. try clear B.
    (* the zero column from byte 5 *)
    zstep. zstep.
    rewrite (t5_cur_at (mv_frame_end v) (mv_pc v) 6 5) in K by lia.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 0) in K by lia.
    rewrite Z.add_0_r in K.
    rewrite ZB0 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 1) in K by lia.
    rewrite ZB1 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 2) in K by lia.
    rewrite ZB2 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 3) in K by lia.
    rewrite ZB3 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 4) in K by lia.
    rewrite ZB4 in K.
    rewrite (t5_byte_out (mv_frame_end v) P (mv_pc v) 5) in K by lia.
    rewrite ?Z.mul_0_r, ?Z.add_0_r in K.
    eapply K; [vat_close; eassumption| exact PB| eassumption| eassumption| eassumption].
  - (* k = >= 6 *)
    (* ld a4,536(sp) ; ld a2,552(sp) ; bgeu a4,a2 *)
    zstep. zstep. zstep.
    br_f B. try clear B.
    (* byte 0 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    zstep.
    br_t B. try clear B.
    (* byte 1 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
    zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
    zstep. t5_hi b1.
    zstep.
    br_f B. try clear B.
    (* byte 2 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
    zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
    zstep.
    br_f B. try clear B.
    (* byte 3 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 3) b3 (wa (mv_prog v + (mv_pc v + 3))) PB NB3 ltac:(lia) eq_refl) as RD3.
    zstep. pose proof (bv_unsigned_in_range 8 b3) as RB3. unfold bv_modulus in RB3. cbn in RB3.
    zstep. t5_hi b3.
    zstep.
    br_f B. try clear B.
    (* byte 4 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (b4 & NB4 & ZB4).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 4) b4 (wa (mv_prog v + (mv_pc v + 4))) PB NB4 ltac:(lia) eq_refl) as RD4.
    zstep. pose proof (bv_unsigned_in_range 8 b4) as RB4. unfold bv_modulus in RB4. cbn in RB4.
    zstep.
    br_f B. try clear B.
    (* byte 5 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v + 5) ltac:(lia) ltac:(lia)) as (b5 & NB5 & ZB5).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 5) b5 (wa (mv_prog v + (mv_pc v + 5))) PB NB5 ltac:(lia) eq_refl) as RD5.
    zstep. pose proof (bv_unsigned_in_range 8 b5) as RB5. unfold bv_modulus in RB5. cbn in RB5.
    zstep. t5_hi b5.
    rewrite (t5_cur_at (mv_frame_end v) (mv_pc v) 6 6) in K by lia.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 0) in K by lia.
    rewrite Z.add_0_r in K.
    rewrite ZB0 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 1) in K by lia.
    rewrite ZB1 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 2) in K by lia.
    rewrite ZB2 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 3) in K by lia.
    rewrite ZB3 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 4) in K by lia.
    rewrite ZB4 in K.
    rewrite (t5_byte_in (mv_frame_end v) P (mv_pc v) 5) in K by lia.
    rewrite ZB5 in K.
    rewrite ?Z.mul_0_r, ?Z.add_0_r in K.
    eapply K; [vat_close; eassumption| exact PB| eassumption| eassumption| eassumption].
Qed.

(** +0x1a68: the op word saved at sp + 264 ; the chain byte (inline u8 at the cursor of [w]) ; the NULL test on s *)
Lemma op5_chain : forall (Q : machine_state -> Prop) (SP pv : Z) (w : vmc) (P : list byte) (w0 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 ->
  VAT psegs m (SP + 520) w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre (SP + 520) w P -> mv_prog w + mv_prog_len w <= SP ->
  rw_cells psegs m (SP + 264) [C8 w0] ->
  (* s = NULL: +0x2470 *)
  (forall (m' : word -> option byte) (z6 : word),
     pv = 0 -> VAT psegs m' (SP + 520) (set_pc w (u8_pc w)) -> u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 264) [C8 x19] ->
     munch [(SP + 264, SP + 272); (SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 z6 x7 x8 x9 (Z_to_bv 64 pv) x11 (Z_to_bv 64 (u8_val w P)) x13 (Z_to_bv 64 (mv_pc w))
                      x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_D5_SKIP) fc None m' (seg_rom psegs))) ->
  (* s live: +0x1a98 *)
  (forall (m' : word -> option byte) (z6 : word),
     pv <> 0 -> VAT psegs m' (SP + 520) (set_pc w (u8_pc w)) -> u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 264) [C8 x19] ->
     munch [(SP + 264, SP + 272); (SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 z6 x7 x8 x9 (Z_to_bv 64 pv) x11 (Z_to_bv 64 (u8_val w P)) x13 (Z_to_bv 64 (mv_pc w))
                      x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_D5_ARGS) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 (Z_to_bv 64 (mv_frame_end w)) x13 (Z_to_bv 64 (mv_pc w))
                   x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D5_OPS_END) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR V PB MI PRE PLO OPC KS KL.
  unfold P_D5_OPS_END, P_D5_ARGS, P_D5_SKIP in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc w WF) as R1. pose proof (wf_frame_end w WF) as R2. pose proof (wf_prog w WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 264, SP + 272); (SP + 520 + 16, SP + 520 + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* sd s3,264(sp) ; bgeu a4,a2 *)
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT|GE].
  - br_f B1. try clear B1.
    (* ld a2,520(sp) ; add t1,a4,1 ; sd t1,536(sp) ; add a2,a2,a4 *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc w) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    pose proof (u8ro_read psegs _ (mv_prog w) P (mv_pc w) b (wa (mv_prog w + mv_pc w)) PB NB ltac:(lia) eq_refl) as RD.
    (* lbu a2 ; zext.b a2 *)
    zstep. pose proof (bv_unsigned_in_range 8 b) as RB. unfold bv_modulus in RB. cbn in RB.
    zstep. rewrite ?(t5_land255 (bv_unsigned b)) by lia.
    assert (U : u8_val w P = bv_unsigned b) by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT); exact ZB).
    assert (UP : u8_pc w = mv_pc w + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    rewrite U, UP in KS, KL.
    (* bnez a0 *)
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    + subst pv. br_f B2. try clear B2. (* j +0x2470 *) zstep.
      eapply KS; [reflexivity| vat_close; eassumption| exact PB| eassumption| eassumption| eassumption| eassumption].
    + br_t B2. try clear B2.
      eapply KL; [exact PNZ| vat_close; eassumption| exact PB| eassumption| eassumption| eassumption| eassumption].
  - br_t B1. try clear B1.
    assert (U : u8_val w P = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    assert (UP : u8_pc w = mv_pc w) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    rewrite U, UP in KS, KL.
    (* +0x1a90: li a2,0 ; beqz a0 *)
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    + subst pv. br_t B2. try clear B2.
      eapply KS; [reflexivity| vat_close; eassumption| exact PB| eassumption| eassumption| eassumption| eassumption].
    + br_f B2. try clear B2.
      eapply KL; [exact PNZ| vat_close; eassumption| exact PB| eassumption| eassumption| eassumption| eassumption].
Qed.

(** +0x1a98: the three u16 % 259, the chain 1 + c % 128, s0..s3 and a1..a4 ; jal deflateTune(s, good, lazy, nice, chain) *)
Lemma op5_args : forall (Q : machine_state -> Prop) (SP pv b0 b1 b2 b3 b4 b5 b6 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x6 x7 x8 x9 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> 0 <= b4 < 256 -> 0 <= b5 < 256 -> 0 <= b6 < 256 ->
  (forall (z5 z15 z16 z17 : word),
     evt psegs Q (MS (mkR (Z_to_bv 64 P_D5_RET_TUNE) (Z_to_bv 64 SP) x3 x4 z5 x6 x7 (Z_to_bv 64 (t5_good b0 b1)) (Z_to_bv 64 (t5_good b2 b3))
                      (Z_to_bv 64 pv) (Z_to_bv 64 (t5_good b0 b1)) (Z_to_bv 64 (t5_good b2 b3)) (Z_to_bv 64 (t5_good b4 b5))
                      (Z_to_bv 64 (t5_chain b6)) z15 z16 z17 (Z_to_bv 64 (t5_good b4 b5)) (Z_to_bv 64 (t5_chain b6))
                      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 (Z_to_bv 64 (256 * b5)) x6 x7 x8 x9 (Z_to_bv 64 pv)
                   (Z_to_bv 64 b0) (Z_to_bv 64 b6) (Z_to_bv 64 (256 * b1)) x14 (Z_to_bv 64 b2) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 b4)
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D5_ARGS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RB0 RB1 RB2 RB3 RB4 RB5 RB6 K. unfold P_D5_ARGS, P_D5_RET_TUNE in *.
  (* +0x1a98 .. +0x1b54: 48 instructions, the last the jal *)
  do 48 zstep.
  t5_findG b0 b1. t5_findG b2 b3. t5_findG b4 b5. t5_find1 b6.
  apply K.
Qed.

(** +0x1b58: back from deflateTune (rc in a0): s4 := rc ; dsl_note(V, fmt, good, lazy, nice, chain, rc) *)
Lemma op5_note : forall (Q : machine_state -> Prop) (SP : Z) (g l n c rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_D5_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 g l (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_D5_FMT) g l n c rc x17
                   n c rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 g l rc x11 x12 x13 x14 x15 x16 x17
                   n c x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D5_RET_TUNE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_D5_RET_TUNE, P_D5_RET_NOTE, P_D5_FMT in *.
  (* mv s4,a0 ; auipc a0 ; add a1 = fmt ; add a0,sp,520 ; mv a2,s0 ; mv a3,s1 ; mv a4,s2 ; mv a5,s3 ; mv a6,s4 ; jal dsl_note *)
  do 10 zstep. exact K.
Qed.

(** +0x1b80: back from the note: snez s11,s4 ; j +0x3960 ; +0x3960: ld s8,256(sp) (the band's statics word) ; li s5,1 ;
    add s4,sp,712 ; ld s3,264(sp) (the op word) ; j +0x3acc (P_ACCT). (11-15 op5_post + P_tails_x.tail_3788's reloads,
    r2 registers: s4 = SPF+712, s5 = 1, s8 = statics; the r2 tail at +0x3960 reloads no s6.) *)
Lemma op5_post : forall (Q : machine_state -> Prop) (SP rcz op : Z) (k : pconst) (af rp : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> -2^31 <= rcz < 2^31 ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26
                   (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 rcz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D5_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC PC HN K. unfold P_D5_RET_NOTE, P_ACCT in *.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in PC. destruct PC as [PCa PCb]. unfold P_HN_OFF in HN.
  (* snez s11,s4 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* j +0x3960 ; ld s8,256(sp) ; li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j +0x3acc *)
    do 6 zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    assert (0 < rcz mod 2 ^ 64).
    { destruct (Z.lt_ge_cases rcz 0).
      - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia].
Qed.

(** the V bytes the shared tail may write: n_ok .. last_rc ([SPF+608, SPF+640)) and digest ([SPF+680, SPF+688)): the 11-15
    P_tails.tail_fp over the r2 V offset (520) *)
Definition tail_fp5 (SP : Z) : list (Z * Z) := [(SP + 608, SP + 640); (SP + 680, SP + 688)].

(** +0x2470: want_def gave NULL: the rc 2 digest (ld digest ; ld op from SP+264 ; xor ; li 2 ; ld P from SP+272 ; mul ; xor 2 ;
    mul ; sw last_rc ; sd digest), then ld s8,256(sp) ; li s5,1 ; add s4,sp,712 ; j +0x3b08 (the shared tail's skip
    counter). (11-15 P_tails_x.tail_26c0 + P_tails.tail_rc2, ending where the 11-15 cnt_skip begins.) *)
Lemma op5_skip : forall (Q : machine_state -> Prop) (SP op : Z) (v : vmc) (k : pconst) (af rp : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> vmc_wf v -> 0 <= op < 256 ->
  VAT psegs m (SP + 520) v -> PCONSTS m SP k af rp -> mem_inv psegs m ->
  rw_cells psegs m (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegs m' (SP + 520) (set_digest_rc v (acct_digest (mv_digest v) op 2) 2) ->
     munch (tail_fp5 SP) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_D5_CNT_SKIP) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D5_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB WF OB V PC MI HN K. unfold P_D5_SKIP, P_D5_CNT_SKIP in *.
  pose proof (munch_refl (tail_fp5 SP) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold tail_fp5 in MU, K.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, P_FNV_PRIME in PC. destruct PC as [PCa PCb]. unfold P_HN_OFF in HN.
  vat_open V.
  (* 0x2470 .. 0x24a4: 14 instructions, the last the j *)
  do 14 zstep.
  eapply K; [| exact MU| exact WM| exact MI].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
  change 18446744073709551615 with (Z.ones 64) in V. rewrite Z.land_ones in V by lia. exact V.
Qed.
