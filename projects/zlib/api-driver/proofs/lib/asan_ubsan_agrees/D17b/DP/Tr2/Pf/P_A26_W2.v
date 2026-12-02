(*                       ARM 26 (OP_CHECKSUM) of the r2 PLAIN pin (api         ,            ), machine pieces 2: after the
   twenty checksum calls.                 11-15                            (agree_wordO l.452-466, op26_agree l.468-493,
   op26_n2 l.498-514, op26_n3 l.519-537, op26_s7 l.542-559), with the r2 offsets and register roles (symbol + offset):
     target_run+0x1e00 the agree word ; the first note's arguments ; jal dsl_note                      (op26_agree_r2)
     target_run+0x1e50 the second note's arguments ; jal dsl_note                                       (op26_n2_r2)
     target_run+0x1e70 the third note's arguments ; s8 := 256(sp) (statics) ; jal dsl_note              (op26_n3_r2)
     target_run+0x1e9c s10 := 80(sp) (cfg_len) ; s6 := 208(sp) (pk_cfg: R6) ; s5 := 1 ; s4 := sp + 712 ; s3 := 264(sp) ;
              j target_run+0x1f70 (the shared rc 0 digest piece,       's tail_rc0_s3_r2, row P_H1_ACCT) (op26_s7_r2)
   At target_run+0x1e00 (after the twentieth call): s0 = gen, s1 = cut, s2 = ac, s3 = a, s4 = cg, s5 = c2, s6 = az, s8 = cc,
   s10 = c1, s11 = n; the frame words [SP+48, SP+80) = a2, a1, cz, c. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_a26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P26_AGREE : Z := (addr! (AddrP.f_target_run + 0x1e00)).    (** after the twentieth call: mv a4,s3 *)
Definition P26_RET_N1 : Z := (addr! (AddrP.f_target_run + 0x1e50)).   (** ra of the first jal dsl_note *)
Definition P26_RET_N2 : Z := (addr! (AddrP.f_target_run + 0x1e70)).   (** ra of the second *)
Definition P26_RET_N3 : Z := (addr! (AddrP.f_target_run + 0x1e9c)).   (** ra of the third *)
Definition P26_TAIL_RC0_S3 : Z := (addr! (AddrP.f_target_run + 0x1f70)).                                                
Definition P26_NOTE : Z := AddrP.f_dsl_note.
Definition P26_FMT1 : Z := AddrP.a_target_run_33.   (** "checksum n=%lu cut=%lu adler=%08lx crc=%08lx agree=%d\n" *)
Definition P26_FMT2 : Z := AddrP.a_target_run_34.   (** "  adler_z=%08lx a1=%08lx a2=%08lx comb=%08lx\n" *)
Definition P26_FMT3 : Z := AddrP.a_target_run_35.   (** "  crc_z=%08lx c1=%08lx c2=%08lx comb=%08lx gen=%08lx op=%08lx\n" *)

(** the agreement flag of the model: PA_a26.agree3 (       twin,     switch) *)

Ltac c26_probe tag :=
  idtac "S7-PROBE26"; idtac tag;
  lazymatch goal with |- evt _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end; fail 1.

(* ===================================================================== *)
(** ** target_run+0x1e00: the agree word ; the first note's arguments     *)
(* ===================================================================== *)
(** the word identity in THIS image's grouping: ((a^az | c^cz) | a^ac) | (c^cc | c^cg), with az = a and cz = c
    (11-15 P_cksumO_head.agree_wordO; the r2 code groups the same way) *)
Lemma agree_wordO : forall a c ac cc cg : Z, 0 <= a -> 0 <= c -> 0 <= ac -> 0 <= cc -> 0 <= cg ->
  (Z.lor (Z.lor (Z.lor (Z.lxor a a) (Z.lxor c c)) (Z.lxor a ac)) (Z.lor (Z.lxor c cc) (Z.lxor c cg)) <? 1)
  = agree3 a c ac cc cg.
Proof.
  intros a c ac cc cg Ha Hc Hac Hcc Hcg. unfold agree3.
  set (x := Z.lor _ _).
  assert (NN : 0 <= x) by (subst x; repeat (apply Z.lor_nonneg; split); apply Z.lxor_nonneg; lia).
  assert (IFF : x = 0 <-> (a = ac /\ c = cc /\ c = cg)).
  { subst x. replace (Z.lxor a a) with 0 by (symmetry; apply Z.lxor_nilpotent).
    replace (Z.lxor c c) with 0 by (symmetry; apply Z.lxor_nilpotent).
    rewrite !Z.lor_0_l. rewrite !Z.lor_eq_0_iff, !Z.lxor_eq_0_iff. tauto. }
  destruct (Z.eqb_spec a ac) as [E1|N1]; destruct (Z.eqb_spec c cc) as [E2|N2]; destruct (Z.eqb_spec c cg) as [E3|N3]; cbn [andb].
  1: { apply Z.ltb_lt. enough (x = 0) by lia. apply IFF. tauto. }
  all: apply Z.ltb_ge; enough (x <> 0) by lia; intros E; apply IFF in E; tauto.
Qed.

Lemma op26_agree_r2 : forall (Q : machine_state -> Prop) (SP n cut a c a1 a2 c1 c2 ac vcc vgen vcg : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x25 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  0 <= a < 2^32 -> 0 <= c < 2^32 -> 0 <= ac < 2^32 -> 0 <= vcc < 2^64 -> 0 <= vcg < 2^64 ->
  rw_cells psegs m (SP + 48) [C8 (Z_to_bv 64 a2); C8 (Z_to_bv 64 a1); C8 (Z_to_bv 64 c); C8 (Z_to_bv 64 c)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P26_RET_N1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vgen) (Z_to_bv 64 cut)
                   (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P26_FMT1) (Z_to_bv 64 n) (Z_to_bv 64 cut) (Z_to_bv 64 a) (Z_to_bv 64 c)
                   (Z_to_bv 64 (Z.b2z (agree3 a c ac vcc vcg))) x17
                   (Z_to_bv 64 ac) (Z_to_bv 64 a) (Z_to_bv 64 vcg) (Z_to_bv 64 c2) (Z_to_bv 64 c) x23
                   (Z_to_bv 64 vcc) x25 (Z_to_bv 64 c1) (Z_to_bv 64 n) x28 x29 x30 x31)
        F (Z_to_bv 64 P26_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vgen) (Z_to_bv 64 cut) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 ac) (Z_to_bv 64 a) (Z_to_bv 64 vcg) (Z_to_bv 64 c2) (Z_to_bv 64 a) x23
                   (Z_to_bv 64 vcc) x25 (Z_to_bv 64 c1) (Z_to_bv 64 n) x28 x29 x30 x31)
        F (Z_to_bv 64 P26_AGREE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB Ra Rc Rac Rcc Rcg FR K.
  unfold P26_AGREE, P26_RET_N1, P26_NOTE, P26_FMT1 in *.
  (* mv a4,s3 ; mv s3,s6 ; xor a0,a4,s6 ; ld s6,64(sp) ; ld a5,72(sp) ; xor a1,a5,s6 ; xor a2,a4,s2 ; or a0,a0,a1 ;
     xor a1,a5,s8 ; or a0,a0,a2 ; xor a2,a5,s4 ; or a1,a1,a2 ; or a0,a0,a1 ; seqz a6,a0 *)
  do 14 zstep.
  first [ rewrite (agree_wordO a c ac vcc vcg) by lia | c26_probe 5 ].
  (* auipc a0 ; add a1,a0,fmt ; add a0,sp,520 ; mv a2,s11 ; mv a3,s1 ; jal dsl_note *)
  do 6 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** target_run+0x1e50: the second note's arguments                     *)
(* ===================================================================== *)
Lemma op26_n2_r2 : forall (Q : machine_state -> Prop) (SP a1 a2 c : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  rw_cells psegs m (SP + 48) [C8 (Z_to_bv 64 a2); C8 (Z_to_bv 64 a1); C8 (Z_to_bv 64 c); C8 (Z_to_bv 64 c)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P26_RET_N2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P26_FMT2) x19 (Z_to_bv 64 a1) (Z_to_bv 64 a2) x18 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_RET_N1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB FR K.
  unfold P26_RET_N1, P26_RET_N2, P26_NOTE, P26_FMT2 in *.
  (* auipc a0 ; add a1,a0,fmt ; add a0,sp,520 ; mv a2,s3 ; ld a3,56(sp) ; ld a4,48(sp) ; mv a5,s2 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** target_run+0x1e70: the third note's arguments ; s8 back from band A *)
(* ===================================================================== *)
Lemma op26_n3_r2 : forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> PCONSTS m SP k af rp ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P26_RET_N3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P26_FMT3) x22 x26 x21 x24 x8 x20
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_RET_N2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PC K.
  unfold P26_RET_N2, P26_RET_N3, P26_NOTE, P26_FMT3 in *.
  unfold PCONSTS in PC. destruct PC as [PCa PCb].
  unfold const_cells, P_BAND_OFF, P_PRIME_OFF, PDSL_STATICS in PCa, PCb. unfold PDSL_STATICS in K.
  (* auipc a0 ; add a1,a0,fmt ; add a0,sp,520 ; mv a2,s6 ; mv a3,s10 ; mv a4,s5 ; mv a5,s8 ; ld s8,256(sp) ;
     mv a6,s0 ; mv a7,s4 ; jal dsl_note *)
  do 11 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** target_run+0x1e9c: the restores ; to the shared rc 0 digest piece target_run+0x1f70 *)
(* ===================================================================== *)
(** (11-15 op26_s7 l.542-559, ending at P_T201C; r2: ends at acct_tailK_r2.P_TAIL_RC0_S3 = target_run+0x1f70,       's
    shared piece tail_rc0_s3_r2, row P_H1_ACCT: not walked here, RULING R3.5) *)
Lemma op26_s7_r2 : forall (Q : machine_state -> Prop) (SP op : Z) (k : pconst) (af rp : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= op < 2^64 ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) x23 x24 x25
                   (Z_to_bv 64 (pk_cfg_len k)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_TAIL_RC0_S3) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_RET_N3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR PC OPC K.
  unfold P26_RET_N3, P26_TAIL_RC0_S3 in *.
  unfold PCONSTS in PC. destruct PC as [PCa PCb].
  unfold const_cells, P_BAND_OFF, P_PRIME_OFF, PDSL_STATICS in PCa, PCb.
  (* ld s10,80(sp) ; ld s6,208(sp) ; li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j target_run+0x1f70 *)
  do 6 zstep. exact K.
Qed.
