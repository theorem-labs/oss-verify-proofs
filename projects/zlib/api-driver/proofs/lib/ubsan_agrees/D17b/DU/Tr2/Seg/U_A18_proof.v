(*                       target_run segment U_A18 = ARM 18 (inf_header) on the frozen r2 build          (UBSAN pin            
           , lps         ): proof of D17b/DU/Tr2/Seg/U_A18.U_A18_stmt (arm_stmtPxB 18 over D17b/DU/Tr2/ArmStmtP).
   Route: the 11-15 plain proof w2 D17b/DP/Sp/P_infhdrO.v (Section Arm18O, infhdr_O; plain-tactic source), with the r2 UBSan
   offsets, frame (V = SPF + 504, hn @264, the op index saved @144) and register roles (op in s5, rc in s10); the machine
   pieces are SegUA18.U_A18_walk (uih_s0 .. uih_s16, uih_x). Composition after the published UBSan arms U_A23 (want_inf with
   the hn word, a zalloc grant, the exit helper) and U_A19 (the dsl_u8 reads, the note).
   Step map 11-15 -> here: WI -> want_inf_site_stmtO_r2; ZIH/ZIE/ZIN/ZIC (inlined zallocs) -> zalloc_siteA_r2 (dsl_zalloc is
   called on UBSan) with LR_ARENA; the six inline operand bytes -> six dsl_u8 calls (U_u8.dsl_u8_spec); HDNEW + IBPUT + ZI_GH +
   HEAD_PUT_SYNC + the PINX note + SETIHDR -> igethdr_siteO_r2 (sites/du,        form) and its two closes; note_siteG ->
   note_siteG_r2 at the site's representation; ACCT -> acct_post_generic_r2. *)
(* ======================================================================================================= *)
(** ** PART 1: the machine pieces (         's walk, built alone as src/U_A18_walk.v), under ITS OWN imports  *)
(**    only (first in the file: the arm's later imports add rewrite hints that change what zstep leaves)       *)
(* ======================================================================================================= *)
(*                       the machine pieces of ARM 18 (OP_INF_HEADER) INLINED in target_run on the r2 UBSAN pin (           
   ubsan         , driver         , lps         ), entry P_ARM_ENTRY 18 = target_run+0x1388. Port by symbol + offset of the
   11-15 plain pieces (w2 D17b/DP/Sp/P_infhdrO_head.v oih_s0, P_infhdrO_grant.v, P_infhdrO_rd.v, P_infhdrO_opt.v oih_s4 ..,
   P_infhdrO_tl.v oih_s11 .. oih_s13) to the r2 UBSan frame (D17b/DU/Tr2/PSpFrame: frame 1312, V @504, hn @264, band A
   statics @136, band B FNV basis @224, the op index saved at @144). In the r2 UBSan pin dsl_u8 and dsl_zalloc are CALLED
   (the 11-15 plain image inlined them), dsl_bounded is inlined as two dsl_u8 calls and the mod; the gz_header is the
   payload dsl_zalloc returns. Read off              ubsan target_run (dis/target_run.dis), 161 own instructions
   (                     ), exits target_run+0x2944 (P_ACCT, the shared accounting tail) and the UBSan trap target_run+0x2c80
   (shown not taken):
     +0x1388 sd zero,264(sp) ; a0 = V ; a1 = &hn ; jal want_inf                                              (uih_s0)
     +0x1398 li s10,2 ; bnez a0 ; [j +0x256c] ; mv s7,a0 ; a0 = V ; li a1,80 ; jal dsl_zalloc                (uih_s1)
     +0x13b4 bnez a0 ; [j +0x256c] ; mv s4,a0 ; sd s5,144(sp) ; a0 = V ; jal dsl_u8                          (uih_s2)
     +0x13cc mv s0,a0 ; a0 = V ; jal dsl_u8                                                                  (uih_s3)
     +0x13d8 s1 := (b0 + 256 b1) % 257 (C257 = a_target_run_40) ; a0 = V ; jal dsl_u8                         (uih_s4)
     +0x1408 mv s2,a0 ; +0x1414 mv s6,a0 ; +0x1420 mv s3,a0 (each then a0 = V ; jal dsl_u8)                  (uih_s5 .. s7)
     +0x142c mv s8,a0 ; bnez s1 ; [j +0x23f8: li s0,0] ; a0 = V ; mv a1,s1 ; jal dsl_zalloc                  (uih_s8)
     +0x1444 mv s0,a0 ; j +0x23fc                                                                             (uih_s9)
     +0x23fc s6 := (b2 + 256 b3) % 129 (C129 = a_target_run_71 into s5) ; beqz s6 ; [+0x243c li s2,0] ;
             a0 = V ; mv a1,s6 ; jal dsl_zalloc                                                               (uih_s10)
     +0x2434 mv s2,a0 ; j +0x2440                                                                             (uih_s11)
     +0x2440 s8 := (b4 + 256 b5) % 129 ; beqz s8 ; [+0x2478 li s3,0] ; a0 = V ; mv a1,s8 ; jal dsl_zalloc     (uih_s12)
     +0x2470 mv s3,a0 ; j +0x247c                                                                             (uih_s13)
     +0x247c the UBSan alignment guard on s4 ; the maxima (0 where the buffer is NULL) ; the six header stores ;
             jal inflateGetHeader(s7, s4)                                                                     (uih_s14)
     +0x24d8 mv s7,a0 ; the note's arguments (WB_OF hn, emax, nmax, cmax, rc ; a_target_run_72) ; jal dsl_note (uih_s15)
     +0x2504 beqz s7 ; [rc <> 0: li s10,1 ; ld s8,136(sp)] ; [rc = 0: li s10,0 ; the ihdr record at statics+40]
             ; li s11,1 ; s6 = sp+696 ; ld s3,224(sp) ; ld s5,144(sp)                                          (uih_s16)
     +0x256c li s7,255 ; li s4,8 ; j +0x2944                                                                  (uih_x)
   The 11-15 pieces proved clang's [(l + 256 h) % d] by an exhaustive vm_compute over the 65536 byte pairs (P_infhdrO_opt.v
   modIH); here it is proved symbolically (lor_shl8, mulhu_div257 / mulhu_div129: the multiply-high constant is
   (2^64 + 256) / 257 resp. (2^64 + 2) / 129), so that no sentence takes over 2 s (RULING    ).
   RAW MACHINE LEVEL: no model, no invariant, no Section. Image-dependent (D17b/DU/AddrU, DUImg, Tr2/PSpFrame of w2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem Mem Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_IH_ENTRY : Z := (addr! (AddrU.f_target_run + 0x1388)).     (** = P_ARM_ENTRY 18 *)
Definition U_IH_RET_WI : Z := (addr! (AddrU.f_target_run + 0x1398)).    (** ra of the jal want_inf *)
Definition U_IH_RET_Z0 : Z := (addr! (AddrU.f_target_run + 0x13b4)).    (** ra of the header's jal dsl_zalloc *)
Definition U_IH_RET_U1 : Z := (addr! (AddrU.f_target_run + 0x13cc)).    (** ra of operand byte 0's jal dsl_u8 *)
Definition U_IH_RET_U2 : Z := (addr! (AddrU.f_target_run + 0x13d8)).
Definition U_IH_RET_U3 : Z := (addr! (AddrU.f_target_run + 0x1408)).
Definition U_IH_RET_U4 : Z := (addr! (AddrU.f_target_run + 0x1414)).
Definition U_IH_RET_U5 : Z := (addr! (AddrU.f_target_run + 0x1420)).
Definition U_IH_RET_U6 : Z := (addr! (AddrU.f_target_run + 0x142c)).    (** ra of operand byte 5's jal dsl_u8 *)
Definition U_IH_RET_Z1 : Z := (addr! (AddrU.f_target_run + 0x1444)).    (** ra of the extra buffer's jal dsl_zalloc *)
Definition U_IH_MOD1 : Z := (addr! (AddrU.f_target_run + 0x23fc)).      (** nm := u16 % 129 *)
Definition U_IH_RET_Z2 : Z := (addr! (AddrU.f_target_run + 0x2434)).    (** ra of the name buffer's jal dsl_zalloc *)
Definition U_IH_MOD2 : Z := (addr! (AddrU.f_target_run + 0x2440)).      (** cm := u16 % 129 *)
Definition U_IH_RET_Z3 : Z := (addr! (AddrU.f_target_run + 0x2470)).    (** ra of the comment buffer's jal dsl_zalloc *)
Definition U_IH_FILL : Z := (addr! (AddrU.f_target_run + 0x247c)).      (** the alignment guard, the header's fields *)
Definition U_IH_RET_GH : Z := (addr! (AddrU.f_target_run + 0x24d8)).    (** ra of the jal inflateGetHeader *)
Definition U_IH_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x2504)).  (** ra of the jal dsl_note *)
Definition U_IH_X : Z := (addr! (AddrU.f_target_run + 0x256c)).         (** li s7,255 ; li s4,8 ; j P_ACCT *)
Definition U_IH_FMT : Z := AddrU.a_target_run_72.   (** "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d\n" *)
Definition U_IH_C129V : Z := (2^64 + 2) / 129.     (** the rodata word a_target_run_71 (x / 129 = mulhu x C129) *)

Lemma U_IH_ENTRY_arm : U_IH_ENTRY = P_ARM_ENTRY 18.
Proof. vm_compute. reflexivity. Qed.

Lemma U_IH_C129V_eq : U_IH_C129V = 142998016075267842.
Proof. vm_compute. reflexivity. Qed.

Ltac brtU := let B := fresh "BR" in br_t B; clear B.
Ltac brfU := let B := fresh "BR" in br_f B; clear B.

(** the ihdr record of the statics: PDSL_STATICS + 40, 48 bytes (11-15 P_infhdrO_tl.v IH_REC, over AddrU) *)
Notation UIH_REC := (addr! (AddrU.d_dsl_alloc_armed + 40)) (only parsing).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** pure helpers                                                                                                   *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** clang's [(h << 8) | l] of two bytes (and of a quotient below 2^56 with a byte) is the sum *)
Lemma lor_shl8 : forall l h, 0 <= l < 256 -> 0 <= h < 2^56 -> Z.lor (Z.shiftl h 8 mod 18446744073709551616) l = l + 256 * h.
Proof.
  intros l h Hl Hh.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite (Z.mod_small (h * 256)) by lia.
  assert (LAND : Z.land (h * 256) l = 0).
  { assert (L : l = Z.land l (Z.ones 8)) by (rewrite Z.land_ones by lia; change (2 ^ 8) with 256; rewrite Z.mod_small; lia).
    rewrite L, (Z.land_comm l (Z.ones 8)), Z.land_assoc.
    replace (Z.land (h * 256) (Z.ones 8)) with 0; [apply Z.land_0_l|].
    rewrite Z.land_ones by lia. change (2 ^ 8) with 256. symmetry. apply Z_mod_mult. }
  rewrite <- (Z.lxor_lor _ _ LAND), <- (Z.add_nocarry_lxor _ _ LAND). lia.
Qed.

Lemma lor_byte_shl8 : forall l h, 0 <= l < 256 -> 0 <= h < 256 ->
  Z.lor (Z.shiftl h 8 mod 18446744073709551616) l mod 4294967296 = l + 256 * h.
Proof. intros l h Hl Hh. rewrite lor_shl8 by lia. apply Z.mod_small. lia. Qed.

(** mulhu by a_target_run_40's word (2^64 + 256) / 257 is the quotient by 257 on 16-bit values *)
Lemma mulhu_div257 : forall X, 0 <= X < 65536 -> Z.shiftr (X * 71777214294589696) 64 = X / 257.
Proof.
  intros X HX. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 64) with 18446744073709551616.
  pose proof (Z.div_mod X 257 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound X 257 ltac:(lia)) as MB.
  pose proof (Z.div_pos X 257 ltac:(lia) ltac:(lia)) as DP.
  set (q := X / 257) in *. set (r := X mod 257) in *.
  symmetry. apply (Z.div_unique _ _ q (X * 71777214294589696 - 18446744073709551616 * q)); [left|]; lia.
Qed.

(** mulhu by a_target_run_71's word (2^64 + 2) / 129 is the quotient by 129 on 16-bit values *)
Lemma mulhu_div129 : forall X, 0 <= X < 65536 -> Z.shiftr (X * 142998016075267842) 64 = X / 129.
Proof.
  intros X HX. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 64) with 18446744073709551616.
  pose proof (Z.div_mod X 129 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound X 129 ltac:(lia)) as MB.
  pose proof (Z.div_pos X 129 ltac:(lia) ltac:(lia)) as DP.
  set (q := X / 129) in *. set (r := X mod 129) in *.
  symmetry. apply (Z.div_unique _ _ q (X * 142998016075267842 - 18446744073709551616 * q)); [left|]; lia.
Qed.

(** the register value zstep leaves for [s1 := u16 % 257] (target_run+0x13d8 .. +0x13fc), rewritten to the mod *)
Ltac mod257U l h :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with (_ - Z.lor _ _) =>
      replace e with ((l + 256 * h) mod 257);
      [| rewrite (lor_byte_shl8 l h) by lia; rewrite (mulhu_div257 (l + 256 * h)) by lia;
         pose proof (Z.div_mod (l + 256 * h) 257 ltac:(lia)); pose proof (Z.mod_pos_bound (l + 256 * h) 257 ltac:(lia));
         pose proof (Z.div_pos (l + 256 * h) 257 ltac:(lia) ltac:(lia));
         set (q := (l + 256 * h) / 257) in *; set (r := (l + 256 * h) mod 257) in *;
         rewrite (Z.mod_small q 18446744073709551616) by lia; rewrite (lor_shl8 q q) by lia; lia ]
    end
  end.

(** the register value zstep leaves for [s6 / s8 := u16 % 129] (target_run+0x23fc .. +0x2420, +0x2440 .. +0x245c) *)
Ltac mod129U l h :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with (_ mod 18446744073709551616 - (Z.shiftl _ 7) mod 18446744073709551616) =>
      replace e with ((l + 256 * h) mod 129);
      [| rewrite (lor_byte_shl8 l h) by lia; rewrite (mulhu_div129 (l + 256 * h)) by lia;
         pose proof (Z.div_mod (l + 256 * h) 129 ltac:(lia)); pose proof (Z.mod_pos_bound (l + 256 * h) 129 ltac:(lia));
         pose proof (Z.div_pos (l + 256 * h) 129 ltac:(lia) ltac:(lia));
         set (q := (l + 256 * h) / 129) in *; set (r := (l + 256 * h) mod 129) in *;
         rewrite (Z.mod_small q 18446744073709551616) by lia; rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 7) with 128;
         rewrite (Z.mod_small (l + 256 * h - q) 18446744073709551616) by lia;
         rewrite (Z.mod_small (q * 128) 18446744073709551616) by lia; lia ]
    end
  end.

(** clang's [r ? e : 0] ([seqz ; add -1 ; and]) then [sext.w], as zstep leaves it (target_run+0x2484 .. +0x24b0), for a
    value below 2^31: the 11-15 selIH (P_infhdrO_tl.v:51) without the sext.w had no lemma; this is its r2 UBSan form *)
Lemma sel_sx32U : forall p e, 0 <= p < 2^64 -> 0 <= e < 2^31 ->
  bv_swrap 32 (Z.land ((Z.b2z (p <? 1) + -1) mod 18446744073709551616) e + 0) = (if p =? 0 then 0 else e).
Proof.
  intros p e Hp He. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  destruct (Z.eqb_spec p 0) as [->|NZ].
  - cbn. reflexivity.
  - replace (p <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
    change ((0 + -1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia.
    rewrite (Z.mod_small e (2 ^ 64)) by lia. rewrite Z.add_0_r. rewrite Z.mod_small by lia. lia.
Qed.

(** the 80-byte gz_header field by field (11-15 P_infhdrO_tl.v:33 hcellsIH; the layout of AddrU.o_gz_header__, the same as
    AddrP's): text, pad, time, xflags, os, extra, extra_len, extra_max, name, name_max, pad, comment, comm_max, hcrc, done, pad *)
Definition hcellsIH (pe emx pn nmx pc cmx : Z) : list cell :=
  [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 emx); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 nmx);
   CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   CB 4 (repeat (Z_to_bv 8 0) 4)].

(** 11-15 P_infhdrO_tl.v:41 hcells_zeroIH *)
Lemma hcells_zeroIH : forall m p, rw_cells psegs m p [CB 80 (repeat (Z_to_bv 8 0) 80)] -> rw_cells psegs m p (hcellsIH 0 0 0 0 0 0).
Proof.
  intros m p H. eapply rw_cells_recast; [exact H| | | reflexivity].
  - unfold hcellsIH. cbn. repeat split; reflexivity.
  - unfold hcellsIH. cbn [cells_bytes cbytes]. rewrite !le8_zero, !le4_zero. cbn [repeat app]. reflexivity.
Qed.

(** 11-15 Lib/CellBridge.v:76 le8_Z_to_bv (CellBridge is not built for r2;    ) *)
Lemma le8_Z_to_bv : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Z_to_le_bytes_mod 8 v 64). lia.
Qed.

(** 11-15 P_infhdrO_tl.v:99 rw_cells_C8_loIH *)
Lemma rw_cells_C8_loIH : forall m A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (Z.shiftr v 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite le8_Z_to_bv in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.

(** 11-15 P_infhdrO_tl.v:111 wb_of_add64IH *)
Lemma wb_of_add64IH : forall hnv, bv_unsigned (Z_to_bv 8 hnv) + -64 = DslZlib.WB_OF hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  lia.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the pieces                                                                                                     *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** +0x1388: hn := 0 at sp + 264 ; want_inf(V, &hn) *)
Lemma uih_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264))
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_want_inf) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold U_IH_ENTRY, U_IH_RET_WI in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_inf *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x1398: back from want_inf (a0 = the stream word): s10 := 2 ; NULL -> +0x256c ; else s7 := the stream,
    dsl_zalloc(V, 80) *)
Lemma uih_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_X) fc None m (seg_rom psegs))) ->
  (pv <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_Z0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 80)
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 pv) x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR KS KZ. unfold U_IH_RET_WI, U_IH_RET_Z0, U_IH_X in *.
  (* li s10,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. brfU. (* j +0x256c *) zstep. exact (KS eq_refl).
  - brtU.
    (* mv s7,a0 ; add a0,sp,504 ; li a1,80 ; jal dsl_zalloc *)
    zstep. zstep. zstep. zstep. exact (KZ PNZ).
Qed.

(** +0x13b4: back from the header's dsl_zalloc (a0 = the payload or 0): NULL -> +0x256c ; else s4 := it, the op index
    (s5) saved at sp + 144, dsl_u8(V) *)
Lemma uih_s2 : forall (Q : machine_state -> Prop) (SP h : Z) (w144 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= h < 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 144) [C8 w144] ->
  (h = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_X) fc None m (seg_rom psegs))) ->
  (h <> 0 -> forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 144) [C8 x21] -> munch [(SP + 144, SP + 152)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11
                      x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 h) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 h) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_Z0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HR MI W144 KS KU. unfold U_IH_RET_Z0, U_IH_RET_U1, U_IH_X in *.
  pose proof (munch_refl [(SP + 144, SP + 152)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec h 0) as [HZ|HNZ].
  - subst h. brfU. (* j +0x256c *) zstep. exact (KS eq_refl).
  - brtU.
    (* mv s4,a0 ; sd s5,144(sp) ; add a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep. zstep. zstep. eapply KU; [exact HNZ| eassumption| exact MU| exact WM| eassumption].
Qed.

(** +0x13cc: byte 0 into s0 ; dsl_u8(V) *)
Lemma uih_s3 : forall (Q : machine_state -> Prop) (SP : Z) (b : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 b x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 b x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_U1, U_IH_RET_U2 in *.
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x13d8: em := (b0 + 256 b1) % 257 into s1 ; dsl_u8(V) *)
Lemma uih_s4 : forall (Q : machine_state -> Prop) (SP b0 b1 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  (forall (y11 y12 : word),
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 b0) (Z_to_bv 64 ((b0 + 256 * b1) mod 257))
                      (Z_to_bv 64 (SP + 504)) y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 b0) x9 (Z_to_bv 64 b1) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI B0 B1 K. unfold U_IH_RET_U2, U_IH_RET_U3 in *.
  (* sll a0,a0,8 ; auipc a1 ; ld a1 = C257 ; or a0,a0,s0 ; sll a0,a0,32 ; srl a0,a0,32 ; mulhu a1,a0,a1 ; sll a2,a1,8 ;
     or a1,a2,a1 ; sub s1,a0,a1 ; add a0,sp,504 ; jal dsl_u8 *)
  do 12 zstep.
  mod257U b0 b1.
  apply K.
Qed.

(** +0x1408 / +0x1414 / +0x1420: bytes 2, 3, 4 into s2, s6, s3 ; dsl_u8(V) *)
Lemma uih_s5 : forall (Q : machine_state -> Prop) (SP : Z) (b : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U4) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   b x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 b x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_U3, U_IH_RET_U4 in *.
  (* mv s2,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

Lemma uih_s6 : forall (Q : machine_state -> Prop) (SP : Z) (b : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U5) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 b x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 b x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U4) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_U4, U_IH_RET_U5 in *.
  (* mv s6,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

Lemma uih_s7 : forall (Q : machine_state -> Prop) (SP : Z) (b : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U6) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 b x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 b x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U5) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_U5, U_IH_RET_U6 in *.
  (* mv s3,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x142c: byte 5 into s8 ; em = 0 -> s0 := 0, on to +0x23fc ; else dsl_zalloc(V, em) *)
Lemma uih_s8 : forall (Q : machine_state -> Prop) (SP em : Z) (b : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= em < 2^64 ->
  (em = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 em) b x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 b x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_MOD1) fc None m (seg_rom psegs))) ->
  (em <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_Z1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 em) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 b x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) b x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_U6) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB EMR KN KZ. unfold U_IH_RET_U6, U_IH_RET_Z1, U_IH_MOD1 in *.
  (* mv s8,a0 ; bnez s1 *)
  zstep. zstep.
  destruct (Z.eq_dec em 0) as [E0|EN0].
  - subst em. brfU.
    (* j +0x23f8 ; li s0,0 *)
    zstep. zstep. exact (KN eq_refl).
  - brtU.
    (* add a0,sp,504 ; mv a1,s1 ; jal dsl_zalloc *)
    zstep. zstep. zstep. exact (KZ EN0).
Qed.

(** +0x1444: back from the extra buffer's dsl_zalloc: s0 := the payload or 0 ; j +0x23fc *)
Lemma uih_s9 : forall (Q : machine_state -> Prop) (SP : Z) (pe : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 pe x9 pe x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_MOD1) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pe x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_Z1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_Z1, U_IH_MOD1 in *.
  (* mv s0,a0 ; j +0x23fc *)
  zstep. zstep. exact K.
Qed.

(** +0x23fc: nm := (b2 + 256 b3) % 129 into s6 (C129 into s5) ; nm = 0 -> s2 := 0, on to +0x2440 ; else dsl_zalloc(V, nm) *)
Lemma uih_s10 : forall (Q : machine_state -> Prop) (SP b2 b3 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  (forall (y10 y11 y12 : word), (b2 + 256 * b3) mod 129 = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 0) x19 x20 (Z_to_bv 64 U_IH_C129V) (Z_to_bv 64 0) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_MOD2) fc None m (seg_rom psegs))) ->
  (forall (y12 : word), (b2 + 256 * b3) mod 129 <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_Z2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 ((b2 + 256 * b3) mod 129)) y12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 b2) x19 x20 (Z_to_bv 64 U_IH_C129V) (Z_to_bv 64 ((b2 + 256 * b3) mod 129)) x23 x24 x25 x26 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b2) x19 x20 x21 (Z_to_bv 64 b3) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_MOD1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI B2 B3 KN KZ. unfold U_IH_MOD1, U_IH_MOD2, U_IH_RET_Z2 in *.
  (* sll s6,s6,8 ; auipc a0 ; ld s5 = C129 ; or a0,s6,s2 ; sll a0,a0,32 ; srl a0,a0,32 ; mulhu a1,a0,s5 ; sll a2,a1,7 ;
     sub a0,a0,a1 ; sub s6,a0,a2 *)
  do 10 zstep.
  mod129U b2 b3.
  pose proof (Z.mod_pos_bound (b2 + 256 * b3) 129 ltac:(lia)) as NMR.
  remember ((b2 + 256 * b3) mod 129) as nm eqn:ENM.
  (* beqz s6 *)
  zstep.
  destruct (Z.eq_dec nm 0) as [E0|EN0].
  - rewrite E0 in *. brtU.
    (* +0x243c: li s2,0 *)
    zstep. rewrite <- U_IH_C129V_eq. apply KN. exact eq_refl.
  - brfU.
    (* add a0,sp,504 ; mv a1,s6 ; jal dsl_zalloc *)
    zstep. zstep. zstep. rewrite <- U_IH_C129V_eq. apply KZ. exact EN0.
Qed.

(** +0x2434: back from the name buffer's dsl_zalloc: s2 := the payload or 0 ; j +0x2440 *)
Lemma uih_s11 : forall (Q : machine_state -> Prop) (SP : Z) (pn : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pn x11 x12 x13 x14 x15 x16 x17
                   pn x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_MOD2) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pn x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_Z2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_Z2, U_IH_MOD2 in *.
  (* mv s2,a0 ; j +0x2440 *)
  zstep. zstep. exact K.
Qed.

(** +0x2440: cm := (b4 + 256 b5) % 129 into s8 (C129 in s5) ; cm = 0 -> s3 := 0, on to +0x247c ; else dsl_zalloc(V, cm) *)
Lemma uih_s12 : forall (Q : machine_state -> Prop) (SP b4 b5 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= b4 < 256 -> 0 <= b5 < 256 ->
  (forall (y10 y11 y12 : word), (b4 + 256 * b5) mod 129 = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 0) x20 (Z_to_bv 64 U_IH_C129V) x22 x23 (Z_to_bv 64 0) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_FILL) fc None m (seg_rom psegs))) ->
  (forall (y12 : word), (b4 + 256 * b5) mod 129 <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_Z3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 ((b4 + 256 * b5) mod 129)) y12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 b4) x20 (Z_to_bv 64 U_IH_C129V) x22 x23 (Z_to_bv 64 ((b4 + 256 * b5) mod 129)) x25 x26 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 b4) x20 (Z_to_bv 64 U_IH_C129V) x22 x23 (Z_to_bv 64 b5) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_MOD2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB B4 B5 KN KZ. unfold U_IH_MOD2, U_IH_FILL, U_IH_RET_Z3 in *. rewrite U_IH_C129V_eq in *.
  (* sll s8,s8,8 ; or a0,s8,s3 ; sll a0,a0,32 ; srl a0,a0,32 ; mulhu a1,a0,s5 ; sll a2,a1,7 ; sub a0,a0,a1 ; sub s8,a0,a2 *)
  do 8 zstep.
  mod129U b4 b5.
  pose proof (Z.mod_pos_bound (b4 + 256 * b5) 129 ltac:(lia)) as CMR.
  remember ((b4 + 256 * b5) mod 129) as cm eqn:ECM.
  (* beqz s8 *)
  zstep.
  destruct (Z.eq_dec cm 0) as [E0|EN0].
  - rewrite E0 in *. brtU.
    (* +0x2478: li s3,0 *)
    zstep. apply KN. reflexivity.
  - brfU.
    (* add a0,sp,504 ; mv a1,s8 ; jal dsl_zalloc *)
    zstep. zstep. zstep. apply KZ. exact EN0.
Qed.

(** +0x2470: back from the comment buffer's dsl_zalloc: s3 := the payload or 0 ; j +0x247c *)
Lemma uih_s13 : forall (Q : machine_state -> Prop) (SP : Z) (pc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pc x11 x12 x13 x14 x15 x16 x17
                   x18 pc x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_FILL) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_Z3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IH_RET_Z3, U_IH_FILL in *.
  (* mv s3,a0 ; j +0x247c *)
  zstep. zstep. exact K.
Qed.

(** +0x247c: the UBSan alignment guard on the header (andi s4,7 ; bnez -> the trap at target_run+0x2c80, not taken) ; the
    maxima, the mod where the buffer is live, else 0 ; the six header stores ; inflateGetHeader(s7, s4) *)
Lemma uih_s14 : forall (Q : machine_state -> Prop) (SP H pv pe pn pc em nm cm : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < H -> H mod 8 = 0 -> H + 80 <= 2^64 -> 0 <= pv < 2^64 ->
  0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 -> 0 <= em < 257 -> 0 <= nm < 129 -> 0 <= cm < 129 ->
  mem_inv psegs m -> rw_cells psegs m H [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
  (forall (m' : word -> option byte) (emx nmx cmx : Z),
     emx = (if pe =? 0 then 0 else em) -> nmx = (if pn =? 0 then 0 else nm) -> cmx = (if pc =? 0 then 0 else cm) ->
     rw_cells psegs m' H (hcellsIH pe emx pn nmx pc cmx) ->
     munch [(H, H + 80)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_GH) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pe) (Z_to_bv 64 emx)
                      (Z_to_bv 64 pv) (Z_to_bv 64 H) x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 H) x21 (Z_to_bv 64 nmx) (Z_to_bv 64 pv) (Z_to_bv 64 cmx) x25
                      x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_inflateGetHeader) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pe) (Z_to_bv 64 em) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 H) x21 (Z_to_bv 64 nm) (Z_to_bv 64 pv) (Z_to_bv 64 cm) x25
                   x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_FILL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB H0 H8 HB PVR PER PNR PCR EMR NMR CMR MI HZ K.
  unfold U_IH_FILL, U_IH_RET_GH in *.
  pose proof (hcells_zeroIH _ _ HZ) as HC. clear HZ. unfold hcellsIH in HC.
  pose proof (munch_refl [(H, H + 80)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* and a0,s4,7 ; bnez a0 -> trap *)
  zstep. rewrite (land7_mod8 H) by lia. zstep. brfU.
  (* seqz a0,s0 ; add a0,a0,-1 ; and a0,a0,s1 ; seqz a1,s2 ; add a1,a1,-1 ; and s6,a1,s6 ; seqz a1,s3 ; add a1,a1,-1 ;
     and s8,a1,s8 ; sext.w s1,a0 ; sext.w s6,s6 ; sext.w s8,s8 *)
  do 12 zstep.
  rewrite (sel_sx32U pe em), (sel_sx32U pn nm), (sel_sx32U pc cm) by lia.
  (* sd s0,24(s4) ; sw s1,36(s4) ; sd s2,40(s4) ; sw s6,48(s4) ; sd s3,56(s4) ; sw s8,64(s4) *)
  do 6 zstep.
  (* mv a0,s7 ; mv a1,s4 ; jal inflateGetHeader *)
  do 3 zstep.
  eapply K; [exact eq_refl| exact eq_refl| exact eq_refl| | exact MU| exact WM| eassumption].
  unfold hcellsIH. eassumption.
Qed.

(** +0x24d8: back from inflateGetHeader (a0 = rc): s7 := rc ; the header line's arguments (a2 = WB_OF hn from the byte at
    sp + 264, a3 = emax, a4 = nmax, a5 = cmax, a6 = rc ; a1 = the format a_target_run_72) ; jal dsl_note *)
Lemma uih_s15 : forall (Q : machine_state -> Prop) (SP hnv emx nmx cmx : Z) (rc : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= emx < 2^64 -> 0 <= nmx < 2^64 -> 0 <= cmx < 2^64 ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 emx)
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U_IH_FMT) (Z_to_bv 64 (DslZlib.WB_OF hnv)) (Z_to_bv 64 emx)
                   (Z_to_bv 64 nmx) (Z_to_bv 64 cmx) rc x17
                   x18 x19 x20 x21 (Z_to_bv 64 nmx) rc (Z_to_bv 64 cmx) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 emx) rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 (Z_to_bv 64 nmx) x23 (Z_to_bv 64 cmx) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_GH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB EXR NXR CXR HN K.
  unfold U_IH_RET_GH, U_IH_RET_NOTE, U_IH_FMT in *.
  (* mv s7,a0 *)
  zstep.
  (* lbu a0,264(sp) *)
  pose proof (rw_cells_C8_loIH _ _ _ HN) as HN1. zstep. clear HN1.
  (* add a2,a0,-64 ; auipc a0 ; add a1 = the format ; add a0,sp,504 ; mv a3,s1 ; mv a4,s6 ; mv a5,s8 ; mv a6,s7 ;
     jal dsl_note *)
  do 9 zstep.
  rewrite wb_of_add64IH.
  exact K.
Qed.

(** +0x2504: back from the header line: rc = 0: s10 := 0 and the ihdr record (the header, the three buffers, their maxima,
    0) at statics + 40, s8 := the statics ; rc <> 0: s10 := 1, s8 := the statics. Then s11 := 1, s6 := sp + 696,
    s3 := the FNV basis (band B @224), s5 := the op index saved at sp + 144 ; on to +0x256c *)
Lemma uih_s16 : forall (Q : machine_state -> Prop) (SP H pe pn pc emx nmx cmx : Z) (k : pconst) (af rp : Z)
    (rc w144 w40 w48 w56 w64 w72 w76 w80 w84 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= H < 2^64 -> 0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
  0 <= emx < 2^64 -> 0 <= nmx < 2^64 -> 0 <= cmx < 2^64 ->
  mem_inv psegs m -> PCONSTS m SP k af rp -> rw_cells psegs m (SP + 144) [C8 w144] ->
  rw_cells psegs m UIH_REC [C8 w40; C8 w48; C8 w56; C8 w64; C4 w72; C4 w76; C4 w80; C4 w84] ->
  (* exit E: rc <> 0: s10 = 1, no record *)
  (bv_unsigned rc <> 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pe) (Z_to_bv 64 emx) x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pn) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 H) w144 (Z_to_bv 64 (SP + P_VH_OFF)) rc
                      (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 1) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_X) fc None m (seg_rom psegs))) ->
  (* exit O: rc = 0: the ihdr record, s10 = 0 *)
  (forall (m' : word -> option byte), bv_unsigned rc = 0 ->
     rw_cells psegs m' UIH_REC [C8 (Z_to_bv 64 H); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pc);
                                C4 (Z_to_bv 64 emx); C4 (Z_to_bv 64 nmx); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0)] ->
     munch [(UIH_REC, UIH_REC + 48)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pe) (Z_to_bv 64 emx) (Z_to_bv 64 PDSL_STATICS) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pn) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 H) w144 (Z_to_bv 64 (SP + P_VH_OFF)) rc
                      (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 0) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_X) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pe) (Z_to_bv 64 emx) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 H) x21 (Z_to_bv 64 nmx) rc (Z_to_bv 64 cmx) x25
                   x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HR PER PNR PCR EXR NXR CXR MI ST S144 IH KE KO.
  unfold PCONSTS, const_cells, const_cellsB, const_cellsC, P_BAND_OFF, P_BANDB_OFF, P_BANDC_OFF in ST.
  destruct ST as (STC & STA & STB).
  unfold U_IH_RET_NOTE, U_IH_X, P_VH_OFF, PDSL_STATICS in *.
  pose proof (munch_refl [(UIH_REC, UIH_REC + 48)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* beqz s7 *)
  zstep.
  destruct (Z.eq_dec (bv_unsigned rc) 0) as [R0|RN].
  2: { brfU.
       (* li s10,1 ; ld s8,136(sp) ; j +0x255c ; li s11,1 ; add s6,sp,696 ; ld s3,224(sp) ; ld s5,144(sp) *)
       do 7 zstep.
       apply KE. exact RN. }
  brtU.
  (* li s10,0 ; ld a0,136(sp) ; sd s4,40(a0) ; sd s0,48(a0) ; sd s2,56(a0) ; sd s3,64(a0) ; sw s1,72(a0) ; sw s6,76(a0) ;
     sw s8,80(a0) ; mv s8,a0 ; sw zero,84(a0) ; li s11,1 ; add s6,sp,696 ; ld s3,224(sp) ; ld s5,144(sp) *)
  do 15 zstep.
  eapply KO; [exact R0| eassumption| exact MU| exact WM| eassumption].
Qed.

(** +0x256c: s7 := 255 ; s4 := 8 ; j P_ACCT (the shared accounting tail at target_run+0x2944) *)
Lemma uih_x : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 8) x21 x22 (Z_to_bv 64 255) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_X) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U_IH_X, P_ACCT in *.
  (* li s7,255 ; li s4,8 ; j +0x2944 *)
  zstep. zstep. zstep. exact K.
Qed.

(* ======================================================================================================= *)
(** ** PART 2: the arm, under the proof's import list (src/U_A18_proof.v, the walk module import dropped)   *)
(* ======================================================================================================= *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Bytes Mem Frame MState Exec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ByteFacts ArmKitP ZArmsD BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model.   (* udecZ_length / sdecZ_length, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2 dsl_zalloc_spec_r2 zalloc_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2 igethdr_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require IgethdrCloseO.   (*         , the rc = 0 close; used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A18.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small pure lemmas restated (RULING    ; each names its 11-15 source) *)
(* ===================================================================== *)

(** 11-15 D17b/DP/Sp/P_arm_lib.v l.76 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** 11-15 D17b/DP/Sp/PA_lib.v l.49 implMD_run_bind *)
Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
    (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  (forall st0, f d st0 = mret (g d) st0) ->
  implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
Proof.
  intros A B f g k d st Q ms RUN H.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
  - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
Qed.

(** 11-15 D17b/DP/Sp/P_icopyO.v l.103 (zgrant_mf0O), over du/dsl_zalloc_spec_r2's zgrant *)
Lemma zgrant_mf0O : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(** 11-15 D17b/DU/Sp/A_sites.v l.72 zgrant_dinv, over du/dsl_zalloc_spec_r2's zgrant; the vm_wf half is the zalloc site's own
    post (zallocA_post's vm_wf d'), so it is a premise here instead of zgrow_wf *)
Lemma zgrant_dinvU : forall (d : DS) p t, dinv d -> vm_wf (zgrant d p t) -> 16 <= t <= 16 + 65536 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] W' T.
  constructor; unfold zgrant in *; dvcbn; try assumption.
  all: first [ (rewrite L; change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)); cbn [snd]; lia)
             | (constructor; [cbn; lia| exact A]) ].
Qed.

(** machine steps after a model step's post (Lib/ITree.v impl_mono with an evt continuation; Spec/Monad.v implM_mono) *)
Lemma implM_post_evtU : forall {A} (c : Monad.M PState A) s (Q Q' : A -> PState -> machine_state -> Prop) ms,
  implM psegs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt psegs (Q' a s') ms') -> implM psegs c s Q' ms.
Proof.
  intros A c s Q Q' ms H HQ. unfold implM in *. remember (c s) as t eqn:Et. clear Et. revert ms H.
  induction t as [r|n k IH]; intros ms H; cbn in *.
  - destruct r as [|[a s']]; cbn in *; [apply evt_done; exact I|]. eapply evt_cut; [exact H|]. intros ms' X. exact (HQ a s' ms' X).
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH. apply Hk.
Qed.

(** a written word cell is some 8 junk bytes (for pscratch) *)
Lemma c8_cb8U : forall m A (w : word), rw_cells psegs m A [C8 w] -> exists bs, rw_cells psegs m A [CB 8 bs].
Proof.
  intros m A w H. exists (le8 w). eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn; repeat split; try reflexivity; try tauto.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
Qed.

(** the arm's window at / above SPF: V, the hn word @264, the op-index save word @144 *)
Definition W18 (F : actxP) (a : Z) : Prop := hnWinO F (ac_sp F + P_WIHN_OFF) a \/ (ac_sp F + 144 <= a < ac_sp F + 152).

Lemma W18_arm : forall F a, W18 F a -> winArmP F a.
Proof. intros F a H. unfold W18, hnWinO, winVP, winArmP, P_V_OFF, P_WIHN_OFF, P_S_OFF, P_SAVES_OFF, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *. lia. Qed.

(** a cell list's byte size, computed once (cbn over a large CB size walks its unary nat: 23 s for 16384) *)
Ltac szU := match goal with |- context [Z.of_nat (cells_size ?cs)] =>
              let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end.

Section HnU.
  Context {rc : runConstT}.

  (** 11-15 D17b/DP/Sp/PA_hnO.v l.42 *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
  Qed.

  (** 11-15 D17b/DP/Sp/PA_hnO.v l.50 *)
  Lemma presP_storeO : forall F st (L : list block) m m' (W : Z -> Prop) l h,
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> ac_sp F <= l ->
    munch [(l, h)] m m' -> wmono psegs m m' -> (forall a, l <= a < h -> W a) ->
    presP F W m m'.
  Proof.
    intros F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
    unfold pclient, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - exact (H2 (HW a Hin)).
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
    - lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_infhdrO.v l.399 presP_storesIH: stores to stack ranges at/above SPF, each inside the window W *)
  Lemma presP_storesIH : forall F st (L : list block) m m' (W : Z -> Prop) (Ws : list (Z * Z)),
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F ->
    Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ (forall a, fst iv <= a < snd iv -> W a)) Ws ->
    munch Ws m m' -> wmono psegs m m' -> presP F W m m'.
  Proof.
    intros F st L m m' W Ws HP AOK FW MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
    split; [| intros X; apply WM; exact X].
    assert (OUT : forall l h, ac_sp F <= l -> (forall x, l <= x < h -> W x) -> ~ (l <= a < h)).
    { intros l h Hl HW Hin. unfold pclient, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
      - exact (H2 (HW a Hin)).
      - destruct HC as (b & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
      - lia. }
    apply MU. rewrite wa_unsigned by lia.
    clear MU WM. induction FW as [|[l h] Ws' [F1 F2] FW' IH]; cbn; [exact I|]. split; [apply OUT; assumption| exact IH].
  Qed.

  (** the model's table steps of the tail, each one pure (11-15 D17b/DP/Sp/P_infhdrO.v l.87-115, same names) *)
  Lemma implMD_hd_newIH : forall {B} (h : gz_header) (k : Z -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (k (zt_next_hid (d_t d)) (sd_t d (snd (zt_new_head (d_t d) h)))) st Q ms ->
    implM psegs (bindD (ZArmsGen.hd_new h) k d) st Q ms.
  Proof.
    intros B h k d st Q ms H. unfold ZArmsGen.hd_new.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (zt_next_hid (d_t d), sd_t d (snd (zt_new_head (d_t d) h))) /\ s' = st /\ ms' = ms).
    - unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold zt_new_head. cbn beta iota zeta.
      unfold DslPrimD.tput. apply implMD_modify_bind. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity].
    - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
  Qed.
  Lemma implMD_ib_putIH : forall {B} (id : Z) (b : ibufs) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (k tt (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b)))) st Q ms ->
    implM psegs (bindD (ZArmsGen.ib_put id b) k d) st Q ms.
  Proof.
    intros B id b k d st Q ms H. unfold ZArmsGen.ib_put.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b))) /\ s' = st /\ ms' = ms).
    - unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
  Qed.
  Lemma implMD_hd_putIH : forall {B} (id : Z) (h : gz_header) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (k tt (sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h)))) st Q ms ->
    implM psegs (bindD (ZArmsGen.hd_put id h) k d) st Q ms.
  Proof.
    intros B id h k d st Q ms H. unfold ZArmsGen.hd_put.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h))) /\ s' = st /\ ms' = ms).
    - unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
  Qed.

  (** the arena chain reads only each block's 16-byte header *)
  Lemma arena_chain_hdrsU : forall m m' (ar : list (bptr * Z)) head (LA : list block), arena_chain psegs m head ar LA ->
    (forall b cs, In b LA -> 16 <= blk_size b -> cells_size cs = 16%nat -> rw_cells psegs m (blk_addr b) cs -> rw_cells psegs m' (blk_addr b) cs) ->
    arena_chain psegs m' head ar LA.
  Proof.
    intros m m' ar. induction ar as [|[bb t] ar IH]; intros head LA H K; destruct LA as [|[[b' A0] sz] LA']; cbn in *; try contradiction; [exact H|].
    destruct H as (E1 & E2 & E3 & E4 & E5 & next & C & R).
    split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact E5|].
    exists next. split; [exact (K (b', A0, sz) [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)] (or_introl eq_refl) ltac:(cbn [blk_size snd]; lia) eq_refl C)|].
    apply IH; [exact R|]. intros b cs Hb. apply K. right. exact Hb.
  Qed.

  (** two blocks of one heap are the same block or lie apart (RHEAP's duplicate-free ids and disjoint ranges) *)
  Lemma blk_apartU : forall st L m hb b, RHEAP st L m -> In hb L -> In b L ->
    b = hb \/ blk_addr b + blk_size b <= blk_addr hb \/ blk_addr hb + blk_size hb <= blk_addr b.
  Proof.
    intros st L m hb b HP Hh Hb. destruct (bptr_eq_dec (blk_id b) (blk_id hb)) as [E|NE].
    - left. exact (nodup_map_inj blk_id L b hb (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) Hb Hh E).
    - right. exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb Hh NE).
  Qed.

  (** a relation the closes turn into librep: the opened invariant rides the inclusion *)
  Lemma minvc_weakenU : forall (P Q : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop) F d st m c,
    (forall m d ps LA LBL, P m d ps LA LBL -> Q m d ps LA LBL) -> MemInvPc P hp F d st m c -> MemInvPc Q hp F d st m c.
  Proof.
    intros P Q hp F d st m c PQ (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & REST).
    exists LA, LBL, errv. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND|]. split; [exact CH|].
    split; [exact SCR|]. split; [exact HP|]. split; [exact (PQ _ _ _ _ _ LR)| exact REST].
  Qed.

  (** stores into the payload of one of the arm's arena blocks keep every client address (pclient: the caller's blocks, the
      stack at/above SPF, the globals) *)
  Lemma presP_heapU : forall F st LA LBL m m' (W : Z -> Prop) hb l h,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> In hb LA -> blk_addr hb <= l -> h <= blk_addr hb + blk_size hb ->
    munch [(l, h)] m m' -> wmono psegs m m' -> presP F W m m'.
  Proof.
    intros F st LA LBL m m' W hb l h HP AOK Hh HL HH MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in ALO.
    assert (HhL : In hb (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hh).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HhL) as (R1 & R2 & R3 & R4 & R5).
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I]. intros Hin.
    unfold pclient in HC. destruct HC as [[H1 _]|[(b & Hb & Hr)|[H3 _]]].
    - lia.
    - assert (NE : blk_id b <> blk_id hb).
      { apply (nodup_map_split blk_id (ac_lb F) (LA ++ LBL) b hb (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) Hb).
        apply in_or_app; left; exact Hh. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb) HhL NE) as DJ. lia.
    - unfold PRELRO_LO, GLOBALS_TOP in H3. lia.
  Qed.

  (** a block of a duplicate-free list is none of the blocks after it *)
  Lemma nd_neU : forall (L l r : list block) x y, List.NoDup (map blk_id L) -> L = l ++ x :: r -> In y r -> x <> y.
  Proof.
    intros L l r x y ND EL Hy E. subst y L. rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [map] in ND.
    apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. apply in_map. exact Hy.
  Qed.

  (** THE ARM'S STORES INTO ITS OWN HEAP BLOCK: everything of the opened invariant but the library relation rides a write
      into the payload of an arena block [hb] (not one of the scratch blocks) *)
  Lemma heap_frameU : forall F (d : DS) st m m' (c : vmc) LA LBL errv hb l h,
    pactx_ok F -> In hb LA -> blk_size hb < 8208 -> blk_addr hb + 16 <= l -> l <= h -> h <= blk_addr hb + blk_size hb ->
    munch [(l, h)] m m' -> wmono psegs m m' ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    stk psegs m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c /\ PCONSTS_any F m'
    /\ arena_chain psegs m' (mv_arena c) (d_arena d) LA /\ scratch_ok m' d LA /\ RHEAP st (ac_lb F ++ LA ++ LBL) m'
    /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ stdout_file m' (ps_so st)
    /\ bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ rw_cells psegs m' RERRNO [C4 errv] /\ stdout_ptr_cells m' /\ prelro_cells0 m'
    /\ stk psegs m' (ac_lo F) (ac_sp F) /\ rauxv_ok m' (ac_ab F).
  Proof.
    intros F d st m m' c LA LBL errv hb l h AOK Hh HSZ HL LH HH MU WM V BAND CH SCR HP ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR ST AUX.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (HhL : In hb (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hh).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HhL) as (R1 & R2 & R3 & R4 & R5).
    (* image cells, stack cells, other blocks, block headers: apart from [l, h) *)
    assert (IMG : forall a k, AddrU.img_lo <= a -> a + k <= AddrU.img_hi -> disjoint_from [(l, h)] a k).
    { intros a k X Y. cbn [disjoint_from]. split; [| exact I]. lia. }
    assert (STK : forall a k, ac_lo F <= a -> disjoint_from [(l, h)] a k).
    { intros a k X. cbn [disjoint_from]. split; [| exact I]. lia. }
    assert (BLK : forall b a k, In b (ac_lb F ++ LA ++ LBL) -> b <> hb -> blk_addr b <= a -> a + k <= blk_addr b + blk_size b ->
                  disjoint_from [(l, h)] a k).
    { intros b a k Hb NE X Y. cbn [disjoint_from]. split; [| exact I].
      destruct (blk_apartU _ _ _ _ _ HP HhL Hb) as [E|DJ]; [contradiction| lia]. }
    assert (HDR : forall b, In b (ac_lb F ++ LA ++ LBL) -> 16 <= blk_size b -> disjoint_from [(l, h)] (blk_addr b) 16).
    { intros b Hb S. cbn [disjoint_from]. split; [| exact I].
      destruct (blk_apartU _ _ _ _ _ HP HhL Hb) as [E|DJ]; [subst b; lia| lia]. }
    assert (NEB : ac_buf F <> hb).
    { intros E. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
      apply (nodup_map_split blk_id (ac_lb F) (LA ++ LBL) (ac_buf F) hb ND INB); [apply in_or_app; left; exact Hh| rewrite E; reflexivity]. }
    assert (LP : 0 <= zlength (d_prog d)) by (unfold zlength; lia).
    assert (LC : 0 <= zlength (d_cfg d)) by (unfold zlength; lia).
    split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM| apply STK; unfold P_V_OFF; lia]. }
    split. { eapply pconsts_transport; [exact BAND| exact MU| exact WM| apply STK; unfold P_BANDC_OFF; lia| apply STK; unfold P_BAND_OFF; lia
                                       | apply STK; unfold P_BANDB_OFF; lia]. }
    split. { eapply arena_chain_hdrsU; [exact CH|]. intros b cs Hb S Hc C. eapply rw_cells_transport; [exact C| exact MU| exact WM|].
             rewrite Hc. change (Z.of_nat 16) with 16. apply HDR; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact S]. }
    split.
    { destruct SCR as (S1 & S2 & S3 & S4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SS & J1 & J2 & J3).
      split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (INS : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b (ac_lb F ++ LA ++ LBL)).
      { intros b Hb. apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app. right. exact Hb. }
      split. { eapply rw_cells_transport; [exact SS| exact MU| exact WM|]. szU. apply IMG; unfold PDSL_STATICS; cbn; lia. }
      split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|]. szU.
               apply (BLK (p1, A1, 8208)); [apply INS; right; right; right; left; reflexivity| intros E; rewrite <- E in HSZ; cbn [blk_size snd] in HSZ; lia
                                           | cbn [blk_addr fst snd]; lia| cbn [blk_addr blk_size fst snd]; lia]. }
      split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|]. szU.
               apply (BLK (p2, A2, 16400)); [apply INS; right; right; left; reflexivity| intros E; rewrite <- E in HSZ; cbn [blk_size snd] in HSZ; lia
                                            | cbn [blk_addr fst snd]; lia| cbn [blk_addr blk_size fst snd]; lia]. }
      eapply rw_cells_transport; [exact J3| exact MU| exact WM|]. szU.
      apply (BLK (p3, A3, 32784)); [apply INS; right; left; reflexivity| intros E; rewrite <- E in HSZ; cbn [blk_size snd] in HSZ; lia
                                   | cbn [blk_addr fst snd]; lia| cbn [blk_addr blk_size fst snd]; lia]. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             constructor; [| constructor]. right; right. exists hb. split; [exact HhL| cbn [fst snd]; lia]. }
    split.
    { destruct ALLOCINJ as (E1 & E2 & E3 & rest & LR & E4). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact E1| exact MU| exact WM| szU; apply IMG; cbn; lia].
      - eapply rw_cells_transport; [exact E2| exact MU| exact WM| szU; apply IMG; cbn; lia].
      - eapply rw_cells_transport; [exact E3| exact MU| exact WM| szU; apply IMG; cbn; lia].
      - exists rest. split; [exact LR|].
        match type of E4 with rw_cells _ _ _ ?cs => assert (SZ4 : Z.of_nat (cells_size cs) = 4096) by reflexivity end.
        eapply rw_cells_transport; [exact E4| exact MU| exact WM| rewrite SZ4; apply IMG; lia]. }
    split.
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_transport; [exact F1| exact MU| exact WM| szU; apply IMG; cbn; lia].
      - eapply rw_cells_transport; [exact F3| exact MU| exact WM| szU; apply IMG; cbn; lia]. }
    split.
    { eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite to_bytes_length.
      apply (BLK (ac_buf F)); [apply in_or_app; left; exact INB| exact NEB| lia| unfold zlength in IB3; lia]. }
    split.
    { eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite to_bytes_length.
      apply (BLK (ac_buf F)); [apply in_or_app; left; exact INB| exact NEB| lia| unfold zlength in IB2, IB3, LP; lia]. }
    split. { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| szU; apply IMG; cbn; lia]. }
    split.
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2]. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| szU; apply IMG; cbn; lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| szU; apply IMG; cbn; lia]. }
    split.
    { intros a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha). apply MU. unfold wz. rewrite unsigned_lit by lia.
      cbn [outside]. split; [| exact I]. lia. }
    split. { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| apply STK; lia]. }
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [| constructor]. cbn [fst snd]. unfold RAUXV_CELL. lia.
  Qed.

  (** cells ride a memory that agrees with the old one on their bytes (wview reads the byte first) *)
  Lemma rw_cells_eqonU : forall m m' A cs, rw_cells psegs m A cs ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) -> rw_cells psegs m' A cs.
  Proof.
    intros m m' A cs [[Hwf HB] HW0] EQ. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf. rewrite (EQ (A + Z.of_nat i)) by lia. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      specialize (W2 i Hi). unfold wview in *. rewrite (EQ (A + i)) by lia. exact W2.
  Qed.

  (** 11-15 D17b/DP/Sp/PA_hnO.v l.67 *)
  Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
  Qed.

  (** 11-15 D17b/DP/Sp/P_icopyO.v l.216 band_presO (the r2 UBSan band in three pieces) *)
  Lemma band_presO : forall F (W : Z -> Prop) m m', PCONSTS_any F m -> presP F W m m' -> pactx_ok F ->
    (forall a, ac_sp F + P_BANDC_OFF <= a < ac_sp F + P_S_OFF -> ~ W a) -> PCONSTS_any F m'.
  Proof.
    intros F W m m' (af & rp & PCC & PCA & PCB) PR AOK NW. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    exists af, rp. unfold PCONSTS in *. unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF in *.
    split; [| split].
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCC| exact PR| lia| cbn; lia|]. intros a Ha. apply NW. cbn in Ha. lia.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCA| exact PR| lia| cbn; lia|]. intros a Ha. apply NW. cbn in Ha. lia.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCB| exact PR| lia| rewrite const_cellsB_size; cbn; lia|].
      intros a Ha. apply NW. rewrite const_cellsB_size in Ha. cbn in Ha. lia.
  Qed.
End HnU.

(* ===================================================================== *)
(** ** the header's grants and fields at the header site                  *)
(* ===================================================================== *)
(** one conditional grant step of the arm's arena list (the join's outcome, ihJ below) seen as a growth of the list [pre] of
    the arm's grants in front of the pre-grant list *)
Definition gstepU (n : Z) (ok : bool) (pre pre' : list block) (p : Z) (b : block) : Prop :=
  (ok = false /\ pre' = pre /\ p = 0) \/ (ok = true /\ pre' = b :: pre /\ p = blk_addr b + 16 /\ blk_size b = 16 + n /\ n <> 0).

Lemma gstep_ofU {rc : runConstT} : forall (d6 dE d2 : DS) (c6 cE c2 : vmc) (LA6 LAE LA2 pre6 : list block) (n : Z) (eok : bool) (pe : Z) (R : Z -> Prop) (b0 : block),
  LA6 = pre6 ++ LA2 -> d_arena d6 = pin_names pre6 ++ d_arena d2 -> d_h d6 = d_h d2 -> d_t d6 = d_t d2 -> d_blocks d6 = d_blocks d2 ->
  pws c6 = pws c2 ->
  ((eok = false /\ dE = d6 /\ cE = c6 /\ LAE = LA6 /\ pe = 0)
   \/ (eok = true /\ n <> 0 /\ exists (pb : bptr) (Ab : Z), dE = zgrant d6 pb (16 + n) /\ cE = zgrow_c c6 Ab (16 + n)
         /\ LAE = (pb, Ab, 16 + n) :: LA6 /\ pe = Ab + 16 /\ rblock_range Ab (16 + n) /\ R Ab)) ->
  exists preE bE, LAE = preE ++ LA2 /\ d_arena dE = pin_names preE ++ d_arena d2 /\ d_h dE = d_h d2 /\ d_t dE = d_t d2
    /\ d_blocks dE = d_blocks d2 /\ pws cE = pws c2 /\ gstepU n eok pre6 preE pe bE /\ (eok = true -> R (blk_addr bE)).
Proof.
  intros d6 dE d2 c6 cE c2 LA6 LAE LA2 pre6 n eok pe R b0 E6 A6 H6 T6 B6 P6
         [(-> & -> & -> & -> & ->)|(-> & NZ & pb & Ab & -> & -> & -> & -> & _ & RA)].
  - exists pre6, b0. split; [exact E6|]. split; [exact A6|]. split; [exact H6|]. split; [exact T6|]. split; [exact B6|].
    split; [exact P6|]. split; [left; auto| intros X; discriminate X].
  - exists ((pb, Ab, 16 + n) :: pre6), (pb, Ab, 16 + n). split; [rewrite E6; reflexivity|].
    split; [change (d_arena (zgrant d6 pb (16 + n))) with ((pb, 16 + n) :: d_arena d6); rewrite A6; reflexivity|].
    split; [exact H6|]. split; [exact T6|]. split; [exact B6|]. split; [exact P6|].
    split; [right; split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| exact NZ]]]]|].
    intros _. exact RA.
Qed.

(** 11-15 D17b/DP/Sp/P_infhdrO.v l.165 *)
Lemma rw_cells_addrIH : forall m A B cs, A = B -> rw_cells psegs m A cs -> rw_cells psegs m B cs.
Proof. intros m A B cs -> H. exact H. Qed.

(** 11-15 D17b/DP/Sp/P_infhdrO.v l.169 (over du/HdNew_r2's hdr_cellsO) *)
Lemma hdrO_of_hcellsIH : forall m s g pe pn pc,
  gzh_text g = 0 -> gzh_time g = 0 -> gzh_xflags g = 0 -> gzh_os g = 0 -> gzh_extra_len g = 0 -> gzh_hcrc g = 0 -> gzh_done g = 0 ->
  rw_cells psegs m s (hcellsIH pe (gzh_extra_max g) pn (gzh_name_max g) pc (gzh_comm_max g)) ->
  hdr_cellsO m s g pe pn pc.
Proof.
  intros m s g pe pn pc E1 E2 E3 E4 E5 E6 E7 H. unfold hcellsIH in H. unfold hdr_cellsO.
  rewrite E1, E2, E3, E4, E5, E6, E7.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) H) as [H0 R1]. cbn [cells_size csize Nat.add] in R1.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R1) as [H1 R2]. cbn [cells_size csize Nat.add] in R2.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R2) as [H2 R3]. cbn [cells_size csize Nat.add] in R3.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R3) as [H3 R4]. cbn [cells_size csize Nat.add] in R4.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R4) as [H4 R5]. cbn [cells_size csize Nat.add] in R5.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R5) as [H5 R6]. cbn [cells_size csize Nat.add] in R6.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R6) as [H6 R7]. cbn [cells_size csize Nat.add] in R7.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R7) as [H7 R8]. cbn [cells_size csize Nat.add] in R8.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R8) as [H8 R9]. cbn [cells_size csize Nat.add] in R9.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R9) as [H9 R10]. cbn [cells_size csize Nat.add] in R10.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R10) as [H10 R11]. cbn [cells_size csize Nat.add] in R11.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R11) as [H11 R12]. cbn [cells_size csize Nat.add] in R12.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R12) as [H12 R13]. cbn [cells_size csize Nat.add] in R13.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R13) as [H13 R14]. cbn [cells_size csize Nat.add] in R14.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R14) as [H14 R15]. cbn [cells_size csize Nat.add] in R15.
  clear H1 H10 R15.
  split; [eapply rw_cells_addrIH; [| exact H0]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H2]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H3]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H4]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H5]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H6]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H7]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H8]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H9]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H11]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H12]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H13]; cbn; lia|].
  eapply rw_cells_addrIH; [| exact H14]; cbn; lia.
Qed.

(** 11-15 D17b/DP/Sp/P_infhdrO.v l.208-213 *)
Lemma zeros_repeatN_IH : forall n, 0 <= n ->
  length (repeatN (Z.to_N n) 0) = Z.to_nat n /\ map (fun v => Z_to_bv 8 v) (repeatN (Z.to_N n) 0) = repeat (Z_to_bv 8 0) (Z.to_nat n).
Proof. intros n Hn. rewrite repeatN_repeat, Z_N_nat. split; [apply repeat_length| apply map_repeat]. Qed.
Lemma bytes_repeatN_IH : forall k, Forall (fun v => 0 <= v < 256) (repeatN k 0).
Proof. intros k. rewrite repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia. Qed.

(** the model's optional zeroed buffers (ZArmsGen.op_inf_header l.644-646) against the site's record premises *)
Lemma some_okU : forall (b : bool) (x : list Z), (if b then Some x else None) <> None -> b = true.
Proof. intros [|] x H; [reflexivity| exfalso; apply H; reflexivity]. Qed.
Lemma opt_zeros_lenU : forall (b : bool) n, 0 <= n ->
  (if b then Z.of_N (Z.to_N n) else 0) = match (if b then Some (repeatN (Z.to_N n) 0) else None) with Some l => zlength l | None => 0 end.
Proof.
  intros [|] n Hn; cbv iota; [| reflexivity]. unfold zlength. rewrite (proj1 (zeros_repeatN_IH n Hn)), Z2Nat.id, Z2N.id by exact Hn. reflexivity.
Qed.
Lemma opt_zeros_forallU : forall (b : bool) n, Forall (fun v => v = 0) (match (if b then Some (repeatN n 0) else None) with Some l => l | None => [] end).
Proof. intros [|] n; cbv iota; [| constructor]. rewrite repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. exact Hx. Qed.
Lemma fits_igethdrU : forall eo no co (be bn bc : bool) em nm cm, 0 <= em < 257 -> 0 <= nm < 129 -> 0 <= cm < 129 ->
  hdr_fitsO (igethdr_g eo (if be then Z.of_N (Z.to_N em) else 0) no (if bn then Z.of_N (Z.to_N nm) else 0) co (if bc then Z.of_N (Z.to_N cm) else 0)).
Proof.
  intros eo no co be bn bc em nm cm EM NM CM. unfold hdr_fitsO, igethdr_g. cbn.
  destruct be, bn, bc; rewrite ?Z2N.id by lia; repeat split; lia.
Qed.

(** a present buffer's maximum is positive (the     premises of du/igethdr_siteO_r2 rev 2): a grant step only with n <> 0 *)
Lemma opt_posU : forall (b : bool) n (pre pre' : list block) p bb (x : list Z), gstepU n b pre pre' p bb -> 0 <= n ->
  (if b then Some x else None) <> None -> 0 < (if b then Z.of_N (Z.to_N n) else 0).
Proof.
  intros b n pre pre' p bb x G Hn X. pose proof (some_okU _ _ X) as ET. subst b.
  destruct G as [(EF & _)|(_ & _ & _ & _ & NZ)]; [discriminate EF| rewrite Z2N.id by lia; lia].
Qed.

Lemma opt_capU : forall (b : bool) n k, 0 <= n < k -> 0 <= (if b then Z.of_N (Z.to_N n) else 0) < k.
Proof. intros [|] n k H; [rewrite Z2N.id by lia; exact H| lia]. Qed.

(** the header steps keep every field the frame relation reads *)
Lemma mf_ht0U : forall (d : DS) t h, d_pc d <= d_fe d -> mf 0 d (sd_h (sd_t d t) h).
Proof. intros d t h Hpc. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma mf_igethdrU : forall (d : DS) g slot z ist hn, d_pc d <= d_fe d -> mf 0 d (igethdr_d d g slot z ist hn).
Proof. intros d g slot z ist hn Hpc. unfold igethdr_d. destruct (igethdr_res d g ist) as [[i r] h0]. apply mf_ht0U. exact Hpc. Qed.
Lemma ob_igethdrU : forall (d : DS) g slot z ist hn, d_out_bytes (igethdr_d d g slot z ist hn) = d_out_bytes d.
Proof. intros d g slot z ist hn. unfold igethdr_d. destruct (igethdr_res d g ist) as [[i r] h0]. reflexivity. Qed.
Lemma pcfe_igethdrU : forall (d : DS) g slot z ist hn, d_pc (igethdr_d d g slot z ist hn) = d_pc d /\ d_fe (igethdr_d d g slot z ist hn) = d_fe d.
Proof. intros d g slot z ist hn. unfold igethdr_d. destruct (igethdr_res d g ist) as [[i r] h0]. split; reflexivity. Qed.

Lemma mf_t0U : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t Hpc. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). Qed.
(** D17b/DU/Tr2/SpineGlue2.v l.673 dinv_sd_t *)
Lemma dinv_sd_tU : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t [W L A H00 HB HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.


(** 11-15 D17b/DP/Sp/P_infO_lib.v l.54-114 (as U_A11 1cb16021 zjunk4_rangeO / junk4_le4O / rw_cells_c8_c4O) *)
Lemma zjunk4_rangeO : forall bs : list byte, length bs = 4%nat -> 0 <= zjunk bs < 2^32.
Proof.
  intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.
Lemma junk4_le4O : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (zjunk bs)) = bs.
Proof.
  intros bs L. unfold le4. pose proof (zjunk4_rangeO bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.
Lemma rw_cells_c8_c4O : forall m A pre (w : word) post,
  rw_cells psegs m A (pre ++ C8 w :: post) ->
  rw_cells psegs m A (pre ++ C4 (Z_to_bv 64 (zjunk (firstn 4 (le8 w)))) :: C4 (Z_to_bv 64 (zjunk (skipn 4 (le8 w)))) :: post).
Proof.
  intros m A pre w post H.
  assert (L8 : length (le8 w) = 8%nat) by apply length_le8.
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. cbn. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. f_equal.
    rewrite (junk4_le4O (firstn 4 (le8 w))) by (rewrite length_firstn; lia).
    rewrite (junk4_le4O (skipn 4 (le8 w))) by (rewrite length_skipn; lia).
    rewrite app_assoc, firstn_skipn. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. lia.
Qed.

(** the ihdr record's 48 bytes (statics + 40) as the arm's typed cells, out of any 88 bytes of statics cells (lr_statics) *)
Lemma rec_cells_ofU : forall m cs, cells_size cs = 88%nat -> rw_cells psegs m PDSL_STATICS cs ->
  exists w40 w48 w56 w64 w72 w76 w80 w84 : word,
    rw_cells psegs m UIH_REC [C8 w40; C8 w48; C8 w56; C8 w64; C4 w72; C4 w76; C4 w80; C4 w84].
Proof.
  intros m cs SZ H.
  pose proof (rw_cells_merge psegs m PDSL_STATICS [] cs [] ltac:(rewrite app_nil_r; exact H)) as Y. rewrite SZ in Y. cbn [app] in Y.
  pose proof (rw_cells_split_CB psegs m PDSL_STATICS [] 88 (cells_bytes cs) [] [40; 32; 16]%nat Y eq_refl) as Z0.
  cbn [mk_CB_cells app] in Z0. clear Y.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) Z0) as [_ Z1]. cbn [cells_size csize Nat.add] in Z1. clear Z0.
  pose proof (rw_cells_cb_words m _ [] 4 _ _ Z1) as Z2. cbn [zjunks zcells app] in Z2. clear Z1.
  match type of Z2 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?r) =>
    pose proof (rw_cells_cb_words m _ [c1; c2; c3; c4] 2 _ [] Z2) as Z3 end.
  cbn [zjunks zcells app] in Z3. clear Z2.
  match type of Z3 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: C8 ?w5 :: C8 ?w6 :: []) =>
    pose proof (rw_cells_c8_c4O m _ [c1; c2; c3; c4] w5 [C8 w6] Z3) as Z4 end.
  cbn [app] in Z4. clear Z3.
  match type of Z4 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: C8 ?w6 :: []) =>
    pose proof (rw_cells_c8_c4O m _ [c1; c2; c3; c4; c5; c6] w6 [] Z4) as Z5 end.
  cbn [app] in Z5. clear Z4.
  do 8 eexists. eapply rw_cells_addrIH; [| exact Z5]. unfold PDSL_STATICS. cbn. lia.
Qed.

(** the header line (dsl.c "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d\n"; 11-15 D17b/DP/Sp/P_infhdrO.v l.234-258) *)
Definition hdr_lineIH (wb em nm cm rc : Z) : list Z :=
  s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ nl.
Lemma zline_inf_headerIH : forall wb em nm cm rc, -2^31 <= wb < 2^31 -> 0 <= em < 2^32 -> 0 <= nm < 2^32 -> 0 <= cm < 2^32 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_header_wb [PA_i wb; PA_u em; PA_u nm; PA_u cm; PA_i rc]
    (s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.
Lemma hdr_lineIH_len : forall wb em nm cm rc, 1 <= zlength (hdr_lineIH wb em nm cm rc) <= 239.
Proof.
  intros wb em nm cm rc. unfold hdr_lineIH, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length wb) as L1. pose proof (PA_model.udecZ_length em) as L2. pose proof (PA_model.udecZ_length nm) as L3.
  pose proof (PA_model.udecZ_length cm) as L4. pose proof (PA_model.sdecZ_length rc) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ wb). generalize dependent (udecZ em). generalize dependent (udecZ nm). generalize dependent (udecZ cm).
  generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma hdr_lineIH_bytes : forall wb em nm cm rc, Forall (fun ch => 0 <= ch < 256) (hdr_lineIH wb em nm cm rc).
Proof.
  intros wb em nm cm rc. unfold hdr_lineIH, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma wb_rangeU : forall n, 0 <= n -> -2^31 <= DslZlib.WB_OF n < 2^31.
Proof.
  intros n Hn. unfold DslZlib.WB_OF. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound n (2^8) ltac:(lia)). unfold DslZlib.WB_BIAS. lia.
Qed.
(** the note's argument words (U_A19 li_arg; the %u form) *)
Lemma li_argU : forall i, -2^31 <= i < 2^31 -> arg_static_r2 (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i Hi. cbn [arg_static_r2]. split; [exact Hi|]. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  replace (bv_modulus 64) with (2^64) by reflexivity.
  Z.div_mod_to_equations. lia.
Qed.
Lemma lu_argU : forall u, 0 <= u < 2^32 -> arg_static_r2 (Z_to_bv 64 u) (PA_u u).
Proof.
  intros u Hu. cbn [arg_static_r2]. split; [exact Hu|]. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  replace (bv_modulus 64) with (2^64) by reflexivity. rewrite (Z.mod_small u (2^64)) by lia. apply Z.mod_small. exact Hu.
Qed.
(** a frame of no cells (U_A19 rw_cells_nil19) *)
Lemma rw_cells_nilU : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split; [split; [constructor| apply bytes_at_nil; lia]|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(* ===================================================================== *)
(** ** the six operand reads, composed (target_run+0x13b4 .. +0x142c)     *)
(* ===================================================================== *)
(** the cursor after n dsl_u8 calls, and the byte the (n+1)-th returns *)
Definition uv1 (v : vmc) : vmc := set_pc v (u8_pc v).
Fixpoint uvn (n : nat) (v : vmc) : vmc := match n with O => v | S k => uv1 (uvn k v) end.
Definition ub (n : nat) (v : vmc) (P : list byte) : Z := u8_val (uvn n v) P.

Lemma ub_range : forall n v P, 0 <= ub n v P < 256.
Proof. intros n v P. unfold ub. apply u8_val_range. Qed.

Lemma sub_fp_144 : forall A B C D, sub_fp [(A, B)] [(A, B); (C, D)].
Proof. intros A B C D x. cbn. tauto. Qed.
Lemma sub_fp_V : forall A B C D, sub_fp [(C, D)] [(A, B); (C, D)].
Proof. intros A B C D x. cbn. tauto. Qed.

(** from the header's grant (a0 = H <> 0) to the return of the sixth dsl_u8: the op-index save, em in s1, the bytes in s0
    (b0), s2 (b2), s6 (b3), s3 (b4), a0 (b5) *)
Lemma uih_reads : forall (Q : machine_state -> Prop) (SP H : Z) (w144 : word) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < H < 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 144) [C8 w144] ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> u8_pre (SP + 504) v P -> mv_prog v + mv_prog_len v <= SP ->
  (forall (m' : word -> option byte) (z11 z12 z13 : word),
     rw_cells psegs m' (SP + 144) [C8 x21] -> munch [(SP + 144, SP + 152); (SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' -> VAT psegs m' (SP + 504) (uv1 (uv1 (uv1 (uv1 (uv1 (uv1 v)))))) -> u8ro psegs m' (mv_prog v) P ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IH_RET_U6) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (u8_val v P))
                      (Z_to_bv 64 ((u8_val v P + 256 * u8_val (uv1 v) P) mod 257)) (Z_to_bv 64 (u8_val (uv1 (uv1 (uv1 (uv1 (uv1 v))))) P))
                      z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 (u8_val (uv1 (uv1 v)) P)) (Z_to_bv 64 (u8_val (uv1 (uv1 (uv1 (uv1 v)))) P)) (Z_to_bv 64 H) x21
                      (Z_to_bv 64 (u8_val (uv1 (uv1 (uv1 v))) P)) x23 x24 x25 x26 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 U_IH_RET_U6) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 H) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IH_RET_Z0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HR MI S144 V PB PRE PLO K.
  set (W := [(SP + 144, SP + 152); (SP + 504 + 16, SP + 504 + 24)]).
  eapply uih_s2; [exact SP0| exact SPB| lia| exact MI| exact S144| intros X; exfalso; lia|].
  intros _ m0 S0 MU0 WM0 MI0.
  assert (V0 : VAT psegs m0 (SP + 504) v).
  { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU0| exact WM0| rewrite vcells_size; try unfold VSIZE; cbn; lia]. }
  assert (PB0 : u8ro psegs m0 (mv_prog v) P).
  { unfold u8ro in *. eapply bytes_at_transport; [exact PB| exact MU0|].
    destruct PRE as (_ & _ & _ & _ & PL & _ & _ & PP & SEP). cbn. lia. }
  assert (MW0 : munch W m m0) by (eapply munch_weaken; [apply sub_fp_144| exact MU0]).
  pose proof PRE as PRE0.
  (* read 1 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) v P m0 F fc); [exact V0| exact PB0| exact MI0| exact PRE0]|].
  intros ms1 (a11 & a12 & a13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even U_IH_RET_U1) by (unfold U_IH_RET_U1; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE0) as PRE1.
  eapply uih_s3; [exact SP0| exact SPB|].
  (* read 2 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (uv1 v) P m1 F fc); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  intros ms2 (b11 & b12 & b13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even U_IH_RET_U2) by (unfold U_IH_RET_U2; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE1) as PRE2.
  eapply uih_s4; [exact SP0| exact SPB| exact MI2| apply u8_val_range| apply u8_val_range|].
  intros y11 y12.
  (* read 3 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (uv1 (uv1 v)) P m2 F fc); [exact V2| exact PB2| exact MI2| exact PRE2]|].
  intros ms3 (c11 & c12 & c13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
  rewrite (ret_pc_even U_IH_RET_U3) by (unfold U_IH_RET_U3; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE2) as PRE3.
  eapply uih_s5; [exact SP0| exact SPB|].
  (* read 4 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (uv1 (uv1 (uv1 v))) P m3 F fc); [exact V3| exact PB3| exact MI3| exact PRE3]|].
  intros ms4 (e11 & e12 & e13 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4).
  rewrite (ret_pc_even U_IH_RET_U4) by (unfold U_IH_RET_U4; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE3) as PRE4.
  eapply uih_s6; [exact SP0| exact SPB|].
  (* read 5 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (uv1 (uv1 (uv1 (uv1 v)))) P m4 F fc); [exact V4| exact PB4| exact MI4| exact PRE4]|].
  intros ms5 (f11 & f12 & f13 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5).
  rewrite (ret_pc_even U_IH_RET_U5) by (unfold U_IH_RET_U5; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE4) as PRE5.
  eapply uih_s7; [exact SP0| exact SPB|].
  (* read 6 *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (uv1 (uv1 (uv1 (uv1 (uv1 v))))) P m5 F fc); [exact V5| exact PB5| exact MI5| exact PRE5]|].
  intros ms6 (g11 & g12 & g13 & m6 & -> & MU6 & WM6 & MI6 & V6 & PB6).
  rewrite (ret_pc_even U_IH_RET_U6) by (unfold U_IH_RET_U6; cbn; lia).
  assert (MUV : forall m' m'', munch [(SP + 504 + 16, SP + 504 + 24)] m' m'' -> munch W m' m'')
    by (intros m' m'' X; eapply munch_weaken; [apply sub_fp_V| exact X]).
  assert (S6 : rw_cells psegs m6 (SP + 144) [C8 x21]).
  { eapply (rw_cells_transport psegs [(SP + 504 + 16, SP + 504 + 24)]); [exact S0| | | cbn; lia].
    - eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [exact MU1| exact MU2]| exact MU3]| exact MU4]| exact MU5]| exact MU6].
    - eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]| exact WM4]| exact WM5]| exact WM6]. }
  apply (K m6 g11 g12 g13 S6).
  - eapply munch_trans; [exact MW0|].
    eapply munch_trans; [apply MUV; exact MU1|]. eapply munch_trans; [apply MUV; exact MU2|]. eapply munch_trans; [apply MUV; exact MU3|].
    eapply munch_trans; [apply MUV; exact MU4|]. eapply munch_trans; [apply MUV; exact MU5| apply MUV; exact MU6].
  - eapply wmono_trans; [exact WM0|].
    eapply wmono_trans; [exact WM1|]. eapply wmono_trans; [exact WM2|]. eapply wmono_trans; [exact WM3|].
    eapply wmono_trans; [exact WM4|]. eapply wmono_trans; [exact WM5| exact WM6].
  - exact MI6.
  - exact V6.
  - exact PB6.
Qed.

(* ===================================================================== *)
(** ** the operand reads on the model side, one dsl_u8 step (as U_A19's Reads section; 11-15 D17b/DP/Sp/PA_lib.v l.73
       u8_pre_ofA and the per-byte facts of P_infhdrO_rd.v) *)
(* ===================================================================== *)
Section Reads.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Lemma u8_pre_ofA : forall F (d : DS) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| Lia.lia].
    unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.

  Lemma u8D_cases : forall (d : DS),
    (d_fe d <= d_pc d /\ u8D d = (0, d)) \/ (d_pc d < d_fe d /\ u8D d = (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1))).
  Proof. intros d. unfold u8D. destruct (Z.leb_spec (d_fe d) (d_pc d)); [left| right]; split; auto; lia. Qed.

  Lemma vm_rel_pc : forall PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
  Proof.
    intros PAY CFG d c x R. unfold vm_rel in *.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                   & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max mv_budget mv_steps
         mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_live mv_h mv_bits mv_nbits set_pc
         d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr
         d_last_rc d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_rng d_live d_h d_bits d_nbits sd_pc].
    repeat split; assumption.
  Qed.

  Lemma vm_rel_pc0 : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG d (set_pc c (d_pc d)).
  Proof.
    intros PAY CFG d c R. unfold vm_rel in *.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                   & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max mv_budget mv_steps
         mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_live mv_h mv_bits mv_nbits set_pc].
    repeat split; assumption || reflexivity.
  Qed.

  (** one dsl_u8 on the model side against V's cell record *)
  Lemma u8_step : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> dinv d ->
    fst (u8D d) = u8_val c (to_bytes (d_prog d))
    /\ vm_rel hp PAY CFG (snd (u8D d)) (uv1 c) /\ dinv (snd (u8D d)) /\ mf 0 d (snd (u8D d))
    /\ d_arena (snd (u8D d)) = d_arena d /\ d_h (snd (u8D d)) = d_h d /\ d_t (snd (u8D d)) = d_t d
    /\ d_blocks (snd (u8D d)) = d_blocks d /\ d_prog (snd (u8D d)) = d_prog d /\ d_cfg (snd (u8D d)) = d_cfg d
    /\ d_sched32 (snd (u8D d)) = d_sched32 d /\ d_alloc_n (snd (u8D d)) = d_alloc_n d /\ d_out_bytes (snd (u8D d)) = d_out_bytes d
    /\ d_live (snd (u8D d)) = d_live d.
  Proof.
    intros PAY CFG d c R DI. pose proof (di_wf _ DI) as W. pose proof (vw_cur _ W) as CUR. pose proof (vw_prog _ W) as FB.
    pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    unfold uv1, u8_val, u8_pc. rewrite E3, E5.
    destruct (u8D_cases d) as [[LE EU]|[LT EU]]; rewrite EU; cbn [fst snd].
    - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia).
      split; [reflexivity|]. split; [apply vm_rel_pc0; exact R|]. split; [exact DI|]. split; [apply mf_refl; lia|].
      repeat split; reflexivity.
    - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia).
      split; [symmetry; apply zbyte_at_to_bytes; [exact FB| lia]|]. split; [apply vm_rel_pc; exact R|].
      split.
      { destruct DI as [W' L A H00 HB HI]. destruct W'. destruct d; cbn in *.
        constructor; [constructor| | | | |]; cbn in *; try assumption; lia. }
      split; [destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity|].
      repeat split; reflexivity.
  Qed.
End Reads.

(* ===================================================================== *)
(** ** ARM 18 (inf_header) on the r2 UBSan build                             *)
(* ===================================================================== *)
Section ArmU18.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the librep laws (11-15 P_infhdrO.v l.348-358 srep/trep frame laws -> Let LR_FRAME l.375, LR_VM l.376; the zalloc sites'
      arena law), in the shape of the D17b/DU/Tr2/ArmStmtP arm_machP fields lr_frame / lr_vm / lr_arena / lr_statics (   ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_STATICS : forall m d ps LA LBL, librep m d ps LA LBL -> exists cs, cells_size cs = 88%nat /\ rw_cells psegs m PDSL_STATICS cs.
  (** malloc (P_infhdrO.v l.366 MALLOC), rl's stdio for the note (l.363 TW;    ) *)
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  (** the sites *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.         (* l.364 WI *)
  Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2_stmt librep hp.                       (* l.378-381 ZIH ZIE ZIN ZIC *)
  Hypothesis igethdr_siteO_r2 : igethdr_siteO_r2_stmt librep hp.                     (* l.367-373 HDNEW IBPUT ZI_GH HEAD_PUT_SYNC SETIHDR *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                                     (* A_noteGO.note_siteG *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.             (* l.377 ACCT *)
  (** the op (l.365 Z18; dsl.c fa6ddf48 l.1295-1323 unchanged, R4) and the budget lift (   ) *)
  Hypothesis Z18 : zstepD 18%N = ZArmsGen.op_inf_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK18 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 18%N.
  Hypothesis BKK18 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 18%N.

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** EVERY EXIT (11-15 P_infhdrO.v l.419 ihdr_exit; U_A23's icopy_exitU): at the accounting tail (P_ACCT) with s5 = 18 and
      s10 = rcv, the arm's post from the relation at the last memory; the scratch bands ride from the entry memory across the
      arm's window W18, the hn word and the op-index word are given at the last memory *)
  Lemma ihdr_exitU : forall F (d dn : DS) (m mn : mem) (stn : PState) (cn : vmc) (rcv : Z) (scr sc2 loc h2 : list byte) (wn w144 : word)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FRn : bvmap 5 word) (fcn : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MINVC F dn stn mn cn -> dinv dn -> arm_frame d dn ->
    rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] ->
    rw_cells psegs m (ac_sp F + 1152) [CB 56 loc] -> rw_cells psegs m (ac_sp F + 272) [CB 232 h2] ->
    presP F (W18 F) m mn -> rw_cells psegs mn (ac_sp F + 264) [C8 wn] -> rw_cells psegs mn (ac_sp F + 144) [C8 w144] -> frm0 fcn ->
    evt psegs (arm_postP librep hp F 18%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun (Z.of_N 18%N) rcv dn) stn)
      (MS (arm_regsP F x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
             (Z_to_bv 64 18) (Z_to_bv 64 rcv) x28 x29 x30 x31)
          FRn (Z_to_bv 64 P_ACCT) fcn None mn (seg_rom psegs)).
  Proof.
    intros until fcn. intros AOK NOK NLE NSK RCB MCn DIn AFn SB0 SB1 SBL SH2 PRn HNn S144n FRMn.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (NW : forall a, ~ (ac_sp F + 144 <= a < ac_sp F + 1152 + 56) -> ~ W18 F a)
      by (intros a Ha X; unfold W18, hnWinO, winVP, P_V_OFF, P_WIHN_OFF in X; lia).
    assert (SB0n : rw_cells psegs mn (ac_sp F) [CB 48 scr])
      by (eapply (rw_cells_presP_keepO F (W18 F) m mn); [exact SB0| exact PRn| lia| cbn; lia| intros a Ha; apply NW; cbn in Ha; lia]).
    assert (SB1n : rw_cells psegs mn (ac_sp F + 64) [CB 32 sc2])
      by (eapply (rw_cells_presP_keepO F (W18 F) m mn); [exact SB1| exact PRn| lia| cbn; lia| intros a Ha; apply NW; cbn in Ha; lia]).
    assert (SBLn : rw_cells psegs mn (ac_sp F + 1152) [CB 56 loc]).
    { eapply (rw_cells_presP_keepO F (W18 F) m mn); [exact SBL| exact PRn| lia| cbn; lia|].
      intros a Ha X. unfold W18, hnWinO, winVP, P_V_OFF, P_WIHN_OFF in X. cbn in Ha. lia. }
    assert (SH2n : rw_cells psegs mn (ac_sp F + 272) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (W18 F) m mn); [exact SH2| exact PRn| lia| cbn; lia|].
      intros a Ha X. unfold W18, hnWinO, winVP, P_V_OFF, P_WIHN_OFF in X. cbn in Ha. lia. }
    assert (HLn : exists hl, rw_cells psegs mn (ac_sp F + 264) [CB 240 hl]).
    { assert (X : rw_cells psegs mn (ac_sp F + 264) ([] ++ [C8 wn; CB 232 h2] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact HNn|]. cbn [cells_size csize Nat.add].
        replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) by lia. exact SH2n. }
      pose proof (rw_cells_merge psegs mn _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
    assert (PSCRn : pscratch F mn).
    { unfold pscratch, P_S_OFF, P_LOCALS_OFF.
      split; [eexists; exact SB0n|]. split; [eexists; exact SB1n|]. split; [exact (c8_cb8U _ _ _ S144n)|]. split; [exact HLn| eexists; exact SBLn]. }
    assert (PRAn : presP F (winArmP F) m mn) by (eapply presP_weakenO; [exact (W18_arm F)| exact PRn]).
    eapply (acct_post_generic_r2 LR_FRAME LR_VM F 18%N d dn m mn stn cn rcv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
              x28 x29 x30 x31 FRn fcn).
    unfold acct_pre. split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [exact RCB|].
    split; [cbn; lia|]. split; [exact MCn|]. split; [exact PSCRn|]. split; [exact PRAn|]. split; [exact DIn|]. split; [exact AFn| exact FRMn].
  Qed.

  (** the relation PINNED to given lists (11-15 P_infhdrO.v l.474 PINX without the header map): opening a MemInvPc over it
      gives back the very lists, so a re-packaged invariant can still be opened at a known arena list *)
  Definition pinL (LAp LBLp : list block) (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop :=
    LA = LAp /\ LBL = LBLp /\ librep m d ps LA LBL.
  Lemma pinL_frame : forall LAp LBLp m m' d ps LA LBL, pinL LAp LBLp m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> pinL LAp LBLp m' d ps LA LBL.
  Proof. intros LAp LBLp m m' d ps LA LBL (E1 & E2 & L) H X. split; [exact E1| split; [exact E2| exact (LR_FRAME _ _ _ _ _ _ L H X)]]. Qed.
  Lemma pinL_vm : forall LAp LBLp m d d' ps LA LBL, pinL LAp LBLp m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
      d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> pinL LAp LBLp m d' ps LA LBL.
  Proof. intros LAp LBLp m d d' ps LA LBL (E1 & E2 & L) H1 H2 H3 H4. split; [exact E1| split; [exact E2| exact (LR_VM _ _ _ _ _ _ L H1 H2 H3 H4)]]. Qed.

  (** the arm's state at the join after a conditional dsl_zalloc(V, n) (11-15: the opened MIo of P_infhdrO.v l.443 at the
      pending relation), relative to the state (d6, c6, LA6, m6) before it: the invariant at the known arena list, the pinned
      pre-grant relation (librep at d2 / LA2), the arm's own cells, the blocks and the library statics kept since m6, and the
      outcome (no grant: nothing changed, the pointer 0; a grant: the fresh zeroed block heads the arena, the pointer its
      payload) *)
  Definition ihJ (F : actxP) (m0 : mem) (d2 : DS) (c2 : vmc) (LA2 : list block) (d6 : DS) (c6 : vmc) (LA6 LBL : list block)
      (m6 : mem) (n : Z) (S5W HNW : word) (MSOK : Z -> mem -> machine_state -> Prop)
      (eok : bool) (dE : DS) (stE : PState) (ms : machine_state) : Prop :=
    exists (mE : mem) (cE : vmc) (LAE : list block) (pe : Z),
      MSOK pe mE ms
      /\ MemInvPc (pinL LAE LBL) hp F dE stE mE cE /\ dinv dE /\ mf 0 d6 dE /\ presP F (W18 F) m0 mE
      /\ librep mE d2 (pws c2) LA2 LBL
      /\ rw_cells psegs mE (ac_sp F + 264) [C8 HNW] /\ rw_cells psegs mE (ac_sp F + 144) [C8 S5W]
      /\ (forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA6 ++ LBL) a -> mE (wa a) = m6 (wa a))
      /\ ((eok = false /\ dE = d6 /\ cE = c6 /\ LAE = LA6 /\ pe = 0)
          \/ (eok = true /\ n <> 0 /\ exists (pb : bptr) (Ab : Z), dE = zgrant d6 pb (16 + n) /\ cE = zgrow_c c6 Ab (16 + n)
                /\ LAE = (pb, Ab, 16 + n) :: LA6 /\ pe = Ab + 16 /\ rblock_range Ab (16 + n)
                /\ rw_cells psegs mE (Ab + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).

  (** THE ARM, the arm_stmtP form (     the core; the xB form below by du/ArmBud_r2) *)
  (** ihdr_fillU: a tail of the core U_A18_core (src/U_A18_proof.v l.1475-1819) as a named Section lemma (      Qed in the
      gate): the hypotheses the tail uses, in context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma ihdr_fillU :
    forall (F : actxP)
      (d : DS)
      (ra : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s10 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (m : mem)
      (AOK : pactx_ok F)
      (scr : list byte)
      (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr])
      (sc2 : list byte)
      (SB1 : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
      (hl : list byte)
      (loc : list byte)
      (SBL : rw_cells psegs m (ac_sp F + 1152) [CB 56 loc])
      (NOK : d_n_ok d < d_budget d)
      (NLE : d_n_liberr d < d_budget d)
      (NSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + 65536 <= ac_sp F)
      (AAB : ac_sp F + 1312 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (SPL : 458752 <= ac_sp F)
      (SPH : ac_sp F + 1312 <= 2 ^ 64),
    let h2 : list byte := firstn 232 (skipn 8 hl) in
    forall (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2])
      (IB11 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB21 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB31 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (slot : N)
      (hnv : Z)
      (z : zstrm)
      (ist : inflate_state)
      (d2 : DS)
      (FR2 : bvmap 5 word)
      (fc2 : bv 32)
      (m2 : mem)
      (c2 : vmc)
      (pv : Z)
      (FRM2 : frm0 fc2)
      (MF2 : mf 1 d d2)
      (PVP : 0 < pv < 2 ^ 64)
      (SLT : (slot < 16)%N)
      (HNR : 0 <= hnv < 2 ^ 64)
      (NTH : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      (PWSL : nthN slot (pws c2) 0 = pv)
      (LA2 : list block)
      (LBL2 : list block)
      (CH2 : arena_chain psegs m2 (mv_arena c2) (d_arena d2) LA2)
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (PVR : 0 <= pv < 2 ^ 64)
      (PC2 : d_pc d2 <= d_fe d2)
      (p : bptr)
      (A : Z)
      (LIVE : d_live d2 + (16 + 80) <= 4194304),
    let cg1 : vmc := zgrow_c c2 A (16 + 80) in
    let dg1 : DS := zgrant d2 p (16 + 80) in
    let LA5 : list (bptr * Z * Z) := (p, A, 16 + 80) :: LA2 in
    forall (BA1 : 0 < A)
      (BA2 : A mod 16 = 0)
      (BA3 : 0 <= 16 + 80)
      (BA4 : A + (16 + 80) <= ATOP)
      (BA5 : A + (16 + 80) <= 65536 \/ 458752 <= A)
      (MFg1 : mf 0 d2 dg1)
      (PAYPg : 0 < ac_pay F)
      (PTOPg : ac_pay F + zlength (d_prog dg1) <= ATOP)
      (Fg1 : mv_prog cg1 = ac_pay F)
      (Fg2 : mv_prog_len cg1 = zlength (d_prog dg1))
      (PLOg : mv_prog cg1 + mv_prog_len cg1 <= ac_sp F)
      (y0 : Z)
      (e1 : DS)
      (EU0 : u8D dg1 = (y0, e1))
      (E1a : d_arena e1 = d_arena dg1)
      (E1h : d_h e1 = d_h dg1)
      (E1t : d_t e1 = d_t dg1)
      (E1b : d_blocks e1 = d_blocks dg1)
      (E1p : d_prog e1 = d_prog dg1)
      (E1c : d_cfg e1 = d_cfg dg1)
      (E1s : d_sched32 e1 = d_sched32 dg1)
      (E1n : d_alloc_n e1 = d_alloc_n dg1)
      (E1o : d_out_bytes e1 = d_out_bytes dg1)
      (E1l : d_live e1 = d_live dg1)
      (y1 : Z)
      (e2 : DS)
      (EU1 : u8D e1 = (y1, e2))
      (E2a : d_arena e2 = d_arena e1)
      (E2h : d_h e2 = d_h e1)
      (E2t : d_t e2 = d_t e1)
      (E2b : d_blocks e2 = d_blocks e1)
      (E2p : d_prog e2 = d_prog e1)
      (E2c : d_cfg e2 = d_cfg e1)
      (E2s : d_sched32 e2 = d_sched32 e1)
      (E2n : d_alloc_n e2 = d_alloc_n e1)
      (E2o : d_out_bytes e2 = d_out_bytes e1)
      (E2l : d_live e2 = d_live e1)
      (y2 : Z)
      (e3 : DS)
      (EU2 : u8D e2 = (y2, e3))
      (E3a : d_arena e3 = d_arena e2)
      (E3h : d_h e3 = d_h e2)
      (E3t : d_t e3 = d_t e2)
      (E3b : d_blocks e3 = d_blocks e2)
      (E3p : d_prog e3 = d_prog e2)
      (E3c : d_cfg e3 = d_cfg e2)
      (E3s : d_sched32 e3 = d_sched32 e2)
      (E3n : d_alloc_n e3 = d_alloc_n e2)
      (E3o : d_out_bytes e3 = d_out_bytes e2)
      (E3l : d_live e3 = d_live e2)
      (y3 : Z)
      (e4 : DS)
      (EU3 : u8D e3 = (y3, e4))
      (E4a : d_arena e4 = d_arena e3)
      (E4h : d_h e4 = d_h e3)
      (E4t : d_t e4 = d_t e3)
      (E4b : d_blocks e4 = d_blocks e3)
      (E4p : d_prog e4 = d_prog e3)
      (E4c : d_cfg e4 = d_cfg e3)
      (E4s : d_sched32 e4 = d_sched32 e3)
      (E4n : d_alloc_n e4 = d_alloc_n e3)
      (E4o : d_out_bytes e4 = d_out_bytes e3)
      (E4l : d_live e4 = d_live e3)
      (y4 : Z)
      (e5 : DS)
      (EU4 : u8D e4 = (y4, e5))
      (E5a : d_arena e5 = d_arena e4)
      (E5h : d_h e5 = d_h e4)
      (E5t : d_t e5 = d_t e4)
      (E5b : d_blocks e5 = d_blocks e4)
      (E5p : d_prog e5 = d_prog e4)
      (E5c : d_cfg e5 = d_cfg e4)
      (E5s : d_sched32 e5 = d_sched32 e4)
      (E5n : d_alloc_n e5 = d_alloc_n e4)
      (E5o : d_out_bytes e5 = d_out_bytes e4)
      (E5l : d_live e5 = d_live e4)
      (y5 : Z)
      (e6 : DS)
      (EU5 : u8D e5 = (y5, e6)),
    let c6 : vmc := uv1 (uv1 (uv1 (uv1 (uv1 (uv1 cg1))))) in
    forall (E6a : d_arena e6 = d_arena e5)
      (E6h : d_h e6 = d_h e5)
      (E6t : d_t e6 = d_t e5)
      (E6b : d_blocks e6 = d_blocks e5)
      (E6p : d_prog e6 = d_prog e5)
      (E6c : d_cfg e6 = d_cfg e5)
      (E6s : d_sched32 e6 = d_sched32 e5)
      (E6n : d_alloc_n e6 = d_alloc_n e5)
      (E6o : d_out_bytes e6 = d_out_bytes e5)
      (E6l : d_live e6 = d_live e5)
      (m5 : mem),
    let S5W : word := Z_to_bv 64 (Z.of_N 18) in
    forall (ZB5 : rw_cells psegs m5 (A + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])
      (Y0R : 0 <= y0 < 256)
      (Y1R : 0 <= y1 < 256)
      (Y2R : 0 <= y2 < 256)
      (Y3R : 0 <= y3 < 256)
      (Y4R : 0 <= y4 < 256)
      (Y5R : 0 <= y5 < 256),
    let emZ : Z := (y0 + 256 * y1) mod 257 in
    forall (EMR : 0 <= emZ < 257)
      (EMN : (Z.to_N (y0 + 256 * y1) mod 257)%N = Z.to_N emZ)
      (IB15 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB25 : ac_cfg F + zlength (d_cfg e6) <= ac_pay F)
      (IB35 : ac_pay F + zlength (d_prog e6) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (MF6 : mf 0 dg1 e6)
      (CUR6 : d_pc e6 <= d_fe e6),
    let QA : Z * DS -> PState -> machine_state -> Prop := fun (r : Z * DS) (st' : PState) (ms' : machine_state) => implM psegs (accountD (Z.of_N 18) r.1 r.2) st' (arm_postP librep hp F 18 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms' in
    forall (NOTV : forall a : Z, in_block (ac_lb F ++ LA5 ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2 ^ 64)
      (eokE : bool)
      (dE : DS)
      (mE : mem)
      (cE : vmc)
      (LAE : list block)
      (pe : Z)
      (MFE : mf 0 e6 dE)
      (BKE : forall a : Z, 0 <= a < 2 ^ 64 -> in_block (ac_lb F ++ LA5 ++ LBL2) a -> mE (wa a) = m5 (wa a))
      (CASEE : eokE = false /\ dE = e6 /\ cE = c6 /\ LAE = LA5 /\ pe = 0 \/ eokE = true /\ emZ <> 0 /\ exists (pb : bptr) (Ab : Z), dE = zgrant e6 pb (16 + emZ) /\ cE = zgrow_c c6 Ab (16 + emZ) /\ LAE = (pb, Ab, 16 + emZ) :: LA5 /\ pe = Ab + 16 /\ rblock_range Ab (16 + emZ) /\ rw_cells psegs mE (Ab + 16) [CB (Z.to_nat emZ) (repeat (Z_to_bv 8 0) (Z.to_nat emZ))])
      (IB1E : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2E : ac_cfg F + zlength (d_cfg dE) <= ac_pay F)
      (IB3E : ac_pay F + zlength (d_prog dE) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (PER : 0 <= pe < 2 ^ 64)
      (CURE : d_pc dE <= d_fe dE),
    let nmZ : Z := (y2 + 256 * y3) mod 129 in
    forall (NMR : 0 <= nmZ < 129)
      (NMN : (Z.to_N (y2 + 256 * y3) mod 129)%N = Z.to_N nmZ)
      (NOTVE : forall a : Z, in_block (ac_lb F ++ LAE ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2 ^ 64)
      (nokN : bool)
      (dN : DS)
      (mN : mem)
      (cN : vmc)
      (LAN : list block)
      (pn : Z)
      (MFN : mf 0 dE dN)
      (BKN : forall a : Z, 0 <= a < 2 ^ 64 -> in_block (ac_lb F ++ LAE ++ LBL2) a -> mN (wa a) = mE (wa a))
      (CASEN : nokN = false /\ dN = dE /\ cN = cE /\ LAN = LAE /\ pn = 0 \/ nokN = true /\ nmZ <> 0 /\ exists (pb : bptr) (Ab : Z), dN = zgrant dE pb (16 + nmZ) /\ cN = zgrow_c cE Ab (16 + nmZ) /\ LAN = (pb, Ab, 16 + nmZ) :: LAE /\ pn = Ab + 16 /\ rblock_range Ab (16 + nmZ) /\ rw_cells psegs mN (Ab + 16) [CB (Z.to_nat nmZ) (repeat (Z_to_bv 8 0) (Z.to_nat nmZ))])
      (IB1N : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2N : ac_cfg F + zlength (d_cfg dN) <= ac_pay F)
      (IB3N : ac_pay F + zlength (d_prog dN) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (PNR : 0 <= pn < 2 ^ 64)
      (CURN : d_pc dN <= d_fe dN),
    let cmZ : Z := (y4 + 256 * y5) mod 129 in
    forall (CMR : 0 <= cmZ < 129)
      (CMN : (Z.to_N (y4 + 256 * y5) mod 129)%N = Z.to_N cmZ),
    let KC : bool -> MD PState bptr zt zobj Z := fun cok : bool => hid <- ZArmsGen.hd_new {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eokE then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eokE then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nokN then Some (repeatN (Z.to_N nmZ) 0) else None; gzh_name_max := if nokN then Z.of_N (Z.to_N nmZ) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N cmZ) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N cmZ) else 0; gzh_hcrc := 0; gzh_done := 0 |};; ZArmsGen.ib_put hid {| ib_extra := gzh_extra {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eokE then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eokE then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nokN then Some (repeatN (Z.to_N nmZ) 0) else None; gzh_name_max := if nokN then Z.of_N (Z.to_N nmZ) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N cmZ) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N cmZ) else 0; gzh_hcrc := 0; gzh_done := 0 |}; ib_name := gzh_name {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eokE then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eokE then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nokN then Some (repeatN (Z.to_N nmZ) 0) else None; gzh_name_max := if nokN then Z.of_N (Z.to_N nmZ) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N cmZ) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N cmZ) else 0; gzh_hcrc := 0; gzh_done := 0 |}; ib_comm := gzh_comment {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eokE then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eokE then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nokN then Some (repeatN (Z.to_N nmZ) 0) else None; gzh_name_max := if nokN then Z.of_N (Z.to_N nmZ) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N cmZ) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N cmZ) else 0; gzh_hcrc := 0; gzh_done := 0 |} |};;; (let '(st', rc, h') := InflateApi2.inflateGetHeader_m ist hid {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eokE then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eokE then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nokN then Some (repeatN (Z.to_N nmZ) 0) else None; gzh_name_max := if nokN then Z.of_N (Z.to_N nmZ) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N cmZ) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N cmZ) else 0; gzh_hcrc := 0; gzh_done := 0 |} in ZArmsGen.hd_put hid h';;; ZArmsGen.hstore slot K_INF (ZO_inf z st') hnv;;; znote ps_so set_so_ps (s "inf_header wb=" ++ sdecZ (WB_OF hnv) ++ s " emax=" ++ udecZ (if eokE then Z.of_N (Z.to_N emZ) else 0) ++ s " nmax=" ++ udecZ (if nokN then Z.of_N (Z.to_N nmZ) else 0) ++ s " cmax=" ++ udecZ (if cok then Z.of_N (Z.to_N cmZ) else 0) ++ s " rc=" ++ sdecZ rc ++ nl);;; (if rc =? Z_OK then t <- tget;; tput (zt_set_ihdr t hid);;; ret DSL_OK else ret DSL_LIBERR)) in
    let MSC : Z -> mem -> machine_state -> Prop := fun (pc : Z) (mC : mem) (ms : machine_state) => exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word, ms = MS (mkR ra (Z_to_bv 64 (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 pe) (Z_to_bv 64 emZ) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 U_IH_C129V) (Z_to_bv 64 nmZ) (Z_to_bv 64 pv) (Z_to_bv 64 cmZ) (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 s11 t3 t4 t5 t6) FR2 (Z_to_bv 64 U_IH_FILL) fc2 None mC (seg_rom psegs) in
    forall (NOTVN : forall a : Z, in_block (ac_lb F ++ LAN ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2 ^ 64)
      (cokC : bool)
      (dC : DS)
      (stC : PState)
      (msC : machine_state)
      (JC : ihJ F m d2 c2 LA2 dN cN LAN LBL2 mN cmZ S5W (Z_to_bv 64 hnv) MSC cokC dC stC msC),
    implM psegs (KC cokC dC) stC QA msC.
  Proof.
    intros F d ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 m AOK scr SB0 sc2 SB1 hl loc SBL NOK NLE NSK NB0 IB1 IB2 IB3 A16 CE ALO AAB AB47 AL AH RM1 RM2 RM3 SPL SPH h2 SH2 IB11 IB21 IB31 slot hnv z ist d2 FR2 fc2 m2 c2 pv FRM2 MF2 PVP SLT HNR NTH PWSL LA2 LBL2 CH2 IB12 IB22 IB32 PVR PC2 p A LIVE cg1 dg1 LA5 BA1 BA2 BA3 BA4 BA5 MFg1 PAYPg PTOPg Fg1 Fg2 PLOg y0 e1 EU0 E1a E1h E1t E1b E1p E1c E1s E1n E1o E1l y1 e2 EU1 E2a E2h E2t E2b E2p E2c E2s E2n E2o E2l y2 e3 EU2 E3a E3h E3t E3b E3p E3c E3s E3n E3o E3l y3 e4 EU3 E4a E4h E4t E4b E4p E4c E4s E4n E4o E4l y4 e5 EU4 E5a E5h E5t E5b E5p E5c E5s E5n E5o E5l y5 e6 EU5 c6 E6a E6h E6t E6b E6p E6c E6s E6n E6o E6l m5 S5W ZB5 Y0R Y1R Y2R Y3R Y4R Y5R emZ EMR EMN IB15 IB25 IB35 MF6 CUR6 QA NOTV eokE dE mE cE LAE pe MFE BKE CASEE IB1E IB2E IB3E PER CURE nmZ NMR NMN NOTVE nokN dN mN cN LAN pn MFN BKN CASEN IB1N IB2N IB3N PNR CURN cmZ CMR CMN KC MSC NOTVN cokC dC stC msC JC.
    destruct JC as (mC & cC & LAC & pc & MSCh & MCC & DIC & MFC & PRC & PINC & HNCc & S144C & BKC & CASEC).
    destruct MSCh as (ra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & s103 & s113 & t33 & t43 & t53 & t63 & ->).
    pose proof MCC as (LAC' & LBLC' & errvC & VC & RELC & WFC & BANDC & CHC & SCRC & HPC & (ELAC & ELBLC & LRC) & AEFC & SOC & PAYC & CFGC
                       & IB1C & IB2C & IB3C & ERRC & UPC & URC & MEMC & STC & AUXC).
    subst LAC' LBLC'.
    assert (PCR : 0 <= pc < 2^64).
    { destruct CASEC as [(_ & _ & _ & _ & EP)|(_ & _ & pb & Ab & _ & _ & _ & EP & RB & _)]; rewrite EP; [clear; lia|].
      pose proof RB as (RB1 & RB2 & RB3 & RB4 & RB5). clear - RB1 RB2 RB3 RB4 RB5 AH. lia. }
    (* the arena lists grow by the granted blocks only *)
    assert (INE : forall b, In b LA5 -> In b LAE).
    { intros b Hb. destruct CASEE as [(_ & _ & _ & EL & _)|(_ & _ & pb' & Ab' & _ & _ & EL & _)]; rewrite EL; [exact Hb| right; exact Hb]. }
    assert (INN : forall b, In b LAE -> In b LAN).
    { intros b Hb. destruct CASEN as [(_ & _ & _ & EL & _)|(_ & _ & pb' & Ab' & _ & _ & EL & _)]; rewrite EL; [exact Hb| right; exact Hb]. }
    assert (INC : forall b, In b LAN -> In b LAC).
    { intros b Hb. destruct CASEC as [(_ & _ & _ & EL & _)|(_ & _ & pb' & Ab' & _ & _ & EL & _)]; rewrite EL; [exact Hb| right; exact Hb]. }
    (* a byte of an arena block at mC is the byte the block had when it was the newest *)
    assert (EQN : forall a, 0 <= a < 2^64 -> in_block LAN a -> mC (wa a) = mN (wa a)).
    { intros a Ha (b & Hb & Hr). apply BKC; [exact Ha|]. exists b. split; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact Hr]. }
    assert (EQE : forall a, 0 <= a < 2^64 -> in_block LAE a -> mC (wa a) = mE (wa a)).
    { intros a Ha (b & Hb & Hr). rewrite (EQN a Ha ltac:(exists b; split; [apply INN; exact Hb| exact Hr])). apply BKN; [exact Ha|].
      exists b. split; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact Hr]. }
    assert (EQ5 : forall a, 0 <= a < 2^64 -> in_block LA5 a -> mC (wa a) = m5 (wa a)).
    { intros a Ha (b & Hb & Hr). rewrite (EQE a Ha ltac:(exists b; split; [apply INE; exact Hb| exact Hr])). apply BKE; [exact Ha|].
      exists b. split; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact Hr]. }
    (* the header's zero cells at mC *)
    assert (ZBC : rw_cells psegs mC (A + 16) [CB 80 (repeat (Z_to_bv 8 0) 80)]).
    { eapply rw_cells_eqonU; [exact ZB5|]. intros a Ha. cbn in Ha. apply EQ5; [clear - Ha BA1 BA2 BA3 BA4 BA5 AH; lia|].
      exists (p, A, 16 + 80). split; [unfold LA5; left; reflexivity| cbn; clear - Ha; lia]. }
    (* ==== +0x247c: the alignment guard, the header's fields, inflateGetHeader(s7, s4) ==== *)
    apply implM_prefix'.
    eapply (uih_s14 _ (ac_sp F) (A + 16) pv pe pn pc emZ nmZ cmZ mC FR2 fc2);
      [ exact SPL| exact SPH| clear - BA1; lia| clear - BA2; Z.div_mod_to_equations; lia| clear - BA4 AH; lia
      | exact PVR| exact PER| exact PNR| exact PCR| exact EMR| exact NMR| exact CMR| exact MEMC| exact ZBC|].
    intros mF emx nmx cmx Eemx Enmx Ecmx HCF MUF WMF MIF. apply evt_done.
    unfold KC. cbv beta zeta.
    (* ==== the model's header steps: hd_new ; ib_put ; inflateGetHeader_m ; hd_put ; hstore ==== *)
    match goal with |- implM _ (bindD (ZArmsGen.hd_new ?hh) _ _) _ _ _ => set (g := hh) end.
    apply implMD_hd_newIH. cbv beta.
    apply implMD_ib_putIH. cbv beta.
    destruct (InflateApi2.inflateGetHeader_m ist (zt_next_hid (d_t dC)) g) as [[ist' rcv] h'] eqn:EGH.
    apply implMD_hd_putIH. cbv beta.
    apply implMD_modify_bind. cbv beta.
    (* ---- the model's state after the header steps is the site's igethdr_d ---- *)
    assert (EGH' : igethdr_res dC g ist = (ist', rcv, h')) by (unfold igethdr_res, igethdr_hid; exact EGH).
    match goal with |- implM _ (?ff ?dd) _ _ _ =>
      assert (ED : igethdr_d dC g slot z ist hnv = dd) by (unfold igethdr_d; rewrite EGH'; reflexivity) end.
    rewrite <- ED. clear ED.
    (* ---- the arm's grants [pre] in front of the pre-grant list LA2 (the three joins' outcomes) ---- *)
    assert (B5L : LA5 = [(p, A, 16 + 80)] ++ LA2) by reflexivity.
    assert (B5A : d_arena e6 = pin_names [(p, A, 16 + 80)] ++ d_arena d2) by (rewrite E6a, E5a, E4a, E3a, E2a, E1a; reflexivity).
    assert (B5H : d_h e6 = d_h d2) by (rewrite E6h, E5h, E4h, E3h, E2h, E1h; reflexivity).
    assert (B5T : d_t e6 = d_t d2) by (rewrite E6t, E5t, E4t, E3t, E2t, E1t; reflexivity).
    assert (B5B : d_blocks e6 = d_blocks d2) by (rewrite E6b, E5b, E4b, E3b, E2b, E1b; reflexivity).
    assert (B5P : pws c6 = pws c2) by reflexivity.
    destruct (gstep_ofU e6 dE d2 c6 cE c2 LA5 LAE LA2 [(p, A, 16 + 80)] emZ eokE pe
                (fun Ab => rw_cells psegs mE (Ab + 16) [CB (Z.to_nat emZ) (repeat (Z_to_bv 8 0) (Z.to_nat emZ))]) (p, A, 16 + 80)
                B5L B5A B5H B5T B5B B5P CASEE) as (preE & eb & LEE & AEE & HEE & TEE & BEE & PEE & GSE & ZBE).
    destruct (gstep_ofU dE dN d2 cE cN c2 LAE LAN LA2 preE nmZ nokN pn
                (fun Ab => rw_cells psegs mN (Ab + 16) [CB (Z.to_nat nmZ) (repeat (Z_to_bv 8 0) (Z.to_nat nmZ))]) (p, A, 16 + 80)
                LEE AEE HEE TEE BEE PEE CASEN) as (preN & nb & LNN & ANN & HNN2 & TNN & BNN & PNN & GSN & ZBN).
    destruct (gstep_ofU dN dC d2 cN cC c2 LAN LAC LA2 preN cmZ cokC pc
                (fun Ab => rw_cells psegs mC (Ab + 16) [CB (Z.to_nat cmZ) (repeat (Z_to_bv 8 0) (Z.to_nat cmZ))]) (p, A, 16 + 80)
                LNN ANN HNN2 TNN BNN PNN CASEC) as (preC & cb & LCC & ACC & HCC & TCC & BCC & PWC & GSC & ZBCc).
    assert (SUFC : exists l1, preC = l1 ++ preN) by (destruct GSC as [(_ & -> & _)|(_ & -> & _)]; [exists []; reflexivity| exists [cb]; reflexivity]).
    assert (SUFN : exists l1, preN = l1 ++ preE) by (destruct GSN as [(_ & -> & _)|(_ & -> & _)]; [exists []; reflexivity| exists [nb]; reflexivity]).
    assert (SUFE : exists l1, preE = l1 ++ [(p, A, 16 + 80)]) by (destruct GSE as [(_ & -> & _)|(_ & -> & _)]; [exists []; reflexivity| exists [eb]; reflexivity]).
    destruct SUFC as (lC & ESC). destruct SUFN as (lN & ESN). destruct SUFE as (lE & ESE).
    assert (HBE5 : In (p, A, 16 + 80) preE) by (rewrite ESE; apply in_or_app; right; left; reflexivity).
    assert (HBN5 : In (p, A, 16 + 80) preN) by (rewrite ESN; apply in_or_app; right; exact HBE5).
    assert (HBpre : In (p, A, 16 + 80) preC) by (rewrite ESC; apply in_or_app; right; exact HBN5).
    assert (EBE : eokE = true -> In eb preE).
    { intros ET. destruct GSE as [(EF & _)|(_ & EPE & _)]; [rewrite ET in EF; discriminate EF| rewrite EPE; left; reflexivity]. }
    assert (NBN : nokN = true -> In nb preN).
    { intros NT. destruct GSN as [(NF & _)|(_ & EPN & _)]; [rewrite NT in NF; discriminate NF| rewrite EPN; left; reflexivity]. }
    assert (CBC : cokC = true -> In cb preC).
    { intros CT. destruct GSC as [(CF & _)|(_ & EPC & _)]; [rewrite CT in CF; discriminate CF| rewrite EPC; left; reflexivity]. }
    assert (EBin : eokE = true -> In eb preC) by (intros ET; rewrite ESC, ESN; apply in_or_app; right; apply in_or_app; right; exact (EBE ET)).
    assert (NBin : nokN = true -> In nb preC) by (intros NT; rewrite ESC; apply in_or_app; right; exact (NBN NT)).
    assert (INC' : forall b, In b preC -> In b LAC) by (intros b Hb; rewrite LCC; apply in_or_app; left; exact Hb).
    assert (NDC : List.NoDup (map blk_id LAC)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPC) as N0. rewrite !map_app in N0.
      apply NoDup_app_remove_l in N0. apply NoDup_app_remove_r in N0. exact N0. }
    assert (EB0 : forall b, In b LAC -> 0 < blk_addr b /\ blk_addr b + blk_size b <= ATOP).
    { intros b Hb. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPC ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
        as (Q1 & _ & _ & Q4 & _). split; [exact Q1| exact Q4]. }
    (* the three buffers apart from the header block and from each other *)
    assert (DEH : eokE = true -> eb <> (p, A, 16 + 80)).
    { intros ET. destruct GSE as [(EF & _)|(_ & EPE & _)]; [rewrite ET in EF; discriminate EF|].
      apply (nd_neU LAC (lC ++ lN) ((p, A, 16 + 80) :: LA2) eb (p, A, 16 + 80) NDC); [| left; reflexivity].
      rewrite LCC, ESC, ESN, EPE, <- !app_assoc. reflexivity. }
    assert (DNH : nokN = true -> nb <> (p, A, 16 + 80) /\ (eokE = true -> nb <> eb)).
    { intros NT. destruct GSN as [(NF & _)|(_ & EPN & _)]; [rewrite NT in NF; discriminate NF|].
      assert (L : LAC = lC ++ nb :: (preE ++ LA2)) by (rewrite LCC, ESC, EPN, <- !app_assoc; reflexivity).
      split; [apply (nd_neU LAC lC (preE ++ LA2) nb _ NDC L); apply in_or_app; left; exact HBE5|].
      intros ET. apply (nd_neU LAC lC (preE ++ LA2) nb _ NDC L). apply in_or_app; left. exact (EBE ET). }
    assert (DCH : cokC = true -> cb <> (p, A, 16 + 80) /\ (eokE = true -> cb <> eb) /\ (nokN = true -> cb <> nb)).
    { intros CT. destruct GSC as [(CF & _)|(_ & EPC & _)]; [rewrite CT in CF; discriminate CF|].
      assert (L : LAC = [] ++ cb :: (preN ++ LA2)) by (rewrite LCC, EPC; reflexivity).
      split; [apply (nd_neU LAC [] (preN ++ LA2) cb _ NDC L); apply in_or_app; left; exact HBN5|].
      split; [intros ET; apply (nd_neU LAC [] (preN ++ LA2) cb _ NDC L); apply in_or_app; left; rewrite ESN; apply in_or_app; right; exact (EBE ET)|].
      intros NT. apply (nd_neU LAC [] (preN ++ LA2) cb _ NDC L). apply in_or_app; left. exact (NBN NT). }
    (* the caps the machine stored are the model's *)
    assert (EMXe : emx = (if eokE then Z.of_N (Z.to_N emZ) else 0)).
    { rewrite Eemx. destruct GSE as [(EF & _ & EP0)|(ET & _ & EPA & _)]; [rewrite EF, EP0; reflexivity|].
      rewrite ET, Z2N.id by (clear - EMR; lia). destruct (EB0 eb (INC' _ (EBin ET))) as [Q1 _].
      replace (pe =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite EPA; clear - Q1; lia). reflexivity. }
    assert (NMXe : nmx = (if nokN then Z.of_N (Z.to_N nmZ) else 0)).
    { rewrite Enmx. destruct GSN as [(NF & _ & NP0)|(NT & _ & NPA & _)]; [rewrite NF, NP0; reflexivity|].
      rewrite NT, Z2N.id by (clear - NMR; lia). destruct (EB0 nb (INC' _ (NBin NT))) as [Q1 _].
      replace (pn =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite NPA; clear - Q1; lia). reflexivity. }
    assert (CMXe : cmx = (if cokC then Z.of_N (Z.to_N cmZ) else 0)).
    { rewrite Ecmx. destruct GSC as [(CF & _ & CP0)|(CT & _ & CPA & _)]; [rewrite CF, CP0; reflexivity|].
      rewrite CT, Z2N.id by (clear - CMR; lia). destruct (EB0 cb (INC' _ (CBC CT))) as [Q1 _].
      replace (pc =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite CPA; clear - Q1; lia). reflexivity. }
    rewrite EMXe, NMXe, CMXe in HCF |- *.
    (* ---- the opened invariant at mF (the struct stores lie in the header block's payload) ---- *)
    destruct (heap_frameU F dC stC mC mF cC LAC LBL2 errvC (p, A, 16 + 80) (A + 16) (A + 16 + 80) AOK (INC' _ HBpre)
                ltac:(cbn [blk_size snd]; clear; lia) ltac:(cbn [blk_addr fst snd]; clear; lia) ltac:(clear; lia)
                ltac:(cbn [blk_addr blk_size fst snd]; clear; lia)
                MUF WMF VC BANDC CHC SCRC HPC AEFC SOC PAYC CFGC IB1C IB2C IB3C ERRC UPC URC STC AUXC)
      as (VF & BANDF & CHF & SCRF & HPF & AEFF & SOF & PAYF & CFGF & ERRF & UPF & URF & STF & AUXF).
    rewrite LCC in CHF, SCRF, HPF.
    assert (HBL : In (p, A, 16 + 80) (ac_lb F ++ LAC ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; exact (INC' _ HBpre)).
    assert (OUTH : forall b a, In b (ac_lb F ++ LAC ++ LBL2) -> b <> (p, A, 16 + 80) -> blk_addr b <= a < blk_addr b + blk_size b ->
                   mF (wa a) = mC (wa a)).
    { intros b a Hb NE Ha. destruct (blk_apartU _ _ _ _ _ HPC HBL Hb) as [E|DJ]; [contradiction|]. cbn [blk_addr blk_size fst snd] in DJ.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPC Hb) as (Q1 & _ & _ & Q4 & _).
      apply MUF. rewrite wa_unsigned by (clear - Ha Q1 Q4 AH; lia). cbn [outside]. split; [| exact I]. clear - DJ Ha. lia. }
    (* the pinned relation at mF *)
    assert (PINF : librep mF d2 (pws cC) LA2 LBL2).
    { rewrite PWC. eapply LR_FRAME; [exact PINC| | eapply arena_chain_blocks_of; exact CH2].
      assert (NDL : List.NoDup (map blk_id (preC ++ (LA2 ++ LBL2)))).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPC) as N0. rewrite LCC, <- app_assoc in N0. rewrite map_app in N0.
        exact (NoDup_app_remove_l _ _ N0). }
      intros a [(b & Hb & Hr)|[(b & Hb & Hr)|Hw]].
      - apply (OUTH b a); [apply in_or_app; right; apply in_or_app; right; exact Hb| | exact Hr].
        intros E. apply (nodup_map_split blk_id preC (LA2 ++ LBL2) (p, A, 16 + 80) b NDL HBpre); [apply in_or_app; right; exact Hb| rewrite E; reflexivity].
      - apply In_lib_arena in Hb.
        apply (OUTH b a); [apply in_or_app; right; apply in_or_app; left; rewrite LCC; apply in_or_app; right; exact Hb| | exact Hr].
        intros E. apply (nodup_map_split blk_id preC (LA2 ++ LBL2) (p, A, 16 + 80) b NDL HBpre); [apply in_or_app; left; exact Hb| rewrite E; reflexivity].
      - apply MUF. unfold PLIB_W_LO, PLIB_W_HI in Hw. rewrite wa_unsigned by (clear - Hw; lia). cbn [outside]. split; [| exact I].
        clear - Hw BA4 BA5 AL. lia. }
    (* the three optional buffers' zeros at mF *)
    assert (ZTR : forall (b : block) (k : Z) (mX : mem), In b LAC -> b <> (p, A, 16 + 80) -> 16 + k <= blk_size b -> 0 <= k ->
               (forall a, blk_addr b + 16 <= a < blk_addr b + 16 + k -> mC (wa a) = mX (wa a)) ->
               rw_cells psegs mX (blk_addr b + 16) [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))] ->
               rw_cells psegs mF (blk_addr b + 16) [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))]).
    { intros b k mX Hb NE S K EQ Z0. eapply rw_cells_eqonU; [exact Z0|]. intros a Ha. cbn [cells_size csize] in Ha.
      rewrite ?Nat.add_0_r, Z2Nat.id in Ha by exact K.
      rewrite <- (EQ a Ha). apply (OUTH b a); [apply in_or_app; right; apply in_or_app; left; exact Hb| exact NE| clear - Ha S; lia]. }
    assert (HBE : hbufO mF preC (if eokE then Some (repeatN (Z.to_N emZ) 0) else None) eb pe).
    { unfold hbufO. destruct GSE as [(EF & _ & EP0)|(ET & EPE & EPA & ESZ & _)]; [rewrite EF; exact EP0|].
      rewrite ET. destruct (zeros_repeatN_IH emZ ltac:(clear - EMR; lia)) as [ZLn ZMp]. rewrite ZLn, ZMp.
      split; [exact (EBin ET)|]. split; [exact EPA|]. split; [rewrite ESZ, Z2Nat.id by (clear - EMR; lia); clear; lia|].
      split.
      { rewrite EPA. apply (ZTR eb emZ mE); [exact (INC' _ (EBin ET))| exact (DEH ET)| rewrite ESZ; clear; lia| clear - EMR; lia| | exact (ZBE ET)].
        intros a Ha. destruct (EB0 eb (INC' _ (EBin ET))) as [Q1 Q4].
        assert (Ra : 0 <= a < 2^64) by (clear - Ha Q1 Q4 ESZ AH; lia).
        assert (Rb : blk_addr eb <= a < blk_addr eb + blk_size eb) by (clear - Ha ESZ; lia).
        rewrite (BKC a Ra); [| exists eb; split; [apply in_or_app; right; apply in_or_app; left; rewrite LNN; apply in_or_app; left;
                                                   rewrite ESN; apply in_or_app; right; exact (EBE ET)| exact Rb]].
        apply BKN; [exact Ra|]. exists eb.
        split; [apply in_or_app; right; apply in_or_app; left; rewrite LEE; apply in_or_app; left; exact (EBE ET)| exact Rb]. }
      split; [apply bytes_repeatN_IH| rewrite Z2Nat.id by (clear - EMR; lia); clear - EMR; lia]. }
    assert (HBN : hbufO mF preC (if nokN then Some (repeatN (Z.to_N nmZ) 0) else None) nb pn).
    { unfold hbufO. destruct GSN as [(NF & _ & NP0)|(NT & EPN & NPA & NSZ & _)]; [rewrite NF; exact NP0|].
      rewrite NT. destruct (zeros_repeatN_IH nmZ ltac:(clear - NMR; lia)) as [ZLn ZMp]. rewrite ZLn, ZMp.
      split; [exact (NBin NT)|]. split; [exact NPA|]. split; [rewrite NSZ, Z2Nat.id by (clear - NMR; lia); clear; lia|].
      split.
      { rewrite NPA. apply (ZTR nb nmZ mN); [exact (INC' _ (NBin NT))| exact (proj1 (DNH NT))| rewrite NSZ; clear; lia| clear - NMR; lia| | exact (ZBN NT)].
        intros a Ha. destruct (EB0 nb (INC' _ (NBin NT))) as [Q1 Q4].
        assert (Ra : 0 <= a < 2^64) by (clear - Ha Q1 Q4 NSZ AH; lia).
        assert (Rb : blk_addr nb <= a < blk_addr nb + blk_size nb) by (clear - Ha NSZ; lia).
        apply BKC; [exact Ra|]. exists nb.
        split; [apply in_or_app; right; apply in_or_app; left; rewrite LNN; apply in_or_app; left; exact (NBN NT)| exact Rb]. }
      split; [apply bytes_repeatN_IH| rewrite Z2Nat.id by (clear - NMR; lia); clear - NMR; lia]. }
    assert (HBC : hbufO mF preC (if cokC then Some (repeatN (Z.to_N cmZ) 0) else None) cb pc).
    { unfold hbufO. destruct GSC as [(CF & _ & CP0)|(CT & EPC & CPA & CSZ & _)]; [rewrite CF; exact CP0|].
      rewrite CT. destruct (zeros_repeatN_IH cmZ ltac:(clear - CMR; lia)) as [ZLn ZMp]. rewrite ZLn, ZMp.
      split; [exact (CBC CT)|]. split; [exact CPA|]. split; [rewrite CSZ, Z2Nat.id by (clear - CMR; lia); clear; lia|].
      split.
      { rewrite CPA. apply (ZTR cb cmZ mC); [exact (INC' _ (CBC CT))| exact (proj1 (DCH CT))| rewrite CSZ; clear; lia| clear - CMR; lia| | exact (ZBCc CT)].
        intros a Ha. reflexivity. }
      split; [apply bytes_repeatN_IH| rewrite Z2Nat.id by (clear - CMR; lia); clear - CMR; lia]. }
    assert (NTHC : nthN slot (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite HCC; exact NTH).
    assert (X1EV : bv_unsigned (Z_to_bv 64 U_IH_RET_GH) mod 2 = 0) by (unfold U_IH_RET_GH; vm_compute; reflexivity).
    assert (EG : g = igethdr_g (if eokE then Some (repeatN (Z.to_N emZ) 0) else None) (if eokE then Z.of_N (Z.to_N emZ) else 0)
                               (if nokN then Some (repeatN (Z.to_N nmZ) 0) else None) (if nokN then Z.of_N (Z.to_N nmZ) else 0)
                               (if cokC then Some (repeatN (Z.to_N cmZ) 0) else None) (if cokC then Z.of_N (Z.to_N cmZ) else 0)) by reflexivity.
    (* ==== inflateGetHeader(strm, H) : igethdr_siteO_r2 ==== *)
    rewrite <- PWSL, <- PWC.
    apply implM_prefix'.
    eapply evt_cut.
    { eapply (igethdr_siteO_r2 F dC d2 stC mF cC LA2 preC LBL2 errvC
               (if eokE then Some (repeatN (Z.to_N emZ) 0) else None) (if nokN then Some (repeatN (Z.to_N nmZ) 0) else None)
               (if cokC then Some (repeatN (Z.to_N cmZ) 0) else None)
               (if eokE then Z.of_N (Z.to_N emZ) else 0) (if nokN then Z.of_N (Z.to_N nmZ) else 0) (if cokC then Z.of_N (Z.to_N cmZ) else 0)
               (p, A, 16 + 80) eb nb cb pe pn pc slot z ist hnv);
        [ exact AOK| exact VF| exact RELC| exact WFC| exact BANDF| exact CHF| exact SCRF| exact HPF| exact ACC| exact HCC| exact TCC| exact BCC
        | exact PINF| exact AEFF| exact SOF| exact PAYF| exact CFGF| exact IB1C| exact IB2C| exact IB3C| exact ERRF| exact UPF| exact URF| exact MIF
        | exact STF| exact AUXF| exact DIC| exact SLT| exact NTHC
        | apply opt_zeros_lenU; clear - EMR; lia| apply opt_zeros_lenU; clear - NMR; lia| apply opt_zeros_lenU; clear - CMR; lia
        | intros X; eapply (opt_posU _ _ _ _ _ _ _ GSE); [clear - EMR; lia| exact X]
        | intros X; eapply (opt_posU _ _ _ _ _ _ _ GSN); [clear - NMR; lia| exact X]
        | intros X; eapply (opt_posU _ _ _ _ _ _ _ GSC); [clear - CMR; lia| exact X]
        | apply opt_zeros_forallU| apply opt_zeros_forallU| apply opt_zeros_forallU
        | exact HBpre| reflexivity| apply hdrO_of_hcellsIH; try reflexivity; exact HCF| apply fits_igethdrU; [exact EMR| exact NMR| exact CMR]
        | exact HBE| exact HBN| exact HBC
        | intros X; exact (DEH (some_okU _ _ X))
        | intros X; destruct (DNH (some_okU _ _ X)) as [N1 N2]; split; [exact N1| intros Y; exact (N2 (some_okU _ _ Y))]
        | intros X; destruct (DCH (some_okU _ _ X)) as (N1 & N2 & N3); split; [exact N1| split; [intros Y; exact (N2 (some_okU _ _ Y))| intros Y; exact (N3 (some_okU _ _ Y))]]
        | exact X1EV| exact FRM2 ]. }
    intros ms11 PO11.
    destruct PO11 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc11 & m11 & Pn & -> & FRM11 & RCR11
                      & LRF11 & LRV11 & MC11 & DI11 & CLE & CLO & PR11).
    rewrite <- EG in RCR11, MC11, DI11, CLO |- *.
    rewrite (ret_pc_even U_IH_RET_GH) by (unfold U_IH_RET_GH; cbn; lia).
    assert (ERC : igethdr_rc dC g ist = rcv) by (unfold igethdr_rc; rewrite EGH'; reflexivity).
    rewrite ERC in RCR11 |- *.
    (* the arm's stack words at m11 (the struct stores are in the heap, the call keeps everything at/above SPF but V) *)
    assert (HNF : rw_cells psegs mF (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
    { eapply rw_cells_transport; [exact HNCc| exact MUF| exact WMF|]. cbn. split; [| exact I]. clear - BA4 CE ALO AL. lia. }
    assert (S144F : rw_cells psegs mF (ac_sp F + 144) [C8 S5W]).
    { eapply rw_cells_transport; [exact S144C| exact MUF| exact WMF|]. cbn. split; [| exact I]. clear - BA4 CE ALO AL. lia. }
    assert (HN11 : rw_cells psegs m11 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
    { eapply (rw_cells_presP_keepO F (winVP F) mF m11); [exact HNF| exact PR11| clear; lia| cbn; clear - SPH; lia|].
      intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X. lia. }
    assert (S14411 : rw_cells psegs m11 (ac_sp F + 144) [C8 S5W]).
    { eapply (rw_cells_presP_keepO F (winVP F) mF m11); [exact S144F| exact PR11| clear; lia| cbn; clear - SPH; lia|].
      intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X. lia. }
    assert (EMX32 : 0 <= (if eokE then Z.of_N (Z.to_N emZ) else 0) < 2^32) by (generalize (opt_capU eokE emZ 257 EMR); clear; lia).
    assert (NMX32 : 0 <= (if nokN then Z.of_N (Z.to_N nmZ) else 0) < 2^32) by (generalize (opt_capU nokN nmZ 129 NMR); clear; lia).
    assert (CMX32 : 0 <= (if cokC then Z.of_N (Z.to_N cmZ) else 0) < 2^32) by (generalize (opt_capU cokC cmZ 129 CMR); clear; lia).
    assert (WBR : -2^31 <= DslZlib.WB_OF hnv < 2^31) by (apply wb_rangeU; clear - HNR; lia).
    (* ==== +0x24d8: s7 := rc ; the header line's arguments ; jal dsl_note ==== *)
    eapply (uih_s15 _ (ac_sp F) hnv (if eokE then Z.of_N (Z.to_N emZ) else 0) (if nokN then Z.of_N (Z.to_N nmZ) else 0)
              (if cokC then Z.of_N (Z.to_N cmZ) else 0) (Z_to_bv 64 rcv) m11 FR2 fc11);
      [exact SPL| exact SPH| clear - EMX32; lia| clear - NMX32; lia| clear - CMX32; lia| exact HN11|].
    apply evt_done.
    (* the frame relation from the arm's entry to the header steps' state *)
    assert (CURC : d_pc dC <= d_fe dC) by (destruct DIC as [WC _ _ _ _ _]; pose proof (vw_cur _ WC) as X; clear - X; lia).
    assert (MFdC : mf 1 d dC).
    { replace 1 with (1 + 0 + 0 + 0 + 0 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF2| exact MFg1| clear; lia| clear; lia]
                                                                       | exact MF6| clear; lia| clear; lia]| exact MFE| clear; lia| clear; lia]
                                          | exact MFN| clear; lia| clear; lia]| exact MFC| clear; lia| clear; lia]. }
    assert (OB11 : d_out_bytes (igethdr_d dC g slot z ist hnv) + 239 < 2^63).
    { rewrite ob_igethdrU. pose proof (mf_out_bytes _ _ _ MFdC) as OBX. clear - OBX RM3. lia. }
    eapply implMD_bind.
    { eapply (note_siteG_r2 Pn hp LRF11 LRV11 TW F (ac_sp F) (igethdr_d dC g slot z ist hnv) stC m11 cC ZF_inf_header_wb _
                [PA_i (DslZlib.WB_OF hnv); PA_u (if eokE then Z.of_N (Z.to_N emZ) else 0); PA_u (if nokN then Z.of_N (Z.to_N nmZ) else 0);
                 PA_u (if cokC then Z.of_N (Z.to_N cmZ) else 0); PA_i rcv] U_IH_FMT [] []);
        [ exact AOK | exact MC11 | apply rw_cells_nilU; clear - SPH SPL; lia | cbn; clear; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
        | cbn [u64s map app]; apply bytes_at_nil; clear - SPH SPL; lia
        | vm_compute; reflexivity
        | cbn [app args_static_r2]; split; [apply li_argU; exact WBR|]; split; [apply lu_argU; exact EMX32|];
          split; [apply lu_argU; exact NMX32|]; split; [apply lu_argU; exact CMX32|]; split; [apply li_argU; exact RCR11| exact I]
        | unfold nl; apply zline_inf_headerIH; [exact WBR| exact EMX32| exact NMX32| exact CMX32| exact RCR11]
        | vm_compute; reflexivity
        | apply hdr_lineIH_len
        | apply hdr_lineIH_bytes
        | unfold zlength; cbn [length Z.of_nat]; clear; lia
        | exact OB11
        | exact FRM11 ]. }
    cbv beta. intros [] dn stn msn PO12.
    destruct PO12 as (nt0 & nt1 & nt2 & nt3 & nt4 & nt5 & nt6 & nt7 & nt8 & nt9 & nt10 & nt11 & nt12 & nt13 & nt14 & FR12 & fc12 & m12 & -> & FRM12
                      & Ed12 & MC12 & FRc12 & PR1112 & MU12 & WM12).
    cbn [snd] in Ed12. subst dn. cbn [snd] in MC12.
    rewrite (ret_pc_even U_IH_RET_NOTE) by (unfold U_IH_RET_NOTE; cbn; lia).
    set (l1 := s"inf_header wb=" ++ _ ++ _) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply hdr_lineIH_len).
    assert (DIn : dinv (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv))) by (apply PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB11| exact DI11]).
    assert (MFn : mf 2 d (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv))).
    { replace 2 with (1 + 0 + 1) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [exact MFdC| apply mf_igethdrU; exact CURC| clear; lia| clear; lia]
                       | apply PA_model.vnote_d_mf; [clear - LL1; lia| destruct (pcfe_igethdrU dC g slot z ist hnv) as [E1 E2]; rewrite E1, E2; exact CURC]
                       | clear; lia| clear; lia]. }
    (* the ihdr record cells at m12 (the statics, lr_statics of the closed relation) *)
    pose proof MC12 as (LA12 & LBL12 & errv12 & V12 & REL12 & WF12 & BAND12 & CH12 & SCR12 & HP12 & LR12 & AEF12 & SO12 & PAY12 & CFG12
                        & IB112 & IB212 & IB312 & ERR12 & UP12 & UR12 & MEMI12 & ST12 & AUX12).
    destruct (LR_STATICS _ _ _ _ _ (CLE _ _ _ _ _ LR12)) as (csS & SZS & CSS).
    destruct (rec_cells_ofU _ _ SZS CSS) as (w40 & w48 & w56 & w64 & w72 & w76 & w80 & w84 & REC12).
    destruct BAND12 as (af12 & rp12 & PC12).
    assert (DJN : forall a k, ac_sp F <= a -> a + k <= ac_sp F + 504 + 144 -> disjoint_from (noteW_G_r2 F (ac_sp F)) a k).
    { intros a k X Y. unfold noteW_G_r2, P_V_OFF. cbn [disjoint_from]. clear - X Y SPL. repeat split; lia. }
    assert (S14412 : rw_cells psegs m12 (ac_sp F + 144) [C8 S5W])
      by (eapply rw_cells_transport; [exact S14411| exact MU12| exact WM12| apply DJN; cbn; clear; lia]).
    assert (HN12 : rw_cells psegs m12 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)])
      by (eapply rw_cells_transport; [exact HN11| exact MU12| exact WM12| apply DJN; cbn; clear; lia]).
    assert (PRCF : presP F (W18 F) mC mF).
    { eapply (presP_heapU F stC LAC LBL2 mC mF _ (p, A, 16 + 80) (A + 16) (A + 16 + 80));
        [exact HPC| exact AOK| exact (INC' _ HBpre)| cbn [blk_addr fst snd]; clear; lia| cbn [blk_addr blk_size fst snd]; clear; lia| exact MUF| exact WMF]. }
    assert (PR012 : presP F (W18 F) m m12).
    { eapply presP_trans; [exact PRC|]. eapply presP_trans; [exact PRCF|].
      eapply presP_trans; [eapply presP_weakenO; [| exact PR11]; intros a X; left; left; exact X|].
      eapply presP_weakenO; [| exact PR1112]; intros a X; left; left; exact X. }
    (* ==== +0x2504: rc <> 0: s10 := 1 ; rc = 0: the ihdr record, s10 := 0 ; the arm registers ; on to +0x256c ==== *)
    apply implM_prefix'.
    eapply (uih_s16 _ (ac_sp F) (A + 16) pe pn pc (if eokE then Z.of_N (Z.to_N emZ) else 0) (if nokN then Z.of_N (Z.to_N nmZ) else 0)
              (if cokC then Z.of_N (Z.to_N cmZ) else 0) (ac_k F) af12 rp12 (Z_to_bv 64 rcv) S5W w40 w48 w56 w64 w72 w76 w80 w84 m12 FR12 fc12);
      [exact SPL| exact SPH| clear - BA1 BA4 AH; lia| exact PER| exact PNR| exact PCR| clear - EMX32; lia| clear - NMX32; lia| clear - CMX32; lia
      | exact MEMI12| exact PC12| exact S14412| exact REC12| |].
    - (* ======== rc <> Z_OK: no record; DSL_LIBERR ======== *)
      intros RN. apply uih_x. apply evt_done.
      assert (RNZ : (rcv =? Z_OK) = false) by (apply Z.eqb_neq; intros E; apply RN; rewrite E; vm_compute; reflexivity).
      rewrite RNZ. cbv iota beta. apply implMD_ret. apply evt_done. cbn [fst snd]. unfold QA. cbv beta.
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (ihdr_exitU F d (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv)) m m12 stn _ DSL_LIBERR scr sc2 loc h2 (Z_to_bv 64 hnv) S5W);
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_LIBERR; clear; lia| exact (minvc_weakenU _ _ hp F _ _ _ _ CLE MC12)| exact DIn
        | eapply mf_arm_frame; [exact MFn| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia]| exact SB0| exact SB1| exact SBL| exact SH2| exact PR012
        | exact HN12| exact S14412| exact FRM12].
    - (* ======== rc = Z_OK: the 48-byte ihdr record; ihdr := the header; DSL_OK ======== *)
      intros m13 R0 REC13 MU13 WM13 MI13. apply uih_x. apply evt_done.
      assert (RZ : rcv = 0).
      { rewrite Z_to_bv_unsigned in R0. unfold bv_wrap, bv_modulus in R0. change (2 ^ Z.of_N 64) with (2^64) in R0.
        clear - R0 RCR11. Z.div_mod_to_equations. lia. }
      assert (RZB : (rcv =? Z_OK) = true) by (rewrite RZ; reflexivity).
      rewrite RZB. cbv iota beta.
      unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify_bind. cbv beta.
      apply implMD_ret. apply evt_done. cbn [fst snd]. unfold QA. cbv beta.
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      assert (REC13' : rw_cells psegs m13 (PDSL_STATICS + 40)
                         [C8 (Z_to_bv 64 (A + 16)); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pc);
                          C4 (Z_to_bv 64 (if eokE then Z.of_N (Z.to_N emZ) else 0)); C4 (Z_to_bv 64 (if nokN then Z.of_N (Z.to_N nmZ) else 0));
                          C4 (Z_to_bv 64 (if cokC then Z.of_N (Z.to_N cmZ) else 0)); C4 (Z_to_bv 64 0)])
        by (eapply rw_cells_addrIH; [| exact REC13]; unfold PDSL_STATICS; reflexivity).
      assert (MU13' : munch [(PDSL_STATICS + 40, PDSL_STATICS + 88)] m12 m13) by (unfold PDSL_STATICS; exact MU13).
      assert (ETn : d_t (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv)) = d_t (igethdr_d dC g slot z ist hnv))
        by (destruct (PA_model.vnote_d_same true l1 (igethdr_d dC g slot z ist hnv)) as (_ & _ & E & _); exact E).
      pose proof (IgethdrCloseO.igethdr_close_ok_minvc librep hp Pn F _ stn m12 m13 _ _ (igethdr_hid dC g) (A + 16) pe pn pc _ _ _ AOK MC12 ETn CLO REC13' MU13' WM13 MI13)
        as MC13.
      assert (CURn : d_pc (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv)) <= d_fe (vnote_d_r2 true l1 (igethdr_d dC g slot z ist hnv)))
        by (destruct DIn as [Wn _ _ _ _ _]; pose proof (vw_cur _ Wn) as X; clear - X; lia).
      assert (PR013 : presP F (W18 F) m m13)
        by (eapply presP_trans; [exact PR012| exact (IgethdrCloseO.igethdr_close_presP hp Pn F _ stn m12 m13 _ (W18 F) AOK MC12 MU13' WM13)]).
      assert (DJR : forall a k, ac_sp F <= a -> disjoint_from [(PDSL_STATICS + 40, PDSL_STATICS + 88)] a k).
      { intros a k X. unfold PDSL_STATICS. cbn [disjoint_from]. split; [| exact I]. clear - X SPL. lia. }
      assert (HN13 : rw_cells psegs m13 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)])
        by (eapply rw_cells_transport; [exact HN12| exact MU13'| exact WM13| apply DJR; clear; lia]).
      assert (S14413 : rw_cells psegs m13 (ac_sp F + 144) [C8 S5W])
        by (eapply rw_cells_transport; [exact S14412| exact MU13'| exact WM13| apply DJR; clear; lia]).
      eapply (ihdr_exitU F d _ m m13 stn _ DSL_OK scr sc2 loc h2 (Z_to_bv 64 hnv) S5W);
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_OK; clear; lia| exact MC13| apply dinv_sd_tU; exact DIn
        | eapply mf_arm_frame; [eapply mf_trans; [exact MFn| apply mf_t0U; exact CURn| clear; lia| clear; lia]| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia]
        | exact SB0| exact SB1| exact SBL| exact SH2| exact PR013| exact HN13| exact S14413| exact FRM12].
  Qed.

  (** ihdr_stagesU: a tail of the core U_A18_core (src/U_A18_proof.v l.1833-2064) as a named Section lemma (      Qed in the
      gate): the hypotheses the tail uses, in context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma ihdr_stagesU :
    forall (F : actxP)
      (d : DS)
      (ra : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s10 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (m : mem)
      (AOK : pactx_ok F)
      (scr : list byte)
      (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr])
      (sc2 : list byte)
      (SB1 : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
      (hl : list byte)
      (loc : list byte)
      (SBL : rw_cells psegs m (ac_sp F + 1152) [CB 56 loc])
      (NOK : d_n_ok d < d_budget d)
      (NLE : d_n_liberr d < d_budget d)
      (NSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + 65536 <= ac_sp F)
      (AAB : ac_sp F + 1312 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (SPL : 458752 <= ac_sp F)
      (SPH : ac_sp F + 1312 <= 2 ^ 64),
    let h2 : list byte := firstn 232 (skipn 8 hl) in
    forall (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2])
      (IB11 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB21 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB31 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (slot : N)
      (hnv : Z)
      (z : zstrm)
      (ist : inflate_state)
      (d2 : DS)
      (FR2 : bvmap 5 word)
      (fc2 : bv 32)
      (m2 : mem)
      (c2 : vmc)
      (pv : Z)
      (FRM2 : frm0 fc2)
      (MF2 : mf 1 d d2)
      (PVP : 0 < pv < 2 ^ 64)
      (SLT : (slot < 16)%N)
      (HNR : 0 <= hnv < 2 ^ 64)
      (NTH : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      (PWSL : nthN slot (pws c2) 0 = pv)
      (LA2 : list block)
      (LBL2 : list block)
      (CH2 : arena_chain psegs m2 (mv_arena c2) (d_arena d2) LA2)
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (PVR : 0 <= pv < 2 ^ 64)
      (PC2 : d_pc d2 <= d_fe d2)
      (p : bptr)
      (A : Z)
      (LIVE : d_live d2 + (16 + 80) <= 4194304),
    let cg1 : vmc := zgrow_c c2 A (16 + 80) in
    let dg1 : DS := zgrant d2 p (16 + 80) in
    let LA5 : list (bptr * Z * Z) := (p, A, 16 + 80) :: LA2 in
    forall (BA1 : 0 < A)
      (BA2 : A mod 16 = 0)
      (BA3 : 0 <= 16 + 80)
      (BA4 : A + (16 + 80) <= ATOP)
      (BA5 : A + (16 + 80) <= 65536 \/ 458752 <= A)
      (MFg1 : mf 0 d2 dg1)
      (PAYPg : 0 < ac_pay F)
      (PTOPg : ac_pay F + zlength (d_prog dg1) <= ATOP)
      (Fg1 : mv_prog cg1 = ac_pay F)
      (Fg2 : mv_prog_len cg1 = zlength (d_prog dg1))
      (PLOg : mv_prog cg1 + mv_prog_len cg1 <= ac_sp F)
      (y0 : Z)
      (e1 : DS)
      (EU0 : u8D dg1 = (y0, e1))
      (E1a : d_arena e1 = d_arena dg1)
      (E1h : d_h e1 = d_h dg1)
      (E1t : d_t e1 = d_t dg1)
      (E1b : d_blocks e1 = d_blocks dg1)
      (E1p : d_prog e1 = d_prog dg1)
      (E1c : d_cfg e1 = d_cfg dg1)
      (E1s : d_sched32 e1 = d_sched32 dg1)
      (E1n : d_alloc_n e1 = d_alloc_n dg1)
      (E1o : d_out_bytes e1 = d_out_bytes dg1)
      (E1l : d_live e1 = d_live dg1)
      (y1 : Z)
      (e2 : DS)
      (EU1 : u8D e1 = (y1, e2))
      (E2a : d_arena e2 = d_arena e1)
      (E2h : d_h e2 = d_h e1)
      (E2t : d_t e2 = d_t e1)
      (E2b : d_blocks e2 = d_blocks e1)
      (E2p : d_prog e2 = d_prog e1)
      (E2c : d_cfg e2 = d_cfg e1)
      (E2s : d_sched32 e2 = d_sched32 e1)
      (E2n : d_alloc_n e2 = d_alloc_n e1)
      (E2o : d_out_bytes e2 = d_out_bytes e1)
      (E2l : d_live e2 = d_live e1)
      (y2 : Z)
      (e3 : DS)
      (EU2 : u8D e2 = (y2, e3))
      (E3a : d_arena e3 = d_arena e2)
      (E3h : d_h e3 = d_h e2)
      (E3t : d_t e3 = d_t e2)
      (E3b : d_blocks e3 = d_blocks e2)
      (E3p : d_prog e3 = d_prog e2)
      (E3c : d_cfg e3 = d_cfg e2)
      (E3s : d_sched32 e3 = d_sched32 e2)
      (E3n : d_alloc_n e3 = d_alloc_n e2)
      (E3o : d_out_bytes e3 = d_out_bytes e2)
      (E3l : d_live e3 = d_live e2)
      (y3 : Z)
      (e4 : DS)
      (EU3 : u8D e3 = (y3, e4))
      (E4a : d_arena e4 = d_arena e3)
      (E4h : d_h e4 = d_h e3)
      (E4t : d_t e4 = d_t e3)
      (E4b : d_blocks e4 = d_blocks e3)
      (E4p : d_prog e4 = d_prog e3)
      (E4c : d_cfg e4 = d_cfg e3)
      (E4s : d_sched32 e4 = d_sched32 e3)
      (E4n : d_alloc_n e4 = d_alloc_n e3)
      (E4o : d_out_bytes e4 = d_out_bytes e3)
      (E4l : d_live e4 = d_live e3)
      (y4 : Z)
      (e5 : DS)
      (EU4 : u8D e4 = (y4, e5))
      (E5a : d_arena e5 = d_arena e4)
      (E5h : d_h e5 = d_h e4)
      (E5t : d_t e5 = d_t e4)
      (E5b : d_blocks e5 = d_blocks e4)
      (E5p : d_prog e5 = d_prog e4)
      (E5c : d_cfg e5 = d_cfg e4)
      (E5s : d_sched32 e5 = d_sched32 e4)
      (E5n : d_alloc_n e5 = d_alloc_n e4)
      (E5o : d_out_bytes e5 = d_out_bytes e4)
      (E5l : d_live e5 = d_live e4)
      (y5 : Z)
      (e6 : DS)
      (EU5 : u8D e5 = (y5, e6)),
    let c6 : vmc := uv1 (uv1 (uv1 (uv1 (uv1 (uv1 cg1))))) in
    forall (E6a : d_arena e6 = d_arena e5)
      (E6h : d_h e6 = d_h e5)
      (E6t : d_t e6 = d_t e5)
      (E6b : d_blocks e6 = d_blocks e5)
      (E6p : d_prog e6 = d_prog e5)
      (E6c : d_cfg e6 = d_cfg e5)
      (E6s : d_sched32 e6 = d_sched32 e5)
      (E6n : d_alloc_n e6 = d_alloc_n e5)
      (E6o : d_out_bytes e6 = d_out_bytes e5)
      (E6l : d_live e6 = d_live e5)
      (m5 : mem),
    let S5W : word := Z_to_bv 64 (Z.of_N 18) in
    forall (ZB5 : rw_cells psegs m5 (A + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])
      (Y0R : 0 <= y0 < 256)
      (Y1R : 0 <= y1 < 256)
      (Y2R : 0 <= y2 < 256)
      (Y3R : 0 <= y3 < 256)
      (Y4R : 0 <= y4 < 256)
      (Y5R : 0 <= y5 < 256),
    let emZ : Z := (y0 + 256 * y1) mod 257 in
    forall (EMR : 0 <= emZ < 257)
      (EMN : (Z.to_N (y0 + 256 * y1) mod 257)%N = Z.to_N emZ)
      (IB15 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB25 : ac_cfg F + zlength (d_cfg e6) <= ac_pay F)
      (IB35 : ac_pay F + zlength (d_prog e6) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (MF6 : mf 0 dg1 e6)
      (CUR6 : d_pc e6 <= d_fe e6),
    let KE : bool -> MD PState bptr zt zobj Z := fun eok : bool => nok <- (if (Z.to_N (y2 + 256 * y3) mod 129 =? 0)%N then ret false else dsl_zalloc raw_malloc Lz (Z.to_N (y2 + 256 * y3) mod 129));; cok <- (if (Z.to_N (y4 + 256 * y5) mod 129 =? 0)%N then ret false else dsl_zalloc raw_malloc Lz (Z.to_N (y4 + 256 * y5) mod 129));; hid <- ZArmsGen.hd_new {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nok then Some (repeatN (Z.to_N (y2 + 256 * y3) mod 129) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N (y4 + 256 * y5) mod 129) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0; gzh_hcrc := 0; gzh_done := 0 |};; ZArmsGen.ib_put hid {| ib_extra := gzh_extra {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nok then Some (repeatN (Z.to_N (y2 + 256 * y3) mod 129) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N (y4 + 256 * y5) mod 129) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0; gzh_hcrc := 0; gzh_done := 0 |}; ib_name := gzh_name {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nok then Some (repeatN (Z.to_N (y2 + 256 * y3) mod 129) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N (y4 + 256 * y5) mod 129) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0; gzh_hcrc := 0; gzh_done := 0 |}; ib_comm := gzh_comment {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nok then Some (repeatN (Z.to_N (y2 + 256 * y3) mod 129) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N (y4 + 256 * y5) mod 129) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0; gzh_hcrc := 0; gzh_done := 0 |} |};;; (let '(st', rc, h') := InflateApi2.inflateGetHeader_m ist hid {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N emZ) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N emZ) else 0; gzh_name := if nok then Some (repeatN (Z.to_N (y2 + 256 * y3) mod 129) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0; gzh_comment := if cok then Some (repeatN (Z.to_N (y4 + 256 * y5) mod 129) 0) else None; gzh_comm_max := if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0; gzh_hcrc := 0; gzh_done := 0 |} in ZArmsGen.hd_put hid h';;; ZArmsGen.hstore slot K_INF (ZO_inf z st') hnv;;; znote ps_so set_so_ps (s "inf_header wb=" ++ sdecZ (WB_OF hnv) ++ s " emax=" ++ udecZ (if eok then Z.of_N (Z.to_N emZ) else 0) ++ s " nmax=" ++ udecZ (if nok then Z.of_N (Z.to_N (y2 + 256 * y3) mod 129) else 0) ++ s " cmax=" ++ udecZ (if cok then Z.of_N (Z.to_N (y4 + 256 * y5) mod 129) else 0) ++ s " rc=" ++ sdecZ rc ++ nl);;; (if rc =? Z_OK then t <- tget;; tput (zt_set_ihdr t hid);;; ret DSL_OK else ret DSL_LIBERR)) in
    let QA : Z * DS -> PState -> machine_state -> Prop := fun (r : Z * DS) (st' : PState) (ms' : machine_state) => implM psegs (accountD (Z.of_N 18) r.1 r.2) st' (arm_postP librep hp F 18 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms' in
    let MSE : Z -> mem -> machine_state -> Prop := fun (pe : Z) (mE : mem) (ms : machine_state) => exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s10 s11 t3 t4 t5 t6 : word, ms = MS (mkR ra (Z_to_bv 64 (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 pe) (Z_to_bv 64 emZ) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 y2) (Z_to_bv 64 y4) (Z_to_bv 64 (A + 16)) s5 (Z_to_bv 64 y3) (Z_to_bv 64 pv) (Z_to_bv 64 y5) (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 s11 t3 t4 t5 t6) FR2 (Z_to_bv 64 U_IH_MOD1) fc2 None mE (seg_rom psegs) in
    forall (NOTV : forall a : Z, in_block (ac_lb F ++ LA5 ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2 ^ 64)
      (eokE : bool)
      (dE : DS)
      (stE : PState)
      (msE : machine_state)
      (JE : ihJ F m d2 c2 LA2 e6 c6 LA5 LBL2 m5 emZ S5W (Z_to_bv 64 hnv) MSE eokE dE stE msE),
    implM psegs (KE eokE dE) stE QA msE.
  Proof.
    intros F d ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 m AOK scr SB0 sc2 SB1 hl loc SBL NOK NLE NSK NB0 IB1 IB2 IB3 A16 CE ALO AAB AB47 AL AH RM1 RM2 RM3 SPL SPH h2 SH2 IB11 IB21 IB31 slot hnv z ist d2 FR2 fc2 m2 c2 pv FRM2 MF2 PVP SLT HNR NTH PWSL LA2 LBL2 CH2 IB12 IB22 IB32 PVR PC2 p A LIVE cg1 dg1 LA5 BA1 BA2 BA3 BA4 BA5 MFg1 PAYPg PTOPg Fg1 Fg2 PLOg y0 e1 EU0 E1a E1h E1t E1b E1p E1c E1s E1n E1o E1l y1 e2 EU1 E2a E2h E2t E2b E2p E2c E2s E2n E2o E2l y2 e3 EU2 E3a E3h E3t E3b E3p E3c E3s E3n E3o E3l y3 e4 EU3 E4a E4h E4t E4b E4p E4c E4s E4n E4o E4l y4 e5 EU4 E5a E5h E5t E5b E5p E5c E5s E5n E5o E5l y5 e6 EU5 c6 E6a E6h E6t E6b E6p E6c E6s E6n E6o E6l m5 S5W ZB5 Y0R Y1R Y2R Y3R Y4R Y5R emZ EMR EMN IB15 IB25 IB35 MF6 CUR6 KE QA MSE NOTV eokE dE stE msE JE.
    destruct JE as (mE & cE & LAE & pe & MSEh & MCE & DIE & MFE & PRE & PINE & HNE & S144E & BKE & CASEE).
    destruct MSEh as (ra1 & t01 & t11 & t21 & a01 & a11 & a21 & a31 & a41 & a51 & a61 & a71 & s51 & s101 & s111 & t31 & t41 & t51 & t61 & ->).
    pose proof MCE as (LAE' & LBLE' & errvE & VE & RELE & WFE & BANDE & CHE & SCRE & HPE & (ELAE & ELBLE & LRE) & AEFE & SOE & PAYE & CFGE
                       & IB1E & IB2E & IB3E & ERRE & UPE & URE & MEME & STE & AUXE).
    subst LAE' LBLE'.
    assert (PER : 0 <= pe < 2^64).
    { destruct CASEE as [(_ & _ & _ & _ & ->)|(_ & _ & pb & Ab & _ & _ & _ & -> & RB & _)]; [lia|].
      pose proof RB as (RB1 & RB2 & RB3 & RB4 & RB5). lia. }
    assert (CURE : d_pc dE <= d_fe dE) by (pose proof (mf_pc _ _ _ MFE); pose proof (mf_fe _ _ _ MFE); lia).
    unfold KE. cbv beta.
    set (nmZ := (y2 + 256 * y3) mod 129) in *.
    assert (NMR : 0 <= nmZ < 129) by (unfold nmZ; apply Z.mod_pos_bound; lia).
    assert (NMN : (Z.to_N (y2 + 256 * y3) mod 129)%N = Z.to_N nmZ) by (unfold nmZ; rewrite Z2N.inj_mod by lia; reflexivity).
    rewrite NMN.
    match goal with |- implM _ (bindD _ ?k _) _ _ _ => set (KN := k) end.
    set (MSN := fun (pn : Z) (mN : mem) (ms : machine_state) => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word),
        ms = MS (mkR ra (Z_to_bv 64 (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 pe) (Z_to_bv 64 emZ) a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 pn) (Z_to_bv 64 y4) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 U_IH_C129V) (Z_to_bv 64 nmZ) (Z_to_bv 64 pv) (Z_to_bv 64 y5)
                 (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 s11 t3 t4 t5 t6) FR2 (Z_to_bv 64 U_IH_MOD2) fc2 None mN (seg_rom psegs)).
    assert (NOTVE : forall a, in_block (ac_lb F ++ LAE ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2^64).
    { intros a (b & Hbin & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPE Hbin) as (Q1 & Q2 & Q3 & Q4 & Q5).
      unfold vwin_al, P_V_OFF. clear - Hr Q1 Q2 Q3 Q4 Q5 CE ALO AL AH. split; lia. }
    enough (NEXT2 : forall nok dN stN ms, ihJ F m d2 c2 LA2 dE cE LAE LBL2 mE nmZ S5W (Z_to_bv 64 hnv) MSN nok dN stN ms ->
                      implM psegs (KN nok dN) stN QA ms).
    { destruct (Z.eq_dec nmZ 0) as [EZ|ENZ].
      - (* ======== nm = 0: no name buffer; s2 := 0 ======== *)
        apply implM_prefix'.
        eapply (uih_s10 _ (ac_sp F) y2 y3 mE FR2 fc2); [exact SPL| exact SPH| exact MEME| exact Y2R| exact Y3R| intros y10' y11' y12' _| intros y12' X; exfalso; exact (X EZ)].
        apply evt_done.
        assert (E0N : (Z.to_N nmZ =? 0)%N = true) by (rewrite EZ; reflexivity).
        rewrite E0N. cbn beta iota.
        eapply (implMD_run_bind (retD false) (fun d0 => (false, d0))); [intros st0; reflexivity|]. cbv beta.
        apply NEXT2.
        exists mE, cE, LAE, 0. split; [unfold MSN; rewrite EZ; do 18 eexists; reflexivity|].
        split; [exact MCE|]. split; [exact DIE|]. split; [apply mf_refl; [lia| exact CURE]|]. split; [exact PRE|]. split; [exact PINE|].
        split; [exact HNE|]. split; [exact S144E|]. split; [intros a _ _; reflexivity|].
        left. repeat split; reflexivity.
      - (* ======== nm <> 0: dsl_zalloc(V, nm) ======== *)
        apply implM_prefix'.
        eapply (uih_s10 _ (ac_sp F) y2 y3 mE FR2 fc2); [exact SPL| exact SPH| exact MEME| exact Y2R| exact Y3R| intros y10' y11' y12' X; exfalso; exact (ENZ X)| intros y12' _].
        apply evt_done.
        assert (E0N : (Z.to_N nmZ =? 0)%N = false).
        { apply N.eqb_neq. intros X. apply ENZ. apply (f_equal Z.of_N) in X. rewrite Z2N.id in X by lia. exact X. }
        rewrite E0N. cbn beta iota.
        eapply implMD_bind with (Q1 := fun r s' ms' => ihJ F m d2 c2 LA2 dE cE LAE LBL2 mE nmZ S5W (Z_to_bv 64 hnv) MSN (fst r) (snd r) s' ms').
        2:{ intros a dN stN msN J. apply NEXT2. exact J. }
        eapply implM_post_evtU.
        { eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F dE stE mE cE LAE LBL2 errvE (ac_sp F) nmZ FR2 fc2);
            first [ exact AOK| exact VE| exact RELE| exact WFE| exact CHE| exact SCRE| exact HPE| exact LRE| exact AEFE| exact SOE| exact PAYE| exact CFGE
                  | exact IB1E| exact IB2E| exact IB3E| exact ERRE| exact UPE| exact URE| exact MEME| exact AUXE| exact STE| exact A16| exact FRM2
                  | (unfold ZALLOC_STACK, RMALLOC_STACK; lia)| lia]. }
        intros [ok dz] st7 ms7 PO. cbv beta.
        destruct PO as (r0' & r1' & r2' & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & r3' & r4' & r5' & r6' & m7 & errv7 & -> & ZC7 & CASE7).
        pose proof ZC7 as (MI7 & ST7 & ERR7 & AUX7 & SOE7 & AEF7 & SO7 & PAY7 & CFG7 & UP7 & UR7 & FRK7 & PR67 & RP67).
        rewrite (ret_pc_even U_IH_RET_Z2) by (unfold U_IH_RET_Z2; cbn; lia).
        assert (BAND7 : PCONSTS_any F m7).
        { eapply (band_presO F (winVP F) mE m7); [exact BANDE| exact PR67| exact AOK|]. intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF in *. lia. }
        assert (HN7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK7 _ _ HNE); [lia| cbn; unfold P_V_OFF; lia]).
        assert (S1447 : rw_cells psegs m7 (ac_sp F + 144) [C8 S5W]) by (apply (FRK7 _ _ S144E); [lia| cbn; unfold P_V_OFF; lia]).
        assert (PR07 : presP F (W18 F) m m7).
        { eapply presP_trans; [exact PRE|]. eapply presP_weakenO; [| exact PR67]. intros a H. left. left. exact H. }
        assert (BK7 : forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LAE ++ LBL2) a -> m7 (wa a) = mE (wa a)).
        { intros a Ha Hb. destruct (NOTVE a Hb) as [NX _]. exact (proj1 (RP67 a Ha (or_intror (or_intror Hb)) NX)). }
        assert (PIN7 : librep m7 d2 (pws c2) LA2 LBL2).
        { eapply LR_FRAME; [exact PINE| | eapply arena_chain_blocks_of; exact CH2].
          intros a Ha3. assert (Ra : 0 <= a < 2^64 /\ ~ vwin_al (ac_sp F + P_V_OFF) a /\ rclient_addr (ac_lb F ++ LAE ++ LBL2) (ac_sp F) a).
          { destruct Ha3 as [Ha|[Ha|Ha]].
            - assert (Hb : in_block (ac_lb F ++ LAE ++ LBL2) a).
              { destruct Ha as (b & Hb & Hr). exists b. split; [apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr]. }
              destruct (NOTVE a Hb) as [NX RA]. split; [exact RA| split; [exact NX| right; right; exact Hb]].
            - assert (Hb : in_block (ac_lb F ++ LAE ++ LBL2) a).
              { destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb. exists b.
                split; [apply in_or_app; right; apply in_or_app; left| exact Hr].
                destruct CASEE as [(_ & _ & _ & -> & _)|(_ & _ & pb & Ab & _ & _ & -> & _)]; [unfold LA5; right; exact Hb| right; unfold LA5; right; exact Hb]. }
              destruct (NOTVE a Hb) as [NX RA]. split; [exact RA| split; [exact NX| right; right; exact Hb]].
            - unfold PLIB_W_LO, PLIB_W_HI in Ha. split; [clear - Ha; lia|]. split; [unfold vwin_al, P_V_OFF; clear - Ha SPL; lia|].
              right. left. split; [clear - Ha; lia|].
              unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. intros X. clear - Ha X.
              repeat match type of X with _ \/ _ => destruct X as [X|X] end; lia. }
          destruct Ra as (RA & NX & RC). exact (proj1 (RP67 a RA RC NX)). }
        destruct ok.
        2:{ (* ======== the arena refused: nothing changed; s2 := 0 ======== *)
          destruct CASE7 as (Edz & Ea0 & V7 & CH7 & SCR7 & HP7 & LR7). subst dz g0. cbn [fst snd].
          eapply (uih_s11 _ (ac_sp F) (wz 0) m7 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
          exists m7, cE, LAE, 0. split; [do 18 eexists; reflexivity|].
          split.
          { exists LAE, LBL2, errv7.
            split; [exact V7|]. split; [exact RELE|]. split; [exact WFE|]. split; [exact BAND7|]. split; [exact CH7|]. split; [exact SCR7|]. split; [exact HP7|].
            split; [exact (conj eq_refl (conj eq_refl LR7))|].
            split; [exact AEF7|]. split; [exact SO7|]. split; [exact PAY7|]. split; [exact CFG7|].
            split; [exact IB1E|]. split; [exact IB2E|]. split; [exact IB3E|].
            split; [exact ERR7|]. split; [exact UP7|]. split; [exact UR7|]. split; [exact MI7|]. split; [exact ST7| exact AUX7]. }
          split; [exact DIE|]. split; [apply mf_refl; [lia| exact CURE]|]. split; [exact PR07|]. split; [exact PIN7|].
          split; [exact HN7|]. split; [exact S1447|]. split; [exact BK7|].
          left. repeat split; reflexivity. }
        (* ======== granted: the zeroed (16 + nm)-byte block heads the arena; s2 := its payload ======== *)
        destruct CASE7 as (pb & Ab & -> & -> & RBR7 & LIVE7 & V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & LR7 & ZB7). cbn [fst snd].
        eapply (uih_s11 _ (ac_sp F) (wz (Ab + 16)) m7 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
        exists m7, (zgrow_c cE Ab (16 + nmZ)), ((pb, Ab, 16 + nmZ) :: LAE), (Ab + 16). split; [do 18 eexists; reflexivity|].
        split.
        { exists ((pb, Ab, 16 + nmZ) :: LAE), LBL2, errv7.
          split; [exact V7|]. split; [exact REL7|]. split; [exact WF7|]. split; [exact BAND7|]. split; [exact CH7|]. split; [exact SCR7|]. split; [exact HP7|].
          split. { split; [reflexivity|]. split; [reflexivity|]. change (pws (zgrow_c cE Ab (16 + nmZ))) with (pws cE).
                   eapply (LR_ARENA m7 (zgrant dE pb (16 + nmZ)) (pws cE) LAE LBL2 dE pb Ab (16 + nmZ)); [reflexivity| reflexivity| reflexivity| reflexivity| exact LR7]. }
          split; [exact AEF7|]. split; [exact SO7|]. split; [exact PAY7|]. split; [exact CFG7|].
          split; [exact IB1E|]. split; [exact IB2E|]. split; [exact IB3E|].
          split; [exact ERR7|]. split; [exact UP7|]. split; [exact UR7|]. split; [exact MI7|]. split; [exact ST7| exact AUX7]. }
        split; [apply zgrant_dinvU; [exact DIE| exact WF7| lia]|]. split; [apply zgrant_mf0O; exact CURE|].
        split; [exact PR07|]. split; [exact PIN7|]. split; [exact HN7|]. split; [exact S1447|]. split; [exact BK7|].
        right. split; [reflexivity|]. split; [exact ENZ|]. exists pb, Ab.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact RBR7| exact ZB7]. }
    (* ==== NEXT2: the comment buffer (from +0x2440) ==== *)
    intros nokN dN stN msN JN.
    destruct JN as (mN & cN & LAN & pn & MSNh & MCN & DIN & MFN & PRN & PINN & HNN & S144N & BKN & CASEN).
    destruct MSNh as (ra2 & t02 & t12 & t22 & a02 & a12 & a22 & a32 & a42 & a52 & a62 & a72 & s102 & s112 & t32 & t42 & t52 & t62 & ->).
    pose proof MCN as (LAN' & LBLN' & errvN & VN & RELN & WFN & BANDN & CHN & SCRN & HPN & (ELAN & ELBLN & LRN) & AEFN & SON & PAYN & CFGN
                       & IB1N & IB2N & IB3N & ERRN & UPN & URN & MEMN & STN & AUXN).
    subst LAN' LBLN'.
    assert (PNR : 0 <= pn < 2^64).
    { destruct CASEN as [(_ & _ & _ & _ & ->)|(_ & _ & pb & Ab & _ & _ & _ & -> & RB & _)]; [clear; lia|].
      pose proof RB as (RB1 & RB2 & RB3 & RB4 & RB5). clear - RB1 RB2 RB3 RB4 RB5. lia. }
    assert (CURN : d_pc dN <= d_fe dN) by (pose proof (mf_pc _ _ _ MFN); pose proof (mf_fe _ _ _ MFN); clear - CURE H H0; lia).
    unfold KN. cbv beta.
    set (cmZ := (y4 + 256 * y5) mod 129) in *.
    assert (CMR : 0 <= cmZ < 129) by (unfold cmZ; apply Z.mod_pos_bound; clear; lia).
    assert (CMN : (Z.to_N (y4 + 256 * y5) mod 129)%N = Z.to_N cmZ) by (unfold cmZ; rewrite Z2N.inj_mod by (clear - Y4R Y5R; lia); reflexivity).
    rewrite CMN.
    match goal with |- implM _ (bindD _ ?k _) _ _ _ => set (KC := k) end.
    set (MSC := fun (pc : Z) (mC : mem) (ms : machine_state) => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word),
        ms = MS (mkR ra (Z_to_bv 64 (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 pe) (Z_to_bv 64 emZ) a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 U_IH_C129V) (Z_to_bv 64 nmZ) (Z_to_bv 64 pv) (Z_to_bv 64 cmZ)
                 (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 s11 t3 t4 t5 t6) FR2 (Z_to_bv 64 U_IH_FILL) fc2 None mC (seg_rom psegs)).
    assert (NOTVN : forall a, in_block (ac_lb F ++ LAN ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2^64).
    { intros a (b & Hbin & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPN Hbin) as (Q1 & Q2 & Q3 & Q4 & Q5).
      unfold vwin_al, P_V_OFF. clear - Hr Q1 Q2 Q3 Q4 Q5 CE ALO AL AH. split; lia. }
    enough (NEXT3 : forall cok dC stC ms, ihJ F m d2 c2 LA2 dN cN LAN LBL2 mN cmZ S5W (Z_to_bv 64 hnv) MSC cok dC stC ms ->
                      implM psegs (KC cok dC) stC QA ms).
    { destruct (Z.eq_dec cmZ 0) as [EZ|ENZ].
      - (* ======== cm = 0: no comment buffer; s3 := 0 ======== *)
        apply implM_prefix'.
        eapply (uih_s12 _ (ac_sp F) y4 y5 mN FR2 fc2); [exact SPL| exact SPH| exact Y4R| exact Y5R| intros y10' y11' y12' _| intros y12' X; exfalso; exact (X EZ)].
        apply evt_done.
        assert (E0N : (Z.to_N cmZ =? 0)%N = true) by (rewrite EZ; reflexivity).
        rewrite E0N. cbn beta iota.
        eapply (implMD_run_bind (retD false) (fun d0 => (false, d0))); [intros st0; reflexivity|]. cbv beta.
        apply NEXT3.
        exists mN, cN, LAN, 0. split; [unfold MSC; rewrite EZ; do 18 eexists; reflexivity|].
        split; [exact MCN|]. split; [exact DIN|]. split; [apply mf_refl; [apply Z.le_refl| exact CURN]|]. split; [exact PRN|]. split; [exact PINN|].
        split; [exact HNN|]. split; [exact S144N|]. split; [intros a _ _; reflexivity|].
        left. repeat split; reflexivity.
      - (* ======== cm <> 0: dsl_zalloc(V, cm) ======== *)
        apply implM_prefix'.
        eapply (uih_s12 _ (ac_sp F) y4 y5 mN FR2 fc2); [exact SPL| exact SPH| exact Y4R| exact Y5R| intros y10' y11' y12' X; exfalso; exact (ENZ X)| intros y12' _].
        apply evt_done.
        assert (E0N : (Z.to_N cmZ =? 0)%N = false).
        { apply N.eqb_neq. intros X. apply ENZ. apply (f_equal Z.of_N) in X. rewrite Z2N.id in X by (clear - CMR; lia). exact X. }
        rewrite E0N. cbn beta iota.
        eapply implMD_bind with (Q1 := fun r s' ms' => ihJ F m d2 c2 LA2 dN cN LAN LBL2 mN cmZ S5W (Z_to_bv 64 hnv) MSC (fst r) (snd r) s' ms').
        2:{ intros a dC stC msC J. apply NEXT3. exact J. }
        eapply implM_post_evtU.
        { eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F dN stN mN cN LAN LBL2 errvN (ac_sp F) cmZ FR2 fc2);
            first [ exact AOK| exact VN| exact RELN| exact WFN| exact CHN| exact SCRN| exact HPN| exact LRN| exact AEFN| exact SON| exact PAYN| exact CFGN
                  | exact IB1N| exact IB2N| exact IB3N| exact ERRN| exact UPN| exact URN| exact MEMN| exact AUXN| exact STN| exact A16| exact FRM2
                  | (unfold ZALLOC_STACK, RMALLOC_STACK; clear - ALO CE AL; lia)| (clear - SPL; lia)| (clear - CMR; lia)]. }
        intros [ok dz] st8 ms8 PO. cbv beta.
        destruct PO as (r0' & r1' & r2' & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & r3' & r4' & r5' & r6' & m8 & errv8 & -> & ZC8 & CASE8).
        pose proof ZC8 as (MI8 & ST8 & ERR8 & AUX8 & SOE8 & AEF8 & SO8 & PAY8 & CFG8 & UP8 & UR8 & FRK8 & PR78 & RP78).
        rewrite (ret_pc_even U_IH_RET_Z3) by (unfold U_IH_RET_Z3; cbn; lia).
        assert (BAND8 : PCONSTS_any F m8).
        { eapply (band_presO F (winVP F) mN m8); [exact BANDN| exact PR78| exact AOK|]. intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF in *. clear - Ha X. lia. }
        assert (HN8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK8 _ _ HNN); [clear; lia| cbn; unfold P_V_OFF; clear; lia]).
        assert (S1448 : rw_cells psegs m8 (ac_sp F + 144) [C8 S5W]) by (apply (FRK8 _ _ S144N); [clear; lia| cbn; unfold P_V_OFF; clear; lia]).
        assert (PR08 : presP F (W18 F) m m8).
        { eapply presP_trans; [exact PRN|]. eapply presP_weakenO; [| exact PR78]. intros a H. left. left. exact H. }
        assert (BK8 : forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LAN ++ LBL2) a -> m8 (wa a) = mN (wa a)).
        { intros a Ha Hb. destruct (NOTVN a Hb) as [NX _]. exact (proj1 (RP78 a Ha (or_intror (or_intror Hb)) NX)). }
        assert (LA2N : forall b, In b LA2 -> In b LAN).
        { intros b Hb.
          assert (H5 : In b LA5) by (unfold LA5; right; exact Hb).
          assert (HE : In b LAE).
          { destruct CASEE as [(_ & _ & _ & EL & _)|(_ & _ & pb' & Ab' & _ & _ & EL & _)]; rewrite EL; [exact H5| right; exact H5]. }
          destruct CASEN as [(_ & _ & _ & EL & _)|(_ & _ & pb & Ab & _ & _ & EL & _)]; rewrite EL; [exact HE| right; exact HE]. }
        assert (PIN8 : librep m8 d2 (pws c2) LA2 LBL2).
        { eapply LR_FRAME; [exact PINN| | eapply arena_chain_blocks_of; exact CH2].
          intros a Ha3. assert (Ra : 0 <= a < 2^64 /\ ~ vwin_al (ac_sp F + P_V_OFF) a /\ rclient_addr (ac_lb F ++ LAN ++ LBL2) (ac_sp F) a).
          { destruct Ha3 as [Ha|[Ha|Ha]].
            - assert (Hb : in_block (ac_lb F ++ LAN ++ LBL2) a).
              { destruct Ha as (b & Hb & Hr). exists b. split; [apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr]. }
              destruct (NOTVN a Hb) as [NX RA]. split; [exact RA| split; [exact NX| right; right; exact Hb]].
            - assert (Hb : in_block (ac_lb F ++ LAN ++ LBL2) a).
              { destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb. exists b.
                split; [apply in_or_app; right; apply in_or_app; left; apply LA2N; exact Hb| exact Hr]. }
              destruct (NOTVN a Hb) as [NX RA]. split; [exact RA| split; [exact NX| right; right; exact Hb]].
            - unfold PLIB_W_LO, PLIB_W_HI in Ha. split; [clear - Ha; lia|]. split; [unfold vwin_al, P_V_OFF; clear - Ha SPL; lia|].
              right. left. split; [clear - Ha; lia|].
              unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. intros X. clear - Ha X.
              repeat match type of X with _ \/ _ => destruct X as [X|X] end; lia. }
          destruct Ra as (RA & NX & RC). exact (proj1 (RP78 a RA RC NX)). }
        destruct ok.
        2:{ (* ======== the arena refused: nothing changed; s3 := 0 ======== *)
          destruct CASE8 as (Edz & Ea0 & V8 & CH8 & SCR8 & HP8 & LR8). subst dz g0. cbn [fst snd].
          eapply (uih_s13 _ (ac_sp F) (wz 0) m8 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
          exists m8, cN, LAN, 0. split; [do 18 eexists; reflexivity|].
          split.
          { exists LAN, LBL2, errv8.
            split; [exact V8|]. split; [exact RELN|]. split; [exact WFN|]. split; [exact BAND8|]. split; [exact CH8|]. split; [exact SCR8|]. split; [exact HP8|].
            split; [exact (conj eq_refl (conj eq_refl LR8))|].
            split; [exact AEF8|]. split; [exact SO8|]. split; [exact PAY8|]. split; [exact CFG8|].
            split; [exact IB1N|]. split; [exact IB2N|]. split; [exact IB3N|].
            split; [exact ERR8|]. split; [exact UP8|]. split; [exact UR8|]. split; [exact MI8|]. split; [exact ST8| exact AUX8]. }
          split; [exact DIN|]. split; [apply mf_refl; [apply Z.le_refl| exact CURN]|]. split; [exact PR08|]. split; [exact PIN8|].
          split; [exact HN8|]. split; [exact S1448|]. split; [exact BK8|].
          left. repeat split; reflexivity. }
        (* ======== granted: the zeroed (16 + cm)-byte block heads the arena; s3 := its payload ======== *)
        destruct CASE8 as (pb & Ab & -> & -> & RBR8 & LIVE8 & V8 & REL8 & WF8 & CH8 & SCR8 & HP8 & LR8 & ZB8). cbn [fst snd].
        eapply (uih_s13 _ (ac_sp F) (wz (Ab + 16)) m8 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
        exists m8, (zgrow_c cN Ab (16 + cmZ)), ((pb, Ab, 16 + cmZ) :: LAN), (Ab + 16). split; [do 18 eexists; reflexivity|].
        split.
        { exists ((pb, Ab, 16 + cmZ) :: LAN), LBL2, errv8.
          split; [exact V8|]. split; [exact REL8|]. split; [exact WF8|]. split; [exact BAND8|]. split; [exact CH8|]. split; [exact SCR8|]. split; [exact HP8|].
          split. { split; [reflexivity|]. split; [reflexivity|]. change (pws (zgrow_c cN Ab (16 + cmZ))) with (pws cN).
                   eapply (LR_ARENA m8 (zgrant dN pb (16 + cmZ)) (pws cN) LAN LBL2 dN pb Ab (16 + cmZ)); [reflexivity| reflexivity| reflexivity| reflexivity| exact LR8]. }
          split; [exact AEF8|]. split; [exact SO8|]. split; [exact PAY8|]. split; [exact CFG8|].
          split; [exact IB1N|]. split; [exact IB2N|]. split; [exact IB3N|].
          split; [exact ERR8|]. split; [exact UP8|]. split; [exact UR8|]. split; [exact MI8|]. split; [exact ST8| exact AUX8]. }
        split; [apply zgrant_dinvU; [exact DIN| exact WF8| clear - CMR; lia]|]. split; [apply zgrant_mf0O; exact CURN|].
        split; [exact PR08|]. split; [exact PIN8|]. split; [exact HN8|]. split; [exact S1448|]. split; [exact BK8|].
        right. split; [reflexivity|]. split; [exact ENZ|]. exists pb, Ab.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact RBR8| exact ZB8]. }
    (* ==== NEXT3: at +0x247c (FILL): the header's fields, the header site, the note, the closes ==== *)
    intros cokC dC stC msC JC.
        exact (ihdr_fillU F d ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 m AOK scr SB0 sc2 SB1 hl loc SBL NOK NLE NSK NB0 IB1 IB2 IB3 A16 CE ALO AAB AB47 AL AH RM1 RM2 RM3 SPL SPH SH2 IB11 IB21 IB31 slot hnv z ist d2 FR2 fc2 m2 c2 pv FRM2 MF2 PVP SLT HNR NTH PWSL LA2 LBL2 CH2 IB12 IB22 IB32 PVR PC2 p A LIVE BA1 BA2 BA3 BA4 BA5 MFg1 PAYPg PTOPg Fg1 Fg2 PLOg y0 e1 EU0 E1a E1h E1t E1b E1p E1c E1s E1n E1o E1l y1 e2 EU1 E2a E2h E2t E2b E2p E2c E2s E2n E2o E2l y2 e3 EU2 E3a E3h E3t E3b E3p E3c E3s E3n E3o E3l y3 e4 EU3 E4a E4h E4t E4b E4p E4c E4s E4n E4o E4l y4 e5 EU4 E5a E5h E5t E5b E5p E5c E5s E5n E5o E5l y5 e6 EU5 E6a E6h E6t E6b E6p E6c E6s E6n E6o E6l m5 ZB5 Y0R Y1R Y2R Y3R Y4R Y5R EMR EMN IB15 IB25 IB35 MF6 CUR6 NOTV eokE dE mE cE LAE pe MFE BKE CASEE IB1E IB2E IB3E PER CURE NMR NMN NOTVE nokN dN mN cN LAN pn MFN BKN CASEN IB1N IB2N IB3N PNR CURN CMR CMN NOTVN cokC dC stC msC JC).
  Qed.

  Theorem U_A18_core : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 18%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SBH) & (loc & SBL)). unfold P_S_OFF, P_LOCALS_OFF in SBH, SBL.
    (* the frame bounds every machine piece asks (proved once: lia in the later, larger contexts is slow) *)
    assert (SPL : AddrU.img_hi <= ac_sp F) by lia.
    assert (SPH : ac_sp F + 1312 <= 2^64) by lia.
    (* the S band: [264,272) the hn word | [272,504) *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SBH ltac:(reflexivity)) as SHs.
    cbn [mk_CB_cells app] in SHs.
    lazymatch type of SHs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h1 := a) in SHs; set (h2 := b) in SHs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h1 [CB 232 h2] SHs) as SHw.
    cbn [zcells zjunks app map firstn skipn] in SHw. clear SHs.
    set (whn := zjunk _) in SHw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SHw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
    clear SHw.
    (* the op-index save word [144,152) *)
    pose proof (rw_cells_cb_words m (ac_sp F + 144) [] 1 sc3 [] ltac:(cbn [app]; exact SB2)) as S144w.
    cbn [zcells zjunks app map firstn skipn] in S144w.
    set (w144 := zjunk _) in S144w.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 18%N d) with (zstepD 18%N d).
    rewrite Z18. unfold ZArmsGen.op_inf_header.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- U_IH_ENTRY_arm. unfold wz in *.
    (* ==== +0x1388: hn := 0 ; want_inf(V, &hn) ==== *)
    apply implM_prefix'. eapply (uih_s0 _ (ac_sp F) (Z_to_bv 64 whn) m FR fc); [lia| lia| exact MEMI| exact HN0|].
    intros m1 HN1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1)
      by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia]).
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (W18 F) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 _ (ac_sp F + 264) (ac_sp F + 272)); [exact HP| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. unfold W18, hnWinO, P_WIHN_OFF. left. right. split; lia. }
    assert (S1441 : rw_cells psegs m1 (ac_sp F + 144) [C8 (Z_to_bv 64 w144)]) by (eapply rw_cells_transport; [exact S144w| exact MU1| exact WM1| cbn; lia]).
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    (* ==== w <- want_inf ==== *)
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (right; split; [reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even U_IH_RET_WI) by (unfold U_IH_RET_WI; cbn; lia).
    destruct (HNC ltac:(lia)) as (w2 & HN2 & HNV).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PR12 : presP F (W18 F) m1 m2) by (eapply presP_weakenO; [| exact PR2]; intros a X; left; exact X).
    assert (PR02 : presP F (W18 F) m m2) by (eapply presP_trans; [exact PR01| exact PR12]).
    assert (AF2 : arm_frame d d2) by (eapply (mf_arm_frame 1); [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    assert (S1442 : rw_cells psegs m2 (ac_sp F + 144) [C8 (Z_to_bv 64 w144)]).
    { eapply (rw_cells_presP_keepO F (hnWinO F (ac_sp F + 264)) m1 m2); [exact S1441| exact PR2| lia| cbn; lia|].
      intros a Ha X. unfold hnWinO, winVP, P_V_OFF in X. cbn in Ha. lia. }
    destruct w as [[[[slot hnv] z] ist]|].
    2:{ (* ===== want_inf gave NULL: SKIP (+0x13a0 -> +0x256c -> the accounting tail with s10 = 2) ===== *)
      subst pv.
      apply implM_prefix'.
      eapply (uih_s1 _ (ac_sp F) 0 m2 FR2 fc2); [lia| lia| lia| |].
      - intros _. apply uih_x. apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (ihdr_exitU F d d2 m m2 st2 c2 DSL_SKIP scr sc2 loc h2 w2 (Z_to_bv 64 w144));
          [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC2| exact DI2| exact AF2| exact SB0| exact SB1
          | exact SBL| exact SH2| exact PR02| exact HN2| exact S1442| exact FRM2].
      - intros X. exfalso. apply X. reflexivity. }
    (* ===== the stream at pv: dsl_zalloc(V, 80) (the header; zalloc_siteA_r2) ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbn beta iota in HNV. subst w2.
    cbn beta iota zeta.
    apply implM_prefix'.
    eapply (uih_s1 _ (ac_sp F) pv m2 FR2 fc2); [lia| lia| lia| intros X; exfalso; lia|].
    intros _. apply evt_done.
    eapply implMD_bind.
    { change SIZEOF_gz_header with (Z.to_N 80).
      eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F d2 st2 m2 c2 LA2 LBL2 errv2 (ac_sp F) 80 FR2 fc2);
        first [ exact AOK| exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2
              | exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact MEMI2| exact AUX2| exact ST2| exact A16| exact FRM2
              | (unfold ZALLOC_STACK, RMALLOC_STACK; lia)| lia]. }
    cbv beta. intros ok dz st4 ms4 PO.
    destruct PO as (q0' & q1' & q2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3' & q4' & q5' & q6' & m4 & errv4 & -> & ZC & CASE).
    pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR24 & RP24).
    rewrite (ret_pc_even U_IH_RET_Z0) by (unfold U_IH_RET_Z0; cbn; lia).
    assert (PR04 : presP F (W18 F) m m4).
    { eapply presP_trans; [exact PR02|]. eapply presP_weakenO; [| exact PR24]. intros a H. unfold W18, hnWinO. left. left. exact H. }
    assert (BAND4 : PCONSTS_any F m4).
    { eapply (band_presO F (winVP F) m2 m4); [exact BAND2| exact PR24| exact AOK|]. intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF in *. lia. }
    assert (HN4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK4 _ _ HN2); [lia| cbn; unfold P_V_OFF; lia]).
    assert (S1444 : rw_cells psegs m4 (ac_sp F + 144) [C8 (Z_to_bv 64 w144)]) by (apply (FRK4 _ _ S1442); [lia| cbn; unfold P_V_OFF; lia]).
    destruct ok.
    2:{ (* ======== the arena refused: DSL_SKIP, nothing changed; back from dsl_zalloc with a0 = 0 ======== *)
      destruct CASE as (Edz & Ea0 & V4 & CH4 & SCR4 & HP4 & LR4). subst dz b0. cbn [negb].
      assert (MC4 : MINVC F d2 st4 m4 c2).
      { exists LA2, LBL2, errv4.
        split; [exact V4|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact BAND4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4|].
        split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
        split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
        split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|]. split; [exact MI4|]. split; [exact ST4| exact AUX4]. }
      apply implM_prefix'.
      eapply (uih_s2 _ (ac_sp F) 0 (Z_to_bv 64 w144) m4 FR2 fc2); [lia| lia| lia| exact MI4| exact S1444| |].
      - intros _. apply uih_x. apply evt_done. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (ihdr_exitU F d d2 m m4 st4 c2 DSL_SKIP scr sc2 loc h2 (Z_to_bv 64 hnv) (Z_to_bv 64 w144));
          [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC4| exact DI2| exact AF2| exact SB0| exact SB1
          | exact SBL| exact SH2| exact PR04| exact HN4| exact S1444| exact FRM2].
      - intros X. exfalso. apply X. reflexivity. }
    (* ======== granted: the zeroed 96-byte header block (p, A) heads the arena; back from dsl_zalloc with a0 = A + 16 ======== *)
    destruct CASE as (p & A & -> & -> & RBR & LIVE & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & ZB4). cbn [negb].
    pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
    set (cg1 := zgrow_c c2 A (16 + 80)) in *.
    set (dg1 := zgrant d2 p (16 + 80)) in *.
    assert (MFg1 : mf 0 d2 dg1) by (apply zgrant_mf0O; exact PC2).
    assert (LRg1 : librep m4 dg1 (pws cg1) ((p, A, 16 + 80) :: LA2) LBL2).
    { change (pws cg1) with (pws c2). eapply (LR_ARENA m4 dg1 (pws c2) LA2 LBL2 d2 p A (16 + 80)); [reflexivity| reflexivity| reflexivity| reflexivity| exact LR4]. }
    assert (MCg1 : MINVC F dg1 st4 m4 cg1).
    { exists ((p, A, 16 + 80) :: LA2), LBL2, errv4.
      split; [exact V4|]. split; [exact REL4|]. split; [exact WF4|]. split; [exact BAND4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LRg1|].
      split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
      split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
      split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|]. split; [exact MI4|]. split; [exact ST4| exact AUX4]. }
    assert (DIg1 : dinv dg1) by (apply zgrant_dinvU; [exact DI2| exact WF4| lia]).
    pose proof (u8_pre_ofA hp F dg1 st4 m4 cg1 _ LBL2 AOK V4 REL4 WF4 CH4 HP4 IB12 IB22 IB32) as (WFCg & PREg & PAYPg & PTOPg).
    pose proof REL4 as (Fg1 & Fg2 & _).
    set (P := to_bytes (d_prog dg1)) in *.
    assert (PBg : u8ro psegs m4 (mv_prog cg1) P) by (unfold u8ro; rewrite Fg1; exact PAY4).
    assert (PLOg : mv_prog cg1 + mv_prog_len cg1 <= ac_sp F) by (rewrite Fg1, Fg2; lia).
    (* ==== the model's three bounded reads: em <- dsl_bounded 256 ;; nm <- dsl_bounded 128 ;; cm <- dsl_bounded 128 ==== *)
    eapply (implMD_run_bind (DslPrimD.dsl_bounded DslZlib.Lz 256) (boundedD 256)); [intros st0; apply dsl_bounded_run|].
    cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_bounded DslZlib.Lz 128) (boundedD 128)); [intros st0; apply dsl_bounded_run|].
    cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_bounded DslZlib.Lz 128) (boundedD 128)); [intros st0; apply dsl_bounded_run|].
    cbv beta.
    pose proof (u8_step hp _ _ dg1 cg1 REL4 DIg1) as T0. destruct (u8D dg1) as [y0 e1] eqn:EU0. cbn [fst snd] in T0.
    destruct T0 as (U0 & R1 & D1 & M1 & E1a & E1h & E1t & E1b & E1p & E1c & E1s & E1n & E1o & E1l).
    pose proof (u8_step hp _ _ e1 (uv1 cg1) R1 D1) as T1. destruct (u8D e1) as [y1 e2] eqn:EU1. cbn [fst snd] in T1.
    destruct T1 as (U1 & R2 & D2' & M2 & E2a & E2h & E2t & E2b & E2p & E2c & E2s & E2n & E2o & E2l).
    pose proof (u8_step hp _ _ e2 (uv1 (uv1 cg1)) R2 D2') as T2. destruct (u8D e2) as [y2 e3] eqn:EU2. cbn [fst snd] in T2.
    destruct T2 as (U2 & R3 & D3 & M3 & E3a & E3h & E3t & E3b & E3p & E3c & E3s & E3n & E3o & E3l).
    pose proof (u8_step hp _ _ e3 (uv1 (uv1 (uv1 cg1))) R3 D3) as T3. destruct (u8D e3) as [y3 e4] eqn:EU3. cbn [fst snd] in T3.
    destruct T3 as (U3 & R4 & D4 & M4 & E4a & E4h & E4t & E4b & E4p & E4c & E4s & E4n & E4o & E4l).
    pose proof (u8_step hp _ _ e4 (uv1 (uv1 (uv1 (uv1 cg1)))) R4 D4) as T4. destruct (u8D e4) as [y4 e5] eqn:EU4. cbn [fst snd] in T4.
    destruct T4 as (U4 & R5 & D5 & M5 & E5a & E5h & E5t & E5b & E5p & E5c & E5s & E5n & E5o & E5l).
    pose proof (u8_step hp _ _ e5 (uv1 (uv1 (uv1 (uv1 (uv1 cg1))))) R5 D5) as T5. destruct (u8D e5) as [y5 e6] eqn:EU5. cbn [fst snd] in T5.
    destruct T5 as (U5 & R6 & D6 & M6 & E6a & E6h & E6t & E6b & E6p & E6c & E6s & E6n & E6o & E6l).
    rewrite E1p in U1. rewrite E2p, E1p in U2. rewrite E3p, E2p, E1p in U3. rewrite E4p, E3p, E2p, E1p in U4.
    rewrite E5p, E4p, E3p, E2p, E1p in U5. fold P in U0, U1, U2, U3, U4, U5.
    unfold boundedD, u16D. rewrite EU0, EU1. cbn beta iota zeta. rewrite EU2, EU3. cbn beta iota zeta. rewrite EU4, EU5. cbn beta iota zeta.
    cbn [fst snd].
    change ((if (DSL_BUF_MAX DslZlib.Lz <? 256)%N then DSL_BUF_MAX DslZlib.Lz else 256%N) + 1)%N with 257%N.
    change ((if (DSL_BUF_MAX DslZlib.Lz <? 128)%N then DSL_BUF_MAX DslZlib.Lz else 128%N) + 1)%N with 129%N.
    (* ==== +0x13b4 .. +0x142c: the header pointer kept, the op index saved @144, six dsl_u8 calls ==== *)
    apply implM_prefix'.
    eapply (uih_reads _ (ac_sp F) (A + 16) (Z_to_bv 64 w144) cg1 P m4 FR2 fc2);
      [lia| lia| lia| exact MI4| exact S1444| exact V4| exact PBg| exact PREg| exact PLOg|].
    intros m5 z11 z12 z13 S1445 MU45 WM45 MI5 V5 PB5.
    set (W5 := [(ac_sp F + 144, ac_sp F + 152); (ac_sp F + 504 + 16, ac_sp F + 504 + 24)]) in *.
    assert (WV5 : wbelow W5 (ac_lo F) (ac_sp F + P_LOCALS_OFF)) by (unfold W5, wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
    assert (BAND5 : PCONSTS_any F m5)
      by (eapply pconsts_transport; [exact BAND4| exact MU45| exact WM45| unfold W5, P_BANDC_OFF; cbn; lia| unfold W5, P_BAND_OFF; cbn; lia| unfold W5, P_BANDB_OFF; cbn; lia]).
    assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST4| exact MU45| exact WM45| unfold W5; cbn; lia]).
    assert (MC5 : MemInvPc (pinL ((p, A, 16 + 80) :: LA2) LBL2) hp F e6 st4 m5 (uv1 (uv1 (uv1 (uv1 (uv1 (uv1 cg1))))))).
    { eapply (minvc_reframe (pinL ((p, A, 16 + 80) :: LA2) LBL2) hp (pinL_frame _ _) (pinL_vm _ _) F dg1 e6 st4 m4 m5 W5 cg1 _
                ((p, A, 16 + 80) :: LA2) LBL2 errv4);
        try first [exact V4| exact REL4| exact WF4| exact CH4| exact SCR4| exact HP4| exact (conj eq_refl (conj eq_refl LRg1))
                  | exact AEF4| exact SO4| exact PAY4| exact CFG4
                  | exact IB12| exact IB22| exact IB32| exact ERR4| exact UP4| exact UR4| exact AUX4| exact AOK| exact BAND5| exact MU45
                  | exact WM45| exact WV5| exact MI5| exact ST5| exact V5| exact R6| exact (di_wf _ D6)| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH4).
      all: try congruence.
      all: assert (ECFGg : d_cfg dg1 = d_cfg d2) by reflexivity; assert (EPRGg : d_prog dg1 = d_prog d2) by reflexivity.
      all: rewrite ?ECFGg, ?EPRGg; unfold zlength in *; lia. }
    (* what the reads keep: everything below SPF + 144 and the S band, the heap, the image *)
    assert (KEEP5 : forall a, 0 <= a < ac_sp F + 144 -> m5 (wa a) = m4 (wa a)).
    { intros a Ha. apply MU45. rewrite wa_unsigned by lia. unfold W5. cbn. lia. }
    assert (PIN5 : librep m5 d2 (pws c2) LA2 LBL2).
    { eapply LR_FRAME; [exact LR4| | eapply arena_chain_blocks_of; exact CH2].
      intros a [Ha|[Ha|Ha]]; apply KEEP5.
      - destruct Ha as (b & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
      - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 ltac:(apply in_or_app; right; apply in_or_app; left; right; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
      - unfold PLIB_W_LO, PLIB_W_HI in Ha. lia. }
    assert (ZB5 : rw_cells psegs m5 (A + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
    { eapply rw_cells_transport; [exact ZB4| exact MU45| exact WM45|]. unfold W5. cbn. lia. }
    assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact HN4| exact MU45| exact WM45| unfold W5; cbn; lia]).
    assert (PR45 : presP F (W18 F) m4 m5).
    { eapply (presP_storesIH F st4 (((p, A, 16 + 80) :: LA2) ++ LBL2) m4 m5 _ W5); [exact HP4| exact AOK| | exact MU45| exact WM45].
      unfold W5.
      constructor; [split; [cbn; lia| intros a Ha; cbn in Ha; unfold W18, hnWinO, winVP, P_V_OFF, P_WIHN_OFF; lia]|].
      constructor; [split; [cbn; lia| intros a Ha; cbn in Ha; unfold W18, hnWinO, winVP, P_V_OFF, P_WIHN_OFF; lia]| constructor]. }
    assert (PR05 : presP F (W18 F) m m5) by (eapply presP_trans; [exact PR04| exact PR45]).
    (* ==== the bytes as the model's values ==== *)
    rewrite <- U0, <- U1, <- U2, <- U3, <- U4, <- U5.
    assert (Y0R : 0 <= y0 < 256) by (rewrite U0; apply u8_val_range).
    assert (Y1R : 0 <= y1 < 256) by (rewrite U1; apply u8_val_range).
    assert (Y2R : 0 <= y2 < 256) by (rewrite U2; apply u8_val_range).
    assert (Y3R : 0 <= y3 < 256) by (rewrite U3; apply u8_val_range).
    assert (Y4R : 0 <= y4 < 256) by (rewrite U4; apply u8_val_range).
    assert (Y5R : 0 <= y5 < 256) by (rewrite U5; apply u8_val_range).
    set (emZ := (y0 + 256 * y1) mod 257) in *.
    assert (EMR : 0 <= emZ < 257) by (unfold emZ; apply Z.mod_pos_bound; lia).
    assert (EMN : (Z.to_N (y0 + 256 * y1) mod 257)%N = Z.to_N emZ) by (unfold emZ; rewrite Z2N.inj_mod by lia; reflexivity).
    rewrite EMN.
    set (c6 := uv1 (uv1 (uv1 (uv1 (uv1 (uv1 cg1)))))) in *.
    set (LA5 := (p, A, 16 + 80) :: LA2) in *.
    match type of S1445 with rw_cells _ _ _ [C8 ?w] => set (S5W := w) in * end.
    pose proof MC5 as (LA5' & LBL5' & errv5 & V5' & REL5 & WF5 & BAND5' & CH5 & SCR5 & HP5 & (ELA5 & ELBL5 & LR5) & AEF5 & SO5 & PAY5 & CFG5
                       & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5' & AUX5).
    subst LA5' LBL5'.
    assert (MF6 : mf 0 dg1 e6).
    { replace 0 with (0 + 0 + 0 + 0 + 0 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact M1| exact M2| lia| lia]| exact M3| lia| lia]
                                         | exact M4| lia| lia]| exact M5| lia| lia]| exact M6| lia| lia]. }
    assert (CUR6 : d_pc e6 <= d_fe e6) by (destruct D6 as [W6 _ _ _ _ _]; pose proof (vw_cur _ W6); lia).
    match goal with |- evt _ (fun _ => implM _ (bindD _ ?k _) _ ?qq _) _ => set (KE := k); set (QA := qq) end.
    set (MSE := fun (pe : Z) (mE : mem) (ms : machine_state) => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s10 s11 t3 t4 t5 t6 : word),
        ms = MS (mkR ra (Z_to_bv 64 (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 pe) (Z_to_bv 64 emZ) a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 y2) (Z_to_bv 64 y4) (Z_to_bv 64 (A + 16)) s5 (Z_to_bv 64 y3) (Z_to_bv 64 pv) (Z_to_bv 64 y5)
                 (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 s11 t3 t4 t5 t6) FR2 (Z_to_bv 64 U_IH_MOD1) fc2 None mE (seg_rom psegs)).
    (* the heap blocks and the library statics a later step keeps (rpres of a zalloc) *)
    assert (NOTV : forall a, in_block (ac_lb F ++ LA5 ++ LBL2) a -> ~ vwin_al (ac_sp F + P_V_OFF) a /\ 0 <= a < 2^64).
    { intros a (b & Hbin & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 Hbin) as (Q1 & Q2 & Q3 & Q4 & Q5).
      unfold vwin_al, P_V_OFF. clear - Hr Q1 Q2 Q3 Q4 Q5 CE ALO AL AH. split; lia. }
    enough (NEXT : forall eok dE stE ms, ihJ F m d2 c2 LA2 e6 c6 LA5 LBL2 m5 emZ S5W (Z_to_bv 64 hnv) MSE eok dE stE ms ->
                     implM psegs (KE eok dE) stE QA ms).
    { destruct (Z.eq_dec emZ 0) as [EZ|ENZ].
      - (* ======== em = 0: no extra buffer; s0 := 0 ======== *)
        eapply (uih_s8 _ (ac_sp F) emZ (Z_to_bv 64 y5) m5 FR2 fc2); [exact SPL| exact SPH| clear - EMR; lia| intros _| intros X; exfalso; exact (X EZ)].
        apply evt_done.
        assert (E0N : (Z.to_N emZ =? 0)%N = true) by (rewrite EZ; reflexivity).
        rewrite E0N. cbn beta iota.
        eapply (implMD_run_bind (retD false) (fun d0 => (false, d0))); [intros st0; reflexivity|]. cbv beta.
        apply NEXT.
        exists m5, c6, LA5, 0. split; [do 19 eexists; reflexivity|].
        split; [exact MC5|]. split; [exact D6|].
        split; [apply mf_refl; [lia| first [exact CUR6| (match goal with |- ?g => idtac "MFGOAL" g end; fail)]]|].
        split; [exact PR05|]. split; [exact PIN5|].
        split; [exact HN5|]. split; [exact S1445|]. split; [intros a _ _; reflexivity|].
        left. repeat split; reflexivity.
      - (* ======== em <> 0: dsl_zalloc(V, em) ======== *)
        eapply (uih_s8 _ (ac_sp F) emZ (Z_to_bv 64 y5) m5 FR2 fc2); [exact SPL| exact SPH| clear - EMR; lia| intros X; exfalso; exact (ENZ X)| intros _].
        apply evt_done.
        assert (E0N : (Z.to_N emZ =? 0)%N = false).
        { apply N.eqb_neq. intros X. apply ENZ. apply (f_equal Z.of_N) in X. rewrite Z2N.id in X by lia. exact X. }
        rewrite E0N. cbn beta iota.
        eapply implMD_bind with (Q1 := fun r s' ms' => ihJ F m d2 c2 LA2 e6 c6 LA5 LBL2 m5 emZ S5W (Z_to_bv 64 hnv) MSE (fst r) (snd r) s' ms').
        2:{ intros a dE stE msE J. apply NEXT. exact J. }
        eapply implM_post_evtU.
        { eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F e6 st4 m5 c6 LA5 LBL2 errv5 (ac_sp F) emZ FR2 fc2);
            first [ exact AOK| exact V5'| exact REL5| exact WF5| exact CH5| exact SCR5| exact HP5| exact LR5| exact AEF5| exact SO5| exact PAY5| exact CFG5
                  | exact IB15| exact IB25| exact IB35| exact ERR5| exact UP5| exact UR5| exact MEMI5| exact AUX5| exact ST5'| exact A16| exact FRM2
                  | (unfold ZALLOC_STACK, RMALLOC_STACK; lia)| lia]. }
        intros [ok dz] st6 ms6 PO. cbv beta.
        destruct PO as (r0' & r1' & r2' & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & r3' & r4' & r5' & r6' & m6 & errv6 & -> & ZC6 & CASE6).
        pose proof ZC6 as (MI6 & ST6 & ERR6 & AUX6 & SOE6 & AEF6 & SO6 & PAY6 & CFG6 & UP6 & UR6 & FRK6 & PR56 & RP56).
        rewrite (ret_pc_even U_IH_RET_Z1) by (unfold U_IH_RET_Z1; cbn; lia).
        assert (BAND6 : PCONSTS_any F m6).
        { eapply (band_presO F (winVP F) m5 m6); [exact BAND5'| exact PR56| exact AOK|]. intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF in *. lia. }
        assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK6 _ _ HN5); [lia| cbn; unfold P_V_OFF; lia]).
        assert (S1446 : rw_cells psegs m6 (ac_sp F + 144) [C8 S5W]) by (apply (FRK6 _ _ S1445); [lia| cbn; unfold P_V_OFF; lia]).
        assert (PR06 : presP F (W18 F) m m6).
        { eapply presP_trans; [exact PR05|]. eapply presP_weakenO; [| exact PR56]. intros a H. left. left. exact H. }
        assert (BK6 : forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA5 ++ LBL2) a -> m6 (wa a) = m5 (wa a)).
        { intros a Ha Hb. destruct (NOTV a Hb) as [NX _]. exact (proj1 (RP56 a Ha (or_intror (or_intror Hb)) NX)). }
        assert (PIN6 : librep m6 d2 (pws c2) LA2 LBL2).
        { eapply LR_FRAME; [exact PIN5| | eapply arena_chain_blocks_of; exact CH2].
          intros a [Ha|[Ha|Ha]].
          - assert (Hb : in_block (ac_lb F ++ LA5 ++ LBL2) a).
            { destruct Ha as (b & Hb & Hr). exists b. split; [apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr]. }
            exact (BK6 a (proj2 (NOTV a Hb)) Hb).
          - assert (Hb : in_block (ac_lb F ++ LA5 ++ LBL2) a).
            { destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb. exists b. split; [apply in_or_app; right; apply in_or_app; left; right; exact Hb| exact Hr]. }
            exact (BK6 a (proj2 (NOTV a Hb)) Hb).
          - unfold PLIB_W_LO, PLIB_W_HI in Ha.
            assert (NX : ~ vwin_al (ac_sp F + P_V_OFF) a) by (unfold vwin_al, P_V_OFF; clear - Ha SPL; lia).
            refine (proj1 (RP56 a ltac:(clear - Ha; lia) _ NX)). right. left. split; [clear - Ha; lia|].
            unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. intros X. clear - Ha X.
            repeat match type of X with _ \/ _ => destruct X as [X|X] end; lia. }
        destruct ok.
        2:{ (* ======== the arena refused: nothing changed; s0 := 0 ======== *)
          destruct CASE6 as (Edz & Ea0 & V6 & CH6 & SCR6 & HP6 & LR6). subst dz g0. cbn [fst snd].
          eapply (uih_s9 _ (ac_sp F) (wz 0) m6 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
          exists m6, c6, LA5, 0. split; [do 19 eexists; reflexivity|].
          split.
          { exists LA5, LBL2, errv6.
            split; [exact V6|]. split; [exact REL5|]. split; [exact WF5|]. split; [exact BAND6|]. split; [exact CH6|]. split; [exact SCR6|]. split; [exact HP6|].
            split; [exact (conj eq_refl (conj eq_refl LR6))|].
            split; [exact AEF6|]. split; [exact SO6|]. split; [exact PAY6|]. split; [exact CFG6|].
            split; [exact IB15|]. split; [exact IB25|]. split; [exact IB35|].
            split; [exact ERR6|]. split; [exact UP6|]. split; [exact UR6|]. split; [exact MI6|]. split; [exact ST6| exact AUX6]. }
          split; [exact D6|]. split; [apply mf_refl; [lia| exact CUR6]|]. split; [exact PR06|]. split; [exact PIN6|].
          split; [exact HN6|]. split; [exact S1446|]. split; [exact BK6|].
          left. repeat split; reflexivity. }
        (* ======== granted: the zeroed (16 + em)-byte block (pb, Ab) heads the arena; s0 := Ab + 16 ======== *)
        destruct CASE6 as (pb & Ab & -> & -> & RBR6 & LIVE6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & LR6 & ZB6). cbn [fst snd].
        eapply (uih_s9 _ (ac_sp F) (wz (Ab + 16)) m6 FR2 fc2); [exact SPL| exact SPH|]. apply evt_done.
        exists m6, (zgrow_c c6 Ab (16 + emZ)), ((pb, Ab, 16 + emZ) :: LA5), (Ab + 16). split; [do 19 eexists; reflexivity|].
        split.
        { exists ((pb, Ab, 16 + emZ) :: LA5), LBL2, errv6.
          split; [exact V6|]. split; [exact REL6|]. split; [exact WF6|]. split; [exact BAND6|]. split; [exact CH6|]. split; [exact SCR6|]. split; [exact HP6|].
          split. { split; [reflexivity|]. split; [reflexivity|]. change (pws (zgrow_c c6 Ab (16 + emZ))) with (pws c6).
                   eapply (LR_ARENA m6 (zgrant e6 pb (16 + emZ)) (pws c6) LA5 LBL2 e6 pb Ab (16 + emZ)); [reflexivity| reflexivity| reflexivity| reflexivity| exact LR6]. }
          split; [exact AEF6|]. split; [exact SO6|]. split; [exact PAY6|]. split; [exact CFG6|].
          split; [exact IB15|]. split; [exact IB25|]. split; [exact IB35|].
          split; [exact ERR6|]. split; [exact UP6|]. split; [exact UR6|]. split; [exact MI6|]. split; [exact ST6| exact AUX6]. }
        split; [apply zgrant_dinvU; [exact D6| exact WF6| lia]|]. split; [apply zgrant_mf0O; exact CUR6|].
        split; [exact PR06|]. split; [exact PIN6|]. split; [exact HN6|]. split; [exact S1446|]. split; [exact BK6|].
        right. split; [reflexivity|]. split; [exact ENZ|]. exists pb, Ab.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact RBR6| exact ZB6]. }
    (* ==== NEXT: the name buffer (from +0x23fc) ==== *)
    intros eokE dE stE msE JE.
        exact (ihdr_stagesU F d ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 m AOK scr SB0 sc2 SB1 hl loc SBL NOK NLE NSK NB0 IB1 IB2 IB3 A16 CE ALO AAB AB47 AL AH RM1 RM2 RM3 SPL SPH SH2 IB11 IB21 IB31 slot hnv z ist d2 FR2 fc2 m2 c2 pv FRM2 MF2 PVP SLT HNR NTH PWSL LA2 LBL2 CH2 IB12 IB22 IB32 PVR PC2 p A LIVE BA1 BA2 BA3 BA4 BA5 MFg1 PAYPg PTOPg Fg1 Fg2 PLOg y0 e1 EU0 E1a E1h E1t E1b E1p E1c E1s E1n E1o E1l y1 e2 EU1 E2a E2h E2t E2b E2p E2c E2s E2n E2o E2l y2 e3 EU2 E3a E3h E3t E3b E3p E3c E3s E3n E3o E3l y3 e4 EU3 E4a E4h E4t E4b E4p E4c E4s E4n E4o E4l y4 e5 EU4 E5a E5h E5t E5b E5p E5c E5s E5n E5o E5l y5 e6 EU5 E6a E6h E6t E6b E6p E6c E6s E6n E6o E6l m5 ZB5 Y0R Y1R Y2R Y3R Y4R Y5R EMR EMN IB15 IB25 IB35 MF6 CUR6 NOTV eokE dE stE msE JE).
  Qed.

  (** the fixed statement U_A18_stmt (D17b/DU/Tr2/Seg/U_A18.v): arm_stmtPxB 18, by the budget lift of sites/du/ArmBud_r2 (   ) *)
  Theorem U_A18_proof : U_A18_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A18_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 18%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 18%N U_A18_core) BK18 BKK18).
  Qed.
End ArmU18.
