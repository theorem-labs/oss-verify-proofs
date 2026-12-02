(*                      (row AU_A18,      reclaim): Pf/AU_A18_proof.v, the AU arm 18 (inf_header) row proof, ONE file:
   seven parts in build order. Parts 1-6 are in-file modules (AU_A18_walkF: the evtF walk pieces; AU_A18_lib: pure lemmas;
   AU_A18_libF: cell lemmas; AU_A18_frame: the frame chain; AU_A18_inv: MemInvAo at fixed lists; AU_A18_walkG: the generic
   stores / dsl_u8 call); each part's Requires come right before it and its Imports inside it, as each was built alone.
   Part 7 (top level) is the arm: hdr_AU18 (Section ArmAU18P, split at the fill entry into fill18) and the row theorem
   AU_A18_proof : Seg.AU_A18.AU_A18_stmt at the AU instance (Section ArmAU18I). Symbol + offset only.
   EDITION 2 (supersedes         ;                        ,                       /          ): over the site statement
   sites/au/igethdr_siteA_r2.v REVISION 2 (31afcc1d: ihdr_okA gains the driver view; igethdr_close_okA gains the block
   premise, edition 1's CLOSE_OK being false at the instance,                      ). The one proof change: the CLOSE_OK
   call passes the new premise, from the heap (au18_blk_above, AMalloc_iface.AI_block_bounds). Same hypothesis list;
   CLOSE_OK is proved at the instance by sites/au/igethdr_siteA_r2_proof.v (igethdr_close_okA_proof). Also (proof only):
   RTlsA edition 2 (        , placed l0rt) gives rauxv_okA four witnesses (av, vs, r, rnd) and a variable list length;
   AU_A18_inv's two rauxv frames destruct that form and bound the list by Arr.u64s_length and its own av bound. *)

(* ======================================================================================================= *)
(** ** part AU_A18_walkF (built alone as src/AU_A18_walkF.v): its Requires, then the module with its Imports and body       *)
(* ======================================================================================================= *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts VmRep.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA.   (*            qualified only (au18F_s14's shadow tests) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.   (*            qualified only (au18F_s15's WB_OF) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require FpKitA.   (* LAST: the footprint kit (LibA/StepF zstep, brF_t / brF_f) *)
Module AU_A18_walkF.
(*                        (api r2          ASAN+UBSAN, pin             asan-ubsan         , lps         ): THE MACHINE PIECES OF
   ARM 18 (OP_INF_HEADER) on the r2 ASan+UBSan pin, for row AU_A18 (             ; statement                 ,
   ArmStmtA.arm_stmtAxB 18). Form of          's AU_A23_walk.v (raw machine level: no model, no invariant, no hypothesis; each
   piece runs from a piece entry to the next callee entry or to the accounting tail, with continuations). Route: the 11-15
   ASan+UBSan walk Both/DUA/Sp/A_tr_18A.v (dsl_step out of line there, with three dsl_bounded calls; on r2 dsl_bounded is
   inlined as two dsl_u8 calls and a modulus by multiply-high,            item 8).
   r2 ASan+UBSan listing (dis/au_target_run.dis; symbol + offset only):
     +0x1b70 sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_inf                                         (au18F_s0)
     +0x1b80 li s4,2 ; bnez a0 (else j +0x35e4) ; mv s3,a0 ; li a1,80 ; mv a0,s10 ; jal dsl_zalloc                (au18F_s1)
     +0x1b9c bnez a0 (else j +0x35e4) ; mv s2,a0 ; sd s3,168(s1) ; sd s6,360(s1) ; mv a0,s10 ; jal dsl_u8        (au18F_s2)
     +0x1bb8 mv s3,a0 ; mv a0,s10 ; jal dsl_u8                                                                   (au18F_s3)
     +0x1bc4 extra_max := (a0 << 8 | s3) mod 257 (multiply-high by the rodata word AddrAU.a_target_run_9) -> s8 ; jal dsl_u8 (au18F_s4)
     +0x1bf4 mv s6,a0 ; jal dsl_u8                                                                               (au18F_s5)
     +0x1c00 mv s5,a0 ; jal dsl_u8                                                                               (au18F_s6)
     +0x1c0c mv s3,a0 ; jal dsl_u8                                                                               (au18F_s7)
     +0x1c18 mv s9,a0 ; bnez s8 (else j +0x2cc4) ; mv a0,s10 ; mv a1,s8 ; jal dsl_zalloc                         (au18F_s8)
     +0x1c30 sd a0,232(s1) ; j +0x2cc8                                                                          (au18F_s9)
     +0x2cc4 sd zero,232(s1)                                                                                    (au18F_s9z)
     +0x2cc8 name_max := (s5 << 8 | s6) mod 129 (rodata word AddrAU.a_target_run_10) -> s5 ; beqz s5 ; dsl_zalloc  (au18F_s10)
     +0x2d00 mv s6,a0 ; j +0x2d0c   /  +0x2d08 li s6,0                                                          (au18F_s11)
     +0x2d0c comm_max := (s9 << 8 | s3) mod 129 -> s3 ; beqz s3 ; dsl_zalloc                                    (au18F_s12)
     +0x2d3c mv s9,a0 ; j +0x2d48   /  +0x2d44 li s9,0                                                          (au18F_s13)
     +0x2d48 the header's six fields behind the UBSan alignment test (+0x3df4) and the ASan shadow tests; inflateGetHeader (au18F_s14)
     +0x2e34 mv s4,a0 ; the note's arguments ; jal dsl_note                                                      (au18F_s15)
     +0x2e60 beqz s4 (rc = 0: +0x2e88 the ihdr record's stores) ; li s4,1 ; +0x2eb0 reloads ; j +0x35e4        (au18F_s16)
   +0x35e4 is the AU accounting tail's entry (AU_H1_ACCT). *)
(*                      (AU_A18 reclaimed           by     ):            's handover (12 pieces, unchanged) plus the pieces it
   left open, au18F_s4 / au18F_s10 / au18F_s12 (the three maxima by multiply-high, proved symbolically as in my DU walk
   D17b/DU/Tr2/Seg/U_A18_proof.v PART 1: lor_shl8, mulhu_div257 / mulhu_div129, restated here (   )), then s14 .. s16.
   Read off              asan-ubsan target_run (dis/au18_a.dis, dis/au18_b.dis). *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.AddrEval.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Image OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ZBridge OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Walk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRep.   (* LAST *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.FpKitA.   (* LAST: the footprint kit (LibA/StepF zstep, brF_t / brF_f) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_AU18_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x1b70)).     (** = op-table word 18 *)
Definition P_AU18_RET_WI : Z := (addr! (AddrAU.f_target_run + 0x1b80)).    (** ra of the jal want_inf *)
Definition P_AU18_RET_ZH : Z := (addr! (AddrAU.f_target_run + 0x1b9c)).    (** ra of the jal dsl_zalloc(80): the header *)
Definition P_AU18_RET_U0 : Z := (addr! (AddrAU.f_target_run + 0x1bb8)).    (** ra of the first jal dsl_u8 *)
Definition P_AU18_RET_U1 : Z := (addr! (AddrAU.f_target_run + 0x1bc4)).
Definition P_AU18_RET_U2 : Z := (addr! (AddrAU.f_target_run + 0x1bf4)).
Definition P_AU18_RET_U3 : Z := (addr! (AddrAU.f_target_run + 0x1c00)).
Definition P_AU18_RET_U4 : Z := (addr! (AddrAU.f_target_run + 0x1c0c)).
Definition P_AU18_RET_U5 : Z := (addr! (AddrAU.f_target_run + 0x1c18)).
Definition P_AU18_RET_ZE : Z := (addr! (AddrAU.f_target_run + 0x1c30)).    (** ra of the jal dsl_zalloc(extra_max) *)
Definition P_AU18_NOEXTRA : Z := (addr! (AddrAU.f_target_run + 0x2cc4)).
Definition P_AU18_NAME : Z := (addr! (AddrAU.f_target_run + 0x2cc8)).      (** the name buffer's size and allocation *)
Definition P_AU18_RET_ZN : Z := (addr! (AddrAU.f_target_run + 0x2d00)).
Definition P_AU18_COMM : Z := (addr! (AddrAU.f_target_run + 0x2d0c)).      (** the comment buffer's size and allocation *)
Definition P_AU18_RET_ZC : Z := (addr! (AddrAU.f_target_run + 0x2d3c)).
Definition P_AU18_FILL : Z := (addr! (AddrAU.f_target_run + 0x2d48)).      (** the header's fields *)
Definition P_AU18_RET_GH : Z := (addr! (AddrAU.f_target_run + 0x2e34)).    (** ra of the jal inflateGetHeader *)
Definition P_AU18_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x2e60)).  (** ra of the jal dsl_note *)
Definition P_AU_ACCT : Z := (addr! (AddrAU.f_target_run + 0x35e4)).        (** the AU accounting tail's entry *)
Definition AU18_C129V : Z := (2^64 + 2) / 129.   (** the rodata word s4 holds from +0x2cd0 on (x / 129 = mulhu x C129) *)

Lemma AU18_C129V_eq : AU18_C129V = 142998016075267842.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** **            pure helpers for the three maxima (from my DU walk, PART 1 of D17b/DU/Tr2/Seg/U_A18_proof.v;    )   *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** clang's [(h << 8) | l] of two bytes (and of a quotient below 2^56 with a byte) is the sum *)
Lemma au18_lor_shl8 : forall l h, 0 <= l < 256 -> 0 <= h < 2^56 -> Z.lor (Z.shiftl h 8 mod 18446744073709551616) l = l + 256 * h.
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

Lemma au18_lor_byte_shl8 : forall l h, 0 <= l < 256 -> 0 <= h < 256 ->
  Z.lor (Z.shiftl h 8 mod 18446744073709551616) l mod 4294967296 = l + 256 * h.
Proof. intros l h Hl Hh. rewrite au18_lor_shl8 by lia. apply Z.mod_small. lia. Qed.

(** mulhu by the word (2^64 + 256) / 257 (AddrAU.a_target_run_9) is the quotient by 257 on 16-bit values *)
Lemma au18_mulhu_div257 : forall X, 0 <= X < 65536 -> Z.shiftr (X * 71777214294589696) 64 = X / 257.
Proof.
  intros X HX. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 64) with 18446744073709551616.
  pose proof (Z.div_mod X 257 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound X 257 ltac:(lia)) as MB.
  pose proof (Z.div_pos X 257 ltac:(lia) ltac:(lia)) as DP.
  set (q := X / 257) in *. set (r := X mod 257) in *.
  symmetry. apply (Z.div_unique _ _ q (X * 71777214294589696 - 18446744073709551616 * q)); [left|]; lia.
Qed.

(** mulhu by the word (2^64 + 2) / 129 (AddrAU.a_target_run_10) is the quotient by 129 on 16-bit values *)
Lemma au18_mulhu_div129 : forall X, 0 <= X < 65536 -> Z.shiftr (X * 142998016075267842) 64 = X / 129.
Proof.
  intros X HX. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 64) with 18446744073709551616.
  pose proof (Z.div_mod X 129 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound X 129 ltac:(lia)) as MB.
  pose proof (Z.div_pos X 129 ltac:(lia) ltac:(lia)) as DP.
  set (q := X / 129) in *. set (r := X mod 129) in *.
  symmetry. apply (Z.div_unique _ _ q (X * 142998016075267842 - 18446744073709551616 * q)); [left|]; lia.
Qed.

(** the register value zstep leaves for [s8 := u16 % 257] (+0x1bc4 .. +0x1be8), rewritten to the mod. Under this walk's
    imports zstep leaves the MASKED form (Z.land _ (2^64 - 1), Z.land _ (2^32 - 1), x + - y): the masks become mods by
    Z.land_ones first (      src/AU18P1.v, round au1p2) *)
Ltac au18_unmask :=
  change 18446744073709551615 with (Z.ones 64); change 4294967295 with (Z.ones 32);
  rewrite ?Z.land_ones by lia; change (2 ^ 64) with 18446744073709551616; change (2 ^ 32) with 4294967296.
Ltac au18_mod257 l h :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with (_ + - Z.lor _ _) =>
      replace e with ((l + 256 * h) mod 257);
      [| au18_unmask; rewrite (au18_lor_byte_shl8 l h) by lia; rewrite (au18_mulhu_div257 (l + 256 * h)) by lia;
         pose proof (Z.div_mod (l + 256 * h) 257 ltac:(lia)); pose proof (Z.mod_pos_bound (l + 256 * h) 257 ltac:(lia));
         pose proof (Z.div_pos (l + 256 * h) 257 ltac:(lia) ltac:(lia));
         set (q := (l + 256 * h) / 257) in *; set (r := (l + 256 * h) mod 257) in *;
         rewrite (Z.mod_small q 18446744073709551616) by lia; rewrite (au18_lor_shl8 q q) by lia; lia ]
    end
  end.

(** the register value zstep leaves for [s5 / s3 := u16 % 129] (+0x2cc8 .. +0x2cec, +0x2d0c .. +0x2d28) *)
Ltac au18_mod129 l h :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with (_ + - _ + - _) =>
      replace e with ((l + 256 * h) mod 129);
      [| au18_unmask; rewrite (au18_lor_byte_shl8 l h) by lia; rewrite (au18_mulhu_div129 (l + 256 * h)) by lia;
         pose proof (Z.div_mod (l + 256 * h) 129 ltac:(lia)); pose proof (Z.mod_pos_bound (l + 256 * h) 129 ltac:(lia));
         pose proof (Z.div_pos (l + 256 * h) 129 ltac:(lia) ltac:(lia));
         set (q := (l + 256 * h) / 129) in *; set (r := (l + 256 * h) mod 129) in *;
         rewrite (Z.mod_small q 18446744073709551616) by lia; rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 7) with 128;
         rewrite (Z.mod_small (q * 128) 18446744073709551616) by lia; lia ]
    end
  end.

(** +0x1b70: hn := 0 (slot SB + 504) ; want_inf(V, &hn) *)
Lemma au18F_s0 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (SB V : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= SB -> SB + 1024 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SB + 504) [C8 w0] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SB 536 ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SB + 504) [C8 (Z_to_bv 64 0)] -> munch [(SB + 504, SB + 512)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_WI) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 V) (Z_to_bv 64 (SB + 504)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_want_inf) fc None m' (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SB0 SBB MI W0 RG K. unfold P_AU18_ENTRY, P_AU18_RET_WI in *.
  pose proof (munch_refl [(SB + 504, SB + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x1b80: s4 := 2 ; the NULL test ; s3 := the stream ; dsl_zalloc(V, 80) (the gz_header) *)
Lemma au18F_s1 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (V pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 2) x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU_ACCT) fc None m (seg_rom psegs))) ->
  (pv <> 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_ZH) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V) (Z_to_bv 64 80) x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 pv) (Z_to_bv 64 2) x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR KN KZ.
  unfold P_AU18_RET_WI, P_AU18_RET_ZH, P_AU_ACCT in *.
  (* li s4,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  { subst pv. brF_f B0. try clear B0. zstep. apply KN. reflexivity. }
  brF_t B0. try clear B0.
  (* mv s3,a0 ; li a1,80 ; mv a0,s10 ; jal dsl_zalloc *)
  zstep. zstep. zstep. zstep.
  apply KZ. exact PNZ.
Qed.

(** +0x1b9c: back from dsl_zalloc(80) (a0 = the header q, or 0): the NULL test ; s2 := q ; the stream to slot 168 and the
    op index (s6) to slot 360 ; dsl_u8(V) *)
Lemma au18F_s2 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (SB V q : Z) (w1 w2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= SB -> SB + 1024 <= 2^64 -> 0 <= q < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SB + 168) [C8 w1] -> rw_cells psegs m (SB + 360) [C8 w2] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SB 536 ->
  (q = 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU_ACCT) fc None m (seg_rom psegs))) ->
  (forall (m' : word -> option byte), q <> 0 ->
     rw_cells psegs m' (SB + 168) [C8 x19] -> rw_cells psegs m' (SB + 360) [C8 x22] ->
     munch [(SB + 168, SB + 176); (SB + 360, SB + 368)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_U0) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 V) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 q) x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_ZH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SB0 SBB QR MI W1 W2 RG KG KU.
  unfold P_AU18_RET_ZH, P_AU18_RET_U0, P_AU_ACCT in *.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec q 0) as [QZ|QNZ].
  { subst q. brF_f B0. try clear B0. zstep. apply KG. reflexivity. }
  brF_t B0. try clear B0.
  pose proof (munch_refl [(SB + 168, SB + 176); (SB + 360, SB + 368)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s2,a0 ; sd s3,168(s1) ; sd s6,360(s1) ; mv a0,s10 ; jal dsl_u8 *)
  zstep. zstep. zstep. zstep. zstep.
  eapply KU; eassumption.
Qed.

(** +0x1bb8: back from the first dsl_u8: s3 := its byte ; dsl_u8(V) *)
Lemma au18F_s3 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (V : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_U1) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V) x11 x12 x13 x14 x15 x16 x17
                   x18 x10 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_U0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_AU18_RET_U0, P_AU18_RET_U1 in *.
  (* mv s3,a0 ; mv a0,s10 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x1bf4 / +0x1c00 / +0x1c0c: back from dsl_u8 3, 4, 5: s6 / s5 / s3 := the byte ; dsl_u8(V) *)
Lemma au18F_s5 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (V : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_U3) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x10 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_U2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_AU18_RET_U2, P_AU18_RET_U3 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma au18F_s6 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (V : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_U4) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x10 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_U3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_AU18_RET_U3, P_AU18_RET_U4 in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma au18F_s7 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (V : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_U5) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V) x11 x12 x13 x14 x15 x16 x17
                   x18 x10 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_U4) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_AU18_RET_U4, P_AU18_RET_U5 in *.
  zstep. zstep. zstep. exact K.
Qed.

(** +0x1c18: back from the sixth dsl_u8: s9 := its byte ; extra_max (s8) = 0 -> +0x2cc4, else dsl_zalloc(V, extra_max) *)
Lemma au18F_s8 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (V em : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
  0 <= em < 2^64 ->
  (em = 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 em) x10 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU18_NOEXTRA) fc None m (seg_rom psegs))) ->
  (em <> 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_ZE) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V) (Z_to_bv 64 em) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 em) x10 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 em) x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_U5) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros EMR KN KZ.
  unfold P_AU18_RET_U5, P_AU18_RET_ZE, P_AU18_NOEXTRA in *.
  (* mv s9,a0 ; bnez s8 *)
  zstep. zstep.
  destruct (Z.eq_dec em 0) as [EZ|ENZ].
  { subst em. brF_f B0. try clear B0. zstep. apply KN. reflexivity. }
  brF_t B0. try clear B0.
  (* mv a0,s10 ; mv a1,s8 ; jal dsl_zalloc *)
  zstep. zstep. zstep.
  apply KZ. exact ENZ.
Qed.

(** +0x1c30: back from dsl_zalloc(extra_max) (a0 = e): slot 232 := e ; j +0x2cc8 *)
Lemma au18F_s9 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (SB : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= SB -> SB + 1024 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SB + 232) [C8 w0] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SB 536 ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SB + 232) [C8 x10] -> munch [(SB + 232, SB + 240)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU18_NAME) fc None m' (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_ZE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SB0 SBB MI W0 RG K. unfold P_AU18_RET_ZE, P_AU18_NAME in *.
  pose proof (munch_refl [(SB + 232, SB + 240)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd a0,232(s1) ; j +0x2cc8 *)
  zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x2cc4: no extra buffer: slot 232 := 0 ; on to +0x2cc8 *)
Lemma au18F_s9z : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (SB : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= SB -> SB + 1024 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SB + 232) [C8 w0] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SB 536 ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SB + 232) [C8 (Z_to_bv 64 0)] -> munch [(SB + 232, SB + 240)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU18_NAME) fc None m' (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_NOEXTRA) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SB0 SBB MI W0 RG K. unfold P_AU18_NOEXTRA, P_AU18_NAME in *.
  pose proof (munch_refl [(SB + 232, SB + 240)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,232(s1) *)
  zstep.
  eapply K; eassumption.
Qed.

(** +0x2d00: back from dsl_zalloc(name_max) (a0 = the name buffer): s6 := it ; j +0x2d0c *)
Lemma au18F_s11 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_COMM) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_ZN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_AU18_RET_ZN, P_AU18_COMM in *.
  (* mv s6,a0 ; j +0x2d0c *)
  zstep. zstep. exact K.
Qed.

(** +0x2d3c: back from dsl_zalloc(comm_max) (a0 = the comment buffer): s9 := it ; j +0x2d48 *)
Lemma au18F_s13 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_FILL) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_ZC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_AU18_RET_ZC, P_AU18_FILL in *.
  (* mv s9,a0 ; j +0x2d48 *)
  zstep. zstep. exact K.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** **            the pieces the handover left open                                                                   *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** +0x1bc4: back from the second dsl_u8 (a0 = b1; s3 = b0): s8 := extra_max = (b0 + 256 b1) % 257 by multiply-high
    with the rodata word (2^64 + 256) / 257 ; dsl_u8(V) *)
Lemma au18F_s4 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (V b0 b1 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  mem_inv psegs m -> 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  (forall (y11 y12 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_U2) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V) y11 y12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 b0) x20 x21 x22 x23 (Z_to_bv 64 ((b0 + 256 * b1) mod 257)) x25 (Z_to_bv 64 V)
                      x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b1) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 b0) x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_U1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MI B0 B1 RI K. unfold P_AU18_RET_U1, P_AU18_RET_U2 in *.
  (* sll a0,a0,8 ; auipc a1 ; ld a1 = C257 ; or a0,a0,s3 ; sll a0,a0,32 ; srl a0,a0,32 ; mulhu a1,a0,a1 ; sll a2,a1,8 ;
     or a1,a2,a1 ; sub s8,a0,a1 ; mv a0,s10 ; jal dsl_u8 *)
  do 12 zstep.
  au18_mod257 b0 b1.
  apply K.
Qed.

(** +0x2cc8: s5 := name_max = (b2 + 256 b3) % 129 (b2 in s6, b3 in s5; C129 loaded into s4) ; name_max = 0 -> s6 := 0, on
    to +0x2d0c ; else dsl_zalloc(V, name_max) *)
Lemma au18F_s10 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (V b2 b3 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  mem_inv psegs m -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  (forall (y10 y11 y12 : word), (b2 + 256 * b3) mod 129 = 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 AU18_C129V) (Z_to_bv 64 0) (Z_to_bv 64 0) x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU18_COMM) fc None m (seg_rom psegs))) ->
  (forall (y12 : word), (b2 + 256 * b3) mod 129 <> 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_ZN) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V)
                      (Z_to_bv 64 ((b2 + 256 * b3) mod 129)) y12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 AU18_C129V) (Z_to_bv 64 ((b2 + 256 * b3) mod 129)) (Z_to_bv 64 b2) x23 x24 x25
                      (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 b3) (Z_to_bv 64 b2) x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_NAME) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MI B2 B3 RI KN KZ. unfold P_AU18_NAME, P_AU18_COMM, P_AU18_RET_ZN in *.
  (* sll s5,s5,8 ; auipc a0 ; ld s4 = C129 ; or a0,s5,s6 ; sll a0,a0,32 ; srl a0,a0,32 ; mulhu a1,a0,s4 ; sll a2,a1,7 ;
     sub a0,a0,a1 ; sub s5,a0,a2 *)
  do 10 zstep.
  au18_mod129 b2 b3.
  pose proof (Z.mod_pos_bound (b2 + 256 * b3) 129 ltac:(lia)) as NMR.
  remember ((b2 + 256 * b3) mod 129) as nm eqn:ENM.
  (* beqz s5 *)
  zstep.
  destruct (Z.eq_dec nm 0) as [E0|EN0].
  - rewrite E0 in *. brF_t B0. try clear B0.
    (* +0x2d08: li s6,0 *)
    zstep. rewrite <- AU18_C129V_eq. apply KN. exact eq_refl.
  - brF_f B0. try clear B0.
    (* mv a0,s10 ; mv a1,s5 ; jal dsl_zalloc *)
    zstep. zstep. zstep. rewrite <- AU18_C129V_eq. apply KZ. exact EN0.
Qed.

(** +0x2d0c: s3 := comm_max = (b4 + 256 b5) % 129 (b4 in s3, b5 in s9; C129 in s4) ; comm_max = 0 -> s9 := 0, on to
    +0x2d48 ; else dsl_zalloc(V, comm_max) (s9 then holds b5 << 8 until the payload replaces it) *)
Lemma au18F_s12 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (V b4 b5 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
  0 <= b4 < 256 -> 0 <= b5 < 256 ->
  (forall (y10 y11 y12 : word), (b4 + 256 * b5) mod 129 = 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 0) (Z_to_bv 64 AU18_C129V) x21 x22 x23 x24 (Z_to_bv 64 0) (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU18_FILL) fc None m (seg_rom psegs))) ->
  (forall (y12 y25 : word), (b4 + 256 * b5) mod 129 <> 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_ZC) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V)
                      (Z_to_bv 64 ((b4 + 256 * b5) mod 129)) y12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 ((b4 + 256 * b5) mod 129)) (Z_to_bv 64 AU18_C129V) x21 x22 x23 x24 y25 (Z_to_bv 64 V)
                      x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 b4) (Z_to_bv 64 AU18_C129V) x21 x22 x23 x24 (Z_to_bv 64 b5) (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_COMM) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros B4 B5 KN KZ. unfold P_AU18_COMM, P_AU18_FILL, P_AU18_RET_ZC in *. rewrite AU18_C129V_eq in *.
  (* sll s9,s9,8 ; or a0,s9,s3 ; sll a0,a0,32 ; srl a0,a0,32 ; mulhu a1,a0,s4 ; sll a2,a1,7 ; sub a0,a0,a1 ; sub s3,a0,a2 *)
  do 8 zstep.
  au18_mod129 b4 b5.
  pose proof (Z.mod_pos_bound (b4 + 256 * b5) 129 ltac:(lia)) as CMR.
  remember ((b4 + 256 * b5) mod 129) as cm eqn:ECM.
  (* beqz s3 *)
  zstep.
  destruct (Z.eq_dec cm 0) as [E0|EN0].
  - rewrite E0 in *. brF_t B0. try clear B0.
    (* +0x2d44: li s9,0 *)
    zstep. apply KN. reflexivity.
  - brF_f B0. try clear B0.
    (* mv a0,s10 ; mv a1,s3 ; jal dsl_zalloc *)
    zstep. zstep. zstep. apply KZ. exact EN0.
Qed.

(** the 80-byte gz_header field by field (my DU walk's hcellsIH; the same struct layout, AddrAUo's offsets): text, pad,
    time, xflags, os, extra @24, extra_len, extra_max @36, name @40, name_max @48, pad, comment @56, comm_max @64, hcrc,
    done @72, pad *)
Definition au18_hcells (pe emx pn nmx pc cmx : Z) : list cell :=
  [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 emx); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 nmx);
   CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   CB 4 (repeat (Z_to_bv 8 0) 4)].

(** D17b/DU/Tr2/PSpFrame.v l.271-272 (a DU frame text; restated here,    ) *)
Lemma au18_le8_zero : le8 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 8. Proof. vm_compute. reflexivity. Qed.
Lemma au18_le4_zero : le4 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 4. Proof. vm_compute. reflexivity. Qed.

Lemma au18_hcells_zero : forall m p, rw_cells psegs m p [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
  rw_cells psegs m p (au18_hcells 0 0 0 0 0 0).
Proof.
  intros m p H. eapply rw_cells_recast; [exact H| | | reflexivity].
  - unfold au18_hcells. cbn. repeat split; reflexivity.
  - unfold au18_hcells. cbn [cells_bytes cbytes]. rewrite !au18_le8_zero, !au18_le4_zero. cbn [repeat app]. reflexivity.
Qed.

(** the shadow address the code computes for the struct's field at q + k (q 8-aligned): the struct's shadow + k / 8 *)
Lemma au18_shadow_off : forall q k, q mod 8 = 0 -> 0 <= q -> 0 <= k ->
  Z.shiftr (q + k) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + k / 8.
Proof.
  intros q k H8 H0 Hk. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (Q : q = (q / 8) * 8) by (pose proof (Z.div_mod q 8 ltac:(lia)); lia).
  rewrite Q at 1. rewrite Z.div_add_l by lia. lia.
Qed.

(** clang's [p ? e : 0] ([seqz ; add -1 ; and]) then [sext.w], as zstep leaves it under this walk's imports (the masked
    twin of my DU walk's sel_sx32U), for a value below 2^31 *)
Lemma au18_sel_sx32 : forall p e, 0 <= p < 2^64 -> 0 <= e < 2^31 ->
  bv_swrap 32 (Z.land (Z.land (Z.b2z (p <? 1) + -1) 18446744073709551615) e + 0) = (if p =? 0 then 0 else e).
Proof.
  intros p e Hp He. change 18446744073709551615 with (Z.ones 64). rewrite (Z.land_ones _ 64) by lia.
  change (2 ^ 64) with 18446744073709551616.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  destruct (Z.eqb_spec p 0) as [->|NZ].
  - cbn. reflexivity.
  - replace (p <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
    change ((0 + -1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia.
    rewrite (Z.mod_small e (2 ^ 64)) by lia. rewrite Z.add_0_r. rewrite Z.mod_small by lia. lia.
Qed.

(** +0x2d48: the header's fields. ld a4 = slot 232 (the extra buffer) ; the UBSan alignment test on s2 (-> +0x3df4, not
    taken) ; then for each of the six fields the ASan shadow test of its address (shadow base from slot 392; an 8-byte
    field's nonzero byte -> the report at +0x3ea4 / +0x3ea8 / +0x3eac, a 4-byte field's -> the slow path +0x3804 / +0x3814
    / +0x3824; none taken: the header's shadow is zero) and its store (the maxima as dsl.c's [p ? max : 0]) ;
    inflateGetHeader(slot 168's stream, s2) *)
Lemma au18F_s14 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (SB q pv pe pn pc em nm cm : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x23 x26 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= SB -> SB + 1024 <= 2^64 ->
  0 < q -> q mod 8 = 0 -> AddrAU.img_hi <= q -> q + 80 <= 2^64 -> (q + 80 <= SB \/ SB + 1024 <= q) ->
  0 <= pv < 2^64 -> 0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
  0 <= em < 257 -> 0 <= nm < 129 -> 0 <= cm < 129 ->
  mem_inv psegs m ->
  rw_cells psegs m (SB + 232) [C8 (Z_to_bv 64 pe)] ->
  rw_cells psegs m (SB + 392) [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)] ->
  rw_cells psegs m (SB + 168) [C8 (Z_to_bv 64 pv)] ->
  rw_cells psegs m q [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
  (* the shadow bytes of the struct's granules 3 .. 8 (fields @24 .. @64; q is 8-aligned), zero, and apart from it *)
  rw_cells psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 3)
    [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  (q + 80 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 3
   \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 9 <= q) ->
  (* the footprint: the frame's slots, the struct, its six shadow bytes *)
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SB 536 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG q 80 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 3) 6 ->
  (forall (m' : word -> option byte) (emx nmx cmx : Z),
     emx = (if pe =? 0 then 0 else em) -> nmx = (if pn =? 0 then 0 else nm) -> cmx = (if pc =? 0 then 0 else cm) ->
     rw_cells psegs m' q (au18_hcells pe emx pn nmx pc cmx) ->
     munch [(q, q + 80)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_GH) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 pv) (Z_to_bv 64 q) x12
                      (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 pe) x15 x16 x17
                      (Z_to_bv 64 q) (Z_to_bv 64 cmx) x20 (Z_to_bv 64 nmx) (Z_to_bv 64 pn) x23 (Z_to_bv 64 emx)
                      (Z_to_bv 64 pc) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_inflateGetHeader) fc None m' (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 q) (Z_to_bv 64 cm) x20 (Z_to_bv 64 nm) (Z_to_bv 64 pn) x23 (Z_to_bv 64 em) (Z_to_bv 64 pc)
                   x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_FILL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SB0 SBB Q0 Q8 QI QB QSB PVR PER PNR PCR EMR NMR CMR MI W232 W392 W168 HZ SHZ SAP RG RQ RS K.
  unfold P_AU18_FILL, P_AU18_RET_GH in *.
  pose proof (au18_hcells_zero _ _ HZ) as HC. clear HZ. unfold au18_hcells in HC.
  pose proof (munch_refl [(q, q + 80)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* ld a4,232(s1) ; and a0,s2,7 *)
  zstep. zstep.
  rewrite (land7_mod8 q) by lia.
  (* beqz a0 (to +0x2d58; else j +0x3df4) *)
  zstep. brF_t B0. try clear B0.
  (* add a0,s2,24 ; srl a1,a0,3 ; ld a3,392(s1) ; add a1,a1,a3 *)
  do 4 zstep.
  rewrite (au18_shadow_off q 24) by lia. change (24 / 8) with 3.
  (* lbu a1,0(a1) *)
  pose proof (Lib.Step.rw_cells_read psegs _ _ _ 0%nat _ SHZ eq_refl) as R.
  cbn [csize cbytes Z.of_nat] in R. rewrite Z.add_0_r in R.
  zstep. clear R.
  (* beqz a1 (to +0x2d74; else the report) ; sd a4,24(s2) *)
  zstep; try (brF_t B0; try clear B0). zstep.
  (* add a0,s2,36 ; srl a1,a0,3 ; add a1,a1,a3 ; lb a1,0(a1) ; bnez a1 (the slow path, not taken) *)
  do 3 zstep. rewrite (au18_shadow_off q 36) by lia. change (36 / 8) with 4.
  pose proof (Lib.Step.rw_cells_read psegs _ _ _ 1%nat _ SHZ eq_refl) as R.
  cbn [csize cbytes Z.of_nat] in R.
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 3 + 1)
    with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 4) in R by lia.
  zstep. clear R. zstep; try (brF_f B0; try clear B0).
  (* seqz a1,a4 ; add a0,s2,40 ; add a1,a1,-1 ; and s8,a1,s8 ; srl a1,a0,3 ; sext.w s8,s8 ; sw s8,36(s2) ; add a1,a1,a3 *)
  do 8 zstep. rewrite (au18_shadow_off q 40) by lia. change (40 / 8) with 5.
  (* lbu a1,0(a1) ; beqz a1 (to +0x2db8; else the report) ; sd s6,40(s2) *)
  pose proof (Lib.Step.rw_cells_read psegs _ _ _ 2%nat _ SHZ eq_refl) as R.
  cbn [csize cbytes Z.of_nat] in R.
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 3 + 2)
    with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 5) in R by lia.
  zstep. clear R. zstep; try (brF_t B0; try clear B0). zstep.
  (* add a0,s2,48 ; srl a1,a0,3 ; add a1,a1,a3 ; lb a1,0(a1) ; bnez a1 (the slow path, not taken) *)
  do 3 zstep. rewrite (au18_shadow_off q 48) by lia. change (48 / 8) with 6.
  pose proof (Lib.Step.rw_cells_read psegs _ _ _ 3%nat _ SHZ eq_refl) as R.
  cbn [csize cbytes Z.of_nat] in R.
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 3 + 3)
    with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 6) in R by lia.
  zstep. clear R. zstep; try (brF_f B0; try clear B0).
  (* seqz a1,s6 ; add a0,s2,56 ; add a1,a1,-1 ; and s5,a1,s5 ; srl a1,a0,3 ; sext.w s5,s5 ; sw s5,48(s2) ; add a1,a1,a3 *)
  do 8 zstep. rewrite (au18_shadow_off q 56) by lia. change (56 / 8) with 7.
  (* lbu a1,0(a1) ; beqz a1 (to +0x2dfc; else the report) ; sd s9,56(s2) *)
  pose proof (Lib.Step.rw_cells_read psegs _ _ _ 4%nat _ SHZ eq_refl) as R.
  cbn [csize cbytes Z.of_nat] in R.
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 3 + 4)
    with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 7) in R by lia.
  zstep. clear R. zstep; try (brF_t B0; try clear B0). zstep.
  (* add a0,s2,64 ; srl a1,a0,3 ; add a1,a1,a3 ; lb a1,0(a1) ; bnez a1 (the slow path, not taken) *)
  do 3 zstep. rewrite (au18_shadow_off q 64) by lia. change (64 / 8) with 8.
  pose proof (Lib.Step.rw_cells_read psegs _ _ _ 5%nat _ SHZ eq_refl) as R.
  cbn [csize cbytes Z.of_nat] in R.
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 3 + 5)
    with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of q + 8) in R by lia.
  zstep. clear R. zstep; try (brF_f B0; try clear B0).
  (* seqz a0,s9 ; add a0,a0,-1 ; and s3,a0,s3 ; sext.w s3,s3 ; sw s3,64(s2) *)
  do 5 zstep.
  (* ld a0,168(s1) ; mv a1,s2 ; jal inflateGetHeader *)
  do 3 zstep.
  rewrite (au18_sel_sx32 pe em), (au18_sel_sx32 pn nm), (au18_sel_sx32 pc cm) in HC |- * by lia.
  eapply K; [exact eq_refl| exact eq_refl| exact eq_refl| | exact MU| exact WM| eassumption].
  unfold au18_hcells. exact HC.
Qed.

(** my DU walk's le8_Z_to_bv / rw_cells_C8_loIH / wb_of_add64IH (11-15 Lib/CellBridge.v:76, P_infhdrO_tl.v:99 / :111;
    restated here,    ) *)
Lemma au18_le8_Z_to_bv : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Z_to_le_bytes_mod 8 v 64). lia.
Qed.

Lemma au18_C8_lo : forall m A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (Z.shiftr v 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite au18_le8_Z_to_bv in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.

Lemma au18_wb_of_add64 : forall hnv, bv_unsigned (Z_to_bv 8 hnv) + -64 = DslZlib.WB_OF hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  lia.
Qed.

(** +0x2e34: back from inflateGetHeader (a0 = rc): s4 := rc ; the note's arguments (a2 = WB_OF hn from the low byte of the
    hn cell at s1 + 504, a3 = emax, a4 = nmax, a5 = cmax, a6 = rc ; a1 = the format AddrAU.d___str__60
    "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d\n") ; dsl_note(V, ..) *)
Lemma au18F_s15 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (SB V hnv emx nmx cmx : Z) (rc : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= SB -> SB + 1024 <= 2^64 -> 0 <= emx < 2^64 -> 0 <= nmx < 2^64 -> 0 <= cmx < 2^64 ->
  rw_cells psegs m (SB + 504) [C8 (Z_to_bv 64 hnv)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SB 536 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU18_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 V)
                   (Z_to_bv 64 AddrAU.d___str__60) (Z_to_bv 64 (DslZlib.WB_OF hnv)) (Z_to_bv 64 emx) (Z_to_bv 64 nmx)
                   (Z_to_bv 64 cmx) rc x17
                   x18 (Z_to_bv 64 cmx) rc (Z_to_bv 64 nmx) x22 x23 (Z_to_bv 64 emx) x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) rc x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 cmx) x20 (Z_to_bv 64 nmx) x22 x23 (Z_to_bv 64 emx) x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_GH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SB0 SBB EXR NXR CXR HN RG K.
  unfold P_AU18_RET_GH, P_AU18_RET_NOTE in *.
  (* mv s4,a0 *)
  zstep.
  (* lbu a0,504(s1) *)
  pose proof (au18_C8_lo _ _ _ HN) as HN1.
  pose proof (Lib.Step.rw_cells_read psegs _ _ _ 0%nat _ HN1 eq_refl) as R.
  cbn [csize cbytes Z.of_nat] in R. rewrite Z.add_0_r in R.
  zstep. clear R HN1.
  (* add a2,a0,-64 ; auipc a0 ; add a1 = the format ; mv a0,s10 ; mv a3,s8 ; mv a4,s5 ; mv a5,s3 ; mv a6,s4 ; jal dsl_note *)
  do 9 zstep.
  rewrite au18_wb_of_add64.
  exact K.
Qed.

(** +0x2e60: back from the note: rc = 0 (beqz s4 -> +0x2e88): dsl.c's ihdr record through the frame word s1 + 336 (the
    struct, the three buffers, their maxima, 0; AddrAU.d_ihdr, 48 bytes) ; rc <> 0: s4 := 1. Then (+0x2eb0) s5 := the
    frame word s1 + 368, s8 := 1, s6 := the frame word s1 + 360 (the op index saved at +0x1bac) ; j +0x35e4, the AU
    accounting tail *)
Lemma au18F_s16 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (SB V q pe pn pc emx nmx cmx : Z)
    (rc w360 w368 w0 w8 w16 w24 w32 w36 w40 w44 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= SB -> SB + 1024 <= 2^64 -> 0 <= q < 2^64 -> 0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
  0 <= emx < 2^64 -> 0 <= nmx < 2^64 -> 0 <= cmx < 2^64 ->
  mem_inv psegs m ->
  rw_cells psegs m (SB + 336) [C8 (Z_to_bv 64 AddrAU.d_ihdr)] -> rw_cells psegs m (SB + 232) [C8 (Z_to_bv 64 pe)] ->
  rw_cells psegs m (SB + 360) [C8 w360] -> rw_cells psegs m (SB + 368) [C8 w368] ->
  rw_cells psegs m AddrAU.d_ihdr [C8 w0; C8 w8; C8 w16; C8 w24; C4 w32; C4 w36; C4 w40; C4 w44] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SB 536 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.d_ihdr 48 ->
  (* exit E: rc <> 0, no record, s4 = 1 *)
  (bv_unsigned rc <> 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 q) (Z_to_bv 64 cmx) (Z_to_bv 64 1) w368 w360 x23 (Z_to_bv 64 1) (Z_to_bv 64 pc)
                      (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU_ACCT) fc None m (seg_rom psegs))) ->
  (* exit O: rc = 0, the ihdr record, s4 = rc *)
  (forall (m' : word -> option byte), bv_unsigned rc = 0 ->
     rw_cells psegs m' AddrAU.d_ihdr [C8 (Z_to_bv 64 q); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pc);
                                      C4 (Z_to_bv 64 emx); C4 (Z_to_bv 64 nmx); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0)] ->
     munch [(AddrAU.d_ihdr, AddrAU.d_ihdr + 48)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 AddrAU.d_ihdr) (Z_to_bv 64 pe) x12 x13 x14 x15
                      x16 x17 (Z_to_bv 64 q) (Z_to_bv 64 cmx) rc w368 w360 x23 (Z_to_bv 64 1) (Z_to_bv 64 pc)
                      (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU_ACCT) fc None m' (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 q) (Z_to_bv 64 cmx) rc (Z_to_bv 64 nmx) (Z_to_bv 64 pn) x23 (Z_to_bv 64 emx) (Z_to_bv 64 pc)
                   (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SB0 SBB QR PER PNR PCR EXR NXR CXR MI W336 W232 W360 W368 IH RG RH KE KO.
  unfold P_AU18_RET_NOTE, P_AU_ACCT in *.
  pose proof (munch_refl [(AddrAU.d_ihdr, AddrAU.d_ihdr + 48)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* beqz s4 *)
  zstep.
  destruct (Z.eq_dec (bv_unsigned rc) 0) as [R0|RN].
  2: { brF_f B0. try clear B0.
       (* li s4,1 ; j +0x2eb0 ; ld s5,368(s1) ; li s8,1 ; ld s6,360(s1) ; j +0x35e4 *)
       do 6 zstep.
       apply KE. exact RN. }
  brF_t B0. try clear B0.
  (* ld a0,336(s1) ; sd s2,0(a0) ; ld a1,232(s1) ; sd a1,8(a0) ; sd s6,16(a0) ; sd s9,24(a0) ; sw s8,32(a0) ;
     sw s5,36(a0) ; sw s3,40(a0) ; sw zero,44(a0) ; ld s5,368(s1) ; li s8,1 ; ld s6,360(s1) ; j +0x35e4 *)
  do 14 zstep.
  eapply KO; [exact R0| eassumption| exact MU| exact WM| eassumption].
Qed.
End AU_A18_walkF.

(* ======================================================================================================= *)
(** ** part AU_A18_lib (built alone as src/AU_A18_lib.v): its Requires, then the module with its Imports and body       *)
(* ======================================================================================================= *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require AddrEval.
From Stdlib Require ZArith NArith List Lia Bool.
From Stdlib Require Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts DState VmRepA ArmSpecA DslMonad DslPrimD DslRunD DslZlibD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteS A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.
Module AU_A18_lib.
(*                      (claim AU_A18): the pure facts the AU arm-18 proof composes with (    local copies, each cited):
   the note's D-state step (sites/au/note_siteA_r2.vnote_dA) against A_ksiteS.mfA and ArmSpecA.dinv (         's
   D17b/DUAU/Tr2/Pf/AU_A21_lib.v vnote_dA_mf / vnote_dA_dinv, restated), and the note's line (dsl.c fa6ddf48's OP_INF_HEADER
   note, ZArmsGen.op_inf_header l.654-655): "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d\n", the pin's format
   AddrAU.d___str__60 (read off the pin by                 ). *)
Import -(notations) DslBytes DslState DslRun.
Import -(notations) ZIface DeflateState InflateState.
Import -(notations) DslZlib.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.AddrEval.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import Stdlib.Strings.String.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_pieces OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_sn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

(** the note's D-state step is one mfA frame (AU_A21_lib.v vnote_dA_mf,    ) *)
Lemma au18_vnote_dA_mf : forall l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 1 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d).
Proof.
  intros l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.

(** dinv rides through the note (AU_A21_lib.v vnote_dA_dinv,    ) *)
Lemma au18_vnote_dA_dinv : forall l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d ->
  dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d).
Proof.
  intros l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia.
Qed.

(** dsl_bounded's value (ArmKitM1A.boundedDA: Z.to_N x mod (cap + 1)) as the walk's Z modulus *)
Lemma au18_bounded_Z : forall x (n : N), 0 <= x -> Z.of_N (Z.to_N x mod n) = x mod Z.of_N n.
Proof. intros x n H. rewrite N2Z.inj_mod. rewrite Z2N.id by exact H. reflexivity. Qed.

(** a grant (A_zallocA.zgrantA) is a zero-line mfA frame *)
Lemma au18_mfA_zgrant : forall (d : DS) p t, d_pc d <= d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p t).
Proof.
  intros d p t PC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA.
  destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(** mfA composes *)
Lemma au18_mfA_trans : forall k1 k2 (d1 d2 d3 : DS), 0 <= k1 -> 0 <= k2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k1 d1 d2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k2 d2 d3 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA (k1 + k2) d1 d3.
Proof.
  intros k1 k2 d1 d2 d3 K1 K2 A B. destruct A, B. constructor; try congruence; try lia.
  - destruct mfa_out as [n1 E1], mfa_out0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mfa_arena as [n1 E1], mfa_arena0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.

(** mfA within the arm's budget is an arm frame (AU_A21_lib.arm_frame_mfA1 at k lines) *)
Lemma au18_mfA_arm_frame : forall k (d d' : DS), 0 <= k <= 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d' -> arm_frame d d'.
Proof.
  intros k d d' K A. destruct A.
  constructor; try congruence; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; try lia; assumption.
Qed.

(** ---- the note's line ---- *)
Lemma au18_udigits_aux_length : forall f v, (List.length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux List.length]; [lia|].
  destruct (v =? 0); cbn [List.length]; [lia|]. rewrite length_app. cbn [List.length]. specialize (IH (v / 10)). lia.
Qed.
Lemma au18_udecZ_length : forall v, (1 <= List.length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [List.length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [List.length]. pose proof (au18_udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma au18_sdecZ_length : forall v, (1 <= List.length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (au18_udecZ_length (- v)). pose proof (au18_udecZ_length v). destruct (v <? 0); cbn [List.length]; lia. Qed.

Definition FMT_inf_headerA : list Z := str "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d" ++ [10; 0].
(** the model's line (ZArmsGen.op_inf_header l.654-655) *)
Definition header_line_r2A (wb emax nmax cmax rcv : Z) : list Z :=
  s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ emax ++ s" nmax=" ++ udecZ nmax ++ s" cmax=" ++ udecZ cmax
  ++ s" rc=" ++ sdecZ rcv ++ nl.

Lemma line_inf_headerA : forall wb emax nmax cmax rcv,
  -2^31 <= wb < 2^31 -> 0 <= emax < 2^32 -> 0 <= nmax < 2^32 -> 0 <= cmax < 2^32 -> -2^31 <= rcv < 2^31 ->
  renders FMT_inf_headerA [PA_i wb; PA_u emax; PA_u nmax; PA_u cmax; PA_i rcv] (header_line_r2A wb emax nmax cmax rcv).
Proof. intros wb emax nmax cmax rcv R1 R2 R3 R4 R5. unfold FMT_inf_headerA, header_line_r2A, nl. pp_line. Qed.

Lemma header_line_r2A_len : forall wb emax nmax cmax rcv, 1 <= zlength (header_line_r2A wb emax nmax cmax rcv) <= 239.
Proof.
  intros wb emax nmax cmax rcv. unfold header_line_r2A, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (au18_sdecZ_length wb) as L1. pose proof (au18_udecZ_length emax) as L2.
  pose proof (au18_udecZ_length nmax) as L3. pose proof (au18_udecZ_length cmax) as L4.
  pose proof (au18_sdecZ_length rcv) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ wb). generalize dependent (udecZ emax). generalize dependent (udecZ nmax).
  generalize dependent (udecZ cmax). generalize dependent (sdecZ rcv). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma header_line_r2A_bytes : forall wb emax nmax cmax rcv,
  Forall (fun ch => 0 <= ch < 256) (header_line_r2A wb emax nmax cmax rcv).
Proof.
  intros. unfold header_line_r2A, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** the format is PenvA's row at AddrAU.d___str__60 *)
Lemma fmt_static_inf_headerA :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.fmt_staticA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__60 FMT_inf_headerA = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_calls_inf_headerA : forall wb emax nmax cmax rcv,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.fp_calls (List.length FMT_inf_headerA) FMT_inf_headerA
    [PA_i wb; PA_u emax; PA_u nmax; PA_u cmax; PA_i rcv] = [].
Proof. intros. vm_compute. reflexivity. Qed.
End AU_A18_lib.

(* ======================================================================================================= *)
(** ** part AU_A18_libF (built alone as src/AU_A18_libF.v): its Requires, then the module with its Imports and body       *)
(* ======================================================================================================= *)
From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Tac Image Walk Arr RunConst Frame Cells InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_tr_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.   (* LAST *)
Module AU_A18_libF.
(*                      (claim AU_A18): frame facts for the AU arm-18 proof (cell carving of target_run's scratch runs). *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Image OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Walk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

(** an 8-byte cell read as a word (11-15 Both A_hdrA.v h18A_cast_midA's one-cell case) *)
Lemma au18_cb8_c8 : forall m A bs, length bs = 8%nat -> rw_cells psegs m A [CB 8 bs] ->
  rw_cells psegs m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs L H. eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. split; [exact I| exact I].
  - cbn [cells_bytes cbytes]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.le8_of_bytes by exact L. reflexivity.
Qed.

(** a 4-byte cell read as a word (ABytes.le4_of_bytes) *)
Lemma au18_cb4_c4 : forall m A bs, length bs = 4%nat -> rw_cells psegs m A [CB 4 bs] ->
  rw_cells psegs m A [C4 (le_bytes_to_word bs)].
Proof.
  intros m A bs L H. eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. split; [exact I| exact I].
  - cbn [cells_bytes cbytes]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.le4_of_bytes by exact L. reflexivity.
Qed.

(** any 48 bytes of cells (LibRepA's ll_staticsA at AddrAU.d_ihdr) as dsl.c's ihdr record's typed cells: four words and
    four 4-byte fields (my DU core's rec_cells_ofU over CB splits) *)
Lemma au18_ihdr_cells : forall m A cs, cells_size cs = 48%nat -> rw_cells psegs m A cs ->
  exists w0 w8 w16 w24 w32 w36 w40 w44 : word,
    rw_cells psegs m A [C8 w0; C8 w8; C8 w16; C8 w24; C4 w32; C4 w36; C4 w40; C4 w44].
Proof.
  intros m A cs SZ H.
  pose proof (rw_cells_merge psegs m A [] cs [] ltac:(rewrite app_nil_r; exact H)) as Y. rewrite SZ in Y. cbn [app] in Y.
  pose proof (rw_cells_split_CB psegs m A [] 48 (cells_bytes cs) [] [8; 8; 8; 8; 4; 4; 4; 4]%nat Y eq_refl) as Z0.
  cbn [mk_CB_cells app] in Z0. clear Y.
  pose proof Z0 as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & _).
  match type of Z0 with rw_cells _ _ _ [CB _ ?b1; CB _ ?b2; CB _ ?b3; CB _ ?b4; CB _ ?b5; CB _ ?b6; CB _ ?b7; CB _ ?b8] =>
    exists (le_bytes_to_word b1), (le_bytes_to_word b2), (le_bytes_to_word b3), (le_bytes_to_word b4),
           (le_bytes_to_word b5), (le_bytes_to_word b6), (le_bytes_to_word b7), (le_bytes_to_word b8);
    eapply rw_cells_recast; [exact Z0| | | reflexivity] end.
  - cbn [cells_wf cell_wf]. repeat split.
  - cbn [cells_bytes cbytes].
    rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.le8_of_bytes, !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.le4_of_bytes
      by assumption.
    reflexivity.
Qed.

(** the first cell of a run and the rest, at a named next address (A_tr_T0.rw_cells_app_inv at [c] ++ cs) *)
Lemma au18_cells_cons : forall m A c cs A', rw_cells psegs m A (c :: cs) -> A' = A + Z.of_nat (csize c) ->
  rw_cells psegs m A [c] /\ rw_cells psegs m A' cs.
Proof.
  intros m A c cs A' H E. change (c :: cs) with ([c] ++ cs) in H.
  destruct (A_tr_T0.rw_cells_app_inv m A _ _ H) as [C1 C2]. split; [exact C1|].
  cbn [cells_size] in C2. rewrite Nat.add_0_r in C2. subst A'. exact C2.
Qed.

(** a 32-byte run cut into its first word and the rest (hn's cell at the start of target_run's SCR4 run) *)
Lemma au18_cb32_c8 : forall m A j, rw_cells psegs m A [CB 32 j] ->
  exists w rest, rw_cells psegs m A [C8 w] /\ rw_cells psegs m (A + 8) [CB 24 rest].
Proof.
  intros m A j H.
  pose proof (rw_cells_split_CB psegs m A [] 32 j [] [8%nat; 24%nat] H eq_refl) as H2.
  cbn [app mk_CB_cells] in H2.
  pose proof H2 as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as [L1 [L2 _]].
  change [CB 8 (firstn 8 j); CB 24 (firstn 24 (skipn 8 j))] with ([CB 8 (firstn 8 j)] ++ [CB 24 (firstn 24 (skipn 8 j))]) in H2.
  destruct (A_tr_T0.rw_cells_app_inv m A _ _ H2) as [C1 C2].
  exists (le_bytes_to_word (firstn 8 j)), (firstn 24 (skipn 8 j)).
  split; [apply au18_cb8_c8; [exact L1| exact C1]| exact C2].
Qed.

(** the four slot runs of target_run's real frame (ASpFrame: [s1, s1 + 112), [s1 + 176, s1 + 232), [s1 + 240, s1 + 360),
    [s1 + 368, s1 + 480)); arm 18's own writes there (the scratch words s1 + 168, 232, 360, [504, 536)) are apart *)
Definition slot_runsA (F : actxA) (a : Z) : Prop :=
  (ac_s1 F <= a < ac_s1 F + 112) \/ (ac_s1 F + 176 <= a < ac_s1 F + 232) \/ (ac_s1 F + 240 <= a < ac_s1 F + 360)
  \/ (ac_s1 F + 368 <= a < ac_s1 F + 480).

Section FrameF18.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  #[local] Ltac slot_lia :=
    unfold slot_runsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *; lia.

  (** AU_A21_libF.pslotsA_presFA with a window that misses only the slot runs (not all of [s1, s1 + 536)) *)
  Lemma pslotsA_presFA_runs : forall F (W : Z -> Prop) m m', ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, slot_runsA F a -> ~ W a) ->
    presFA AI F W m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F W m m' S1 TOP NW P (s & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    exists s. split; [exact SC|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [|split; [|split]].
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact P| |exact R1]. intros a Ha. rewrite Z1 in Ha.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk AI); [slot_lia| apply NW; slot_lia].
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact P| |exact R2]. intros a Ha. rewrite Z2 in Ha.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk AI); [slot_lia| apply NW; slot_lia].
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact P| |exact R3]. intros a Ha. rewrite Z3 in Ha.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk AI); [slot_lia| apply NW; slot_lia].
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact P| |exact R4]. intros a Ha. rewrite Z4 in Ha.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk AI); [slot_lia| apply NW; slot_lia].
  Qed.
End FrameF18.
End AU_A18_libF.

(* ======================================================================================================= *)
(** ** part AU_A18_frame (built alone as src/AU_A18_frame.v): its Requires, then the module with its Imports and body       *)
(* ======================================================================================================= *)
From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_tr_T0 A_tr_T1 ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2_proof.   (* tail_sepA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A15_hn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.   (* LAST *)
Module AU_A18_frame.
(*                      (claim AU_A18): the frame facts of AU arm 18 (inf_header) that            's Pf/AU_A15_hn (        ,
        reused, not rewritten) leaves to the arm: arm 18 writes FOUR scratch words of target_run's real frame, s1 + 168 (the
   last word of pscratchA's SCR1 run), s1 + 232 (SCR2), s1 + 360 (SCR3) and the hn word s1 + 504 (SCR4), so its presFA chain
   runs over
     win18A F := AU_A15_hn.winHnA F \/ [s1 + 168, s1 + 176) \/ [s1 + 232, s1 + 240) \/ [s1 + 360, s1 + 368)
   (inside winArmA, arm_postA's window). Given here: win18A_arm, the windows of the arm's word stores and of its callees,
   pslotsA_presF18 (the slot runs across presFA (win18A)), pscratchA_18A (pscratchA back from presFA (win18A), the four
   cells (any words) and the four shadow bytes kept: AU_A15_hn.pscratchA_hnA's proof with SCR1 re-cut as CB 56 ++ C8 and
   SCR2 / SCR3 whole words), the bkeepA / cell steps across a word store or a presFA (winVA) callee.
   Image-free; symbol + offset only. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Image OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Walk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.
Module SH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.
Module LF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module H15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_hn.

(** the arm's chain window: V, the hn word and the three other scratch words arm 18 stores *)
Definition win18A (F : actxA) (a : Z) : Prop :=
  H15.winHnA F a \/ (ac_s1 F + 168 <= a < ac_s1 F + 176) \/ (ac_s1 F + AF.A_SCR2 <= a < ac_s1 F + AF.A_SCR2 + 8)
  \/ (ac_s1 F + AF.A_SCR3 <= a < ac_s1 F + AF.A_SCR3 + 8).

Lemma win18A_arm : forall F a, win18A F a -> winArmA F a.
Proof.
  intros F a [H|[H|[H|H]]]; [exact (H15.winHnA_arm F a H)| | |];
    unfold winArmA, winVA, AF.A_SCR1, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4, AF.A_TR_LOCALS in *; lia.
Qed.

Lemma winVA_18A : forall F a, winVA F a -> win18A F a.
Proof. intros F a H. left. left. exact H. Qed.

Lemma winHn_18A : forall F a, H15.winHnA F a -> win18A F a.
Proof. intros F a H. left. exact H. Qed.

(** the window of the arm's 8-byte store at one of its four scratch words (A_hnslotA.presFA_hnA's window at hn := w) *)
Lemma wordwin_18A : forall F w a,
  (w = ac_s1 F + 168 \/ w = ac_s1 F + AF.A_SCR2 \/ w = ac_s1 F + AF.A_SCR3 \/ w = ac_s1 F + AF.A_SCR4) ->
  (winVA F a \/ (w <> 0 /\ w <= a < w + 8)) -> win18A F a.
Proof.
  intros F w a Hw [H|(_ & H)]; [left; left; exact H|].
  unfold win18A, H15.winHnA, winVA, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4 in *. lia.
Qed.

(** one shadow byte over one granule: the whole shadow run of an 8-byte word *)
Lemma bkeep_granuleA : forall (m m' : mem) P, P mod 8 = 0 -> 0 <= P -> H15.bkeepA m m' (SH.shadow_of P) ->
  forall a, SH.shadow_of P <= a < SH.shadow_of P + Z.of_nat (SH.nshz P 8) -> H15.bkeepA m m' a.
Proof.
  intros m m' P P8 P0 K a Ha. rewrite A_minvA.nshz_val in Ha by lia.
  assert (E : a = SH.shadow_of P) by (clear - Ha P8 P0; Z.div_mod_to_equations; lia). subst a. exact K.
Qed.

Section Frame18.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** a stack word's shadow byte across an 8-byte store at any word of the stack (the shadow band lies far below) *)
  Lemma bkeepA_store_anyA : forall (m m' : mem) w b, munch [(w, w + 8)] m m' -> wmono psegs m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= w -> w + 8 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= b < 2^47 -> H15.bkeepA m m' (SH.shadow_of b).
  Proof.
    intros m m' w b MU WM H1 H2 HB.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    assert (SR : 0 <= SH.shadow_of b < w).
    { rewrite A_minvA.shadow_of_div. unfold SH.SHB. pose proof (A_minvA.div8_bounds b). lia. }
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside]. split; [| exact I]. lia.
  Qed.

  (** a real-frame word's shadow byte is a client address of presFA (winVA) *)
  Lemma shsh_presF18 : forall F m m' b, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    ac_s1 F <= b < ac_s1 F + 536 -> presFA AI F (winVA F) m m' -> H15.bkeepA m m' (SH.shadow_of b).
  Proof.
    intros F m m' b AOK S1 TOP HB P.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1) as VS.
    pose proof AOK as (_ & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc).
    apply (H15.bkeepA_presF AI F (winVA F)); [exact P| |].
    - rewrite A_minvA.shadow_of_div. pose proof (A_minvA.div8_bounds b). unfold SH.SHB in *. lia.
    - unfold aclientA. right; right; right; right. exists b.
      split; [left; lia|]. split; [unfold winVA; lia| reflexivity].
  Qed.

  (** cells inside the real frame, outside V, through a presFA (winVA) stretch *)
  Lemma cell_presF18 : forall F m m' b cs, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    ac_s1 F <= b -> b + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= ac_s1 F + 536 ->
    presFA AI F (winVA F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m b cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' b cs.
  Proof.
    intros F m m' b cs AOK S1 TOP B1 B2 P HC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1) as VS.
    eapply LF.rw_cells_presFA; [exact P| |exact HC]. intros a Ha.
    apply LF.aclient_stk; [lia| unfold winVA; lia].
  Qed.

  #[local] Ltac slot_lia :=
    unfold AF.A_SLOT_RUN1, AF.A_SLOT_RUN2, AF.A_SLOT_RUN3, AF.A_SLOT_RUN4, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4 in *; lia.

  (** the slot runs ([s1, s1 + 112), [176, 232), [240, 360), [368, 480)) across presFA (win18A) *)
  Lemma pslotsA_presF18 : forall F (m m' : mem), actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (win18A F) m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' AOK S1 TOP P (s & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1) as VS.
    pose proof (AF.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    assert (NW : forall a, (ac_s1 F <= a < ac_s1 F + 112) \/ (ac_s1 F + 176 <= a < ac_s1 F + 232)
                           \/ (ac_s1 F + 240 <= a < ac_s1 F + 360) \/ (ac_s1 F + 368 <= a < ac_s1 F + 480) -> ~ win18A F a).
    { intros a Ha X. unfold win18A, H15.winHnA, winVA, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4 in X. lia. }
    exists s. split; [exact SC|].
    unfold AF.A_SLOT_RUN1, AF.A_SLOT_RUN2, AF.A_SLOT_RUN3, AF.A_SLOT_RUN4 in *.
    split; [|split; [|split]].
    - eapply LF.rw_cells_presFA; [exact P| |exact R1]. intros a Ha. rewrite Z1 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R2]. intros a Ha. rewrite Z2 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R3]. intros a Ha. rewrite Z3 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R4]. intros a Ha. rewrite Z4 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
  Qed.

  #[local] Ltac scr_lia :=
    unfold AF.A_SCR1, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4, AF.A_TR_LOCALS, A_V_OFF, A_V_SIZE in *; lia.

  (** pscratchA back across presFA (win18A), given the four written words' cells (any words) and their shadow bytes kept *)
  Lemma pscratchA_18A : forall F (m m' : mem) w1 w2 w3 w4, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (win18A F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + 168) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w1] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + AF.A_SCR2) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w2] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + AF.A_SCR3) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w3] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + AF.A_SCR4) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w4] ->
    H15.bkeepA m m' (SH.shadow_of (ac_s1 F + 168)) -> H15.bkeepA m m' (SH.shadow_of (ac_s1 F + AF.A_SCR2)) ->
    H15.bkeepA m m' (SH.shadow_of (ac_s1 F + AF.A_SCR3)) -> H15.bkeepA m m' (SH.shadow_of (ac_s1 F + AF.A_SCR4)) ->
    pscratchA F m -> pscratchA F m'.
  Proof.
    intros F m m' w1 w2 w3 w4 AOK S1 TOP P HC1 HC2 HC3 HC4 HK1 HK2 HK3 HK4
           (P1 & P2 & P3 & P4 & P5 & P6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & VLOC0 & _).
    destruct VLOC0 as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc). unfold ARM_STACK_A in ALS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1) as VS.
    (* the frame ranges the window misses *)
    assert (NW : forall a, (ac_s1 F <= a < ac_s1 F + 168) \/ (ac_s1 F + 176 <= a < ac_s1 F + AF.A_SCR2)
                           \/ (ac_s1 F + AF.A_SCR2 + 8 <= a < ac_s1 F + AF.A_SCR3)
                           \/ (ac_s1 F + AF.A_SCR3 + 8 <= a < ac_s1 F + AF.A_SCR4)
                           \/ (ac_s1 F + AF.A_SCR4 + 8 <= a < ac_s1 F + 536) -> ~ win18A F a).
    { intros a Ha X. unfold win18A, H15.winHnA, winVA, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4 in *. lia. }
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ win18A F a).
    { intros a Ha X. unfold win18A, H15.winHnA, winVA, V_A, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4, A_V_OFF, A_V_SIZE in *. lia. }
    assert (S8 : (ac_s1 F) mod 8 = 0) by (rewrite S1; clear - A32; Z.div_mod_to_equations; lia).
    assert (S1P : 0 <= ac_s1 F) by lia.
    unfold SH.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    split.
    { (* SCR1: its first 56 bytes (kept by presFA) and the word at s1 + 168 (C8 w1 at m'), merged back into one CB 64 *)
      destruct P1 as (j & P1).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m (ac_s1 F + AF.A_SCR1) [] 64 j [] [56%nat; 8%nat] P1 eq_refl) as SP.
      cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in SP.
      pose proof (A_tr_T0.rw_cells_app_inv m (ac_s1 F + AF.A_SCR1)
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 56 (firstn 56 j)]
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (firstn 8 (skipn 56 j))] SP) as (R56 & _).
      assert (R56' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + AF.A_SCR1)
                       [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 56 (firstn 56 j)]).
      { eapply LF.rw_cells_presFA; [exact P| |exact R56]. intros a Ha. change (Z.of_nat _) with 56 in Ha.
        apply LF.aclient_stk; [scr_lia| apply NW; scr_lia]. }
      assert (HC1' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m'
                       (ac_s1 F + AF.A_SCR1 + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size
                                                         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 56 (firstn 56 j)]))
                       [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w1]).
      { change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size
                            [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 56 (firstn 56 j)])) with 56.
        unfold AF.A_SCR1. replace (ac_s1 F + 112 + 56) with (ac_s1 F + 168) by lia. exact HC1. }
      pose proof (A_tr_T1.rw_cells_app_join m' _ _ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 56 (firstn 56 j)]
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w1] R56' HC1' eq_refl) as J.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_merge psegs m' (ac_s1 F + AF.A_SCR1) []
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 56 (firstn 56 j); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w1] [] J) as M.
      eexists. exact M. }
    split; [pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_merge psegs m' (ac_s1 F + AF.A_SCR2) []
                          [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w2] [] HC2) as M; eexists; exact M|].
    split; [pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_merge psegs m' (ac_s1 F + AF.A_SCR3) []
                          [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w3] [] HC3) as M; eexists; exact M|].
    split.
    { (* SCR4: the hn word (C8 w4 at m') and the 24 bytes above it (kept), merged back into one CB 32 (AU_A15_hn) *)
      destruct P4 as (j & P4).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m (ac_s1 F + AF.A_SCR4) [] 32 j [] [8%nat; 24%nat] P4 eq_refl) as SP.
      cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in SP.
      pose proof (A_tr_T0.rw_cells_app_inv m (ac_s1 F + AF.A_SCR4)
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (firstn 8 j)]
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (firstn 24 (skipn 8 j))] SP) as (_ & R24).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in R24.
      change (Z.of_nat 8) with 8 in R24.
      assert (R24' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + AF.A_SCR4 + 8)
                       [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (firstn 24 (skipn 8 j))]).
      { eapply LF.rw_cells_presFA; [exact P| |exact R24]. intros a Ha. change (Z.of_nat _) with 24 in Ha.
        apply LF.aclient_stk; [scr_lia| apply NW; scr_lia]. }
      pose proof (A_tr_T1.rw_cells_app_join m' (ac_s1 F + AF.A_SCR4) (ac_s1 F + AF.A_SCR4 + 8)
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w4] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (firstn 24 (skipn 8 j))]
                    HC4 R24' eq_refl) as J.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_merge psegs m' (ac_s1 F + AF.A_SCR4) []
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (firstn 24 (skipn 8 j))] [] J) as M.
      eexists. exact M. }
    split.
    { destruct P5 as (j & P5); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P5]; intros a Ha.
      change (Z.of_nat _) with 448 in Ha. right; right; left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      split; [scr_lia| apply NWf; scr_lia]. }
    split.
    { eapply LF.rw_cells_presFA; [exact P| |exact P6]; intros a Ha.
      change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size AF.fkband_cells)) with 56 in Ha.
      apply (LF.aclient_shadow_fk AI F (win18A F) _ (ac_fr F + 32) 448 a INF);
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
        try scr_lia.
      - intros x Hx. apply NWf. lia.
      - rewrite A_minvA.nshz_val by lia. rewrite !A_minvA.shadow_of_div in *. lia. }
    (* SCR1's eight shadow bytes: bytes 0-6 (the shadow of [s1 + 112, s1 + 168)) by presFA, byte 7 (s1 + 168's) by bkeepA *)
    assert (KS1 : forall a, SH.shadow_of (ac_s1 F + AF.A_SCR1) <= a
                            < SH.shadow_of (ac_s1 F + AF.A_SCR1) + Z.of_nat (SH.nshz (ac_s1 F + AF.A_SCR1) 64) -> H15.bkeepA m m' a).
    { intros a Ha. rewrite A_minvA.nshz_val in Ha by (unfold AF.A_SCR1; lia).
      assert (SHN : SH.shadow_of (ac_s1 F + 168) = SH.shadow_of (ac_s1 F + AF.A_SCR1) + 7).
      { unfold AF.A_SCR1. rewrite !A_minvA.shadow_of_div. clear - S8. Z.div_mod_to_equations. lia. }
      destruct (Z.eq_dec a (SH.shadow_of (ac_s1 F + 168))) as [->|NE]; [exact HK1|].
      apply (H15.bkeepA_presF AI F (win18A F)); [exact P| |].
      - rewrite A_minvA.shadow_of_div in Ha. unfold SH.SHB in Ha. clear - Ha TOP S1P. unfold AF.A_SCR1 in *. Z.div_mod_to_equations. lia.
      - apply (LF.aclient_shadow_stk AI F (win18A F) (ac_s1 F + AF.A_SCR1) 56 a);
          [unfold AF.A_SCR1; lia| unfold AF.A_SCR1; lia| unfold AF.A_SCR1; clear - S8; Z.div_mod_to_equations; lia
          | unfold AF.A_SCR1 in *; lia| lia| intros x Hx; apply NW; unfold AF.A_SCR1 in *; lia|].
        rewrite A_minvA.nshz_val by (unfold AF.A_SCR1 in *; lia).
        rewrite !A_minvA.shadow_of_div in *. unfold AF.A_SCR1 in *. clear - Ha NE SHN S8. Z.div_mod_to_equations. lia. }
    assert (A2 : (ac_s1 F + AF.A_SCR2) mod 8 = 0) by (unfold AF.A_SCR2; clear - S8; Z.div_mod_to_equations; lia).
    assert (A3 : (ac_s1 F + AF.A_SCR3) mod 8 = 0) by (unfold AF.A_SCR3; clear - S8; Z.div_mod_to_equations; lia).
    assert (KS2 := bkeep_granuleA m m' (ac_s1 F + AF.A_SCR2) A2 ltac:(unfold AF.A_SCR2; lia) HK2).
    assert (KS3 := bkeep_granuleA m m' (ac_s1 F + AF.A_SCR3) A3 ltac:(unfold AF.A_SCR3; lia) HK3).
    (* SCR4's four shadow bytes: byte 0 = hn's (bkeepA), bytes 1-3 = the shadow of [s1 + 512, s1 + 536) (presFA) *)
    assert (A8 : (ac_s1 F + AF.A_SCR4) mod 8 = 0) by (unfold AF.A_SCR4; clear - S8; Z.div_mod_to_equations; lia).
    assert (KS4 : forall a, SH.shadow_of (ac_s1 F + AF.A_SCR4) <= a
                            < SH.shadow_of (ac_s1 F + AF.A_SCR4) + Z.of_nat (SH.nshz (ac_s1 F + AF.A_SCR4) 32) -> H15.bkeepA m m' a).
    { intros a Ha. destruct (Z.eq_dec a (SH.shadow_of (ac_s1 F + AF.A_SCR4))) as [->|NE]; [exact HK4|].
      rewrite A_minvA.nshz_val in Ha by (unfold AF.A_SCR4 in *; lia).
      assert (SHN : SH.shadow_of (ac_s1 F + AF.A_SCR4 + 8) = SH.shadow_of (ac_s1 F + AF.A_SCR4) + 1).
      { rewrite !A_minvA.shadow_of_div. clear - A8. Z.div_mod_to_equations. lia. }
      apply (H15.bkeepA_presF AI F (win18A F)); [exact P| |].
      - rewrite A_minvA.shadow_of_div in Ha. unfold SH.SHB in Ha. clear - Ha TOP S1P. unfold AF.A_SCR4 in *. Z.div_mod_to_equations. lia.
      - apply (LF.aclient_shadow_stk AI F (win18A F) (ac_s1 F + AF.A_SCR4 + 8) 24 a);
          [unfold AF.A_SCR4; lia| unfold AF.A_SCR4; lia| clear - A8; Z.div_mod_to_equations; lia| unfold AF.A_SCR4 in *; lia| lia
          | intros x Hx; apply NW; unfold AF.A_SCR4 in *; lia|].
        rewrite A_minvA.nshz_val by (unfold AF.A_SCR4 in *; lia). rewrite SHN.
        rewrite !A_minvA.shadow_of_div in *. clear - Ha NE A8. Z.div_mod_to_equations. lia. }
    split; [eapply H15.bytes_at_bkeepA; [| exact Z1]; intros a Ha; rewrite repeat_length in Ha; exact (KS1 a Ha)|].
    split; [eapply H15.wr_at_bkeepA; [| exact W1]; exact KS1|].
    split; [eapply H15.bytes_at_bkeepA; [| exact Z2]; intros a Ha; rewrite repeat_length in Ha; exact (KS2 a Ha)|].
    split; [eapply H15.wr_at_bkeepA; [| exact W2]; exact KS2|].
    split; [eapply H15.bytes_at_bkeepA; [| exact Z3]; intros a Ha; rewrite repeat_length in Ha; exact (KS3 a Ha)|].
    split; [eapply H15.wr_at_bkeepA; [| exact W3]; exact KS3|].
    split; [eapply H15.bytes_at_bkeepA; [| exact Z4]; intros a Ha; rewrite repeat_length in Ha; exact (KS4 a Ha)|].
    eapply H15.wr_at_bkeepA; [| exact W4]; exact KS4.
  Qed.

  (** the arm's frame chain from m0: presFA over win18A and the four written words' shadow bytes kept *)
  Definition fr18A (F : actxA) (m0 m : mem) : Prop :=
    presFA AI F (win18A F) m0 m /\ H15.bkeepA m0 m (SH.shadow_of (ac_s1 F + 168))
    /\ H15.bkeepA m0 m (SH.shadow_of (ac_s1 F + AF.A_SCR2)) /\ H15.bkeepA m0 m (SH.shadow_of (ac_s1 F + AF.A_SCR3))
    /\ H15.bkeepA m0 m (SH.shadow_of (ac_s1 F + AF.A_SCR4)).

  Lemma fr18_refl : forall F m, fr18A F m m.
  Proof.
    intros F m. split; [apply (ASpPres.presFA_refl AI)|].
    split; [apply H15.bkeepA_refl|]. split; [apply H15.bkeepA_refl|]. split; [apply H15.bkeepA_refl| apply H15.bkeepA_refl].
  Qed.

  (** across a callee that keeps the client addresses outside V *)
  Lemma fr18_callee : forall F m0 m m', actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    fr18A F m0 m -> presFA AI F (winVA F) m m' -> fr18A F m0 m'.
  Proof.
    intros F m0 m m' AOK S1 TOP (P & K1 & K2 & K3 & K4) P'.
    split; [eapply (ASpPres.presFA_trans AI); [exact P| eapply (ASpPres.presFA_weaken AI F (winVA F) (win18A F) m m' P'); apply winVA_18A]|].
    unfold AF.A_SCR2, AF.A_SCR3, AF.A_SCR4 in *.
    split; [eapply H15.bkeepA_trans; [exact K1| apply (shsh_presF18 F m m'); [exact AOK| exact S1| exact TOP| lia| exact P']]|].
    split; [eapply H15.bkeepA_trans; [exact K2| apply (shsh_presF18 F m m'); [exact AOK| exact S1| exact TOP| lia| exact P']]|].
    split; [eapply H15.bkeepA_trans; [exact K3| apply (shsh_presF18 F m m'); [exact AOK| exact S1| exact TOP| lia| exact P']]|].
    eapply H15.bkeepA_trans; [exact K4| apply (shsh_presF18 F m m'); [exact AOK| exact S1| exact TOP| lia| exact P']].
  Qed.

  (** across the arm's own 8-byte store at one of its four words (the store's presFA: A_hnslotA.presFA_hnA at hn := w) *)
  Lemma fr18_store : forall F m0 m m' w, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (w = ac_s1 F + 168 \/ w = ac_s1 F + AF.A_SCR2 \/ w = ac_s1 F + AF.A_SCR3 \/ w = ac_s1 F + AF.A_SCR4) ->
    fr18A F m0 m -> presFA AI F (fun a => winVA F a \/ (w <> 0 /\ w <= a < w + 8)) m m' ->
    munch [(w, w + 8)] m m' -> wmono psegs m m' -> fr18A F m0 m'.
  Proof.
    intros F m0 m m' w AOK S1 TOP HW (P & K1 & K2 & K3 & K4) P' MU WM.
    pose proof AOK as (_ & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    split; [eapply (ASpPres.presFA_trans AI); [exact P| eapply (ASpPres.presFA_weaken AI F _ (win18A F) m m' P'); intros a Ha; exact (wordwin_18A F w a HW Ha)]|].
    unfold AF.A_SCR2, AF.A_SCR3, AF.A_SCR4 in *.
    assert (WR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= w /\ w + 8 <= 2^47) by lia.
    split; [eapply H15.bkeepA_trans; [exact K1| apply (bkeepA_store_anyA m m' w); [exact MU| exact WM| lia| lia| lia]]|].
    split; [eapply H15.bkeepA_trans; [exact K2| apply (bkeepA_store_anyA m m' w); [exact MU| exact WM| lia| lia| lia]]|].
    split; [eapply H15.bkeepA_trans; [exact K3| apply (bkeepA_store_anyA m m' w); [exact MU| exact WM| lia| lia| lia]]|].
    eapply H15.bkeepA_trans; [exact K4| apply (bkeepA_store_anyA m m' w); [exact MU| exact WM| lia| lia| lia]].
  Qed.

  (** the four words' cells *)
  Definition cells18 (F : actxA) (m : mem) (w1 w2 w3 w4 : word) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 168) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w1]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + AF.A_SCR2) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w2]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + AF.A_SCR3) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w3]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + AF.A_SCR4) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w4].

  (** a word of the real frame at offset k (outside V) through a presFA (winVA) stretch *)
  Lemma cell_presF18k : forall F m m' k w, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    0 <= k -> k + 8 <= 536 -> presFA AI F (winVA F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + k) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + k) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w].
  Proof.
    intros F m m' k w AOK S1 TOP K0 K8 P HC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1) as VS.
    eapply LF.rw_cells_presFA; [exact P| |exact HC]. intros a Ha.
    change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w])) with 8 in Ha.
    apply LF.aclient_stk; [lia| unfold winVA; lia].
  Qed.

  Lemma cells18_callee : forall F m m' w1 w2 w3 w4, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' -> cells18 F m w1 w2 w3 w4 -> cells18 F m' w1 w2 w3 w4.
  Proof.
    intros F m m' w1 w2 w3 w4 AOK S1 TOP P (C1 & C2 & C3 & C4). unfold cells18, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4 in *.
    split; [exact (cell_presF18k F m m' 168 w1 AOK S1 TOP ltac:(lia) ltac:(lia) P C1)|].
    split; [exact (cell_presF18k F m m' 232 w2 AOK S1 TOP ltac:(lia) ltac:(lia) P C2)|].
    split; [exact (cell_presF18k F m m' 360 w3 AOK S1 TOP ltac:(lia) ltac:(lia) P C3)|].
    exact (cell_presF18k F m m' 504 w4 AOK S1 TOP ltac:(lia) ltac:(lia) P C4).
  Qed.

  (** the slot words the arm reads at its end (AU_A15_hn.slot368A's way): s1 + 336 = &ihdr (run 3, cell 12), s1 + 392 = the
      shadow offset SHB (run 4, cell 3) *)
  Lemma slot336A : forall F m, pslotsA F m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 336)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr)].
  Proof.
    intros F m (s & SC & _ & _ & R3 & _).
    unfold slots_ctxA in SC. cbv zeta in SC.
    destruct SC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HI & _).
    unfold AF.wcells, AF.slotsA_run3, AF.A_SLOT_RUN3 in R3. cbn [map] in R3.
    match type of R3 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?L =>
      assert (E : L = firstn 12 L ++ skipn 12 L) by (symmetry; apply firstn_skipn) end.
    rewrite E in R3. apply A_tr_T0.rw_cells_app_inv in R3. destruct R3 as [_ R3]. cbn [firstn skipn] in R3.
    match type of R3 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?L =>
      assert (E2 : L = firstn 1 L ++ skipn 1 L) by (symmetry; apply firstn_skipn) end.
    rewrite E2 in R3. apply A_tr_T0.rw_cells_app_inv in R3. destruct R3 as [R3 _]. cbn [firstn] in R3.
    rewrite HI in R3.
    match type of R3 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ (ac_s1 F + 240 + Z.of_nat ?k) _ =>
      replace (ac_s1 F + 240 + Z.of_nat k) with (ac_s1 F + 336) in R3 by (change (Z.of_nat k) with 96; lia) end.
    exact R3.
  Qed.

  Lemma slot392A : forall F m, pslotsA F m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 392)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 SH.SHB)].
  Proof.
    intros F m (s & SC & _ & _ & _ & R4).
    unfold slots_ctxA in SC. cbv zeta in SC.
    destruct SC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & _ & _ & _ & _ & HS & _).
    unfold AF.wcells, AF.slotsA_run4, AF.A_SLOT_RUN4 in R4. cbn [map] in R4.
    match type of R4 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?L =>
      assert (E : L = firstn 3 L ++ skipn 3 L) by (symmetry; apply firstn_skipn) end.
    rewrite E in R4. apply A_tr_T0.rw_cells_app_inv in R4. destruct R4 as [_ R4]. cbn [firstn skipn] in R4.
    match type of R4 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?L =>
      assert (E2 : L = firstn 1 L ++ skipn 1 L) by (symmetry; apply firstn_skipn) end.
    rewrite E2 in R4. apply A_tr_T0.rw_cells_app_inv in R4. destruct R4 as [R4 _]. cbn [firstn] in R4.
    rewrite HS in R4.
    match type of R4 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ (ac_s1 F + 368 + Z.of_nat ?k) _ =>
      replace (ac_s1 F + 368 + Z.of_nat k) with (ac_s1 F + 392) in R4 by (change (Z.of_nat k) with 24; lia) end.
    exact R4.
  Qed.

  (** the join's three frame facts back from the chain and the four words' cells *)
  Lemma fr18_out : forall F (m0 mE : mem) w1 w2 w3 w4, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    fr18A F m0 mE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mE (ac_s1 F + 168) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w1] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mE (ac_s1 F + AF.A_SCR2) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w2] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mE (ac_s1 F + AF.A_SCR3) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w3] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mE (ac_s1 F + AF.A_SCR4) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w4] ->
    pscratchA F m0 -> pslotsA F m0 ->
    pscratchA F mE /\ pslotsA F mE /\ presFA AI F (winArmA F) m0 mE.
  Proof.
    intros F m0 mE w1 w2 w3 w4 AOK S1 TOP (P & K1 & K2 & K3 & K4) C1 C2 C3 C4 PSC PSL.
    split; [exact (pscratchA_18A F m0 mE w1 w2 w3 w4 AOK S1 TOP P C1 C2 C3 C4 K1 K2 K3 K4 PSC)|].
    split; [exact (pslotsA_presF18 F m0 mE AOK S1 TOP P PSL)|].
    exact (ASpPres.presFA_weaken AI F (win18A F) (winArmA F) m0 mE P (win18A_arm F)).
  Qed.
End Frame18.
End AU_A18_frame.

(* ======================================================================================================= *)
(** ** part AU_A18_inv (built alone as src/AU_A18_inv.v): its Requires, then the module with its Imports and body       *)
(* ======================================================================================================= *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_hsiteS A_hsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA PenvKeepA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 zalloc_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmTopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A14_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.   (* LAST of the vocabulary *)
Module AU_A18_inv.
(*                      (claim AU_A18): the opened invariant (A_minvA.MemInvAo) of AU arm 18 at FIXED block lists.
   Arm 18 grants up to four arena blocks before its inflateGetHeader site, whose PRE (sites/au/igethdr_siteA_r2, the PINNED
   form) asks MemInvAo's conjuncts at one list pre ++ LA0 / LBL and the library relation at the pre-grant list LA0, so the
   arm carries MemInvAo with its lists named, not MemInvAc (which hides them). Given here (    local copies, each cited):
   - minvo_close_arm18 = A_minvA.minvc_close_armA (l.789-832) with its conclusion at the same LA / LBL / errv;
   - closeVSo = ArmTopKitA.closeVS (l.374-426) over minvo_close_arm18;
   - u8_closeAo = Pf/AU_A15_exit.u8_closeA (        , l.159-183) over closeVSo;
   - zfalse_minvo18 / zgrant_minvo18: MemInvAo after sites/au/zalloc_siteA_r2's refusal / grant (the post's pieces, LR_ARENA
     for the grown list, PenvKeepA.penvA_m_keepA over its zpresA);
   - librep_keep_subA = Sp/A_sitesA.librep_keepA (l.407-432) for a relation at a SUB-list LA of the heap's list LAb (the
     pre-grant relation across a later grant).
   Symbol + offset only. *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.AddrEval.
Import -(notations) DslBytes DslState DslRun.
Import -(notations) ZIface DeflateState InflateState.
Import -(notations) DslZlib.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Image OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Walk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.   (* LAST of the vocabulary *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* Pf/AU_A14_proof's closure (STower) sets the zify div/mod flag to false at top level; this file's lia needs mod facts *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Module TK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.

(** MemInvAo's other conjuncts from MemInvAo (the relation dropped) *)
Lemma minvo_lrT : forall {rc : runConstT} (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) hp AI glob_shzA F RNG d s m c LA LBL errv,
  MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> MemInvAo (fun _ _ _ _ _ => True) hp AI glob_shzA F RNG d s m c LA LBL errv.
Proof.
  intros rc librep hp AI glob_shzA F RNG d s m c LA LBL errv MO.
  destruct MO as (V & REL & WF & CH & SCR & HP & _ & REST). repeat (split; [assumption|]). split; [exact I| exact REST].
Qed.
Module LW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.
Module AMI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.

(** the heap's block list grows at LA's head *)
Lemma LBa_incl_cons : forall F b (LA LBL : list ablk3), incl (LBa F LA LBL) (LBa F (b :: LA) LBL).
Proof.
  intros F b LA LBL x Hx. unfold LBa in *. apply in_app_or in Hx. apply in_or_app. destruct Hx as [Hx|Hx]; [left| right; exact Hx].
  apply in_map_iff in Hx. destruct Hx as (y & <- & Hy). apply in_map.
  apply in_app_or in Hy. destruct Hy as [Hy|Hy]; apply in_or_app; [left; exact Hy| right; right].
  exact Hy.
Qed.

(** the arena chain reads each block's 16-byte header only (VmRepA.arena_chain); Sp/A_sitesA.arena_chain_keepA (l.359-370)
    with the keep asked over the headers *)
Lemma arena_chain_keep_hdrA : forall (m m' : mem) head ar (LA : list ablk3),
  (forall b x, In b LA -> 16 <= ab3_size b -> ab3_addr b <= x < ab3_addr b + 16 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x) ->
  arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
Proof.
  intros m m' head ar. revert head.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
  repeat (split; [first [reflexivity| assumption]|]). exists next. split.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
    assert (E16 : Z.of_nat (cells_size [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)]) = 16) by reflexivity.
    rewrite E16 in Hx. apply (K (b, A, t) x); [left; reflexivity| unfold ab3_size; cbn [fst snd]; lia| unfold ab3_addr; cbn [fst snd]; lia].
  - apply IH; [| exact CH']. intros b0 x Hb. apply K. right. exact Hb.
Qed.

(** MemInvAo's conjuncts other than the library relation: MemInvAo at the trivial relation *)
Definition lrT (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop := True.

Section Apart18.
  Context {rc : runConstT}.
  Variable AI : AMI.AMallocIface.

  (** what LR_FRAMEc names lies below the stack's floor page and apart from V *)
  Lemma far_stackV : forall F RNG st (LA LAb LBL : list ablk3) (m : mem) x,
    actx_siteA F -> AMI.AHEAP AI (ac_L F) RNG st (LBa F LAb LBL) m -> incl LA LAb -> 0 <= x < 2^64 ->
    (in_ablk3 LBL x \/ in_ablk3 (lib_arenaA LA) x \/ (A_DSLC_LO <= x < A_DSLC_HI)
     \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ x = shadow_of a')) ->
    x < ac_lo F + 4096 /\ (x < V_A F \/ V_A F + A_V_SIZE <= x).
  Proof.
    intros F RNG st LA LAb LBL m x AOK HP SUB Hx HX.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & (cf & INF & VSZ) & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (BLK : forall b, In b LBL \/ In b (lib_arenaA LA) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
              /\ ab3_addr b + ab3_size b <= ATOP
              /\ (ab3_addr b + ab3_size b <= ac_fr F
                  \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b)).
    { intros b Hb.
      assert (HbL : In b (ac_lb F ++ LAb ++ LBL)).
      { destruct Hb as [Hb|Hb]; apply in_or_app; right; apply in_or_app; [right; exact Hb| left].
        apply SUB. eapply A_minvA.In_lib_arenaA; exact Hb. }
      pose proof (A_minvA.blkA_range AI _ _ _ F LAb LBL m b HP HbL) as (BK & BS & BT).
      destruct b as [[p A] k].
      pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (A_minvA.In_LBa_l _ _ _ _ HbL) (A_minvA.In_LBa_fk _ _ _ _ INF)
                    ltac:(discriminate)) as DJ.
      cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      unfold ab3_addr, ab3_size in *. cbn [fst snd] in *. split; [exact BK|]. split; [exact BT| lia]. }
    destruct HX as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
    - destruct (BLK b (or_introl Hb)) as (BK & BT & DJ). unfold V_A, A_V_OFF, A_V_SIZE in *. lia.
    - destruct (BLK b (or_intror Hb)) as (BK & BT & DJ). unfold V_A, A_V_OFF, A_V_SIZE in *. lia.
    - unfold A_DSLC_LO, A_DSLC_HI in Hd. unfold V_A, A_V_OFF, A_V_SIZE in *. lia.
    - assert (HB : exists b, (In b LBL \/ In b (lib_arenaA LA)) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
      { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; [left| right]; exact Hb. }
      destruct HB as (b & Hb & Hr). destruct (BLK b Hb) as (BK & BT & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      unfold SHB, HIGHMEM_LO in SR. unfold V_A, A_V_OFF, A_V_SIZE in *. lia.
  Qed.

  (** an arena block lies below the stack's floor page and apart from V *)
  Lemma blk_far_stackV : forall F RNG st (LAb LBL : list ablk3) (m : mem) bk,
    actx_siteA F -> AMI.AHEAP AI (ac_L F) RNG st (LBa F LAb LBL) m -> In bk LAb ->
    ab3_addr bk + ab3_size bk <= ac_lo F + 4096 /\ (ab3_addr bk + ab3_size bk <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr bk)
    /\ 0 <= ab3_addr bk.
  Proof.
    intros F RNG st LAb LBL m bk AOK HP Hb.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & (cf & INF & VSZ) & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (HbL : In bk (ac_lb F ++ LAb ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
    pose proof (A_minvA.blkA_range AI _ _ _ F LAb LBL m bk HP HbL) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    destruct bk as [[p A] k].
    pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (A_minvA.In_LBa_l _ _ _ _ HbL) (A_minvA.In_LBa_fk _ _ _ _ INF)
                  ltac:(discriminate)) as DJ.
    cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
    unfold ab3_addr, ab3_size in *. cbn [fst snd] in *. unfold V_A, A_V_OFF, A_V_SIZE. lia.
  Qed.

  (** the 96-byte header block's shadow bytes 5 .. 10 (the fields at q + 24 .. q + 72, q = A + 16) as six zero byte
      cells, and the footprint over them (AU_A14_proof.blk_sliceA14; AI_block's writable shadow window) *)
  Lemma hdr_shz_cellsA : forall L RNG st LB (m : mem) p A,
    AMI.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A 96) LB ->
    rw_cells psegs m (shadow_of (A + 16) + 3)
      [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (A + 16) + 3) 6
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (A + 16) 80
    /\ u8ro psegs m (shadow_of (A + 16 + 72)) [Z_to_bv 8 0]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (A + 16 + 72) 4
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (A + 16 + 72)) 1
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A (A + 96) /\ A mod 16 = 0 /\ A + 96 <= ATOP.
  Proof.
    intros L RNG st LB m p A HP IN.
    pose proof (AMI.AI_block AI _ _ _ _ _ p A 96 HP IN) as (_ & (ABK & _ & ATP & A16) & _ & _ & _ & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & _ & RWR)).
    assert (M40 : (A + 16 + 24 - A) mod 8 = 0) by (replace (A + 16 + 24 - A) with 40 by ring; reflexivity).
    assert (M16 : (A + 16 - A) mod 8 = 0) by (replace (A + 16 - A) with 16 by ring; reflexivity).
    assert (M88 : (A + 16 + 72 - A) mod 8 = 0) by (replace (A + 16 + 72 - A) with 88 by ring; reflexivity).
    assert (L1 : A <= A + 16 + 24 /\ A + 16 + 24 + 48 <= A + 96 /\ A <= A + 16 /\ A + 16 + 80 <= A + 96
                 /\ A <= A + 16 + 72 /\ A + 16 + 72 + 8 <= A + 96) by (clear; lia).
    destruct L1 as (L1a & L1b & L2a & L2b & L3a & L3b).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A14_proof.blk_sliceA14 AI L RNG st LB m p A 96 (A + 16 + 24) 48
                  HP IN L1a M40 eq_refl eq_refl L1b) as (R1 & R2 & Z1 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A14_proof.blk_sliceA14 AI L RNG st LB m p A 96 (A + 16) 80
                  HP IN L2a M16 eq_refl eq_refl L2b) as (R3 & _ & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A14_proof.blk_sliceA14 AI L RNG st LB m p A 96 (A + 16 + 72) 8
                  HP IN L3a M88 eq_refl eq_refl L3b) as (R4 & R5 & Z5 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (A0 : 0 <= A) by lia.
    assert (SH3 : shadow_of (A + 16 + 24) = shadow_of (A + 16) + 3).
    { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - A16 A0. Z.div_mod_to_equations. lia. }
    assert (NZ6 : Z.of_nat (nshz (A + 16 + 24) 48) = 6).
    { rewrite A_minvA.nshz_val by lia. clear - A16 A0. Z.div_mod_to_equations. lia. }
    assert (NZ1 : Z.of_nat (nshz (A + 16 + 72) 8) = 1).
    { rewrite A_minvA.nshz_val by lia. clear - A16 A0. Z.div_mod_to_equations. lia. }
    unfold shz0, u8ro in Z1, Z5. rewrite SH3 in Z1, R2.
    assert (NZ6' : nshz (A + 16 + 24) 48 = 6%nat) by lia.
    assert (NZ1' : nshz (A + 16 + 72) 8 = 1%nat) by lia.
    rewrite NZ6' in Z1. rewrite NZ1' in Z5. rewrite NZ6 in R2. rewrite NZ1 in R5.
    split.
    { split; [split; [cbn; repeat split; reflexivity| exact Z1]|].
      (* writable: inside AI_block's shadow window *)
      destruct RWR as (W0 & W1 & W). cbn [cells_size csize Nat.add].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in *.
      assert (SR : Z.shiftr RLO 3 + 2147450880 <= shadow_of (A + 16) + 3
                   /\ shadow_of (A + 16) + 3 + 6 <= Z.shiftr RLO 3 + 2147450880 + Z.shiftr (RHI - RLO) 3).
      { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - RLA RHA RL0 RH0 A16 A0. Z.div_mod_to_equations. lia. }
      assert (SB64 : shadow_of (A + 16) + 3 + 6 <= 2 ^ 64).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - ATP AH A0. Z.div_mod_to_equations. lia. }
      split; [lia|]. split; [change (Z.of_nat 6) with 6; lia|].
      intros i Hi.
      replace (shadow_of (A + 16) + 3 + i) with (2147450880 + Z.shiftr RLO 3 + (shadow_of (A + 16) + 3 + i - (Z.shiftr RLO 3 + 2147450880))) by ring.
      apply W. change (Z.of_nat 6) with 6 in Hi. clear - SR Hi. lia. }
    split; [exact R2|]. split; [exact R3|]. split; [exact Z5|]. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R4| lia| lia]|].
    split; [exact R5|]. split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia|]. split; [exact A16| exact ATP].
  Qed.

  (** the header struct (q = A + 16, 80 bytes) misses its own shadow bytes 3 .. 8 (low heap below SHB, high heap above) *)
  Lemma hdr_shadow_apartA : forall A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A (A + 96) ->
    A + 16 + 80 <= shadow_of (A + 16) + 3 \/ shadow_of (A + 16) + 9 <= A + 16.
  Proof.
    intros A AB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AB.
    assert (A0 : 0 <= A + 16) by lia.
    unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    destruct AB as [AB|AB]; [left| right]; clear - AB A0; Z.div_mod_to_equations; lia.
  Qed.

  (** a granted buffer's payload pointer A + 16 (ablock_range A (16 + n)) is a 64-bit value *)
  Lemma ptr16_rangeA : forall A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + n) -> 0 <= n ->
    0 < A + 16 < 2^64 /\ A + 16 + n <= ATOP.
  Proof.
    intros A n (AB & _ & AT & _) N0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AB.
    pose proof (@ATOP_hi rc) as AH. lia.
  Qed.

  Lemma apart_stackV : forall F RNG st (LA LAb LBL : list ablk3) (m : mem) W,
    actx_siteA F -> AMI.AHEAP AI (ac_L F) RNG st (LBa F LAb LBL) m -> incl LA LAb ->
    Forall (fun iv => (ac_lo F + 4096 <= fst iv /\ snd iv <= 2^47) \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)) W ->
    forall x, 0 <= x < 2^64 ->
      (in_ablk3 LBL x \/ in_ablk3 (lib_arenaA LA) x \/ (A_DSLC_LO <= x < A_DSLC_HI)
       \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ x = shadow_of a')) -> outside W x.
  Proof.
    intros F RNG st LA LAb LBL m W AOK HP SUB HW x Hx HX.
    destruct (far_stackV F RNG st LA LAb LBL m x AOK HP SUB Hx HX) as [X1 X2].
    clear HX. induction HW as [|[l h] W' X _ IH]; cbn [outside]; [exact I|].
    split; [cbn [fst snd] in X; lia| exact IH].
  Qed.

  (** what LR_FRAMEc names at the pre-grant list LA misses a range inside a block granted after it (pre) *)
  Lemma apart_blk : forall F RNG st (pre LA LBL : list ablk3) (m : mem) hb q n,
    AMI.AHEAP AI (ac_L F) RNG st (LBa F (pre ++ LA) LBL) m -> In hb pre ->
    ab3_addr hb <= q -> q + n <= ab3_addr hb + ab3_size hb ->
    forall x, 0 <= x < 2^64 ->
      (in_ablk3 LBL x \/ in_ablk3 (lib_arenaA LA) x \/ (A_DSLC_LO <= x < A_DSLC_HI)
       \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ x = shadow_of a')) -> outside [(q, q + n)] x.
  Proof.
    intros F RNG st pre LA LBL m hb q n HP IHB Q1 Q2 x Hx HX.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbL : In hb (ac_lb F ++ (pre ++ LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact IHB).
    pose proof (A_minvA.blkA_range AI _ _ _ F (pre ++ LA) LBL m hb HP HbL) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (AMI.AI_blocks_nodup AI _ _ _ _ _ HP) as ND. unfold LBa in ND. rewrite !map_app in ND. rewrite <- !app_assoc in ND.
    rewrite app_assoc in ND.
    (* a block of LA ++ LBL is apart from hb *)
    assert (DB : forall b, In b (LA ++ LBL) -> ab3_addr b + ab3_size b <= ab3_addr hb \/ ab3_addr hb + ab3_size hb <= ab3_addr b).
    { intros b Hb.
      assert (IB : In (to_ablock b) (map to_ablock LA ++ map to_ablock LBL ++ ac_fk F)).
      { apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; apply in_map; exact Hb|].
        apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hb. }
      assert (IHh : In (to_ablock hb) (map to_ablock (ac_lb F) ++ map to_ablock pre)) by (apply in_or_app; right; apply in_map; exact IHB).
      pose proof (A_minvA.nodup_app_neq _ _ _ _ ND IHh IB) as NE.
      assert (INb : In b (ac_lb F ++ (pre ++ LA) ++ LBL)).
      { apply in_app_or in Hb. apply in_or_app; right. destruct Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; right; exact Hb| right; exact Hb]. }
      pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (A_minvA.In_LBa_l _ _ _ _ HbL) (A_minvA.In_LBa_l _ _ _ _ INb) NE) as DJ.
      destruct b as [[p A] k]. destruct hb as [[ph Ah] kh]. cbn in DJ. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *. lia. }
    destruct HX as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]]; cbn [outside]; (split; [| exact I]).
    - destruct (DB b ltac:(apply in_or_app; right; exact Hb)) as [D|D]; lia.
    - destruct (DB b ltac:(apply in_or_app; left; eapply A_minvA.In_lib_arenaA; exact Hb)) as [D|D]; lia.
    - unfold A_DSLC_LO, A_DSLC_HI in Hd. lia.
    - assert (HB : exists b, In b (LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
      { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply in_or_app;
          [right; exact Hb| left; eapply A_minvA.In_lib_arenaA; exact Hb]. }
      destruct HB as (b & Hb & Hr).
      assert (INb : In b (ac_lb F ++ (pre ++ LA) ++ LBL)).
      { apply in_app_or in Hb. apply in_or_app; right. destruct Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; right; exact Hb| right; exact Hb]. }
      pose proof (A_minvA.blkA_range AI _ _ _ F (pre ++ LA) LBL m b HP INb) as (BKb & _ & BTb).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKb.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      unfold SHB, HIGHMEM_LO in SR. lia.
  Qed.
End Apart18.

Section Inv18.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMI.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (AMI.aci AI).
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : LW.asan_lawsA_r2 AI glob_shzA.

  (** A_minvA.minvc_close_armA (l.789-832), its conclusion at the same lists and errno *)
  Lemma minvo_close_arm18 : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    Mem.mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAo librep hp AI glob_shzA F RNG d' s' m' c' LA LBL errv.
  Proof.
    intros F RNG d d' s s' m m' W S c c' LA LBL errv MO AOK MU WM WA SI MI' ST' SO' HEQ SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    pose proof LAWS as [_ _ GS_FRAME ACI_FILE ACI_BUF _ _ _ _ _ _ _ _].
    unfold LW.gs_frame_lawA_r2, LW.aci_file_lawA_r2, LW.aci_buf_lawA_r2 in GS_FRAME, ACI_FILE, ACI_BUF.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB); pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC.
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply A_minvA.arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { rewrite HEQ. fold (LBa F LA LBL). eapply A_minvA.AHEAP_frame_armA; eassumption. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply A_minvA.librep_frame_armA; try eassumption. eapply A_minvA.arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by (eapply A_minvA.aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply A_minvA.bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply A_minvA.bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply A_minvA.errno_frame_armA; eassumption|].
    split; [eapply A_minvA.astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply A_minvA.rauxv_ok_frame_armA; eassumption|].
    split; [eapply A_minvA.rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply A_minvA.shz0_V_frame_armA; eassumption|].
    split; [eapply A_minvA.glob_shz_frame_armA; eassumption|].
    split; [eapply A_minvA.vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply A_minvA.penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (** ArmTopKitA.closeVS (l.374-426) at the same lists and errno *)
  Lemma closeVSo : forall F RNG (d d' : DS) s (m m' : mem) W (c c' : vmc) LA LBL errv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> Forall (TK.VSw F) W ->
    Mem.mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAo librep hp AI glob_shzA F RNG d' s m' c' LA LBL errv.
  Proof.
    intros F RNG d d' s m m' W c c' LA LBL errv MO AS MU WM HW MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    pose proof MO as (_ & _ & _ & _ & SCR & HP & _ & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
    fold (A_minvA.LBa F LA LBL) in HP.
    pose proof AS as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _ & _ & _ & VIM & VAB & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (VT : V_A F + A_V_SIZE <= ATOP) by (unfold V_A, A_V_OFF, A_V_SIZE; lia).
    assert (IMG : forall A n, A + n <= AddrAU.img_hi -> disjoint_from W A n).
    { intros A n H. apply (TK.dj_VS F); [exact HW| left| left]; unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia. }
    assert (SHI : shadow_of (ac_sp F - ARM_STACK_A) + Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A) <= 17594333495296
                  /\ 2147450880 <= shadow_of (ac_sp F - ARM_STACK_A)).
    { rewrite A_minvA.nshz_val by (unfold ARM_STACK_A in *; lia). rewrite A_minvA.shadow_of_div. unfold SHB, ARM_STACK_A in *.
      clear - ALS AAB AB47 ALO AL. Z.div_mod_to_equations. lia. }
    assert (DSH : disjoint_from W (shadow_of (ac_sp F - ARM_STACK_A)) (Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A))).
    { apply (TK.dj_VS F); [exact HW| left; unfold ARM_STACK_A in *; lia|].
      destruct FK as [[K1 K2]|[K1 K2]]; [right| left]; unfold V_A, A_V_OFF, A_V_SIZE in *; lia. }
    assert (SO' : StdioFilesA.stdout_file m' (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| apply IMG| apply IMG];
        apply Z.leb_le; vm_compute; reflexivity. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply (A_hsiteA.scratch_okA_munchA W m m' d d' LA); [exact SCR| exact ET| exact MU| exact WM| | | | |].
      1-4: apply IMG; apply Z.leb_le; vm_compute; reflexivity.
      intros [[p A0] k] Hb.
      assert (HbL : In (p, A0, k) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP HbL) as (BK & BS & BT).
      pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (A_minvA.In_LBa_l _ _ _ _ HbL) (A_minvA.In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DJ.
      cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
      apply (TK.dj_VS F); [exact HW| left; unfold ARM_STACK_A in *; lia| unfold V_A, A_V_OFF, A_V_SIZE in *; lia]. }
    assert (SZ' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, shz0, u8ro in *.
      eapply Frame.bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length. exact DSH. }
    eapply (minvo_close_arm18 F RNG d d' s s m m' W [] c c' LA LBL errv MO AS MU WM (TK.VS_warm F W HW));
      first [ exact MI' | exact ST' | exact SO' | exact SZ' | exact SCR' | exact V' | exact REL' | exact WF'
            | exact EAR | exact EHV | exact EA | exact EH | exact ET | exact EB | exact EP | exact EC | exact ES | exact EN
            | reflexivity | intros iv [] ].
  Qed.

  (** Pf/AU_A15_exit.u8_closeA (        , l.159-183) at the same lists and errno *)
  Lemma u8_closeAo : forall F RNG (d : DS) s (m m' : mem) c LA LBL errv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_okA F ->
    VAT psegs m' (V_A F) (set_pc c (U_u8.u8_pc c)) -> Mem.mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    munch [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)] m m' -> wmono psegs m m' ->
    fst (A_hsiteS.u8DA d) = U_u8.u8_val c (to_bytes (d_prog d))
    /\ MemInvAo librep hp AI glob_shzA F RNG (snd (A_hsiteS.u8DA d)) s m' (set_pc c (U_u8.u8_pc c)) LA LBL errv
    /\ presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv MO AOK V' MI' ST' MU WM.
    pose proof (actx_okA_site F AOK) as AS.
    pose proof MO as (V & REL & WF & _ & _ & HP & _).
    pose proof (A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL2 & WF2 & K2).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    assert (HW : Forall (TK.VSw F) [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)]).
    { unfold TK.VSw. constructor; [right; cbn [fst snd]; unfold A_V_SIZE; lia|].
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    split; [exact UB|]. split.
    - unfold A_hsiteA.dkeepA in K2.
      repeat match type of K2 with _ /\ _ => let X := fresh "KE" in destruct K2 as [X K2] end.
      eapply (closeVSo F RNG d (snd (A_hsiteS.u8DA d)) s m m' _ c (set_pc c (U_u8.u8_pc c)) LA LBL errv MO AS MU WM HW MI' ST' V' REL2 WF2);
        first [reflexivity| assumption].
    - apply (A_minvA.presF_armA AI F RNG s LA LBL m m' _ [] HP AS MU WM (TK.VS_warm F _ HW)). intros iv [].
  Qed.

  (** penvA across a step that keeps the allocator's client view at sp (A_zallocA.zpresA), AHEAP at both ends *)
  Lemma zpenvA : forall F RNG RNG' s s' (LA LBL : list ablk3) LB' (sp : Z) (m m' : mem),
    actx_siteA F -> AMI.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> AMI.AHEAP AI (ac_L F) RNG' (psa_m s') LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    A_zallocA.zpresA AI (LBa F LA LBL) sp (V_A F) m m' -> PenvA.penvA RNG m -> PenvA.penvA RNG' m'.
  Proof.
    intros F RNG RNG' s s' LA LBL LB' sp m m' AOK HP HP' FPLE ZP (PM & PR).
    pose proof LAWS as [_ _ _ _ _ ARSEG ABUFH _ _ _ _ _ ASSP].
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    split; [| exact (A_minvA.penvA_rng_mono RNG RNG' FPLE PR)].
    apply (PenvKeepA.penvA_m_keepA AI ASSP ABUFH ARSEG m m' (ac_L F) RNG (psa_m s) (LBa F LA LBL) (ac_L F) RNG' (psa_m s') LB');
      [| | exact HP| exact HP'| exact PM].
    - intros a (iv & IN & Hr). exact (A_sitesA.zraw_aci AI F LA LBL sp m m' AOK ZP iv a IN Hr).
    - intros a (iv & IN & Hr).
      assert (A47 : 0 <= a < 2 ^ 47).
      { pose proof (AMI.AI_aci_img AI iv IN) as HI. pose proof (AMI.AI_aci_lo AI iv IN) as HL.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. lia. }
      apply ZP.
      + unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + right; right; right. exists a. split; [right; left; exists iv; split; [exact IN| exact Hr]| symmetry; apply A_sitesA.shad_shadow_of].
      + unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, A_V_SIZE, VSIZE in *. rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  (** MemInvAo after zalloc_siteA_r2's refusal: the post's pieces (zsite_commonA, the false branch) *)
  Lemma zfalse_minvo18 : forall F RNG RNG' (d : DS) s s' (m m' : mem) c LA LBL errv (sp : Z),
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    zalloc_siteA_r2.zsite_commonA AI glob_shzA F s s' d LA LBL sp m m' errv -> vhull_okA RNG' m' (V_A F) ->
    VAT psegs m' (V_A F) c -> arena_chain psegs m' (mv_arena c) (d_arena d) LA -> scratch_okA m' d LA ->
    AMI.AHEAP AI (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' -> librep m' d (pws c) LA LBL ->
    MemInvAo librep hp AI glob_shzA F RNG' d s' m' c LA LBL errv.
  Proof.
    intros F RNG RNG' d s s' m m' c LA LBL errv sp MO AOK FPLE COM VH' V' CH' SCR' HP' LR'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct COM as (MI' & ST' & ERR' & AUX' & SOE & AEF' & SO' & PAY' & CFG' & SPC' & RT' & SZS' & SWS' & SZV' & GS' & KEEP'
                     & PRF' & ZP).
    split; [exact V'|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH'|]. split; [exact SCR'|].
    split; [exact HP'|]. split; [exact LR'|]. split; [exact AEF'|]. split; [exact SO'|]. split; [exact PAY'|].
    split; [exact CFG'|]. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR'|].
    split; [exact SPC'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|]. split; [exact RT'|].
    split; [exact SZS'|]. split; [exact SWS'|]. split; [exact SZV'|]. split; [exact GS'|]. split; [exact VH'|].
    exact (zpenvA F RNG RNG' s s' LA LBL _ sp m m' AOK HP HP' FPLE ZP PEN).
  Qed.

  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.

  (** MemInvAo after zalloc_siteA_r2's grant of [16 + n] bytes at (p, A): at the grown list, the library by LR_ARENA *)
  Lemma zgrant_minvo18 : forall F RNG RNG' (d : DS) s s' (m m' : mem) c LA LBL errv (sp n : Z) p A,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    zalloc_siteA_r2.zsite_commonA AI glob_shzA F s s' d LA LBL sp m m' errv -> vhull_okA RNG' m' (V_A F) ->
    VAT psegs m' (V_A F) (set_arena c A (mv_live c + (16 + n))) ->
    vm_rel hp (ac_pay F) (ac_cfg F) (A_zallocA.zgrantA d p (16 + n)) (set_arena c A (mv_live c + (16 + n))) ->
    vm_wf (A_zallocA.zgrantA d p (16 + n)) ->
    arena_chain psegs m' A (d_arena (A_zallocA.zgrantA d p (16 + n))) ((p, A, 16 + n) :: LA) ->
    scratch_okA m' (A_zallocA.zgrantA d p (16 + n)) ((p, A, 16 + n) :: LA) ->
    AMI.AHEAP AI (ac_L F) RNG' (psa_m s') (LBa F ((p, A, 16 + n) :: LA) LBL) m' ->
    librep m' d (pws c) LA LBL ->
    MemInvAo librep hp AI glob_shzA F RNG' (A_zallocA.zgrantA d p (16 + n)) s' m' (set_arena c A (mv_live c + (16 + n)))
      ((p, A, 16 + n) :: LA) LBL errv.
  Proof.
    intros F RNG RNG' d s s' m m' c LA LBL errv sp n p A MO AOK FPLE COM VH' V' REL' WF' CH' SCR' HP' LR'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct COM as (MI' & ST' & ERR' & AUX' & SOE & AEF' & SO' & PAY' & CFG' & SPC' & RT' & SZS' & SWS' & SZV' & GS' & KEEP'
                     & PRF' & ZP).
    pose proof (A_sitesA.zgrantA_fields d p (16 + n)) as (EAR & EH & ET & EB & EP & EC & EL).
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact CH'|]. split; [exact SCR'|].
    split; [exact HP'|].
    split; [exact (LR_ARENA m' (A_zallocA.zgrantA d p (16 + n)) (pws c) LA LBL d p A (16 + n) EAR EH ET EB LR')|].
    split; [exact AEF'|]. split; [exact SO'|].
    rewrite EP, EC.
    split; [exact PAY'|]. split; [exact CFG'|]. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR'|].
    split; [exact SPC'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|]. split; [exact RT'|].
    split; [exact SZS'|]. split; [exact SWS'|]. split; [exact SZV'|]. split; [exact GS'|]. split; [exact VH'|].
    exact (zpenvA F RNG RNG' s s' LA LBL _ sp m m' AOK HP HP' FPLE ZP PEN).
  Qed.

  (** the library relation across a write that misses everything LR_FRAMEc names *)
  Lemma librep_munchA : forall (LA LBL : list ablk3) (m m' : mem) W d ps,
    munch W m m' -> wmono psegs m m' ->
    (forall x, 0 <= x < 2^64 ->
       (in_ablk3 LBL x \/ in_ablk3 (lib_arenaA LA) x \/ (A_DSLC_LO <= x < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ x = shadow_of a')) -> outside W x) ->
    librep m d ps LA LBL -> arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Proof.
    intros LA LBL m m' W d ps MU WM AP LR ABO.
    apply (LR_FRAMEc m m' d ps LA LBL LR); [| exact ABO].
    intros a Ha HA. split; [apply MU; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia; exact (AP a Ha HA)|].
    intros X; apply WM; exact X.
  Qed.

  (** Sp/A_sitesA.librep_keepA (l.407-432) for the relation at a sub-list LA of the heap's arena list LAb *)
  Lemma librep_keep_subA : forall F RNG s (LA LAb LBL : list ablk3) sp m m' RNG' st' LB' d ps,
    actx_siteA F -> AMI.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F LAb LBL) m -> incl LA LAb -> ac_lo F <= sp ->
    A_zallocA.zpresA AI (LBa F LAb LBL) sp (V_A F) m m' ->
    AMI.AHEAP AI (ac_L F) RNG' st' LB' m' -> incl (LBa F LAb LBL) LB' ->
    librep m d ps LA LBL -> arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Proof.
    intros F RNG s LA LAb LBL sp m m' RNG' st' LB' d ps AOK HP SUB SPL ZP HP' INC LR ABO.
    pose proof LAWS as [_ _ _ _ _ _ _ ACI_DSLC _ _ _ _ _]. unfold LW.aci_dslc_lawA_r2 in ACI_DSLC.
    apply (LR_FRAMEc m m' d ps LA LBL LR); [| exact ABO].
    intros a Ha HA.
    assert (INL : forall b, In b (lib_arenaA LA) -> In b (ac_lb F ++ LAb ++ LBL)).
    { intros b Hb. apply in_or_app; right; apply in_or_app; left. apply SUB. eapply A_minvA.In_lib_arenaA; exact Hb. }
    destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
    - eapply A_sitesA.zraw_blk; try eassumption. apply in_or_app; right; apply in_or_app; right; exact Hb.
    - eapply A_sitesA.zraw_blk; try eassumption. apply INL. exact Hb.
    - pose proof ACI_DSLC as (iv & IN & L & H). eapply A_sitesA.zraw_aci; try eassumption. lia.
    - assert (HB : exists b, In b (ac_lb F ++ LAb ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
      { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr.
        - apply in_or_app; right; apply in_or_app; right; exact Hb.
        - apply INL. exact Hb. }
      destruct HB as ([[p A] k] & Hb & Hr). unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LAb LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HP' (INC _ IN) Hr) as [E W].
      split; [exact E| intros _; exact W].
  Qed.

  (** MemInvAo's other conjuncts (the relation dropped: lrT) across the arm's stores into the payload of an arena block
      of LA (the gz_header fill, walk au18F_s14): Sp/A_sitesA.zkeep_minvA's proof (l.451-662) and A_minvA's
      rt_cells_frame_armA (l.628-639), with the per-address keeps from the stores' munch in place of zpresA *)
  Lemma fill_keepA : forall F RNG (d : DS) s (m m' : mem) c (LA LBL : list ablk3) errv (hb : ablk3) (q n : Z),
    MemInvAo lrT hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    In hb LA -> ab3_size hb < 8208 -> ab3_addr hb + 16 <= q -> q + n <= ab3_addr hb + ab3_size hb -> 0 <= n ->
    munch [(q, q + n)] m m' -> wmono psegs m m' -> Mem.mem_inv psegs m' ->
    MemInvAo lrT hp AI glob_shzA F RNG d s m' c LA LBL errv.
  Proof.
    intros F RNG d s m m' c LA LBL errv hb q n MO AOK HIN HSZ Q1 Q2 N0 MU WM MI'.
    destruct MO as (V & REL & WF & CH & SCR & HP & _ & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZS0 & SW0 & SZV & GS & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof LAWS as [_ _ GS_FRAME ACI_FILE ACI_BUF ARSEG ABUFH ACI_DSLC ACI_ERRNO _ _ ACI_AUXV ASSP].
    unfold LW.gs_frame_lawA_r2, LW.aci_file_lawA_r2, LW.aci_buf_lawA_r2, LW.aci_dslc_lawA_r2, LW.aci_errno_lawA_r2,
      LW.aci_auxv_lawA_r2 in GS_FRAME, ACI_FILE, ACI_BUF, ACI_DSLC, ACI_ERRNO, ACI_AUXV.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AOK as (_ & H & _); exact H).
    assert (HbL : In hb (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact HIN).
    pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m hb HP HbL) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    (* the raw keep outside the stores, then per kind of address *)
    assert (KR : forall x, 0 <= x < 2^64 -> (x < q \/ q + n <= x) ->
                 m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegs m (Mem.wa x) <> None -> wview psegs m' (Mem.wa x) <> None)).
    { intros x Hx Hq. split; [apply MU; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia; cbn [outside]; split; [lia| exact I]|].
      intros X; apply WM; exact X. }
    assert (KX : forall x, 0 <= x < 2^64 -> (x < q \/ q + n <= x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x)
      by (intros x Hx Hq; destruct (KR x Hx Hq) as [E W]; apply A_zallocA.rd_keep_eq; assumption).
    assert (KS : forall x, ac_lo F <= x < 2^47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x)
      by (intros x Hx; apply KX; lia).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x).
    { intros iv x IN Hx. pose proof (AMI.AI_aci_img AI iv IN) as HI. pose proof (AMI.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. apply KX; lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA ++ LBL) -> to_ablock b <> to_ablock hb ->
                 ab3_addr b <= x < ab3_addr b + ab3_size b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x).
    { intros b x Hb NE Hx.
      pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (A_minvA.In_LBa_l _ _ _ _ Hb) (A_minvA.In_LBa_l _ _ _ _ HbL) NE) as DJ.
      pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m b HP Hb) as (BKb & _ & BTb).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKb.
      destruct b as [[p A] k]. destruct hb as [[ph Ah] kh]. cbn in DJ. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
      apply KX; lia. }
    assert (KF : forall b x, In b (ac_fk F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= x
                             < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x).
    { intros b x Hb Hx.
      pose proof (AMI.AI_blocks_nodup AI _ _ _ _ _ HP) as ND. unfold LBa in ND.
      assert (NE : to_ablock hb <> b) by (apply (A_minvA.nodup_app_neq _ _ _ _ ND); [apply in_map; exact HbL| exact Hb]).
      pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (A_minvA.In_LBa_l _ _ _ _ HbL) (A_minvA.In_LBa_fk _ _ _ _ Hb) NE) as DJ.
      pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP (A_minvA.In_LBa_fk _ _ _ _ Hb)) as (BB0 & _ & BB).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BB0.
      destruct hb as [[ph Ah] kh]. cbn in DJ. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *. apply KX; lia. }
    assert (SRg : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < HIGHMEM_LO).
    { intros a' Ha'. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (KH : forall a', 0 <= a' < 2^47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SRg a' Ha') as SR. unfold SHB, HIGHMEM_LO in SR. apply KX; lia. }
    assert (KHr : forall a', 0 <= a' < 2^47 ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros a' Ha'. pose proof (SRg a' Ha') as SR. unfold SHB, HIGHMEM_LO in SR. apply KR; lia. }
    (* the stack's shadow below ac_sp (zkeep_minvA's KW) *)
    set (LW := ac_sp F - ARM_STACK_A) in *.
    assert (LW8 : LW mod 8 = 0) by (unfold LW, ARM_STACK_A; lia).
    assert (LWA : ATOP <= LW) by (unfold LW, ARM_STACK_A in *; lia).
    assert (NW : Z.of_nat (nshz LW ARM_STACK_A) = ARM_STACK_A / 8).
    { rewrite nshz_val by (unfold LW, ARM_STACK_A in *; lia). unfold ARM_STACK_A. Z.div_mod_to_equations. lia. }
    assert (KW : forall i, 0 <= i < Z.of_nat (nshz LW ARM_STACK_A) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' (shadow_of LW + i)).
    { intros i Hi. rewrite NW in Hi.
      replace (shadow_of LW + i) with (shadow_of (LW + 8 * i))
        by (unfold shadow_of; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by lia; ring).
      apply KH. unfold LW, ARM_STACK_A in *. lia. }
    #[local] Ltac aci_cells18 ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
      pose proof ACI as (iv & IN & L & H);
      let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN); cbn in Hx;
      unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST in *; lia.
    #[local] Ltac img_cell K H := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|];
      let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply K; cbn in Hx; lia.
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    (* V *)
    split.
    { unfold VAT in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact V|]. intros x Hx.
      rewrite vcells_size in Hx. apply (KF _ x INF).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      unfold V_A, A_V_OFF, VSIZE in *. lia. }
    split; [exact REL|]. split; [exact WF|].
    split.
    { eapply arena_chain_keep_hdrA; [| exact CH]. intros b x Hb B16 Hx.
      destruct (A_minvA.ablk3_eq_dec b hb) as [->|NEb]; [apply KX; lia|].
      apply (KB b x); [apply in_or_app; right; apply in_or_app; left; exact Hb| | lia].
      intros E. apply NEb. destruct b as [[p A] k], hb as [[ph Ah] kh]. cbn in E. injection E as E1 E2 E3. subst. reflexivity. }
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & S1 & S2 & S3 & S4 & J1 & J2 & J3).
    assert (INS : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                  In b (ac_lb F ++ LA ++ LBL)).
    { intros bq Hb. apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right; exact Hb. }
    assert (NEs : forall p A k, 8208 <= k -> to_ablock (p, A, k) <> to_ablock hb).
    { intros p A k K E. destruct hb as [[ph Ah] kh]. cbn in E. injection E as E1 E2 E3. unfold ab3_size in HSZ. cbn [fst snd] in HSZ. lia. }
    assert (KG : forall A0 cs, rw_cells psegs m A0 cs -> A_DSLC_LO <= A0 -> A0 + Z.of_nat (cells_size cs) <= A_DSLC_HI ->
                 rw_cells psegs m' A0 cs).
    { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
      pose proof ACI_DSLC as (iv & IN & IL & IH). intros x Hx. apply (KI iv x IN). lia. }
    assert (SG : rw_cells psegs m' AddrAU.d_sc_in [C8 (Z_to_bv 64 (A1 + 16))] /\ rw_cells psegs m' AddrAU.d_sc_out [C8 (Z_to_bv 64 (A2 + 16))]
                 /\ rw_cells psegs m' AddrAU.d_sc_dict [C8 (Z_to_bv 64 (A3 + 16))] /\ rw_cells psegs m' AddrAU.d_sc_win [C8 (Z_to_bv 64 (A4 + 16))]).
    { unfold A_DSLC_LO, A_DSLC_HI in KG.
      split; [apply KG; [exact S1| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S2| cbn; lia| cbn; lia]|].
      split; [apply KG; [exact S3| cbn; lia| cbn; lia]| apply KG; [exact S4| cbn; lia| cbn; lia]]. }
    assert (E1 : Z.of_nat 8192 = 8192) by (vm_compute; reflexivity).
    assert (E2 : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity).
    assert (E3 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity).
    assert (SJ : rw_cells psegs m' (A1 + 16) [CB 8192 j1] /\ rw_cells psegs m' (A2 + 16) [CB 16384 j2]
                 /\ rw_cells psegs m' (A3 + 16) [CB 32768 j3]).
    { split; [| split].
      - apply (A_sitesA.cb_keepA m m'); [exact J1|]. intros x Hx. rewrite E1 in Hx.
        apply (KB (p1, A1, 8208) x); [apply INS; cbn; tauto| apply NEs; lia| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
      - apply (A_sitesA.cb_keepA m m'); [exact J2|]. intros x Hx. rewrite E2 in Hx.
        apply (KB (p2, A2, 16400) x); [apply INS; cbn; tauto| apply NEs; lia| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
      - apply (A_sitesA.cb_keepA m m'); [exact J3|]. intros x Hx. rewrite E3 in Hx.
        apply (KB (p3, A3, 32784) x); [apply INS; cbn; tauto| apply NEs; lia| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
    destruct SG as (S1' & S2' & S3' & S4'). destruct SJ as (J1' & J2' & J3').
    split.
    { unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      repeat (split; [assumption|]). exact J3'. }
    (* the heap: the stores lie in a block of its list (AI_frame) *)
    assert (HP' : AMI.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m').
    { eapply (AMI.AI_frame AI); [exact HP| exact MU| exact WM|]. constructor; [| constructor].
      right; left. exists (to_ablock hb). split; [exact (A_minvA.In_LBa_l _ _ _ _ HbL)|].
      destruct hb as [[ph Ah] kh]. cbn. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *. lia. }
    split; [exact HP'|].
    split; [exact I|].
    split.
    { destruct AEF as (A1' & A2' & A3' & rest & LRr & A4').
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A1'| aci_cells18 ACI_DSLC KI]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A2'| aci_cells18 ACI_DSLC KI]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A3'| aci_cells18 ACI_DSLC KI]|].
      exists rest. split; [exact LRr|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A4'|].
      pose proof ACI_DSLC as (iv & IN & L & H). intros x Hx. apply (KI iv x IN).
      match type of Hx with context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 in Hx end.
      unfold A_DSLC_LO, A_DSLC_HI, PAEF_EXT in *; lia. }
    split.
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|]|].
      { pose proof ACI_FILE as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
      split; [exact F2|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|]|].
      { pose proof ACI_BUF as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
      split; [exact F4|]. split; [exact F5| exact F6]. }
    assert (NEbuf : to_ablock (ac_buf F) <> to_ablock hb).
    { pose proof (AMI.AI_blocks_nodup AI _ _ _ _ _ HP) as ND. unfold LBa in ND. rewrite map_app in ND. rewrite <- app_assoc in ND.
      apply (A_minvA.nodup_app_neq _ _ _ _ ND); [apply in_map; exact INB|].
      apply in_or_app; left. apply in_map. apply in_or_app; left; exact HIN. }
    assert (TB : forall A0 bs, bytes_at psegs m A0 bs -> ab3_addr (ac_buf F) <= A0 ->
                 A0 + Z.of_nat (length bs) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegs m' A0 bs).
    { intros A0 bs H B1 B2. eapply A_zallocA.bytes_at_keep; [exact H|].
      intros i Hi. apply (proj1 (KB (ac_buf F) (A0 + Z.of_nat i) (in_or_app _ _ _ (or_introl INB)) NEbuf ltac:(lia))). }
    split. { apply (TB _ _ PAY); [unfold zlength in *; lia| unfold to_bytes; rewrite length_map; unfold zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold zlength in *; lia| unfold to_bytes; rewrite length_map; unfold zlength in *; lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR|]. aci_cells18 ACI_ERRNO KI. }
    split.
    { unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *. destruct SPC as [P1 P2]. split; [img_cell KX P1| img_cell KX P2]. }
    split; [exact MI'|].
    split.
    { pose proof STK as (S0 & S1s & SS). split; [exact S0|]. split; [exact S1s|].
      intros a Ha. destruct (KS a ltac:(lia)) as [RD WV]. destruct (SS a Ha) as [W1 (b0 & R1)].
      split; [apply WV; exact W1| exists b0; rewrite RD; exact R1]. }
    split.
    { (* RTlsA edition 2 (        , placed l0rt): rauxv_okA's four witnesses (av, vs, r, rnd), its list's length variable *)
      destruct AUX as (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
        pose proof ACI_AUXV as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia.
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s_length (rauxv_listA auvs aur rnd)) as LN.
        eapply A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT,
        shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR in *.
      destruct RTC as ((R1 & R2) & U1' & U2' & (M1 & M2 & M3 & M4) & L1 & L2).
      #[local] Ltac rwq MU WM H := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from]; split; [cbn; lia| exact I]].
      #[local] Ltac clq MU H := eapply A_minvA.cell_munchA; [exact MU| cbn [disjoint_from]; split; [cbn; lia| exact I]| lia| cbn; lia| exact H].
      split; [split; [rwq MU WM R1| rwq MU WM R2]|]. split; [rwq MU WM U1'|]. split; [rwq MU WM U2'|].
      split; [split; [clq MU M1| split; [clq MU M2| split; [clq MU M3| clq MU M4]]]|]. split; [rwq MU WM L1| rwq MU WM L2]. }
    split.
    { unfold stk_shz0, shz0, u8ro in *. fold LW in SZS0 |- *.
      eapply A_zallocA.bytes_at_keep; [exact SZS0|]. intros i Hi.
      rewrite repeat_length in Hi. apply (proj1 (KW (Z.of_nat i) ltac:(lia))). }
    split.
    { unfold stk_shw, shw in *. fold LW in SW0 |- *. eapply A_sitesA.wr_at_keepA; [exact SW0|]. intros x Hx.
      replace x with (shadow_of LW + (x - shadow_of LW)) by ring. apply KW. lia. }
    split.
    { unfold shz0, u8ro in *. eapply A_zallocA.bytes_at_keep; [exact SZV|]. intros i Hi0. rewrite repeat_length in Hi0.
      assert (Hi : Z.of_nat i < Z.of_nat (nshz (V_A F) A_V_SIZE)) by lia.
      rewrite nshz_val in Hi by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
      pose proof (FKA _ INF) as FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      assert (SV : shadow_of (V_A F) + Z.of_nat i = shadow_of (8 * (V_A F / 8) + 8 * Z.of_nat i)).
      { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by (unfold V_A, A_V_OFF in *; lia). change (2 ^ 3) with 8.
        replace (8 * (V_A F / 8) + 8 * Z.of_nat i) with ((V_A F / 8 + Z.of_nat i) * 8) by ring. rewrite Z.div_mul by lia. lia. }
      rewrite SV. apply (proj1 (KH (8 * (V_A F / 8) + 8 * Z.of_nat i) ltac:(unfold V_A, A_V_OFF, A_V_SIZE in *; Z.div_mod_to_equations; lia))). }
    split.
    { apply (GS_FRAME m m' GS). intros a Ha.
      destruct Ha as (iv & Hin & Hr).
      pose proof (AMI.AI_aci_img AI iv Hin) as HI. pose proof (AMI.AI_aci_lo AI iv Hin) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply KHr. lia. }
    split; [eapply A_minvA.vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [| exact PENr].
    apply (PenvKeepA.penvA_m_keepA AI ASSP ABUFH ARSEG m m' (ac_L F) RNG (psa_m s) (LBa F LA LBL) (ac_L F) RNG (psa_m s) (LBa F LA LBL));
      [| | exact HP| exact HP'| exact PENm].
    - intros a (iv & IN & Hr). pose proof (AMI.AI_aci_img AI iv IN) as HI. pose proof (AMI.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. apply KR; lia.
    - intros a (iv & IN & Hr). pose proof (AMI.AI_aci_img AI iv IN) as HI. pose proof (AMI.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. apply KHr. lia.
  Qed.

  (** Sp/PenvKeepA.penvA_m_keepA (l.84-191;     copy) with its image keep RESTRICTED to the two client image ranges penvA_m
      reads, the stack guard and the R segment (the placed lemma asks every aci byte; the ihdr record write keeps all
      but d_ihdr's 48) *)
  Lemma penvA_m_keep18 : forall m m' L RNG st LB0 L' RNG' st' LB',
    (forall a, AddrAU.d___stack_chk_guard <= a < AddrAU.d___stack_chk_guard + 8 ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (forall a, AddrAU.seg0_lo <= a < (AddrAU.seg0_hi + 0x1000) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (forall a', (exists iv, In iv CI /\ fst iv <= a' < snd iv) ->
       m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
       /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)) ->
    AMI.AHEAP AI L RNG st LB0 m -> AMI.AHEAP AI L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m'.
  Proof.
    intros m m' L RNG st LB0 L' RNG' st' LB' KSSP KSEG KCS HP HP'.
    pose proof LAWS as [_ _ _ _ _ ACI_RSEG ACI_BUFH _ _ _ _ _ _].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m.
    intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
    pose proof (AMI.AI_rtcells AI _ _ _ _ _ HP') as RTC'.
    assert (KSH : forall lo hi s0, (exists iv, In iv CI /\ fst iv <= 8 * (lo / 8) /\ hi <= snd iv) -> 0 <= lo -> lo < hi ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad lo <= s0
                <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (hi - 1) ->
              m' (Mem.wa s0) = m (Mem.wa s0) /\ (wview psegs m (Mem.wa s0) <> None -> wview psegs m' (Mem.wa s0) <> None)).
    { intros lo hi s0 (iv & IN & I1 & I2) L0 LH Hs.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hs.
      rewrite !Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs.
      assert (E : shadow_of (8 * (s0 - 2147450880)) = s0).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (s0 - 2147450880)) with ((s0 - 2147450880) * 8) by ring. rewrite Z.div_mul by lia. lia. }
      rewrite <- E. apply KCS. exists iv. split; [exact IN|].
      Z.div_mod_to_equations. lia. }
    split; [exact (PenvKeepA.artcells_ashenvP _ RTC')|].
    split.
    { exists can. split.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact S1|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp in Ha.
        rewrite (AMI.AI_relro AI _ _ _ _ _ HP' a), (AMI.AI_relro AI _ _ _ _ _ HP a)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI; lia).
        reflexivity.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact S2|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard in Ha.
        apply (proj1 (KSSP a ltac:(lia))). }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout in *.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_hi
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi] in *.
      split; [| exact LT]. destruct SH as (U & H64 & WR & AB).
      split; [| split; [exact H64| split; [| exact AB]]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
        apply (proj1 (KSH (addr! (AddrAU.d_stdout__buf + 0x8)) AddrAU.d_stdin__buf s0
                        ltac:(destruct ACI_BUFH as (iv & IN & I1 & I2); exists iv; split; [exact IN| cbn; lia])
                        ltac:(lia) ltac:(lia) Hs)).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.wr_at_keepA; [exact WR|]. intros x Hx. cbn in Hx.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx.
        rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
        assert (Hx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad AddrAU.d_ofl_lock <= x
                      <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad ((addr! (AddrAU.d_stdin__buf + 0x20)) - 1)).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        destruct (KSH AddrAU.d_ofl_lock (addr! (AddrAU.d_stdin__buf + 0x20)) x
                    ltac:(destruct ACI_BUFH as (iv & IN & I1 & I2); exists iv; split; [exact IN| cbn; lia])
                    ltac:(lia) ltac:(lia) Hx') as [E W].
        apply A_zallocA.rd_keep_eq; assumption. }
    pose proof PenvKeepA.spine_strs_rsegP as SB.
    apply Forall_forall. intros [a str] Hp.
    pose proof (proj1 (Forall_forall _ _) STRS _ Hp) as (B & FB & A1 & A2 & U & AW).
    pose proof (proj1 (Forall_forall _ _) SB _ Hp) as (R1 & R2). cbn [fst snd] in *.
    destruct ACI_RSEG as (iv & IN & I1 & I2).
    assert (CI1 : forall x, AddrAU.seg0_lo <= x < (AddrAU.seg0_hi + 0x1000) -> exists iv, In iv CI /\ fst iv <= x < snd iv)
      by (intros x Hx; exists iv; split; [exact IN| lia]).
    split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
    - eapply A_zallocA.bytes_at_keep; [exact B|]. intros i Hi.
      rewrite length_app in Hi. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb in Hi.
      rewrite length_map in Hi. cbn [length] in Hi. unfold zlength in R2.
      destruct (KSEG (a + Z.of_nat i) ltac:(lia)) as [E _].
      unfold Mem.mrd. rewrite E. reflexivity.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
      apply (proj1 (KSH a (a + zlength str + 1) s0
                      ltac:(exists iv; split; [exact IN| unfold zlength in *; Z.div_mod_to_equations; lia])
                      ltac:(lia) ltac:(unfold zlength in *; lia) Hs)).
    - destruct AW as (AR & AN & RLO & RHI & W1 & W2 & W3 & W4 & SW). split; [exact AR|]. split; [exact AN|].
      exists (64 * (a / 64)), (64 * ((a + (zlength str + 1) + 63) / 64)).
      assert (Wb : RLO <= 64 * (a / 64) /\ 64 * ((a + (zlength str + 1) + 63) / 64) <= RHI) by (Z.div_mod_to_equations; lia).
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      unfold shw, Mem.wr_at in *. destruct SW as (Sw0 & Sw1 & Sw2).
      unfold zlength in *.
      assert (WIN : shadow_of RLO <= shadow_of (64 * (a / 64))
                    /\ shadow_of (64 * (a / 64))
                       + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                       <= shadow_of RLO + Z.of_nat (nshz RLO (RHI - RLO))
                    /\ AddrAU.seg0_lo <= 8 * (shadow_of (64 * (a / 64)) - 2147450880)
                    /\ 8 * (shadow_of (64 * (a / 64))
                            + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                            - 2147450880) <= (AddrAU.seg0_hi + 0x1000)).
      { unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      destruct WIN as (WN1 & WN2 & WN3 & WN4).
      split; [lia|]. split; [lia|]. intros i Hi.
      assert (E : shadow_of (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) = shadow_of (64 * (a / 64)) + i).
      { unfold shadow_of at 1. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) with ((shadow_of (64 * (a / 64)) + i - 2147450880) * 8) by ring.
        rewrite Z.div_mul by lia. lia. }
      destruct (KCS (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) ltac:(apply CI1; lia)) as [_ W1'].
      rewrite E in W1'. apply W1'.
      replace (shadow_of (64 * (a / 64)) + i) with (shadow_of RLO + (shadow_of (64 * (a / 64)) + i - shadow_of RLO)) by ring.
      apply Sw2. lia.
  Qed.

  (** MemInvAo (lrT) across dsl.c's 48-byte ihdr record write at AddrAU.d_ihdr (target_run+0x2e88 .. +0x2eac), and the
      frame: the record lies in the dsl library's data (DSLC, alib_w), apart from every other cell the invariant reads *)
  Lemma ihdr_keepA : forall F RNG (d : DS) s (m m' : mem) c (LA LBL : list ablk3) errv,
    MemInvAo lrT hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch [(AddrAU.d_ihdr, AddrAU.d_ihdr + 48)] m m' -> wmono psegs m m' -> Mem.mem_inv psegs m' ->
    MemInvAo lrT hp AI glob_shzA F RNG d s m' c LA LBL errv /\ presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv MO AOK MU WM MI'.
    destruct MO as (V & REL & WF & CH & SCR & HP & _ & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZS0 & SW0 & SZV & GS & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof LAWS as [_ _ GS_FRAME ACI_FILE ACI_BUF ARSEG ABUFH ACI_DSLC ACI_ERRNO _ _ ACI_AUXV ASSP].
    unfold LW.gs_frame_lawA_r2, LW.aci_dslc_lawA_r2 in GS_FRAME, ACI_DSLC.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AOK as (_ & H & _); exact H).
    assert (KR : forall x, 0 <= x < 2^64 -> (x < AddrAU.d_ihdr \/ AddrAU.d_ihdr + 48 <= x) ->
                 m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegs m (Mem.wa x) <> None -> wview psegs m' (Mem.wa x) <> None)).
    { intros x Hx Hq. split; [apply MU; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia; cbn [outside]; split; [lia| exact I]|].
      intros X; apply WM; exact X. }
    assert (KX : forall x, 0 <= x < 2^64 -> (x < AddrAU.d_ihdr \/ AddrAU.d_ihdr + 48 <= x) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x)
      by (intros x Hx Hq; destruct (KR x Hx Hq) as [E W]; apply A_zallocA.rd_keep_eq; assumption).
    assert (KS : forall x, ac_lo F <= x < 2^47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x)
      by (intros x Hx; apply KX; lia).
    assert (KB : forall b x, In b (ac_lb F ++ LA ++ LBL) ->
                 ab3_addr b <= x < ab3_addr b + ab3_size b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x).
    { intros b x Hb Hx.
      pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m b HP Hb) as (BKb & _ & BTb).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKb.
      apply KX; lia. }
    assert (KF : forall b x, In b (ac_fk F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= x
                             < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x).
    { intros b x Hb Hx.
      pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP (A_minvA.In_LBa_fk _ _ _ _ Hb)) as (BB0 & _ & BB).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BB0. apply KX; lia. }
    assert (SRg : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < HIGHMEM_LO).
    { intros a' Ha'. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (KH : forall a', 0 <= a' < 2^47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SRg a' Ha') as SR. unfold SHB, HIGHMEM_LO in SR. apply KX; lia. }
    assert (KHr : forall a', 0 <= a' < 2^47 ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros a' Ha'. pose proof (SRg a' Ha') as SR. unfold SHB, HIGHMEM_LO in SR. apply KR; lia. }
    set (LW := ac_sp F - ARM_STACK_A) in *.
    assert (LW8 : LW mod 8 = 0) by (unfold LW, ARM_STACK_A; lia).
    assert (NW : Z.of_nat (nshz LW ARM_STACK_A) = ARM_STACK_A / 8).
    { rewrite nshz_val by (unfold LW, ARM_STACK_A in *; lia). unfold ARM_STACK_A. Z.div_mod_to_equations. lia. }
    assert (KW : forall i, 0 <= i < Z.of_nat (nshz LW ARM_STACK_A) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' (shadow_of LW + i)).
    { intros i Hi. rewrite NW in Hi.
      replace (shadow_of LW + i) with (shadow_of (LW + 8 * i))
        by (unfold shadow_of; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by lia; ring).
      apply KH. unfold LW, ARM_STACK_A in *. lia. }
    (* an image cell apart from the record *)
    #[local] Ltac far18 KX := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply KX; cbn in Hx;
      unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST in *;
      lia.
    #[local] Ltac kfar18 KX H := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H| far18 KX].
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (MO' : MemInvAo lrT hp AI glob_shzA F RNG d s m' c LA LBL errv).
    { split.
      { unfold VAT in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact V|]. intros x Hx.
        rewrite vcells_size in Hx. apply (KF _ x INF).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        unfold V_A, A_V_OFF, VSIZE in *. lia. }
      split; [exact REL|]. split; [exact WF|].
      split.
      { eapply arena_chain_keep_hdrA; [| exact CH]. intros b x Hb B16 Hx.
        apply (KB b x); [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]. }
      pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                         & S1 & S2 & S3 & S4 & J1 & J2 & J3).
      assert (INS : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                    In b (ac_lb F ++ LA ++ LBL)).
      { intros bq Hb. apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right; exact Hb. }
      assert (E1 : Z.of_nat 8192 = 8192) by (vm_compute; reflexivity).
      assert (E2 : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity).
      assert (E3 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity).
      split.
      { unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
        exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
        split; [kfar18 KX S1|]. split; [kfar18 KX S2|]. split; [kfar18 KX S3|]. split; [kfar18 KX S4|].
        split; [apply (A_sitesA.cb_keepA m m'); [exact J1|]; intros x Hx; rewrite E1 in Hx;
                apply (KB (p1, A1, 8208) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]|].
        split; [apply (A_sitesA.cb_keepA m m'); [exact J2|]; intros x Hx; rewrite E2 in Hx;
                apply (KB (p2, A2, 16400) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]|].
        apply (A_sitesA.cb_keepA m m'); [exact J3|]; intros x Hx; rewrite E3 in Hx;
          apply (KB (p3, A3, 32784) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
      (* the heap: the record lies in an aci range (ACI_DSLC) *)
      assert (HP' : AMI.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m').
      { eapply (AMI.AI_frame AI); [exact HP| exact MU| exact WM|]. constructor; [| constructor].
        left. right. left. destruct ACI_DSLC as (iv & IN & IL & IH). exists iv. split; [exact IN|].
        cbn [fst snd]. unfold A_DSLC_LO, A_DSLC_HI in *. lia. }
      split; [exact HP'|].
      split; [exact I|].
      split.
      { destruct AEF as (A1' & A2' & A3' & rest & LRr & A4').
        split; [kfar18 KX A1'|]. split; [kfar18 KX A2'|]. split; [kfar18 KX A3'|].
        exists rest. split; [exact LRr|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A4'|].
        intros x Hx.
        match type of Hx with context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 in Hx end.
        apply KX; unfold A_DSLC_LO, A_DSLC_HI, PAEF_EXT in *; lia. }
      split.
      { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes.
        split; [kfar18 KX F1|]. split; [exact F2|]. split; [kfar18 KX F3|].
        split; [exact F4|]. split; [exact F5| exact F6]. }
      assert (TB : forall A0 bs, bytes_at psegs m A0 bs -> ab3_addr (ac_buf F) <= A0 ->
                   A0 + Z.of_nat (length bs) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegs m' A0 bs).
      { intros A0 bs H B1 B2. eapply A_zallocA.bytes_at_keep; [exact H|].
        intros i Hi. apply (proj1 (KB (ac_buf F) (A0 + Z.of_nat i) (in_or_app _ _ _ (or_introl INB)) ltac:(lia))). }
      split. { apply (TB _ _ PAY); [unfold zlength in *; lia| unfold to_bytes; rewrite length_map; unfold zlength in *; lia]. }
      split. { apply (TB _ _ CFG); [unfold zlength in *; lia| unfold to_bytes; rewrite length_map; unfold zlength in *; lia]. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [kfar18 KX ERR|].
      split.
      { unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *. destruct SPC as [P1 P2]. split; [kfar18 KX P1| kfar18 KX P2]. }
      split; [exact MI'|].
      split.
      { pose proof STK as (S0 & S1s & SS). split; [exact S0|]. split; [exact S1s|].
        intros a Ha. destruct (KS a ltac:(lia)) as [RD WV]. destruct (SS a Ha) as [W1 (b0 & R1)].
        split; [apply WV; exact W1| exists b0; rewrite RD; exact R1]. }
      split.
      { (* RTlsA edition 2 (        , placed l0rt): rauxv_okA's four witnesses (av, vs, r, rnd), its list's length variable *)
        destruct AUX as (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, auvs, aur, rnd. split; [| split; [| split]].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
          intros x Hx. cbn in Hx. unfold RAUXV_CELL in Hx. apply KX; lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s_length (rauxv_listA auvs aur rnd)) as LN.
          eapply A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
        - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
          eapply A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
        - repeat (split; [assumption|]). exact XS. }
      split.
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT,
          shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR in *.
        destruct RTC as ((R1 & R2) & U1' & U2' & (M1 & M2 & M3 & M4) & L1 & L2).
        #[local] Ltac rwq18 MU WM H := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from]; split; [cbn; lia| exact I]].
        #[local] Ltac clq18 MU H := eapply A_minvA.cell_munchA; [exact MU| cbn [disjoint_from]; split; [cbn; lia| exact I]| lia| cbn; lia| exact H].
        split; [split; [rwq18 MU WM R1| rwq18 MU WM R2]|]. split; [rwq18 MU WM U1'|]. split; [rwq18 MU WM U2'|].
        split; [split; [clq18 MU M1| split; [clq18 MU M2| split; [clq18 MU M3| clq18 MU M4]]]|]. split; [rwq18 MU WM L1| rwq18 MU WM L2]. }
      split.
      { unfold stk_shz0, shz0, u8ro in *. fold LW in SZS0 |- *.
        eapply A_zallocA.bytes_at_keep; [exact SZS0|]. intros i Hi.
        rewrite repeat_length in Hi. apply (proj1 (KW (Z.of_nat i) ltac:(lia))). }
      split.
      { unfold stk_shw, shw in *. fold LW in SW0 |- *. eapply A_sitesA.wr_at_keepA; [exact SW0|]. intros x Hx.
        replace x with (shadow_of LW + (x - shadow_of LW)) by ring. apply KW. lia. }
      split.
      { unfold shz0, u8ro in *. eapply A_zallocA.bytes_at_keep; [exact SZV|]. intros i Hi0. rewrite repeat_length in Hi0.
        assert (Hi : Z.of_nat i < Z.of_nat (nshz (V_A F) A_V_SIZE)) by lia.
        rewrite nshz_val in Hi by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
        pose proof (FKA _ INF) as FK.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
        assert (SV : shadow_of (V_A F) + Z.of_nat i = shadow_of (8 * (V_A F / 8) + 8 * Z.of_nat i)).
        { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by (unfold V_A, A_V_OFF in *; lia). change (2 ^ 3) with 8.
          replace (8 * (V_A F / 8) + 8 * Z.of_nat i) with ((V_A F / 8 + Z.of_nat i) * 8) by ring. rewrite Z.div_mul by lia. lia. }
        rewrite SV. apply (proj1 (KH (8 * (V_A F / 8) + 8 * Z.of_nat i) ltac:(unfold V_A, A_V_OFF, A_V_SIZE in *; Z.div_mod_to_equations; lia))). }
      split.
      { apply (GS_FRAME m m' GS). intros a Ha.
        destruct Ha as (iv & Hin & Hr).
        pose proof (AMI.AI_aci_img AI iv Hin) as HI. pose proof (AMI.AI_aci_lo AI iv Hin) as HL.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
        apply KHr. lia. }
      split; [eapply A_minvA.vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
      split; [| exact PENr].
      apply (penvA_m_keep18 m m' (ac_L F) RNG (psa_m s) (LBa F LA LBL) (ac_L F) RNG (psa_m s) (LBa F LA LBL)); [| | | exact HP| exact HP'| exact PENm].
      - intros a Ha. apply KR; lia.
      - intros a Ha. apply KR; lia.
      - intros a (iv & IN & Hr). pose proof (AMI.AI_aci_img AI iv IN) as HI. pose proof (AMI.AI_aci_lo AI iv IN) as HL.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. apply KHr. lia. }
    split; [exact MO'|].
    (* the frame: no client address of the arm lies in the record *)
    intros a Ha HC. apply KR; [exact Ha|].
    destruct HC as [(H1 & _)|[(b & Hb & Hr)|[(b & Hb & Hr & _)|[(HI & NL)|(a' & HA' & _ & ->)]]]].
    - right. lia.
    - right. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m b HP HbL) as (BKb & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKb. lia.
    - right. pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP (A_minvA.In_LBa_fk _ _ _ _ Hb)) as (BB0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BB0. lia.
    - destruct (Z_lt_le_dec a AddrAU.d_ihdr) as [L|L]; [left; exact L|].
      destruct (Z_lt_le_dec a (AddrAU.d_ihdr + 48)) as [L'|L']; [|right; exact L'].
      exfalso. apply NL. left. unfold A_DSLC_LO, A_DSLC_HI. lia.
    - right. assert (A0 : 0 <= a' < 2^47).
      { destruct HA' as [HA'|(b & Hb & Hr)]; [lia|].
        pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP (A_minvA.In_LBa_fk _ _ _ _ Hb)) as (BB0 & _ & BB).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BB0. lia. }
      pose proof (SRg a' A0) as SR. unfold SHB, HIGHMEM_LO in SR. lia.
  Qed.
End Inv18.
End AU_A18_inv.

(* ======================================================================================================= *)
(** ** part AU_A18_walkG (built alone as src/AU_A18_walkG.v): its Requires, then the module with its Imports and body       *)
(* ======================================================================================================= *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require FpKitA.   (* LAST: the footprint kit *)
Module AU_A18_walkG.
(*                      (claim AU_A18): machine pieces of AU arm 18 that the proof composes besides AU_A18_walkF:
   - au18G_s2a / au18G_s2b: walkF's au18F_s2 (+0x1b9c .. +0x1bb4) cut after its first store, so that each piece writes ONE
     scratch word (Sp/A_hnslotA's minvo_hnA / presFA_hnA take an 8-byte store):
       +0x1b9c bnez a0 (else j +0x35e4) ; mv s2,a0 ; sd s3,168(s1)                                    (au18G_s2a)
       +0x1bac sd s6,360(s1) ; mv a0,s10 ; jal dsl_u8                                                (au18G_s2b)
   - au18G_u8: one call of dsl_u8 from the arm (the AU contract Sites/dsl_u8_specA_r2), back at its return address R:
                's Pf/AU_A15_walk.au15_wback (        , l.135-171) from the callee's entry on, R a parameter.
   Read off              asan-ubsan target_run (               ). Symbol + offset only. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.AddrEval.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Image OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ZBridge OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Walk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).

Module W := AU_A18_walkF.

Definition P_AU18_ST360 : Z := (addr! (AddrAU.f_target_run + 0x1bac)).   (** the second scratch store of walkF's au18F_s2 *)

(** +0x1b9c: back from dsl_zalloc(80) (a0 = the header q, or 0): the NULL test ; s2 := q ; the stream to slot 168 *)
Lemma au18G_s2a : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (SB V q : Z) (w1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= SB -> SB + 1024 <= 2^64 -> 0 <= q < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SB + 168) [C8 w1] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SB 536 ->
  (q = 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 W.P_AU_ACCT) fc None m (seg_rom psegs))) ->
  (forall (m' : word -> option byte), q <> 0 ->
     rw_cells psegs m' (SB + 168) [C8 x19] ->
     munch [(SB + 168, SB + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 q) x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU18_ST360) fc None m' (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 W.P_AU18_RET_ZH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SB0 SBB QR MI W1 RG KG KU.
  unfold W.P_AU18_RET_ZH, P_AU18_ST360, W.P_AU_ACCT in *.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec q 0) as [QZ|QNZ].
  { subst q. brF_f B0. try clear B0. zstep. apply KG. reflexivity. }
  brF_t B0. try clear B0.
  pose proof (munch_refl [(SB + 168, SB + 176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s2,a0 ; sd s3,168(s1) *)
  zstep. zstep.
  eapply KU; eassumption.
Qed.

(** +0x1bac: the op index (s6) to slot 360 ; dsl_u8(V) *)
Lemma au18G_s2b : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (SB V : Z) (w2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= SB -> SB + 1024 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SB + 360) [C8 w2] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SB 536 ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SB + 360) [C8 x22] ->
     munch [(SB + 360, SB + 368)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 W.P_AU18_RET_U0) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 V) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU18_ST360) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SB0 SBB MI W2 RG KU.
  unfold P_AU18_ST360, W.P_AU18_RET_U0 in *.
  pose proof (munch_refl [(SB + 360, SB + 368)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd s6,360(s1) ; mv a0,s10 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  eapply KU; eassumption.
Qed.

Section U8Call.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  (** the AU dsl_u8 contract (                     ; the core instantiates the placed dsl_u8_specA_r2_proof) *)
  Hypothesis dsl_u8_specA_r2 : dsl_u8_specA_r2_stmt.

  (** one dsl_u8 call from its entry, the return address R (even) in ra: Pf/AU_A15_walk.au15_wback l.135-171 from
      `jal dsl_u8` on *)
  Lemma au18G_u8 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (R sp vA lo : Z) (v : vmc) (P : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= R < 2^64 -> R mod 2 = 0 ->
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> Mem.mem_inv psegs m -> u8_pre vA v P ->
    stk psegs m lo sp -> lo + 16 <= sp -> RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 16) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    ShadowA.shbase_ok psegs m -> ShadowA.shz0 psegs m vA VSIZE -> ShadowA.shz psegs m (mv_prog v) (mv_prog_len v) ->
    LayoutA.amem_rng vA VSIZE -> LayoutA.amem_rng (mv_prog v) (mv_prog_len v) -> AddrAU.img_hi <= vA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ShadowA.shadow_of vA) (Z.of_nat (ShadowA.nshz vA VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (mv_prog v) (mv_prog_len v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ShadowA.shadow_of (mv_prog v)) (Z.of_nat (ShadowA.nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : word -> option byte) (y1 y11 y12 y13 y14 y15 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> Mem.mem_inv psegs m' -> stk psegs m' lo sp ->
       ShadowA.shbase_ok psegs m' -> ShadowA.shz0 psegs m' vA VSIZE -> ShadowA.shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (sp - 16, sp)] m m' -> wmono psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR y1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (u8_val v P)) y11 y12 y13 y14 y15 x16 x17
                                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (wz R) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz R) (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR R2 V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS K.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    call (dsl_u8_specA_r2 RNG sp vA v P lo);
      [exact V| exact PB| exact MI| exact PRE| exact ST| exact LO| exact LOA| exact SEPV| exact SEPP| exact PLP| exact SHB0
      | exact SZV| exact SZP| exact RV| exact RP| exact VIM|].
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even R) by lia.
    eapply K; [exact V2| exact PB2| exact MI0| exact ST2| exact SHB2| exact SZV2| exact SZP2| exact MU| exact WM].
  Qed.
End U8Call.
End AU_A18_walkG.

(* ======================================================================================================= *)
(** ** part 7: the arm (built alone as src/AU18Core.v), its own imports at top level                       *)
(* ======================================================================================================= *)
(*           DEV (never published as is): the AU arm-18 core, rebuilt on            's AU_A15_proof skeleton
   (D17b/DUAU/Tr2/Pf/AU_A15_proof.v           reset_AU15 l.270-424, note_tailA l.160-268). Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep MState Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZHooksD DslRunD DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA ArmReadA ShadowKitA AFpZoneA A_hnslotA A_cstrWA A_ksiteS ArmKit25A ArmKitM2A ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmTopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof want_inf_siteA_r2 note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require zalloc_siteA_r2 zalloc_siteA_r2_proof igethdr_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_tr_T0 RelroLawsA ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2 acct_tailK_r2_proof AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_lib AU_A21_libF AU_A15_hn AU_A15_exit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP.   (* the AU instance (AU_A15_proof's RA-1 ed.2 form) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A18.   (* the row statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST of the vocabulary *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* AU_A18_inv's closure (Pf/AU_A14_proof -> STower) sets the zify div/mod flag to false at top level *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
(* the lia this file was built with (AgentSubmission/PropExec's, last in its own Require order), restated #[local] so the
   one-file row build (LiaTuning's lia last there) runs the same tactic *)
#[local] Ltac lia ::=
  tryif OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.noncert_goal_has_var then (Zify.zify; xlia zchecker)
  else first [ solve [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.noncert_clear_all; Zify.zify; xlia zchecker]
             | Zify.zify; xlia zchecker ].

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Module W := AU_A18_walkF.
Module H15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_hn.
Module E15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_exit.
Module WI3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.   (* ED.3 2c37b5b8: stmt3 / wiA_postA3 *)
Module TK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.
Module HN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.
Module LW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.
Module LF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.

Lemma AU18_ENTRY_arm : W.P_AU18_ENTRY = A_ARM_ENTRY 18.
Proof. vm_compute. reflexivity. Qed.
(** the AU accounting tail's entry the walk jumps to is the clamp entry of acct_tailK_r2 *)
Lemma AU18_ACCT_clamp : W.P_AU_ACCT = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP.
Proof. vm_compute. reflexivity. Qed.

Module IGH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.igethdr_siteA_r2.

(** the filled struct (walk s14's sixteen cells) as the site's hdr_cellsA at op_inf_header's record (igethdr_gA) *)
Lemma au18_hdr_cellsA : forall m q eo emx no nmx co cmx pe pn pc,
  rw_cells psegs m q (W.au18_hcells pe emx pn nmx pc cmx) ->
  IGH.hdr_cellsA m q (IGH.igethdr_gA eo emx no nmx co cmx) pe pn pc.
Proof.
  intros m q eo emx no nmx co cmx pe pn pc H. unfold W.au18_hcells in H.
  #[local] Ltac cc18 A' H H' C :=
    destruct (AU_A18_libF.au18_cells_cons _ _ _ _ A' H ltac:(cbn [csize]; lia)) as (C & H'); clear H.
  cc18 (q + 4) H H1 K0. cc18 (q + 8) H1 H2 P0. cc18 (q + 16) H2 H3 K1. cc18 (q + 20) H3 H4 K2. cc18 (q + 24) H4 H5 K3.
  cc18 (q + 32) H5 H6 K4. cc18 (q + 36) H6 H7 K5. cc18 (q + 40) H7 H8 K6. cc18 (q + 48) H8 H9 K7. cc18 (q + 52) H9 H10 K8.
  cc18 (q + 56) H10 H11 P1. cc18 (q + 64) H11 H12 K9. cc18 (q + 68) H12 H13 K10. cc18 (q + 72) H13 H14 K11.
  cc18 (q + 76) H14 H15 K12.
  unfold IGH.hdr_cellsA, IGH.igethdr_gA.
  cbn [GzHeader.gzh_text GzHeader.gzh_time GzHeader.gzh_xflags GzHeader.gzh_os GzHeader.gzh_extra_len GzHeader.gzh_extra_max
       GzHeader.gzh_name_max GzHeader.gzh_comm_max GzHeader.gzh_hcrc GzHeader.gzh_done].
  rewrite Z.add_0_r.
  split; [exact K0|]. split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [exact K4|]. split; [exact K5|].
  split; [exact K6|]. split; [exact K7|]. split; [exact K8|]. split; [exact K9|]. split; [exact K10|]. split; [exact K11| exact K12].
Qed.

(** the arm's PIN across its grants and byte reads (igethdr_siteA_r2's PRE at b): d's arena = the grants' names in front of
    b's, heads / table / blocks / pws unchanged, dinv, a zero-note frame from b *)
Definition pin18 (d b : DS) (c c0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (pre : list ablk3) : Prop :=
  d_arena d = IGH.pin_namesA pre ++ d_arena b /\ d_h d = d_h b /\ d_t d = d_t b /\ d_blocks d = d_blocks b
  /\ pws c = pws c0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 0 b d.

Lemma au18_mfA_u8 : forall (d d' : DS) x, d_pc d <= d_fe d -> A_hsiteS.u8DA d = (x, d') ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 0 d d'.
Proof.
  intros d d' x PC E. unfold A_hsiteS.u8DA in E.
  destruct (d_fe d <=? d_pc d) eqn:FE.
  - injection E as _ <-. destruct d; cbn in *; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
  - injection E as _ <-. apply Z.leb_gt in FE.
    destruct d; cbn in *; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma pin18_refl : forall (d : DS) c, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> d_pc d <= d_fe d ->
  pin18 d d c c [].
Proof.
  intros d c DI PC. split; [reflexivity|]. do 4 (split; [reflexivity|]). split; [exact DI|].
  destruct d; cbn in *; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma pin18_u8 : forall (d d' b : DS) c c0 pre x, pin18 d b c c0 pre -> A_hsiteS.u8DA d = (x, d') -> pin18 d' b c c0 pre.
Proof.
  intros d d' b c c0 pre x (EA & EH & ET & EB & EP & DI & MF) E.
  pose proof (A_hsiteA.dinv_u8DA d DI) as DI'. rewrite E in DI'. cbn [snd] in DI'.
  assert (PC : d_pc d <= d_fe d)
    by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MF);
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MF); lia).
  pose proof (au18_mfA_u8 d d' x PC E) as MF'.
  unfold A_hsiteS.u8DA in E. destruct (d_fe d <=? d_pc d); inversion E; subst; clear E.
  - split; [exact EA|]. split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact EP|]. split; [exact DI'| exact MF].
  - cbn [d_arena d_h d_t d_blocks sd_pc]. split; [exact EA|]. split; [exact EH|]. split; [exact ET|]. split; [exact EB|].
    split; [exact EP|]. split; [exact DI'|].
    exact (AU_A18_lib.au18_mfA_trans 0 0 _ _ _ ltac:(lia) ltac:(lia) MF MF').
Qed.

Lemma pin18_grant : forall (d b : DS) c c0 pre p A n k, pin18 d b c c0 pre -> 0 <= n <= 65536 ->
  d_live d + (16 + n) <= 4194304 ->
  pin18 (A_zallocA.zgrantA d p (16 + n)) b (set_arena c A k) c0 ((p, A, 16 + n) :: pre).
Proof.
  intros d b c c0 pre p A n k (EA & EH & ET & EB & EP & DI & MF) N0 LV.
  assert (PC : d_pc d <= d_fe d)
    by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MF);
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MF); lia).
  split; [unfold A_zallocA.zgrantA, IGH.pin_namesA; cbn; rewrite EA; reflexivity|].
  split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact EP|].
  split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrantA_dinv; [exact DI| lia| exact LV]|].
  exact (AU_A18_lib.au18_mfA_trans 0 0 _ _ _ ltac:(lia) ltac:(lia) MF (AU_A18_lib.au18_mfA_zgrant d p (16 + n) PC)).
Qed.

Module AMI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.

(** an optional buffer of op_inf_header after its zalloc: none (p = 0), or a block b of pre whose payload p = b + 16 holds
    n zero bytes *)
Definition bufok18 (m : mem) (pre : list ablk3) (ok : bool) (n : Z) (b : ablk3) (p : Z) : Prop :=
  (ok = false -> p = 0)
  /\ (ok = true -> In b pre /\ p = ab3_addr b + 16 /\ ab3_size b = 16 + n /\ n <> 0 /\ 0 < p < 2^64
       /\ rw_cells psegs m p [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]).

(** the record from czalloc18's outcome (extra18 / name18 / comm18), the new block at the head of the grown list *)
Lemma bufok18_of : forall {rc : runConstT} RNG' (m' : mem) (d d' : DS) c c' (pre LA0 preg : list ablk3) (ok : bool) (n pa : Z)
    (hb : ablk3),
  0 <= n ->
  ((ok = false /\ d' = d /\ c' = c /\ preg ++ LA0 = pre ++ LA0 /\ pa = 0)
   \/ (ok = true /\ n <> 0 /\ exists p A, d' = A_zallocA.zgrantA d p (16 + n) /\ c' = set_arena c A (mv_live c + (16 + n))
         /\ preg ++ LA0 = (p, A, 16 + n) :: pre ++ LA0 /\ pa = A + 16
         /\ AB.ablock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
         /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' A (16 + n))) ->
  exists b, bufok18 m' preg ok n b pa /\ (ok = true -> preg = b :: pre) /\ (ok = false -> preg = pre).
Proof.
  intros rc RNG' m' d d' c c' pre LA0 preg ok n pa hb N0
    [(EF & _ & _ & EL & EP)|(ET & NZ & p & A & _ & _ & EL & EP & AR & _ & ZC & _)].
  - exists hb. apply app_inv_tail in EL. subst ok.
    split; [split; [intros _; exact EP| intros X; discriminate X]|]. split; [intros X; discriminate X| intros _; exact EL].
  - exists (p, A, 16 + n). change ((p, A, 16 + n) :: pre ++ LA0) with (((p, A, 16 + n) :: pre) ++ LA0) in EL.
    apply app_inv_tail in EL. subst ok preg pa.
    pose proof (AU_A18_inv.ptr16_rangeA A n AR N0) as (PR & _).
    split; [split; [intros X; discriminate X|]|].
    + intros _. split; [left; reflexivity|]. unfold ab3_addr, ab3_size. cbn [fst snd].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact NZ|]. split; [exact PR| exact ZC].
    + split; [intros _; reflexivity| intros X; discriminate X].
Qed.

Lemma bufok18_keep : forall m m' pre pre' ok n b p, bufok18 m pre ok n b p -> incl pre pre' ->
  (ok = true -> rw_cells psegs m p [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
                rw_cells psegs m' p [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]) ->
  bufok18 m' pre' ok n b p.
Proof.
  intros m m' pre pre' ok n b p (BF & BT) SUB K. split; [exact BF|]. intros ET.
  destruct (BT ET) as (IN & EP & ES & NZ & PR & RW). split; [apply SUB; exact IN|].
  split; [exact EP|]. split; [exact ES|]. split; [exact NZ|]. split; [exact PR| exact (K ET RW)].
Qed.

(** a block at the head of the heap's list is none of the blocks after it *)
Lemma au18_fresh_head : forall F (b : ablk3) (pre LA LBL : list ablk3) y,
  List.NoDup (A_minvA.LBa F (b :: pre ++ LA) LBL) -> In y pre -> b <> y.
Proof.
  intros F b pre LA LBL y ND IN E. subst y. unfold A_minvA.LBa in ND.
  apply List.NoDup_app_remove_r in ND. rewrite !map_app in ND. apply List.NoDup_app_remove_l in ND.
  apply List.NoDup_app_remove_r in ND. cbn [map] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. apply in_map. apply in_or_app. left. exact IN.
Qed.

(** my DU core's U_A18_m.v l.1124-1156 over the AU site's names (   ) *)
Lemma au18_some_ok : forall (b : bool) (x : list Z), (if b then Some x else None) <> None -> b = true.
Proof. intros [|] x H; [reflexivity| exfalso; apply H; reflexivity]. Qed.
Lemma au18_opt_len : forall (b : bool) n, 0 <= n ->
  (if b then Z.of_N (Z.to_N n) else 0)
  = match (if b then Some (repeatN (Z.to_N n) 0) else None) with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end.
Proof.
  intros [|] n Hn; cbv iota; [| reflexivity]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength.
  rewrite repeatN_repeat, Z_N_nat, repeat_length, Z2N.id, Z2Nat.id by exact Hn. reflexivity.
Qed.
Lemma au18_opt_zeros : forall (b : bool) n,
  Forall (fun v => v = 0) (match (if b then Some (repeatN n 0) else None) with Some l => l | None => [] end).
Proof. intros [|] n; cbv iota; [| constructor]. rewrite repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. exact Hx. Qed.
Lemma au18_fits : forall eo no co (be bn bc : bool) em nm cm, 0 <= em < 257 -> 0 <= nm < 129 -> 0 <= cm < 129 ->
  IGH.hdr_fitsA (IGH.igethdr_gA eo (if be then Z.of_N (Z.to_N em) else 0) no (if bn then Z.of_N (Z.to_N nm) else 0)
                   co (if bc then Z.of_N (Z.to_N cm) else 0)).
Proof.
  intros eo no co be bn bc em nm cm EM NM CM. unfold IGH.hdr_fitsA, IGH.igethdr_gA. cbn.
  destruct be, bn, bc; rewrite ?Z2N.id by lia; repeat split; lia.
Qed.
Lemma au18_opt_pos : forall (b : bool) n (x : list Z), (b = true -> n <> 0) -> 0 <= n ->
  (if b then Some x else None) <> None -> 0 < (if b then Z.of_N (Z.to_N n) else 0).
Proof.
  intros [|] n x NZ N0 X; [rewrite Z2N.id by lia; specialize (NZ eq_refl); lia| exfalso; apply X; reflexivity].
Qed.
(** the walk's maximum (dsl.c's [p ? max : 0]) is the model's (op_inf_header's [ok ? max : 0]) *)
Lemma au18_max_eq : forall m pre (ok : bool) n b p, bufok18 m pre ok n b p -> 0 <= n ->
  (if p =? 0 then 0 else n) = (if ok then Z.of_N (Z.to_N n) else 0).
Proof.
  intros m pre [|] n b p (BF & BT) N0.
  - destruct (BT eq_refl) as (_ & _ & _ & _ & PR & _). replace (p =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite Z2N.id by lia. reflexivity.
  - rewrite (BF eq_refl). reflexivity.
Qed.
Lemma au18_hbufA : forall (m : mem) (pre : list ablk3) (ok : bool) (n : Z) (b : ablk3) (p : Z),
  0 <= n < 2^16 -> bufok18 m pre ok n b p ->
  IGH.hbufA m pre (if ok then Some (repeatN (Z.to_N n) 0) else None) b p.
Proof.
  intros m pre ok n b p NR (BF & BT). unfold IGH.hbufA. destruct ok; cbv beta iota.
  - destruct (BT eq_refl) as (IN & EP & ES & _ & _ & RW).
    rewrite repeatN_repeat, Z_N_nat, repeat_length, map_repeat.
    split; [exact IN|]. split; [exact EP|]. split; [rewrite ES, Z2Nat.id by lia; lia|].
    split; [exact RW|]. split; [apply Forall_forall; intros x Hx; apply repeat_spec in Hx; lia| rewrite Z2Nat.id by lia; lia].
  - exact (BF eq_refl).
Qed.

Lemma au18_cap : forall (b : bool) n k, 0 <= n < k -> 0 <= (if b then Z.of_N (Z.to_N n) else 0) < k.
Proof. intros [|] n k H; [rewrite Z2N.id by lia; exact H| lia]. Qed.

Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module PM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.

(** the note's five register arguments (AU_A15_proof.args_reset_staticA's form) *)
Lemma args_header_staticA : forall wb e n c r (x17 : word),
  -2^31 <= wb < 2^31 -> 0 <= e < 2^32 -> 0 <= n < 2^32 -> 0 <= c < 2^32 -> -2^31 <= r < 2^31 ->
  NS.args_staticA ([wz wb; wz e; wz n; wz c; wz r; x17] ++ []) [PM.PA_i wb; PM.PA_u e; PM.PA_u n; PM.PA_u c; PM.PA_i r].
Proof.
  intros wb e n c r x17 WB E N C R. cbn [app NS.args_staticA NS.arg_staticA].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  split; [split; [lia| clear - WB; Z.div_mod_to_equations; lia]|].
  split; [split; [lia| rewrite (Z.mod_small e) by lia; apply Z.mod_small; lia]|].
  split; [split; [lia| rewrite (Z.mod_small n) by lia; apply Z.mod_small; lia]|].
  split; [split; [lia| rewrite (Z.mod_small c) by lia; apply Z.mod_small; lia]|].
  split; [split; [lia| clear - R; Z.div_mod_to_equations; lia]| exact I].
Qed.

Lemma au18_wb_range : forall n, -2^31 <= DslZlib.WB_OF n < 2^31.
Proof.
  intros n. unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound n (2^8) ltac:(lia)). lia.
Qed.

(** the invariant at another library relation (the closes swap librepH HA for librep) *)
Lemma minvc_swap18 : forall {rc : runConstT} (R1 R2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) hp AI glob_shzA F RNG
    (d : DS) s m c,
  (forall m d ps LA LBL, R1 m d ps LA LBL -> R2 m d ps LA LBL) ->
  MemInvAc R1 hp AI glob_shzA F RNG d s m c -> MemInvAc R2 hp AI glob_shzA F RNG d s m c.
Proof.
  intros rc R1 R2 hp AI glob_shzA F RNG d s m c K MC.
  destruct (proj1 (MemInvAc_iff R1 hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
  apply (proj2 (MemInvAc_iff R2 hp AI glob_shzA F RNG d s m c)). exists LA, LBL, errv.
  destruct MO as (V & REL & WF & CH & SCR & HP & LR & REST). do 6 (split; [assumption|]). split; [apply K; exact LR| exact REST].
Qed.
Lemma minvo_of_lrT : forall {rc : runConstT} (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) hp AI glob_shzA F RNG
    (d : DS) s m c LA LBL errv,
  MemInvAo AU_A18_inv.lrT hp AI glob_shzA F RNG d s m c LA LBL errv -> librep m d (pws c) LA LBL ->
  MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv.
Proof.
  intros rc librep hp AI glob_shzA F RNG d s m c LA LBL errv MO LR.
  destruct MO as (V & REL & WF & CH & SCR & HP & _ & REST). do 6 (split; [assumption|]). split; [exact LR| exact REST].
Qed.
(** the invariant at sd_t d t (the record zput): vm_wf is a record (Sp/A_fr_R5.vm_wf_sd_tA's proof), the rest reads d's
    other fields *)
Lemma minvo_sd_t18 : forall {rc : runConstT} (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) hp AI glob_shzA F RNG
    (d : DS) t s m c LA LBL errv,
  MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> librep m (sd_t d t) (pws c) LA LBL ->
  DslZlib.zt_in_ok t = DslZlib.zt_in_ok (d_t d) -> DslZlib.zt_out_ok t = DslZlib.zt_out_ok (d_t d) ->
  DslZlib.zt_dict_ok t = DslZlib.zt_dict_ok (d_t d) -> DslZlib.zt_win_ok t = DslZlib.zt_win_ok (d_t d) ->
  MemInvAo librep hp AI glob_shzA F RNG (sd_t d t) s m c LA LBL errv.
Proof.
  intros rc librep hp AI glob_shzA F RNG d t s m c LA LBL errv MO LR E1 E2 E3 E4.
  destruct MO as (V & REL & WF & CH & (T1 & T2 & T3 & T4 & SCR) & HP & _ & REST).
  split; [exact V|]. split; [exact REL|]. split; [destruct WF; constructor; assumption|].
  split; [exact CH|]. split; [unfold scratch_okA; cbn [d_t sd_t]; rewrite E1, E2, E3, E4; split; [exact T1|]; split; [exact T2|]; split; [exact T3|];
                              split; [exact T4| exact SCR]|].
  split; [exact HP|]. split; [exact LR| exact REST].
Qed.
Lemma au18_vnote_t : forall f l (d : DS), d_t (NS.vnote_dA f l d) = d_t d.
Proof.
  intros f l d. unfold NS.vnote_dA. cbv zeta.
  destruct (d_terse d); [reflexivity|]. destruct (_ <? _); reflexivity.
Qed.
(** my DU core's dinv_sd_tU / mf_t0U (U_A18_m.v l.1168-1172) *)
Lemma au18_dinv_sd_t : forall (d : DS) t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (sd_t d t).
Proof. intros d t [W L A H00 HB HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
Lemma au18_mfA_sd_t : forall (d : DS) t, d_pc d <= d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 0 d (sd_t d t).
Proof. intros d t Hpc. destruct d; cbn in *; constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(** the site's model steps are a zero-note frame (my DU core's mf_igethdrU) *)
Lemma au18_mfA_igethdr : forall (d : DS) g slot z ist hn, d_pc d <= d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 0 d (IGH.igethdr_dA d g slot z ist hn).
Proof.
  intros d g slot z ist hn Hpc. unfold IGH.igethdr_dA. destruct (IGH.igethdr_resA d g ist) as [[i r] h0].
  destruct d; cbn in *; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Section Buf18.
  Context {rc : runConstT}.
  Variable AI : AMI.AMallocIface.

  (** the model's table steps of op_inf_header, each pure (my DU core's implMD_hd_newIH / ib_putIH / hd_putIH over
      A_hsiteA.implMDA_run_bind) *)
  Lemma au18_hd_newA : forall {B} RNG (h : GzHeader.gz_header) (k : Z -> MD PStateA aptrA zt zobj B) (d : DS) s Q ms,
    ImplA.implMDA RNG (k (fst (zt_new_head (d_t d) h)) (sd_t d (snd (zt_new_head (d_t d) h)))) s Q ms ->
    ImplA.implMDA RNG (bindD (ZArmsGen.hd_new h) k d) s Q ms.
  Proof.
    intros B RNG h k d s Q ms H.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 => (fst (zt_new_head (d_t d0) h), sd_t d0 (snd (zt_new_head (d_t d0) h)))));
      [intros s0; reflexivity| exact H].
  Qed.
  Lemma au18_ib_putA : forall {B} RNG (id : Z) (b : ibufs) (k : unit -> MD PStateA aptrA zt zobj B) (d : DS) s Q ms,
    ImplA.implMDA RNG (k tt (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b)))) s Q ms ->
    ImplA.implMDA RNG (bindD (ZArmsGen.ib_put id b) k d) s Q ms.
  Proof.
    intros B RNG id b k d s Q ms H.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 => (tt, sd_t d0 (zt_set_ibufs (d_t d0) (ib_update (zt_ibufs (d_t d0)) id b)))));
      [intros s0; reflexivity| exact H].
  Qed.
  Lemma au18_hd_putA : forall {B} RNG (id : Z) (h : GzHeader.gz_header) (k : unit -> MD PStateA aptrA zt zobj B) (d : DS) s Q ms,
    ImplA.implMDA RNG (k tt (sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h)))) s Q ms ->
    ImplA.implMDA RNG (bindD (ZArmsGen.hd_put id h) k d) s Q ms.
  Proof.
    intros B RNG id h k d s Q ms H.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 => (tt, sd_t d0 (zt_set_heads (d_t d0) (hd_update (zt_heads (d_t d0)) id h)))));
      [intros s0; reflexivity| exact H].
  Qed.

  (** the library arena's blocks miss the ihdr record (ZtLawsA.ihdr_apartA): heap blocks lie above the image *)
  Lemma au18_ihdr_apart : forall F RNG st (LA LBL : list ablk3) (m : mem),
    AMI.AHEAP AI (ac_L F) RNG st (A_minvA.LBa F LA LBL) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtLawsA.ihdr_apartA LA.
  Proof.
    intros F RNG st LA LBL m HP a (b & Hb & Hr) HI. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA in HI.
    assert (HbL : In b (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply A_minvA.In_lib_arenaA; exact Hb).
    pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m b HP HbL) as (BK & _ & _).
    unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK. lia.
  Qed.

  (** edition 2 (site statement revision 2, CLOSE_OK's block premise): every block of the arena and of the library's list
      lies above the image (AMalloc_iface.AI_block_bounds) *)
  Lemma au18_blk_above : forall F RNG st (LA LBL : list ablk3) (m : mem),
    AMI.AHEAP AI (ac_L F) RNG st (A_minvA.LBa F LA LBL) m ->
    forall blk, In blk (LA ++ LBL) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= ab3_addr blk.
  Proof.
    intros F RNG st LA LBL m HP blk Hb.
    assert (HbL : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; exact Hb).
    pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP (A_minvA.In_LBa_l _ _ _ _ HbL)) as (BB & _ & _).
    destruct blk as [[p A] k]. unfold to_ablock, AB.AIMG_HI in BB. cbn in BB. unfold ab3_addr. cbn. exact BB.
  Qed.

  (** a run inside a block b of the heap's LA survives a write into another block hb of LA *)
  Lemma au18_blk_transport : forall F RNG st (LA LBL : list ablk3) (m m' : mem) b hb q n p cs,
    AMI.AHEAP AI (ac_L F) RNG st (A_minvA.LBa F LA LBL) m -> In b LA -> In hb LA -> b <> hb ->
    ab3_addr hb <= q -> q + n <= ab3_addr hb + ab3_size hb ->
    ab3_addr b <= p -> p + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b ->
    munch [(q, q + n)] m m' -> wmono psegs m m' -> rw_cells psegs m p cs -> rw_cells psegs m' p cs.
  Proof.
    intros F RNG st LA LBL m m' b hb q n p cs HP Hb Hhb NE Q1 Q2 P1 P2 MU WM RW.
    assert (NE' : to_ablock b <> to_ablock hb).
    { intros E. apply NE. destruct b as [[p1 A1] k1], hb as [[p2 A2] k2]. unfold to_ablock in E. cbn in E.
      injection E; intros; subst; reflexivity. }
    assert (IL : forall x, In x LA -> In x (ac_lb F ++ LA ++ LBL))
      by (intros x Hx; apply in_or_app; right; apply in_or_app; left; exact Hx).
    pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (A_minvA.In_LBa_l _ _ _ _ (IL _ Hb))
                  (A_minvA.In_LBa_l _ _ _ _ (IL _ Hhb)) NE') as DJ.
    destruct b as [[p1 A1] k1], hb as [[p2 A2] k2].
    cbn [to_ablock fst snd AB.ab_addr AB.ab_size] in DJ. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
    eapply Frame.rw_cells_transport; [exact RW| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
  Qed.
End Buf18.

Section ArmAU18P.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable librepH : (Z -> option Z) -> mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  Hypothesis Z18 : zstepD 18%N = ZArmsGen.op_inf_header (amallocD RESV) afreeD psa_so set_so_psa.
  (** the librep laws (A_minvA's LR_FRAME / LR_VM texts; AU_A15_proof's LR_FRAMEc / LR_VM) *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** zalloc_siteA_r2's laws beyond LAWS (AU_A14_proof's InfNewCoreA forms) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  (** the callee sites *)
  Hypothesis WISITE : WI3.want_inf_siteA_r2_stmt3 RESV librep hp AI glob_shzA.
  Hypothesis IGHSITE : IGH.igethdr_siteA_r2_stmt librep librepH hp AI glob_shzA.
  Hypothesis NSITE_H : forall HA, NS.note_siteA_r2_stmt (librepH HA) hp AI glob_shzA.
  (** LibRepA's ll_staticsA (the ihdr record's 48 bytes of cells) and the site file's two closes *)
  Hypothesis LR_IHDR : forall m d ps LA LBL, librep m d ps LA LBL ->
    exists cs, cells_size cs = 48%nat /\ rw_cells psegs m AddrAU.d_ihdr cs.
  Hypothesis CLOSE_ERR : IGH.igethdr_close_errA librep librepH.
  Hypothesis CLOSE_OK : IGH.igethdr_close_okA librep librepH.

  (** one dsl_u8 call of the arm (the placed Sites.dsl_u8_specA_r2_proof through walkG.au18G_u8): MemInvAo at the same
      lists after it (AU_A18_inv.u8_closeAo), the pre-grant relation at LA0 carried (librep_munchA, apart_stackV) *)
  Lemma u8step18 : forall F RNG (d b : DS) s (m : mem) c (LAg LA0 LBL : list ablk3) errv (R : Z)
      (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_okA F -> fpA F RNG ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c LAg LBL errv -> incl LA0 LAg -> librep m b (pws c) LA0 LBL ->
    arena_blocks_ofA b LA0 -> 0 < Z.of_nat (length (d_prog d)) ->
    0 <= R < 2^64 -> R mod 2 = 0 ->
    (forall (m' : mem) (y1 y11 y12 y13 y14 y15 : word),
       MemInvAo librep hp AI glob_shzA F RNG (snd (A_hsiteS.u8DA d)) s m' (set_pc c (U_u8.u8_pc c)) LAg LBL errv ->
       librep m' b (pws c) LA0 LBL -> presFA AI F (winVA F) m m' -> 0 <= fst (A_hsiteS.u8DA d) < 256 ->
       (forall bk A0 cs, In bk LAg -> ab3_addr bk <= A0 -> A0 + Z.of_nat (cells_size cs) <= ab3_addr bk + ab3_size bk ->
          rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR y1 (wz (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (wz (fst (A_hsiteS.u8DA d))) y11 y12 y13 y14 y15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (wz R) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR (wz R) (wz (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_u8) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d b s m c LAg LA0 LBL errv R Q FR fc x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x24 x25 x26 x27 x28 x29 x30 x31 AOK FP MO SUB LRb ABO PLP RR R2 K.
    pose proof (actx_okA_site F AOK) as AS.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)); exists LAg, LBL, errv; exact MO).
    pose proof (TK.entry_sitesA librep hp AI glob_shzA F RNG d s m c AOK FP MC PLP) as ES. cbv zeta in ES.
    destruct ES as (V2 & PB2 & MI2 & PRE2 & FOK2 & ST2 & LS2 & AT2 & VL2 & PL2 & PL2' & SHB2 & SZV2 & SZP2 & RV2 & RP2 & VIM2
                    & FS2 & FI2 & FV2 & FVS2 & FP2 & FPS2).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    eapply (AU_A18_walkG.au18G_u8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof
              _ RNG R (ac_sp F) (V_A F) (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [ exact RR | exact R2 | exact V2 | exact PB2 | exact MI2 | exact PRE2 | exact ST2 | lia | exact AT2 | right; lia | exact PL2
      | exact PL2' | exact SHB2 | exact SZV2 | exact SZP2 | exact RV2 | exact RP2 | exact VIM2 | exact FS2 | exact FI2 | exact FV2
      | exact FVS2 | exact FP2 | exact FPS2 | ].
    intros m' y1 y11 y12 y13 y14 y15 V3 PB3 MI3 ST3 SHB3 SZV3 SZP3 MU3 WM3.
    pose proof (AU_A18_inv.u8_closeAo librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG d s m m' c LAg LBL errv
                  MO AOK V3 MI3 ST3 MU3 WM3) as (UB & MO' & PR').
    pose proof (U_u8.u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    rewrite <- UB.
    apply (K m' y1 y11 y12 y13 y14 y15 MO'); [| exact PR'| exact BR|].
    2: { intros bk A0 cs Hb B1 B2 RC. eapply Frame.rw_cells_transport; [exact RC| exact MU3| exact WM3|].
         destruct (AU_A18_inv.blk_far_stackV AI F RNG (psa_m s) LAg LBL m bk AS HP Hb) as (X1 & X2 & X3).
         cbn [disjoint_from]. unfold A_V_SIZE in X2. split; [lia| split; [lia| exact I]]. }
    apply (AU_A18_inv.librep_munchA librep LR_FRAMEc LA0 LBL m m' _ b (pws c) MU3 WM3); [| exact LRb| exact ABO].
    apply (AU_A18_inv.apart_stackV AI F RNG (psa_m s) LA0 LAg LBL m _ AS HP SUB).
    constructor; [right; cbn [fst snd]; unfold A_V_SIZE; lia|].
    constructor; [left; cbn [fst snd]; lia| constructor].
  Qed.

  (** one dsl_zalloc call of the arm at sp = ac_sp F (the placed Sites.zalloc_siteA_r2_proof), its outcome at the arm's
      lists: MemInvAo rebuilt (AU_A18_inv.zfalse_minvo18 / zgrant_minvo18), the pre-grant relation at LA0 carried
      (librep_keep_subA), the frame chain from m0 (fr18_callee), the payloads of the earlier grants kept *)
  Lemma czalloc18 : forall F RNG (d b : DS) s (m0 m : mem) c (pre LA0 LBL : list ablk3) errv (n : Z) Qk
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c (pre ++ LA0) LBL errv -> librep m b (pws c) LA0 LBL -> arena_blocks_ofA b LA0 ->
    AU_A18_frame.fr18A AI F m0 m -> 0 < n <= 65536 ->
    (forall (ok : bool) (d' : DS) s' RNG' (m' : mem) c' (LAg' : list ablk3) (pa : Z)
            (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
       MemInvAo librep hp AI glob_shzA F RNG' d' s' m' c' LAg' LBL errv -> librep m' b (pws c') LA0 LBL ->
       AU_A18_frame.fr18A AI F m0 m' -> presFA AI F (winVA F) m m' ->
       (forall bk A0 cs, In bk (pre ++ LA0) -> ab3_addr bk <= A0 -> A0 + Z.of_nat (cells_size cs) <= ab3_addr bk + ab3_size bk ->
          rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs) ->
       ((ok = false /\ d' = d /\ c' = c /\ LAg' = pre ++ LA0 /\ pa = 0)
        \/ (ok = true /\ exists p A, d' = A_zallocA.zgrantA d p (16 + n) /\ c' = set_arena c A (mv_live c + (16 + n))
              /\ LAg' = (p, A, 16 + n) :: pre ++ LA0 /\ pa = A + 16
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + n)
              /\ d_live d + (16 + n) <= 4194304
              /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' A (16 + n))) ->
       Qk (ok, d') s' RNG'
         (MS (mkR x1 (wz (ac_sp F)) x3 (wz RATP_A) t0 t1 t2 x8 x9 (wz pa) a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m'
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    ImplA.implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N n) d) s Qk
      (MS (mkR x1 (wz (ac_sp F)) x3 (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz n) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_zalloc) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d b s m0 m c pre LA0 LBL errv n Qk FR fc x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x24 x25 x26 x27 x28 x29 x30 x31 AOK S1SP SLT47 FP RV MO LRb ABO FR0 NR K.
    pose proof (actx_okA_site F AOK) as AS.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (LBa F (pre ++ LA0) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AS as (_ & H & _); exact H).
    assert (SUB : incl LA0 (pre ++ LA0)) by (intros x Hx; apply in_or_app; right; exact Hx).
    eapply ImplAKit.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zalloc_siteA_r2_proof.zalloc_siteA_r2_proof RESV librep hp AI glob_shzA
                MSETF LR_FRAMEc LR_ARENA (LW.al_gs_frame _ _ LAWS) (LW.al_aci_dslc _ _ LAWS) (LW.al_aci_errno _ _ LAWS)
                ACI_GOTSTD ACI_STDC (LW.al_aci_auxv _ _ LAWS) (LW.al_aci_file _ _ LAWS) (LW.al_aci_buf _ _ LAWS)
                F RNG d s m c (pre ++ LA0) LBL errv (ac_sp F) n FR fc).
      - exact AS.
      - exact FP.
      - exact MO.
      - exact RV.
      - exact STK.
      - unfold A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK. lia.
      - lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - unfold StackA.stk_shz0 in *.
        eapply (ShadowKitA.shz0_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SZ0];
          unfold A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *; lia.
      - lia. }
    cbv beta. intros [ok d'] s' RNG' ms' [FPLE PO].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zalloc_siteA_r2.zallocA_siteA_post in PO. cbv beta iota in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & COM & VH' & RES).
    pose proof COM as (MI' & ST' & ERR' & AUX' & SOE & AEF' & SO' & PAY' & CFG' & SPC' & RT' & SZS' & SWS' & SZV' & GS' & KEEP'
                       & PR & ZP).
    pose proof (AU_A18_frame.fr18_callee AI F m0 m m' AOK S1SP SLT47 FR0 PR) as FR'.
    assert (KBLK : forall bk A0 cs, In bk (pre ++ LA0) -> ab3_addr bk <= A0 -> A0 + Z.of_nat (cells_size cs) <= ab3_addr bk + ab3_size bk ->
                   rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs).
    { intros bk A0 cs Hb B1 B2 RC. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
      intros x Hx. apply (A_sitesA.zkeep_blk AI F RNG s (pre ++ LA0) LBL (ac_sp F) m m' AS HP ZP bk x);
        [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]. }
    destruct ok.
    - destruct RES as (p & A & -> & -> & ABR & LIVE & V' & REL' & WF' & CH' & SCR' & HP' & LR' & HZ & RA & RS).
      pose proof (AU_A18_inv.zgrant_minvo18 librep hp AI glob_shzA LAWS LR_ARENA F RNG RNG' d s s' m m' c (pre ++ LA0) LBL errv
                    (ac_sp F) n p A MO AS FPLE COM VH' V' REL' WF' CH' SCR' HP' LR') as MO'.
      apply (K true (A_zallocA.zgrantA d p (16 + n)) s' RNG' m' (set_arena c A (mv_live c + (16 + n))) ((p, A, 16 + n) :: pre ++ LA0)
               (A + 16) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FPLE MO'); [| exact FR'| exact PR| exact KBLK|].
      + eapply (AU_A18_inv.librep_keep_subA librep AI glob_shzA LR_FRAMEc LAWS F RNG s LA0 (pre ++ LA0) LBL (ac_sp F) m m'
                  RNG' (psa_m s') _ b (pws c) AS HP SUB ltac:(lia) ZP HP' (AU_A18_inv.LBa_incl_cons F _ _ _) LRb ABO).
      + right. split; [reflexivity|]. exists p, A. repeat (split; [first [reflexivity| assumption]|]). exact RA.
    - destruct RES as (-> & -> & V' & CH' & SCR' & HP' & LR').
      pose proof (AU_A18_inv.zfalse_minvo18 librep hp AI glob_shzA LAWS F RNG RNG' d s s' m m' c (pre ++ LA0) LBL errv
                    (ac_sp F) MO AS FPLE COM VH' V' CH' SCR' HP' LR') as MO'.
      apply (K false d s' RNG' m' c (pre ++ LA0) 0 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FPLE MO'); [| exact FR'| exact PR| exact KBLK|].
      + eapply (AU_A18_inv.librep_keep_subA librep AI glob_shzA LR_FRAMEc LAWS F RNG s LA0 (pre ++ LA0) LBL (ac_sp F) m m'
                  RNG' (psa_m s') _ b (pws c) AS HP SUB ltac:(lia) ZP HP' (incl_refl _) LRb ABO).
      + left. repeat split.
  Qed.

  (** the name buffer (+0x2cc8 .. the comment block's entry +0x2d0c): name_max := (b2 + 256 b3) mod 129, the model's
      `nok <- (if nm =? 0 then ret false else dsl_zalloc nm)`, walk au18F_s10 / au18F_s11, the call by czalloc18 *)
  Lemma name18 : forall F RNG (d b : DS) s (m0 m : mem) c (pre LA0 LBL : list ablk3) errv (b2 b3 : Z)
      (REST2 : bool -> DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA (Z * DS)) Q
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c (pre ++ LA0) LBL errv -> librep m b (pws c) LA0 LBL -> arena_blocks_ofA b LA0 ->
    AU_A18_frame.fr18A AI F m0 m -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
    (forall (nok : bool) (nm : Z) (d' : DS) s' RNG' (m' : mem) c' (LAg' : list ablk3) (pn : Z)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       nm = (b2 + 256 * b3) mod 129 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
       MemInvAo librep hp AI glob_shzA F RNG' d' s' m' c' LAg' LBL errv -> librep m' b (pws c') LA0 LBL ->
       AU_A18_frame.fr18A AI F m0 m' -> presFA AI F (winVA F) m m' ->
       (forall bk A0 cs, In bk (pre ++ LA0) -> ab3_addr bk <= A0 -> A0 + Z.of_nat (cells_size cs) <= ab3_addr bk + ab3_size bk ->
          rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs) ->
       ((nok = false /\ d' = d /\ c' = c /\ LAg' = pre ++ LA0 /\ pn = 0)
        \/ (nok = true /\ nm <> 0 /\ exists p A, d' = A_zallocA.zgrantA d p (16 + nm) /\ c' = set_arena c A (mv_live c + (16 + nm))
              /\ LAg' = (p, A, 16 + nm) :: pre ++ LA0 /\ pn = A + 16
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + nm)
              /\ d_live d + (16 + nm) <= 4194304
              /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat nm) (repeat (Z_to_bv 8 0) (Z.to_nat nm))]
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' A (16 + nm))) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG' (fun ms' => ImplA.implMDA RNG' (REST2 nok d') s' Q ms')
         (MS (mkR y1 (wz (ac_sp F)) x3 (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                  x18 x19 (wz W.AU18_C129V) (wz nm) (wz pn) x23 x24 x25 (wz (V_A F)) x27 y28 y29 y30 y31)
             FR (wz W.P_AU18_COMM) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
      (fun ms' => ImplA.implMDA RNG
         (bindD (if (Z.to_N (b2 + 256 * b3) mod 129 =? 0)%N then ret false
                 else DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N (b2 + 256 * b3) mod 129)) REST2 d) s Q ms')
      (MS (mkR x1 (wz (ac_sp F)) x3 (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 (wz b3) (wz b2) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz W.P_AU18_NAME) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d b s m0 m c pre LA0 LBL errv b2 b3 REST2 Q FR fc x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
           x23 x24 x25 x27 x28 x29 x30 x31 AOK S1SP SLT47 FP RV MO LRb ABO FR0 B2 B3 K.
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof FP as (_ & _ & FIMG & _).
    assert (NMZ : Z.of_N (Z.to_N (b2 + 256 * b3) mod 129) = (b2 + 256 * b3) mod 129)
      by (apply (AU_A18_lib.au18_bounded_Z (b2 + 256 * b3) 129); lia).
    eapply (W.au18F_s10 _ RNG (V_A F) b2 b3 m FR fc); [exact MI| exact B2| exact B3| exact FIMG| intros y10 y11 y12 NZ0| intros y12 NNZ].
    - (* name_max = 0: no buffer, s6 := 0 *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. apply A_hsiteA.implMDA_bindD_cps.
      replace (Z.to_N (b2 + 256 * b3) mod 129 =? 0)%N with true by (symmetry; apply N.eqb_eq; apply N2Z.inj; rewrite NMZ; exact NZ0).
      apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      apply (K false 0 d s RNG m c (pre ++ LA0) 0 x1 x5 x6 x7 y10 y11 y12 x13 x14 x15 x16 x17 x28 x29 x30 x31 (eq_sym NZ0)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl RNG) MO LRb FR0 (ASpPres.presFA_refl AI F (winVA F) m)).
      + intros bk A0 cs _ _ _ RC. exact RC.
      + left. repeat split.
    - (* name_max <> 0: dsl_zalloc(V, name_max) *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. apply A_hsiteA.implMDA_bindD_cps.
      replace (Z.to_N (b2 + 256 * b3) mod 129 =? 0)%N with false
        by (symmetry; apply N.eqb_neq; intros X; apply NNZ; rewrite <- NMZ, X; reflexivity).
      replace (Z.to_N (b2 + 256 * b3) mod 129)%N with (Z.to_N ((b2 + 256 * b3) mod 129))
        by (apply N2Z.inj; rewrite NMZ, Z2N.id; [reflexivity| pose proof (Z.mod_pos_bound (b2 + 256 * b3) 129); lia]).
      eapply (czalloc18 F RNG d b s m0 m c pre LA0 LBL errv ((b2 + 256 * b3) mod 129) _ FR fc);
        [exact AOK| exact S1SP| exact SLT47| exact FP| exact RV| exact MO| exact LRb| exact ABO| exact FR0
        | pose proof (Z.mod_pos_bound (b2 + 256 * b3) 129); lia| ].
      intros nok d' s' RNG' m' c' LAg' pa t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FPLE MO' LRb' FR' PR KB OUT.
      cbv beta. cbn [fst snd].
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W.P_AU18_RET_ZN) by (unfold W.P_AU18_RET_ZN; cbn; lia).
      apply A_zallocA.implMDA_prefix.
      eapply (W.au18F_s11 _ RNG' m' FR fc).
      apply (K nok ((b2 + 256 * b3) mod 129) d' s' RNG' m' c' LAg' pa (wz W.P_AU18_RET_ZN) t0 t1 t2 (wz pa) a1 a2 a3 a4 a5 a6 a7
               t3 t4 t5 t6 eq_refl FPLE MO' LRb' FR' PR KB).
      destruct OUT as [OUT|(E & OUT)]; [left; exact OUT| right; split; [exact E| split; [exact NNZ| exact OUT]]].
  Qed.

  (** the comment buffer (+0x2d0c .. the fill +0x2d48): comm_max := (b4 + 256 b5) mod 129, the model's
      `cok <- (if cm =? 0 then ret false else dsl_zalloc cm)`, walk au18F_s12 / au18F_s13, the call by czalloc18 *)
  Lemma comm18 : forall F RNG (d b : DS) s (m0 m : mem) c (pre LA0 LBL : list ablk3) errv (b4 b5 : Z)
      (REST3 : bool -> DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA (Z * DS)) Q
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c (pre ++ LA0) LBL errv -> librep m b (pws c) LA0 LBL -> arena_blocks_ofA b LA0 ->
    AU_A18_frame.fr18A AI F m0 m -> 0 <= b4 < 256 -> 0 <= b5 < 256 ->
    (forall (cok : bool) (cm : Z) (d' : DS) s' RNG' (m' : mem) c' (LAg' : list ablk3) (pc : Z)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       cm = (b4 + 256 * b5) mod 129 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
       MemInvAo librep hp AI glob_shzA F RNG' d' s' m' c' LAg' LBL errv -> librep m' b (pws c') LA0 LBL ->
       AU_A18_frame.fr18A AI F m0 m' -> presFA AI F (winVA F) m m' ->
       (forall bk A0 cs, In bk (pre ++ LA0) -> ab3_addr bk <= A0 -> A0 + Z.of_nat (cells_size cs) <= ab3_addr bk + ab3_size bk ->
          rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs) ->
       ((cok = false /\ d' = d /\ c' = c /\ LAg' = pre ++ LA0 /\ pc = 0)
        \/ (cok = true /\ cm <> 0 /\ exists p A, d' = A_zallocA.zgrantA d p (16 + cm) /\ c' = set_arena c A (mv_live c + (16 + cm))
              /\ LAg' = (p, A, 16 + cm) :: pre ++ LA0 /\ pc = A + 16
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + cm)
              /\ d_live d + (16 + cm) <= 4194304
              /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat cm) (repeat (Z_to_bv 8 0) (Z.to_nat cm))]
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' A (16 + cm))) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG' (fun ms' => ImplA.implMDA RNG' (REST3 cok d') s' Q ms')
         (MS (mkR y1 (wz (ac_sp F)) x3 (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                  x18 (wz cm) (wz W.AU18_C129V) x21 x22 x23 x24 (wz pc) (wz (V_A F)) x27 y28 y29 y30 y31)
             FR (wz W.P_AU18_FILL) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
      (fun ms' => ImplA.implMDA RNG
         (bindD (if (Z.to_N (b4 + 256 * b5) mod 129 =? 0)%N then ret false
                 else DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N (b4 + 256 * b5) mod 129)) REST3 d) s Q ms')
      (MS (mkR x1 (wz (ac_sp F)) x3 (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 (wz b4) (wz W.AU18_C129V) x21 x22 x23 x24 (wz b5) (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz W.P_AU18_COMM) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d b s m0 m c pre LA0 LBL errv b4 b5 REST3 Q FR fc x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22
           x23 x24 x27 x28 x29 x30 x31 AOK S1SP SLT47 FP RV MO LRb ABO FR0 B4 B5 K.
    assert (CMZ : Z.of_N (Z.to_N (b4 + 256 * b5) mod 129) = (b4 + 256 * b5) mod 129)
      by (apply (AU_A18_lib.au18_bounded_Z (b4 + 256 * b5) 129); lia).
    eapply (W.au18F_s12 _ RNG (V_A F) b4 b5 m FR fc); [exact B4| exact B5| intros y10 y11 y12 NZ0| intros y12 y25 NNZ].
    - (* comm_max = 0: no buffer, s9 := 0 *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. apply A_hsiteA.implMDA_bindD_cps.
      replace (Z.to_N (b4 + 256 * b5) mod 129 =? 0)%N with true by (symmetry; apply N.eqb_eq; apply N2Z.inj; rewrite CMZ; exact NZ0).
      apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      apply (K false 0 d s RNG m c (pre ++ LA0) 0 x1 x5 x6 x7 y10 y11 y12 x13 x14 x15 x16 x17 x28 x29 x30 x31 (eq_sym NZ0)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl RNG) MO LRb FR0 (ASpPres.presFA_refl AI F (winVA F) m)).
      + intros bk A0 cs _ _ _ RC. exact RC.
      + left. repeat split.
    - (* comm_max <> 0: dsl_zalloc(V, comm_max) *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. apply A_hsiteA.implMDA_bindD_cps.
      replace (Z.to_N (b4 + 256 * b5) mod 129 =? 0)%N with false
        by (symmetry; apply N.eqb_neq; intros X; apply NNZ; rewrite <- CMZ, X; reflexivity).
      replace (Z.to_N (b4 + 256 * b5) mod 129)%N with (Z.to_N ((b4 + 256 * b5) mod 129))
        by (apply N2Z.inj; rewrite CMZ, Z2N.id; [reflexivity| pose proof (Z.mod_pos_bound (b4 + 256 * b5) 129); lia]).
      eapply (czalloc18 F RNG d b s m0 m c pre LA0 LBL errv ((b4 + 256 * b5) mod 129) _ FR fc);
        [exact AOK| exact S1SP| exact SLT47| exact FP| exact RV| exact MO| exact LRb| exact ABO| exact FR0
        | pose proof (Z.mod_pos_bound (b4 + 256 * b5) 129); lia| ].
      intros cok d' s' RNG' m' c' LAg' pa t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FPLE MO' LRb' FR' PR KB OUT.
      cbv beta. cbn [fst snd].
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W.P_AU18_RET_ZC) by (unfold W.P_AU18_RET_ZC; cbn; lia).
      apply A_zallocA.implMDA_prefix.
      eapply (W.au18F_s13 _ RNG' m' FR fc).
      apply (K cok ((b4 + 256 * b5) mod 129) d' s' RNG' m' c' LAg' pa (wz W.P_AU18_RET_ZC) t0 t1 t2 (wz pa) a1 a2 a3 a4 a5 a6 a7
               t3 t4 t5 t6 eq_refl FPLE MO' LRb' FR' PR KB).
      destruct OUT as [OUT|(E & OUT)]; [left; exact OUT| right; split; [exact E| split; [exact NNZ| exact OUT]]].
  Qed.

  (** the arm's 8-byte store at a scratch word w of its frame (walk pieces): MemInvAo (A_hnslotA.minvo_hnA), the pre-grant
      relation (librep_munchA), the frame chain (fr18_store), the other words' cells and the grants' payloads carried *)
  Lemma store18 : forall F RNG (d b : DS) s (m0 m m' : mem) c (pre LA0 LBL : list ablk3) errv (w : Z),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (w = ac_s1 F + 168 \/ w = ac_s1 F + AF.A_SCR2 \/ w = ac_s1 F + AF.A_SCR3 \/ w = ac_s1 F + AF.A_SCR4) ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c (pre ++ LA0) LBL errv -> librep m b (pws c) LA0 LBL -> arena_blocks_ofA b LA0 ->
    AU_A18_frame.fr18A AI F m0 m ->
    munch [(w, w + 8)] m m' -> wmono psegs m m' -> Mem.mem_inv psegs m' ->
    MemInvAo librep hp AI glob_shzA F RNG d s m' c (pre ++ LA0) LBL errv /\ librep m' b (pws c) LA0 LBL
    /\ AU_A18_frame.fr18A AI F m0 m'
    /\ (forall A0 cs, (A0 + Z.of_nat (cells_size cs) <= w \/ w + 8 <= A0) -> rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs)
    /\ (forall bk A0 cs, In bk (pre ++ LA0) -> ab3_addr bk <= A0 -> A0 + Z.of_nat (cells_size cs) <= ab3_addr bk + ab3_size bk ->
          rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs).
  Proof.
    intros F RNG d b s m0 m m' c pre LA0 LBL errv w AOK S1SP SLT47 HW MO LRb ABO FR0 MU WM MI'.
    pose proof (actx_okA_site F AOK) as AS.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _). fold (LBa F (pre ++ LA0) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof (@ATOP_lo rc) as AL.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AS as (_ & H & _); exact H).
    assert (WR : ac_lo F + 4096 <= w /\ w + 8 <= ac_ab F /\ ac_sp F <= w /\ w + 8 <= 2^47)
      by (unfold AF.A_SCR2, AF.A_SCR3, AF.A_SCR4 in HW; lia).
    assert (SUB : incl LA0 (pre ++ LA0)) by (intros x Hx; apply in_or_app; right; exact Hx).
    assert (TR : forall A0 cs, (A0 + Z.of_nat (cells_size cs) <= w \/ w + 8 <= A0) -> rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs).
    { intros A0 cs D RC. eapply Frame.rw_cells_transport; [exact RC| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I]. }
    split; [exact (HN.minvo_hnA librep hp AI glob_shzA LR_FRAMEc (LW.al_gs_frame _ _ LAWS) F RNG d s m m' c (pre ++ LA0) LBL errv w
                     AS MO MU WM MI' ltac:(lia) ltac:(lia))|].
    split.
    { apply (AU_A18_inv.librep_munchA librep LR_FRAMEc LA0 LBL m m' _ b (pws c) MU WM); [| exact LRb| exact ABO].
      apply (AU_A18_inv.apart_stackV AI F RNG (psa_m s) LA0 (pre ++ LA0) LBL m [(w, w + 8)] AS HP SUB).
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    split.
    { eapply (AU_A18_frame.fr18_store AI F m0 m m' w AOK S1SP SLT47 HW FR0); [| exact MU| exact WM].
      exact (HN.presFA_hnA AI F RNG s (pre ++ LA0) LBL m m m' w AS HP MU WM ltac:(lia) ltac:(lia)). }
    split; [exact TR|].
    intros bk A0 cs Hb B1 B2 RC. apply TR; [| exact RC].
    assert (HbL : In bk (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
    pose proof (A_minvA.blkA_range AI _ _ _ F (pre ++ LA0) LBL m bk HP HbL) as (_ & _ & BT). left. lia.
  Qed.

  (** the extra buffer (+0x1c18 .. the name block's entry +0x2cc8): the model's
      `eok <- (if em =? 0 then ret false else dsl_zalloc em)`, walk au18F_s8 / au18F_s9 / au18F_s9z (slot 232 := the buffer
      or 0), the call by czalloc18, the store by store18 *)
  Lemma extra18 : forall F RNG (d b : DS) s (m0 m : mem) c (pre LA0 LBL : list ablk3) errv (b0 b1 : Z) (w1 w2 w3 w4 : word)
      (REST1 : bool -> DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA (Z * DS)) Q
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_s1 F) 536 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c (pre ++ LA0) LBL errv -> librep m b (pws c) LA0 LBL -> arena_blocks_ofA b LA0 ->
    AU_A18_frame.fr18A AI F m0 m -> AU_A18_frame.cells18 F m w1 w2 w3 w4 -> 0 <= b0 < 256 -> 0 <= b1 < 256 ->
    (forall (eok : bool) (em : Z) (d' : DS) s' RNG' (m' : mem) c' (LAg' : list ablk3) (pe : Z)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       em = (b0 + 256 * b1) mod 257 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
       MemInvAo librep hp AI glob_shzA F RNG' d' s' m' c' LAg' LBL errv -> librep m' b (pws c') LA0 LBL ->
       AU_A18_frame.fr18A AI F m0 m' -> AU_A18_frame.cells18 F m' w1 (wz pe) w3 w4 ->
       (forall bk A0 cs, In bk (pre ++ LA0) -> ab3_addr bk <= A0 -> A0 + Z.of_nat (cells_size cs) <= ab3_addr bk + ab3_size bk ->
          rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs) ->
       ((eok = false /\ d' = d /\ c' = c /\ LAg' = pre ++ LA0 /\ pe = 0)
        \/ (eok = true /\ em <> 0 /\ exists p A, d' = A_zallocA.zgrantA d p (16 + em) /\ c' = set_arena c A (mv_live c + (16 + em))
              /\ LAg' = (p, A, 16 + em) :: pre ++ LA0 /\ pe = A + 16
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + em)
              /\ d_live d + (16 + em) <= 4194304
              /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat em) (repeat (Z_to_bv 8 0) (Z.to_nat em))]
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' A (16 + em))) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG' (fun ms' => ImplA.implMDA RNG' (REST1 eok d') s' Q ms')
         (MS (mkR y1 (wz (ac_sp F)) x3 (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 (wz em) x10 (wz (V_A F)) x27 y28 y29 y30 y31)
             FR (wz W.P_AU18_NAME) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
      (fun ms' => ImplA.implMDA RNG
         (bindD (if (Z.to_N (b0 + 256 * b1) mod 257 =? 0)%N then ret false
                 else DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N (b0 + 256 * b1) mod 257)) REST1 d) s Q ms')
      (MS (mkR x1 (wz (ac_sp F)) x3 (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 (wz ((b0 + 256 * b1) mod 257)) x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz W.P_AU18_RET_U5) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d b s m0 m c pre LA0 LBL errv b0 b1 w1 w2 w3 w4 REST1 Q FR fc x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17
           x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 AOK S1SP SLT47 FP FS1 RV MO LRb ABO FR0 CL B0 B1 K.
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof CL as (C1 & C2 & C3 & C4). unfold AF.A_SCR2, AF.A_SCR3, AF.A_SCR4 in C2, C3, C4.
    assert (EMZ : Z.of_N (Z.to_N (b0 + 256 * b1) mod 257) = (b0 + 256 * b1) mod 257)
      by (apply (AU_A18_lib.au18_bounded_Z (b0 + 256 * b1) 257); lia).
    pose proof (Z.mod_pos_bound (b0 + 256 * b1) 257 ltac:(lia)) as EMB.
    (* the store at slot 232 and what K needs after it *)
    assert (ST232 : forall d' s' RNG' (m' m'' : mem) c' LAg' (pre' : list ablk3) pe,
              LAg' = pre' ++ LA0 -> MemInvAo librep hp AI glob_shzA F RNG' d' s' m' c' LAg' LBL errv -> librep m' b (pws c') LA0 LBL ->
              AU_A18_frame.fr18A AI F m0 m' -> AU_A18_frame.cells18 F m' w1 w2 w3 w4 ->
              rw_cells psegs m'' (ac_s1 F + 232) [C8 (wz pe)] -> munch [(ac_s1 F + 232, ac_s1 F + 240)] m' m'' -> wmono psegs m' m'' ->
              Mem.mem_inv psegs m'' ->
              MemInvAo librep hp AI glob_shzA F RNG' d' s' m'' c' LAg' LBL errv /\ librep m'' b (pws c') LA0 LBL
              /\ AU_A18_frame.fr18A AI F m0 m'' /\ AU_A18_frame.cells18 F m'' w1 (wz pe) w3 w4
              /\ (forall bk A0 cs, In bk (pre' ++ LA0) -> ab3_addr bk <= A0 -> A0 + Z.of_nat (cells_size cs) <= ab3_addr bk + ab3_size bk ->
                    rw_cells psegs m' A0 cs -> rw_cells psegs m'' A0 cs)).
    { intros d' s' RNG' m' m'' c' LAg' pre' pe -> MO' LRb' FR' CL' C232 MU WM MI''.
      replace (ac_s1 F + 240) with (ac_s1 F + 232 + 8) in MU by lia.
      destruct (store18 F RNG' d' b s' m0 m' m'' c' pre' LA0 LBL errv (ac_s1 F + 232) AOK S1SP SLT47
                  (or_intror (or_introl eq_refl)) MO' LRb' ABO FR' MU WM MI'') as (MO'' & LR'' & FR'' & TR & KB).
      pose proof CL' as (C1' & _ & C3' & C4'). unfold AF.A_SCR2, AF.A_SCR3, AF.A_SCR4 in C3', C4'.
      split; [exact MO''|]. split; [exact LR''|]. split; [exact FR''|].
      split; [| exact KB].
      unfold AU_A18_frame.cells18, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4.
      split; [apply TR; [change (Z.of_nat (cells_size [C8 w1])) with 8; lia| exact C1']|].
      split; [exact C232|].
      split; [apply TR; [change (Z.of_nat (cells_size [C8 w3])) with 8; lia| exact C3']| apply TR; [change (Z.of_nat (cells_size [C8 w4])) with 8; lia| exact C4']]. }
    eapply (W.au18F_s8 _ RNG (V_A F) ((b0 + 256 * b1) mod 257) m FR fc); [lia| intros EZ| intros ENZ].
    - (* extra_max = 0: no buffer; +0x2cc4 sd zero,232(s1) *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. apply A_hsiteA.implMDA_bindD_cps.
      replace (Z.to_N (b0 + 256 * b1) mod 257 =? 0)%N with true by (symmetry; apply N.eqb_eq; apply N2Z.inj; rewrite EMZ; exact EZ).
      apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      eapply (W.au18F_s9z _ RNG (ac_s1 F) w2 m FR fc);
        [lia| lia| exact MI| exact C2| exact FS1| ].
      intros m' C232 MU WM MI'.
      destruct (ST232 d s RNG m m' c (pre ++ LA0) pre 0 eq_refl MO LRb FR0 CL C232 MU WM MI') as (MO' & LR' & FR' & CL' & KB').
      apply (K false ((b0 + 256 * b1) mod 257) d s RNG m' c (pre ++ LA0) 0 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
               eq_refl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl RNG) MO' LR' FR' CL' KB').
      left. repeat split.
    - (* extra_max <> 0: dsl_zalloc(V, extra_max) ; +0x1c30 sd a0,232(s1) *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. apply A_hsiteA.implMDA_bindD_cps.
      replace (Z.to_N (b0 + 256 * b1) mod 257 =? 0)%N with false
        by (symmetry; apply N.eqb_neq; intros X; apply ENZ; rewrite <- EMZ, X; reflexivity).
      replace (Z.to_N (b0 + 256 * b1) mod 257)%N with (Z.to_N ((b0 + 256 * b1) mod 257))
        by (apply N2Z.inj; rewrite EMZ, Z2N.id; [reflexivity| lia]).
      eapply (czalloc18 F RNG d b s m0 m c pre LA0 LBL errv ((b0 + 256 * b1) mod 257) _ FR fc);
        [exact AOK| exact S1SP| exact SLT47| exact FP| exact RV| exact MO| exact LRb| exact ABO| exact FR0| lia| ].
      intros eok d' s' RNG' m' c' LAg' pa t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FPLE MO' LRb' FR' PR KB OUT.
      cbv beta. cbn [fst snd].
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W.P_AU18_RET_ZE) by (unfold W.P_AU18_RET_ZE; cbn; lia).
      apply A_zallocA.implMDA_prefix.
      pose proof (AU_A18_frame.cells18_callee AI F m m' w1 w2 w3 w4 AOK S1SP SLT47 PR CL) as CL'.
      pose proof CL' as (_ & C2' & _). unfold AF.A_SCR2 in C2'.
      pose proof MO' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI' & _).
      assert (FSTK' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' (ac_s1 F) 536)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact FPLE| exact FS1]).
      eapply (W.au18F_s9 _ RNG' (ac_s1 F) w2 m' FR fc); [lia| lia| exact MI'| exact C2'| exact FSTK'| ].
      intros m'' C232 MU WM MI''.
      assert (EL : exists pre', LAg' = pre' ++ LA0 /\ incl pre pre').
      { destruct OUT as [(_ & _ & _ & -> & _)|(_ & p & A & _ & _ & -> & _)]; [exists pre; split; [reflexivity| apply incl_refl]|].
        exists ((p, A, 16 + (b0 + 256 * b1) mod 257) :: pre). split; [reflexivity| intros x Hx; right; exact Hx]. }
      destruct EL as (pre' & ELA & SUBP).
      destruct (ST232 d' s' RNG' m' m'' c' LAg' pre' pa ELA MO' LRb' FR' CL' C232 MU WM MI'') as (MO'' & LR'' & FR'' & CL'' & KB'').
      apply (K eok ((b0 + 256 * b1) mod 257) d' s' RNG' m'' c' LAg' pa (wz W.P_AU18_RET_ZE) t0 t1 t2 (wz pa) a1 a2 a3 a4 a5 a6 a7
               t3 t4 t5 t6 eq_refl FPLE MO'' LR'' FR'' CL'').
      + intros bk A0 cs Hb Bk1 Bk2 RC. apply (KB'' bk A0 cs); [| exact Bk1| exact Bk2| exact (KB bk A0 cs Hb Bk1 Bk2 RC)].
        apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb]; [left; apply SUBP; exact Hb| right; exact Hb].
      + destruct OUT as [OUT|(E & p & A & Ed & Ec & EL & Ep & ABR & LV & HZ & RA)]; [left; exact OUT|].
        right. split; [exact E|]. split; [exact ENZ|]. exists p, A.
        repeat (split; [assumption|]). split; [| exact RA].
        assert (ELA' : pre' ++ LA0 = (p, A, 16 + (b0 + 256 * b1) mod 257) :: pre ++ LA0) by (rewrite <- ELA; exact EL).
        pose proof ABR as (_ & AN & _).
        apply (KB'' (p, A, 16 + (b0 + 256 * b1) mod 257) (A + 16)); [rewrite ELA'; left; reflexivity
          | unfold ab3_addr; cbn [fst snd]; lia
          | unfold ab3_addr, ab3_size; cbn [fst snd cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia; lia| exact HZ].
  Qed.

  (** op_inf_header's record and its steps after the three buffers (the model at the fill entry), and the arm's
      accounting post: named, so the tail below states its goal compactly (      hdr_AU18's Qed in two halves) *)
  Definition hdr_rec18 (eok nok cok : bool) (en nn cn : N) : GzHeader.gz_header :=
    {| GzHeader.gzh_text := 0; GzHeader.gzh_time := 0; GzHeader.gzh_xflags := 0; GzHeader.gzh_os := 0;
       GzHeader.gzh_extra := if eok then Some (repeatN en 0) else None; GzHeader.gzh_extra_len := 0;
       GzHeader.gzh_extra_max := if eok then Z.of_N en else 0;
       GzHeader.gzh_name := if nok then Some (repeatN nn 0) else None;
       GzHeader.gzh_name_max := if nok then Z.of_N nn else 0;
       GzHeader.gzh_comment := if cok then Some (repeatN cn 0) else None;
       GzHeader.gzh_comm_max := if cok then Z.of_N cn else 0; GzHeader.gzh_hcrc := 0; GzHeader.gzh_done := 0 |}.
  Definition model18 (eok nok cok : bool) (en nn cn : N) (slot : N) (z : zstrm) (ist : inflate_state) (hnv : Z)
      : MD PStateA aptrA zt zobj Z :=
    hid <- ZArmsGen.hd_new (hdr_rec18 eok nok cok en nn cn);;
    ZArmsGen.ib_put hid {| ib_extra := GzHeader.gzh_extra (hdr_rec18 eok nok cok en nn cn);
                           ib_name := GzHeader.gzh_name (hdr_rec18 eok nok cok en nn cn);
                           ib_comm := GzHeader.gzh_comment (hdr_rec18 eok nok cok en nn cn) |};;;
    (let '(st', rc, h') := InflateApi2.inflateGetHeader_m ist hid (hdr_rec18 eok nok cok en nn cn) in
     ZArmsGen.hd_put hid h';;;
     ZArmsGen.hstore slot K_INF (ZO_inf z st') hnv;;;
     znote psa_so set_so_psa
       (AU_A18_lib.header_line_r2A (DslZlib.WB_OF hnv) (if eok then Z.of_N en else 0) (if nok then Z.of_N nn else 0)
          (if cok then Z.of_N cn else 0) rc);;;
     (if rc =? Z_OK then t <- tget;; tput (zt_set_ihdr t hid);;; ret DSL_OK else ret DSL_LIBERR)).
  Definition qacct18 (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (m : mem) (s0 : word)
      : Z * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => ImplA.implMDA RNG' (accountD (Z.of_N 18) (fst r) (snd r)) s'
      (fun r0 s'0 RNG'0 ms'1 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'0
                                /\ arm_postA librep hp AI glob_shzA F 18 d m (wz (ac_gp F)) (wz RATP_A) s0 r0 s'0 RNG'0 ms'1) ms'.

  (** hdr_AU18 from the fill entry (+0x2d48) on: the fill, the inflateGetHeader site, the note, the record, the two
      closes, the clamp tail (the facts the head hands over;      split) *)
  Lemma fill18 : forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (m : mem) (s0 : word)
      (RNGN RNGC RNGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d1 dG6 dE dN dC : DS) (sE sN sC : PStateA)
      (m3 mE mN mC : mem) (cG6 c1 cE cN cC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc)
      (LA2 LBL2 preE preN preC : list ablk3) (errv2 : word) (ph : aptrA) (Ah : Z) (eok nok cok : bool)
      (em nm cm pe pn pc b0 b1 b2 b3 b4 b5 : Z) (slot : N) (z : zstrm) (ist : inflate_state) (hnv pv : Z)
      (FR1 : bvmap 5 word) (fc1 : bv 32)
      (yC1 yC5 yC6 yC7 yC10 yC11 yC12 yC13 yC14 yC15 yC16 yC17 yC28 yC29 yC30 yC31 : word),
    actx_okA F -> actx_siteA F -> ac_s1 F = ac_sp F
    -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47
    -> fpA F RNG
    -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0
    -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3
    -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d
    -> arm_room d -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (d_prog d)
    -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc1
    -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk Ah (Ah + (16 + 80))
    -> Ah + (16 + 80) <= ac_lo F + 4096 -> arena_blocks_ofA d1 LA2
    -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> 0 <= b4 < 256 -> 0 <= b5 < 256
    -> em = (b0 + 256 * b1) mod 257 -> nm = (b2 + 256 * b3) mod 129 -> cm = (b4 + 256 * b5) mod 129
    -> 0 <= em < 257 -> 0 <= nm < 129 -> 0 <= cm < 129
    -> AU_A18_frame.cells18 F mC (wz pv) (wz pe) (wz (Z.of_N 18)) (wz hnv)
    -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGN
    -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNGN RNGC
    -> AU_A18_frame.fr18A AI F m3 mC
    -> In (ph, Ah, 16 + 80) preE
    -> rw_cells psegs mC (Ah + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]
    -> (forall (bk : ablk3) (A0 : Z) (cs : list cell), In bk (preN ++ LA2) -> ab3_addr bk <= A0
          -> A0 + Z.of_nat (cells_size cs) <= ab3_addr bk + ab3_size bk -> rw_cells psegs mN A0 cs -> rw_cells psegs mC A0 cs)
    -> (forall (bk : ablk3) (A0 : Z) (cs : list cell), In bk (preE ++ LA2) -> ab3_addr bk <= A0
          -> A0 + Z.of_nat (cells_size cs) <= ab3_addr bk + ab3_size bk -> rw_cells psegs mE A0 cs -> rw_cells psegs mN A0 cs)
    -> librep mC d1 (pws cC) LA2 LBL2
    -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 1 d d1
    -> MemInvAo librep hp AI glob_shzA F RNGC dC sC mC cC (preC ++ LA2) LBL2 errv2
    -> MemInvAo librep hp AI glob_shzA F RNGE dE sE mE cE (preE ++ LA2) LBL2 errv2
    -> MemInvAo librep hp AI glob_shzA F RNGN dN sN mN cN (preN ++ LA2) LBL2 errv2
    -> nthN slot (d_h d1) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}
    -> ((eok = false /\ dE = dG6 /\ cE = cG6 /\ preE ++ LA2 = [(ph, Ah, 16 + 80)] ++ LA2 /\ pe = 0)
        \/ (eok = true /\ em <> 0 /\ exists (p : aptrA) (A : Z), dE = A_zallocA.zgrantA dG6 p (16 + em)
              /\ cE = set_arena cG6 A (mv_live cG6 + (16 + em)) /\ preE ++ LA2 = (p, A, 16 + em) :: [(ph, Ah, 16 + 80)] ++ LA2
              /\ pe = A + 16 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + em)
              /\ d_live dG6 + (16 + em) <= 4194304
              /\ rw_cells psegs mE (A + 16) [CB (Z.to_nat em) (repeat (Z_to_bv 8 0) (Z.to_nat em))]
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGE A (16 + em)))
    -> ((nok = false /\ dN = dE /\ cN = cE /\ preN ++ LA2 = preE ++ LA2 /\ pn = 0)
        \/ (nok = true /\ nm <> 0 /\ exists (p : aptrA) (A : Z), dN = A_zallocA.zgrantA dE p (16 + nm)
              /\ cN = set_arena cE A (mv_live cE + (16 + nm)) /\ preN ++ LA2 = (p, A, 16 + nm) :: preE ++ LA2
              /\ pn = A + 16 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + nm)
              /\ d_live dE + (16 + nm) <= 4194304
              /\ rw_cells psegs mN (A + 16) [CB (Z.to_nat nm) (repeat (Z_to_bv 8 0) (Z.to_nat nm))]
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGN A (16 + nm)))
    -> ((cok = false /\ dC = dN /\ cC = cN /\ preC ++ LA2 = preN ++ LA2 /\ pc = 0)
        \/ (cok = true /\ cm <> 0 /\ exists (p : aptrA) (A : Z), dC = A_zallocA.zgrantA dN p (16 + cm)
              /\ cC = set_arena cN A (mv_live cN + (16 + cm)) /\ preC ++ LA2 = (p, A, 16 + cm) :: preN ++ LA2
              /\ pc = A + 16 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + cm)
              /\ d_live dN + (16 + cm) <= 4194304
              /\ rw_cells psegs mC (A + 16) [CB (Z.to_nat cm) (repeat (Z_to_bv 8 0) (Z.to_nat cm))]
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGC A (16 + cm)))
    -> d_pc d1 <= d_fe d1 -> pin18 dC d1 cC c1 preC
    -> presFA AI F (winArmA F) m m3 -> pscratchA F m3 -> pslotsA F m3
    -> 0 <= pv < 2^64 -> nthN slot (pws c1) 0 = pv -> (slot < 16)%N
    -> incl preN preC -> incl preE preN
    -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNGC
         (fun ms' => ImplA.implMDA RNGC
            (model18 eok nok cok (Z.to_N (b0 + 256 * b1) mod 257) (Z.to_N (b2 + 256 * b3) mod 129) (Z.to_N (b4 + 256 * b5) mod 129)
               slot z ist hnv dC) sC (qacct18 F RNG d m s0) ms')
         (MS (mkR yC1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) yC5 yC6 yC7 s0 (wz (ac_s1 F)) yC10 yC11 yC12 yC13 yC14 yC15 yC16 yC17
                  (wz (Ah + 16)) (wz cm) (wz W.AU18_C129V) (wz nm) (wz pn) (wz (shadow_of (ac_fr F))) (wz em) (wz pc)
                  (wz (V_A F)) (wz (V_A F + 576)) yC28 yC29 yC30 yC31)
             FR1 (wz W.P_AU18_FILL) fc1 None mC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d m s0 RNGN RNGC RNGE d1 dG6 dE dN dC sE sN sC m3 mE mN mC cG6 c1 cE cN cC LA2 LBL2 preE preN preC errv2
           ph Ah eok nok cok em nm cm pe pn pc b0 b1 b2 b3 b4 b5 slot z ist hnv pv FR1 fc1
           yC1 yC5 yC6 yC7 yC10 yC11 yC12 yC13 yC14 yC15 yC16 yC17 yC28 yC29 yC30 yC31
           AOK AS S1SP SLT SLT47 FP SMF0 SMF3 NOK NLE NSK RM PLP FRM1 ABK3 HF1 ABO2 BR0 BR1 BR2 BR3 BR4 BR5 EEM ENM ECM EMR NMR CMR
           CLC FPKN FPLEC FRC HBE HZC KBC KBN LRC MF1 MOC MOE MON NTH1 OUTE OUTN OUTC PC1 PINC PRA3 PSC3 PSL3 PVR PWS1 SLT'
           SUBC SUBN.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold model18, hdr_rec18, qacct18. cbn [fst snd].
    (* ==== the model's buffer sizes as Z.to_N of the walk's maxima; the model's record named once (a small goal) ==== *)
    assert (EM0 : 0 <= em) by (clear - EMR; lia). assert (NM0 : 0 <= nm) by (clear - NMR; lia).
    assert (CM0 : 0 <= cm) by (clear - CMR; lia).
    assert (EMN : (Z.to_N (b0 + 256 * b1) mod 257)%N = Z.to_N em).
    { apply N2Z.inj. rewrite (AU_A18_lib.au18_bounded_Z (b0 + 256 * b1) 257) by (clear - BR0 BR1; lia).
      rewrite Z2N.id by exact EM0. rewrite EEM. reflexivity. }
    assert (ENN : (Z.to_N (b2 + 256 * b3) mod 129)%N = Z.to_N nm).
    { apply N2Z.inj. rewrite (AU_A18_lib.au18_bounded_Z (b2 + 256 * b3) 129) by (clear - BR2 BR3; lia).
      rewrite Z2N.id by exact NM0. rewrite ENM. reflexivity. }
    assert (ECN : (Z.to_N (b4 + 256 * b5) mod 129)%N = Z.to_N cm).
    { apply N2Z.inj. rewrite (AU_A18_lib.au18_bounded_Z (b4 + 256 * b5) 129) by (clear - BR4 BR5; lia).
      rewrite Z2N.id by exact CM0. rewrite ECM. reflexivity. }
    rewrite EMN, ENN, ECN.
    match goal with |- context [ZArmsGen.hd_new ?hh] => set (gg := hh) end.
    (* the model post-predicate as one name through the walk, the site and s15 (each walk step's type stays small) *)
    match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ ?P _ => set (PM := P) end.
    Optimize Proof.
    (* ==== +0x2d48: the header's fields (W.au18F_s14) ==== *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_r _ _ _ _ FPKN FPLEC) as FPKC.
    assert (MCC : MemInvAc librep hp AI glob_shzA F RNGC dC sC mC cC)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNGC dC sC mC cC)); exists (preC ++ LA2), LBL2, errv2; exact MOC).
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNGC RNGC dC sC mC cC AS MCC FPKC FP) as FPC.
    pose proof FPC as (FSTKC & _).
    pose proof MOC as (_ & _ & _ & _ & _ & HPC & _).
    pose proof MOC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIC & _).
    assert (HBC : In (ph, Ah, 16 + 80) (preC ++ LA2)) by (apply in_or_app; left; apply SUBC, SUBN; exact HBE).
    assert (HBCL : In (ph, Ah, 16 + 80) (ac_lb F ++ (preC ++ LA2) ++ LBL2))
      by (apply in_or_app; right; apply in_or_app; left; exact HBC).
    destruct (AU_A18_inv.hdr_shz_cellsA AI _ _ _ _ mC ph Ah HPC (A_minvA.In_LBa_l _ _ _ _ HBCL))
      as (SHZC & RSC & RQC & _ & _ & _ & ABKC & A16C & ATPC).
    pose proof (AU_A18_inv.hdr_shadow_apartA Ah ABKC) as SAPC.
    pose proof (AU_A18_frame.slot392A F mC
                  (AU_A18_frame.pslotsA_presF18 AI F m3 mC AOK S1SP SLT47 (proj1 FRC) PSL3)) as S392C.
    pose proof CLC as (C168C & C232C & _ & _).
    assert (PER : 0 <= pe < 2^64).
    { destruct OUTE as [(_ & _ & _ & _ & ->)|(_ & EZ & p & A & _ & _ & _ & -> & AR & _)]; [lia|].
      apply AU_A18_inv.ptr16_rangeA in AR; [lia|]. rewrite EEM. apply Z.mod_pos_bound. lia. }
    assert (PNR : 0 <= pn < 2^64).
    { destruct OUTN as [(_ & _ & _ & _ & ->)|(_ & EZ & p & A & _ & _ & _ & -> & AR & _)]; [lia|].
      apply AU_A18_inv.ptr16_rangeA in AR; [lia|]. rewrite ENM. apply Z.mod_pos_bound. lia. }
    assert (PCR : 0 <= pc < 2^64).
    { destruct OUTC as [(_ & _ & _ & _ & ->)|(_ & EZ & p & A & _ & _ & _ & -> & AR & _)]; [lia|].
      apply AU_A18_inv.ptr16_rangeA in AR; [lia|]. rewrite ECM. apply Z.mod_pos_bound. lia. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK3.
    assert (A16C_8 : (Ah + 16) mod 8 = 0) by (clear - A16C; lia).
    assert (G14a : AddrAU.img_hi <= ac_s1 F) by (clear - S1SP ALS ALO AL; lia).
    assert (G14b : ac_s1 F + 1024 <= 2^64) by lia.
    assert (G14c : 0 < Ah + 16) by lia.
    assert (G14d : AddrAU.img_hi <= Ah + 16) by lia.
    assert (G14e : Ah + 16 + 80 <= 2^64) by (clear - ABK3 AH; lia).
    assert (G14f : Ah + 16 + 80 <= ac_s1 F \/ ac_s1 F + 1024 <= Ah + 16) by (clear - HF1 ALS S1SP; lia).
    assert (G14g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGC (ac_s1 F) 536)
      by (clear - FSTKC S1SP SLT ALS; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTKC| lia| lia]).
    eapply (W.au18F_s14 _ RNGC (ac_s1 F) (Ah + 16) pv pe pn pc em nm cm mC FR1 fc1);
      [exact G14a| exact G14b| exact G14c| exact A16C_8| exact G14d| exact G14e| exact G14f| exact PVR| exact PER| exact PNR| exact PCR
      | exact EMR| exact NMR| exact CMR| exact MIC| exact C232C| exact S392C| exact C168C| exact HZC| exact SHZC| exact SAPC
      | exact G14g| exact RQC| exact RSC| ].
    intros mF emx nmx cmx EMX NMX CMX HCF MUF WMF MIF.
    (* ==== the three buffers' records (bufok18) at mF ==== *)
    destruct (bufok18_of RNGE mE _ _ _ _ [(ph, Ah, 16 + 80)] LA2 preE eok em pe (ph, Ah, 16 + 80) EM0 OUTE)
      as (eb & BE & EPE1 & EPE0).
    destruct (bufok18_of RNGN mN _ _ _ _ preE LA2 preN nok nm pn (ph, Ah, 16 + 80) NM0 OUTN) as (nb & BN & EPN1 & EPN0).
    destruct (bufok18_of RNGC mC _ _ _ _ preN LA2 preC cok cm pc (ph, Ah, 16 + 80) CM0 OUTC) as (cb & BC & EPC1 & EPC0).
    pose proof MOE as (_ & _ & _ & _ & _ & HPE & _). pose proof MON as (_ & _ & _ & _ & _ & HPN & _).
    pose proof (AMI.AI_blocks_nodup AI _ _ _ _ _ HPE) as NDE. pose proof (AMI.AI_blocks_nodup AI _ _ _ _ _ HPN) as NDN.
    pose proof (AMI.AI_blocks_nodup AI _ _ _ _ _ HPC) as NDC.
    assert (EBI : eok = true -> In eb preE) by (intros ET; rewrite (EPE1 ET); left; reflexivity).
    assert (NBI : nok = true -> In nb preN) by (intros NT; rewrite (EPN1 NT); left; reflexivity).
    assert (CBI : cok = true -> In cb preC) by (intros CT; rewrite (EPC1 CT); left; reflexivity).
    assert (DEH : eok = true -> eb <> (ph, Ah, 16 + 80)).
    { intros ET. rewrite (EPE1 ET) in NDE. exact (au18_fresh_head F eb [(ph, Ah, 16 + 80)] LA2 LBL2 _ NDE (or_introl eq_refl)). }
    assert (DNH : nok = true -> nb <> (ph, Ah, 16 + 80) /\ (eok = true -> nb <> eb)).
    { intros NT. rewrite (EPN1 NT) in NDN. split; [exact (au18_fresh_head F nb preE LA2 LBL2 _ NDN HBE)|].
      intros ET. exact (au18_fresh_head F nb preE LA2 LBL2 _ NDN (EBI ET)). }
    assert (DCH : cok = true -> cb <> (ph, Ah, 16 + 80) /\ (eok = true -> cb <> eb) /\ (nok = true -> cb <> nb)).
    { intros CT. rewrite (EPC1 CT) in NDC. split; [exact (au18_fresh_head F cb preN LA2 LBL2 _ NDC (SUBN _ HBE))|].
      split; [intros ET; exact (au18_fresh_head F cb preN LA2 LBL2 _ NDC (SUBN _ (EBI ET)))|].
      intros NT. exact (au18_fresh_head F cb preN LA2 LBL2 _ NDC (NBI NT)). }
    assert (QH0 : ab3_addr (ph, Ah, 16 + 80) <= Ah + 16) by (unfold ab3_addr; cbn [fst snd]; clear; lia).
    assert (QH1 : ab3_addr (ph, Ah, 16 + 80) + 16 <= Ah + 16) by (unfold ab3_addr; cbn [fst snd]; clear; lia).
    assert (QH2 : Ah + 16 + 80 <= ab3_addr (ph, Ah, 16 + 80) + ab3_size (ph, Ah, 16 + 80))
      by (unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia).
    assert (SZH : ab3_size (ph, Ah, 16 + 80) < 8208) by (unfold ab3_size; cbn [snd]; clear; lia).
    #[local] Ltac zsz18 N0 := cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (clear - N0; lia).
    (* the fill (munch of the struct) keeps a buffer of preC ++ LA2 other than the header block *)
    #[local] Ltac fill18 HPC HBC QH0 QH2 MUF WMF IN NE B1 B2 :=
      eapply (au18_blk_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ HPC (in_or_app _ _ _ (or_introl IN)) HBC NE QH0 QH2 B1 B2 MUF WMF).
    assert (BEF : bufok18 mF preC eok em eb pe).
    { apply (bufok18_keep mE mF preE preC eok em eb pe BE (fun x Hx => SUBC _ (SUBN _ Hx))).
      intros ET RW. destruct BE as (_ & BT). destruct (BT ET) as (IN & EP & ES & _).
      assert (B1 : ab3_addr eb <= pe) by (clear - EP; lia).
      assert (B2 : pe + Z.of_nat (cells_size [CB (Z.to_nat em) (repeat (Z_to_bv 8 0) (Z.to_nat em))]) <= ab3_addr eb + ab3_size eb)
        by (zsz18 EM0; clear - EP ES; lia).
      fill18 HPC HBC QH0 QH2 MUF WMF (SUBC _ (SUBN _ IN)) (DEH ET) B1 B2.
      apply (KBC _ _ _ (in_or_app _ _ _ (or_introl (SUBN _ IN))) B1 B2). apply (KBN _ _ _ (in_or_app _ _ _ (or_introl IN)) B1 B2).
      exact RW. }
    assert (BNF : bufok18 mF preC nok nm nb pn).
    { apply (bufok18_keep mN mF preN preC nok nm nb pn BN SUBC).
      intros NT RW. destruct BN as (_ & BT). destruct (BT NT) as (IN & EP & ES & _).
      assert (B1 : ab3_addr nb <= pn) by (clear - EP; lia).
      assert (B2 : pn + Z.of_nat (cells_size [CB (Z.to_nat nm) (repeat (Z_to_bv 8 0) (Z.to_nat nm))]) <= ab3_addr nb + ab3_size nb)
        by (zsz18 NM0; clear - EP ES; lia).
      fill18 HPC HBC QH0 QH2 MUF WMF (SUBC _ IN) (proj1 (DNH NT)) B1 B2.
      apply (KBC _ _ _ (in_or_app _ _ _ (or_introl IN)) B1 B2). exact RW. }
    assert (BCF : bufok18 mF preC cok cm cb pc).
    { apply (bufok18_keep mC mF preC preC cok cm cb pc BC (incl_refl _)).
      intros CT RW. destruct BC as (_ & BT). destruct (BT CT) as (IN & EP & ES & _).
      assert (B1 : ab3_addr cb <= pc) by (clear - EP; lia).
      assert (B2 : pc + Z.of_nat (cells_size [CB (Z.to_nat cm) (repeat (Z_to_bv 8 0) (Z.to_nat cm))]) <= ab3_addr cb + ab3_size cb)
        by (zsz18 CM0; clear - EP ES; lia).
      fill18 HPC HBC QH0 QH2 MUF WMF IN (proj1 (DCH CT)) B1 B2. exact RW. }
    (* ==== the state at mF: MemInvAo (lrT) by fill_keepA, the pinned librep, the header's shadow facts ==== *)
    pose proof (AU_A18_inv.fill_keepA hp AI glob_shzA LAWS F RNGC dC sC mC mF cC (preC ++ LA2) LBL2 errv2 (ph, Ah, 16 + 80)
                  (Ah + 16) 80 (AU_A18_inv.minvo_lrT librep hp AI glob_shzA F RNGC dC sC mC cC (preC ++ LA2) LBL2 errv2 MOC)
                  AS HBC SZH QH1 QH2 ltac:(clear; lia) MUF WMF MIF) as MOF.
    assert (HBpre : In (ph, Ah, 16 + 80) preC) by (apply SUBC, SUBN; exact HBE).
    pose proof (AU_A18_inv.librep_munchA librep LR_FRAMEc LA2 LBL2 mC mF _ d1 (pws cC) MUF WMF
                  (AU_A18_inv.apart_blk AI F RNGC (psa_m sC) preC LA2 LBL2 mC (ph, Ah, 16 + 80) (Ah + 16) 80 HPC HBpre QH0 QH2)
                  LRC ABO2) as LRF.
    destruct MOF as (VF & RELF & WFF & CHF & SCRF & HPF & _ & AEFF & SOF & PAYF & CFGF & IB1F & IB2F & IB3F & ERRF & SPCF
                     & MIF2 & STKF & AUXF & RTCF & SZ0F & SWF & SHZVF & GLOBF & VHF & PENF).
    destruct (AU_A18_inv.hdr_shz_cellsA AI _ _ _ _ mF ph Ah HPF (A_minvA.In_LBa_l _ _ _ _ HBCL))
      as (_ & _ & _ & U72 & R72 & RS72 & _).
    destruct PINC as (PAC & PHC & PTC & PBC & PWC & DIC & MFC).
    rewrite EMX, NMX, CMX, (au18_max_eq _ _ _ _ _ _ BEF EM0), (au18_max_eq _ _ _ _ _ _ BNF NM0), (au18_max_eq _ _ _ _ _ _ BCF CM0)
      in HCF |- *.
    assert (PVC : pv = nthN slot (pws cC) 0) by (rewrite PWC; symmetry; exact PWS1).
    rewrite PVC.
    (* ==== +0x2e30 jal inflateGetHeader: the site (igethdr_siteA_r2, the pinned PRE) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (IGHSITE F RNGC dC d1 sC mF cC LA2 preC LBL2 errv2
                (if eok then Some (repeatN (Z.to_N em) 0) else None) (if nok then Some (repeatN (Z.to_N nm) 0) else None)
                (if cok then Some (repeatN (Z.to_N cm) 0) else None)
                (if eok then Z.of_N (Z.to_N em) else 0) (if nok then Z.of_N (Z.to_N nm) else 0) (if cok then Z.of_N (Z.to_N cm) else 0)
                (ph, Ah, 16 + 80) eb nb cb pe pn pc slot z ist hnv).
      - exact AOK.
      - exact S1SP.
      - exact FPC.
      - exact VF.
      - exact RELF.
      - exact WFF.
      - exact CHF.
      - exact SCRF.
      - exact HPF.
      - exact PAC.
      - exact PHC.
      - exact PTC.
      - exact PBC.
      - exact LRF.
      - exact AEFF.
      - exact SOF.
      - exact PAYF.
      - exact CFGF.
      - exact IB1F.
      - exact IB2F.
      - exact IB3F.
      - exact ERRF.
      - exact SPCF.
      - exact MIF2.
      - exact STKF.
      - exact AUXF.
      - exact RTCF.
      - exact SZ0F.
      - exact SWF.
      - exact SHZVF.
      - exact GLOBF.
      - exact VHF.
      - exact PENF.
      - exact DIC.
      - exact SLT'.
      - rewrite PHC. exact NTH1.
      - exact (au18_opt_len eok em EM0).
      - exact (au18_opt_len nok nm NM0).
      - exact (au18_opt_len cok cm CM0).
      - apply (au18_opt_pos eok em _ (fun ET => proj1 (proj2 (proj2 (proj2 (proj2 BEF ET))))) EM0).
      - apply (au18_opt_pos nok nm _ (fun NT => proj1 (proj2 (proj2 (proj2 (proj2 BNF NT))))) NM0).
      - apply (au18_opt_pos cok cm _ (fun CT => proj1 (proj2 (proj2 (proj2 (proj2 BCF CT))))) CM0).
      - apply au18_opt_zeros.
      - apply au18_opt_zeros.
      - apply au18_opt_zeros.
      - exact HBpre.
      - reflexivity.
      - apply au18_hdr_cellsA. exact HCF.
      - apply au18_fits; assumption.
      - apply au18_hbufA; [clear - EMR; lia| exact BEF].
      - apply au18_hbufA; [clear - NMR; lia| exact BNF].
      - apply au18_hbufA; [clear - CMR; lia| exact BCF].
      - intros X. exact (DEH (au18_some_ok _ _ X)).
      - intros X. pose proof (DNH (au18_some_ok _ _ X)) as [D1 D2]. split; [exact D1| intros Y; exact (D2 (au18_some_ok _ _ Y))].
      - intros X. pose proof (DCH (au18_some_ok _ _ X)) as (D1 & D2 & D3).
        split; [exact D1|]. split; [intros Y; exact (D2 (au18_some_ok _ _ Y))| intros Y; exact (D3 (au18_some_ok _ _ Y))].
      - exact A16C_8.
      - exact G14d.
      - exact U72.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, SHB, HIGHMEM_LO, IGH.AS.ab3_addr. cbn [fst snd].
        clear - ABK3 AH. lia.
      - exact R72.
      - exact RS72.
      - unfold W.P_AU18_RET_GH. vm_compute. reflexivity.
      - exact FRM1. }
    intros msG POG.
    unfold IGH.igethdr_postA in POG. cbv zeta in POG.
    destruct POG as (gt0 & gt1 & gt2 & ga1 & ga2 & ga3 & ga4 & ga5 & ga6 & ga7 & gt3 & gt4 & gt5 & gt6 & FRG & fcG & mG & HA
                     & -> & FRMG & RCR & MCG & DIG & HAQ & IHOK & PRFG).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W.P_AU18_RET_GH) by (unfold W.P_AU18_RET_GH; cbn; lia).
    (* the frame chain from mC: across the fill (AU_A14_proof.presF_callA14) and the site (presFA winVA) *)
    assert (PRCF : presFA AI F (winVA F) mC mF).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A14_proof.presF_callA14 AI F RNGC RNGC sC sC (preC ++ LA2) LBL2 []
               (ac_sp F) mC mF (fun a => Ah + 16 <= a < Ah + 16 + 80) AS HPC HPF); [clear - ALS; lia| lia| |].
      - intros a Ha _ NX. split; [apply MUF; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia;
                                  cbn [outside]; split; [clear - NX; lia| exact I]| intros Y; apply WMF; exact Y].
      - intros a Xa. left. exists (ph, Ah, 16 + 80). split; [exact HBC|]. unfold ab3_addr, ab3_size. cbn [fst snd]. clear - Xa; lia. }
    pose proof (AU_A18_frame.fr18_callee AI F m3 mC mF AOK S1SP SLT47 FRC PRCF) as FRF.
    pose proof (AU_A18_frame.fr18_callee AI F m3 mF mG AOK S1SP SLT47 FRF PRFG) as FRGG.
    pose proof (AU_A18_frame.cells18_callee AI F mC mF _ _ _ _ AOK S1SP SLT47 PRCF CLC) as CLF.
    pose proof (AU_A18_frame.cells18_callee AI F mF mG _ _ _ _ AOK S1SP SLT47 PRFG CLF) as CLG.
    pose proof CLG as (C168G & C232G & C360G & HNG).
    (* ==== +0x2e34: s4 := rc ; the note's arguments ; jal dsl_note (W.au18F_s15) ==== *)
    eapply (W.au18F_s15 _ RNGC (ac_s1 F) (V_A F) hnv (if eok then Z.of_N (Z.to_N em) else 0) (if nok then Z.of_N (Z.to_N nm) else 0)
              (if cok then Z.of_N (Z.to_N cm) else 0) _ mG FRG fcG);
      [exact G14a| exact G14b| apply au18_cap; clear - EMR; lia| apply au18_cap; clear - NMR; lia| apply au18_cap; clear - CMR; lia
      | exact HNG| exact G14g| ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. unfold PM. cbv beta.
    (* ==== the model's table steps: hd_new ; ib_put ; inflateGetHeader_m ; hd_put ; hstore (= igethdr_dA) ==== *)
    match goal with |- ImplA.implMDA _ (bindD (ZArmsGen.hd_new ?hh) _ _) _ _ _ => set (g := hh) end.
    apply au18_hd_newA. cbv beta.
    apply au18_ib_putA. cbv beta.
    destruct (InflateApi2.inflateGetHeader_m ist (fst (zt_new_head (d_t dC) g)) g) as [[ist' rcv] h'] eqn:EGH.
    apply au18_hd_putA. cbv beta.
    unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
    assert (EGH' : IGH.igethdr_resA dC g ist = (ist', rcv, h')) by (unfold IGH.igethdr_resA, IGH.igethdr_hidA; exact EGH).
    match goal with |- ImplA.implMDA _ (?ff ?dd) _ _ _ =>
      assert (ED : IGH.igethdr_dA dC g slot z ist hnv = dd)
        by (unfold IGH.igethdr_dA, IGH.igethdr_t2A, IGH.igethdr_hidA, IGH.igethdr_ibA; rewrite EGH'; reflexivity) end.
    rewrite <- ED. clear ED.
    assert (RCV : IGH.igethdr_rcA dC (IGH.igethdr_gA (if eok then Some (repeatN (Z.to_N em) 0) else None) (if eok then Z.of_N (Z.to_N em) else 0)
                    (if nok then Some (repeatN (Z.to_N nm) 0) else None) (if nok then Z.of_N (Z.to_N nm) else 0)
                    (if cok then Some (repeatN (Z.to_N cm) 0) else None) (if cok then Z.of_N (Z.to_N cm) else 0)) ist = rcv).
    { change (IGH.igethdr_rcA dC g ist = rcv). unfold IGH.igethdr_rcA. rewrite EGH'. reflexivity. }
    rewrite RCV in RCR |- *.
    (* ==== +0x2e5c jal dsl_note: the note site at the header map HA (NSITE_H) ==== *)
    assert (PCC : d_pc dC <= d_fe dC).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MFC) as Q1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MFC) as Q2. clear - Q1 Q2 PC1; lia. }
    pose proof (AU_A18_lib.au18_mfA_trans 0 0 _ _ _ ltac:(lia) ltac:(lia) MFC (au18_mfA_igethdr dC g slot z ist hnv PCC)) as MF1G.
    pose proof (AU_A18_lib.au18_mfA_trans 1 (0 + 0) _ _ _ ltac:(lia) ltac:(lia) MF1 MF1G) as MFG.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply ImplAKit.implMDA_mono.
    { eapply (NSITE_H HA F RNGC (IGH.igethdr_dA dC g slot z ist hnv) sC mG cC AU_A18_lib.FMT_inf_headerA
                (AU_A18_lib.header_line_r2A (DslZlib.WB_OF hnv) (if eok then Z.of_N (Z.to_N em) else 0)
                   (if nok then Z.of_N (Z.to_N nm) else 0) (if cok then Z.of_N (Z.to_N cm) else 0) rcv)
                [PM.PA_i (DslZlib.WB_OF hnv); PM.PA_u (if eok then Z.of_N (Z.to_N em) else 0); PM.PA_u (if nok then Z.of_N (Z.to_N nm) else 0);
                 PM.PA_u (if cok then Z.of_N (Z.to_N cm) else 0); PM.PA_i rcv] AddrAU.d___str__60 (ac_sp F) []).
      - exact AS.
      - exact FPC.
      - exact MCG.
      - exact SMF0.
      - exact SMF3.
      - unfold NS.NOTE_STACK_A, ARM_STACK_A. clear; lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. clear; lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. clear - ALS AAB AB47 ALO AL; lia.
      - exact AU_A18_lib.fmt_static_inf_headerA.
      - apply args_header_staticA; [apply au18_wb_range| apply au18_cap; clear - EMR; lia| apply au18_cap; clear - NMR; lia
                                   | apply au18_cap; clear - CMR; lia| exact RCR].
      - apply AU_A18_lib.line_inf_headerA; [apply au18_wb_range| apply au18_cap; clear - EMR; lia| apply au18_cap; clear - NMR; lia
                                                   | apply au18_cap; clear - CMR; lia| exact RCR].
      - apply AU_A18_lib.fp_calls_inf_headerA.
      - apply AU_A18_lib.header_line_r2A_len.
      - apply AU_A18_lib.header_line_r2A_bytes.
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MFG) as OB.
        destruct RM as (_ & _ & RMo). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RMo. clear - OB RMo. nia.
      - exact FRMG. }
    cbv beta. intros [[] d6] st3 RNG3 ms5 [FPK3 PO5].
    unfold NS.note_postA in PO5.
    destruct PO5 as (nt0 & nt1 & nt2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & nt3 & nt4 & nt5 & nt6 & FRT & fcT & mT
                     & -> & FRMT & Ed6 & MCT & PRT & MUT & WMT & KPT).
    cbn [snd] in Ed6, MCT |- *.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W.P_AU18_RET_NOTE) by (unfold W.P_AU18_RET_NOTE; cbn; lia).
    match type of MCT with context [MemInvAc _ _ _ _ _ _ _ _ _ ?cc] => set (cT := cc) in * end.
    (* the frame, the footprint and the invariant at mT (after the note) *)
    pose proof (AU_A18_frame.fr18_callee AI F m3 mG mT AOK S1SP SLT47 FRGG PRT) as FRT'.
    pose proof (AU_A18_frame.cells18_callee AI F mG mT _ _ _ _ AOK S1SP SLT47 PRT CLG) as CLT.
    pose proof CLT as (C168f & C232f & C360f & HNf).
    pose proof (AU_A18_frame.pslotsA_presF18 AI F m3 mT AOK S1SP SLT47 (proj1 FRT') PSL3) as PSLT.
    pose proof (AU_A18_frame.slot336A F mT PSLT) as S336.
    pose proof (H15.slot368A F mT PSLT) as S368.
    assert (FPK03 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG3)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPKC| exact FPK3]).
    pose proof (AFpZoneA.fpA_fpk_minvc AI (librepH HA) hp glob_shzA F RNG RNG3 RNG3 d6 st3 mT cT AS MCT FPK03 FP) as FPT.
    pose proof FPT as (FSTKT & _ & FIMGT & _).
    assert (RST : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG3 (ac_s1 F) 536)
      by (clear - FSTKT S1SP SLT ALS; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTKT| lia| lia]).
    assert (RIT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG3 AddrAU.d_ihdr 48)
      by (clear - FIMGT; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGT| lia| lia]).
    destruct (proj1 (MemInvAc_iff (librepH HA) hp AI glob_shzA F RNG3 d6 st3 mT cT) MCT) as (LAT & LBLT & errvT & MOT).
    pose proof MOT as (VT & _ & _ & _ & _ & HPT & LRHT & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIT & _).
    destruct (LR_IHDR _ _ _ _ _ (CLOSE_ERR _ _ _ _ _ _ LRHT)) as (ics & ISZ & ICS).
    destruct (AU_A18_libF.au18_ihdr_cells _ _ _ ISZ ICS) as (iw0 & iw8 & iw16 & iw24 & iw32 & iw36 & iw40 & iw44 & IREC).
    pose proof (AU_A18_frame.fr18_out AI F m3 mT _ _ _ _ AOK S1SP SLT47 FRT' C168f C232f C360f HNf PSC3 PSL3)
      as (PSCT & PSLTb & PR3TA).
    (* the note's D-state: dinv and the frame *)
    pose proof (AU_A18_lib.header_line_r2A_len (DslZlib.WB_OF hnv) (if eok then Z.of_N (Z.to_N em) else 0)
                  (if nok then Z.of_N (Z.to_N nm) else 0) (if cok then Z.of_N (Z.to_N cm) else 0) rcv) as LL.
    assert (PCG : d_pc (IGH.igethdr_dA dC g slot z ist hnv) <= d_fe (IGH.igethdr_dA dC g slot z ist hnv)).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MF1G) as Q1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MF1G) as Q2. clear - Q1 Q2 PCC; lia. }
    assert (OBG : d_out_bytes (IGH.igethdr_dA dC g slot z ist hnv) + 239 < 2^63).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MFG) as OB.
      destruct RM as (_ & _ & RMo). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RMo. clear - OB RMo. nia. }
    assert (DI6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d6)
      by (rewrite Ed6; apply AU_A18_lib.au18_vnote_dA_dinv; [clear - LL; lia| exact OBG| exact DIG]).
    assert (MF6' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 1 (IGH.igethdr_dA dC g slot z ist hnv) d6)
      by (rewrite Ed6; apply AU_A18_lib.au18_vnote_dA_mf; [clear - LL; lia| exact PCG]).
    assert (K1 : 0 <= 1 + (0 + 0)) by (clear; lia). assert (K2 : 0 <= 1) by (clear; lia).
    pose proof (AU_A18_lib.au18_mfA_trans (1 + (0 + 0)) 1 d (IGH.igethdr_dA dC g slot z ist hnv) d6 K1 K2 MFG MF6') as MF6.
    assert (PRAT : presFA AI F (winArmA F) m mT) by (eapply (ASpPres.presFA_trans AI); [exact PRA3| exact PR3TA]).
    pose proof (ArmReadA.rd_pre_ofA (librepH HA) hp AI glob_shzA F RNG3 d6 st3 mT cT AS MCT
                  ltac:(rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_prog _ _ _ MF6);
                        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in PLP; exact PLP)) as (WFCT & _).
    destruct (Z.eq_dec rcv 0) as [R0|RN].
    - (* ===== rc = Z_OK: the ihdr record; zt_set_ihdr ; DSL_OK ; the clamp tail with s4 = 0 ===== *)
      rewrite R0 in RCR |- *.
      replace (0 =? Z_OK) with true by reflexivity.
      apply (A_hsiteA.implMDA_run RNG3 _ (fun d0 => (DSL_OK, sd_t d0 (zt_set_ihdr (d_t d0) (fst (zt_new_head (d_t dC) g))))));
        [intros st0; reflexivity|].
      cbv beta. cbn [fst snd].
      eapply (W.au18F_s16 _ RNG3 (ac_s1 F) (V_A F) _ _ _ _ _ _ _ _ (wz (Z.of_N 18)) (wz (ac_fr F + 160))
                iw0 iw8 iw16 iw24 iw32 iw36 iw40 iw44 mT FRT fcT);
        [exact G14a| exact G14b| clear - G14e G14c; lia| exact PER| exact PNR| exact PCR
        | apply au18_cap; clear - EMR; lia| apply au18_cap; clear - NMR; lia| apply au18_cap; clear - CMR; lia
        | exact MIT| exact S336| exact C232f| exact C360f| exact S368| exact IREC| exact RST| exact RIT| |].
      + intros RNZ. exfalso. apply RNZ. reflexivity.
      + intros mR _ RECR MUR WMR MIR.
        destruct (AU_A18_inv.ihdr_keepA hp AI glob_shzA LAWS F RNG3 d6 st3 mT mR cT LAT LBLT errvT
                    (AU_A18_inv.minvo_lrT _ _ _ _ _ _ _ _ _ _ _ _ _ MOT) AS MUR WMR MIR) as (MOR & PRTR).
        assert (KPR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.keepsA mT mR
                        (fun a => ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA a)).
        { intros a Ha NA. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA in NA.
          split; [apply MUR; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia; cbn [outside]; split; [lia| exact I]|].
          intros X; apply WMR; exact X. }
        assert (IHOK6 : IGH.ihdr_okA HA (d_t d6) (fst (zt_new_head (d_t dC) g)) (Ah + 16) pe pn pc
                          (if eok then Z.of_N (Z.to_N em) else 0) (if nok then Z.of_N (Z.to_N nm) else 0)
                          (if cok then Z.of_N (Z.to_N cm) else 0))
          by (rewrite Ed6, au18_vnote_t; exact IHOK).
        pose proof (CLOSE_OK HA mT mR d6 (pws cT) LAT LBLT _ _ _ _ _ _ _ _ LRHT IHOK6
                      (au18_ihdr_apart AI F RNG3 (psa_m st3) LAT LBLT mT HPT)
                      (au18_blk_above AI F RNG3 (psa_m st3) LAT LBLT mT HPT) RECR KPR) as LRR.
        set (dR := sd_t d6 (zt_set_ihdr (d_t d6) (fst (zt_new_head (d_t dC) g)))) in *.
        assert (MCR : MemInvAc librep hp AI glob_shzA F RNG3 dR st3 mR cT).
        { apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG3 dR st3 mR cT)). exists LAT, LBLT, errvT.
          exact (minvo_of_lrT librep hp AI glob_shzA F RNG3 dR st3 mR cT LAT LBLT errvT
                   (minvo_sd_t18 AU_A18_inv.lrT hp AI glob_shzA F RNG3 d6 (zt_set_ihdr (d_t d6) (fst (zt_new_head (d_t dC) g)))
                      st3 mR cT LAT LBLT errvT MOR I
                      eq_refl eq_refl eq_refl eq_refl) LRR). }
        pose proof MOR as (VRR & _).
        pose proof (AU_A18_frame.fr18_callee AI F m3 mT mR AOK S1SP SLT47 FRT' PRTR) as FRR.
        pose proof (AU_A18_frame.cells18_callee AI F mT mR _ _ _ _ AOK S1SP SLT47 PRTR CLT) as CLR.
        pose proof CLR as (C168g & C232g & C360g & HNg).
        pose proof (AU_A18_frame.fr18_out AI F m3 mR _ _ _ _ AOK S1SP SLT47 FRR C168g C232g C360g HNg PSC3 PSL3)
          as (PSCR & PSLR & PR3RA).
        assert (PRAR : presFA AI F (winArmA F) m mR) by (eapply (ASpPres.presFA_trans AI); [exact PRA3| exact PR3RA]).
        assert (PC6 : d_pc d6 <= d_fe d6).
        { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MF6) as Q1.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MF6) as Q2. clear - Q1 Q2; lia. }
        change DSL_OK with 0.
        rewrite AU18_ACCT_clamp.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG3 cT FRT fcT WFCT mR (Z.of_N 18) 0);
          [clear; lia| clear; lia| | exact VRR| exact MIR| ].
        * split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FPT| exact PSLR].
        * change (Z.min 0 2) with 0.
          eapply (E15.exit_hnA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS 18%N F RNG RNG3 d dR st3 m mR cT 0);
            [ exact AOK | exact S1SP | exact SLT47 | exact FRMT | clear; lia | exact NOK | exact NLE | exact NSK | exact FPK03 | exact MCR
            | exact PSLR | exact PSCR | exact PRAR
            | apply au18_dinv_sd_t; exact DI6
            | apply (AU_A18_lib.au18_mfA_arm_frame (1 + (0 + 0) + 1 + 0)); [clear; lia|];
              exact (AU_A18_lib.au18_mfA_trans (1 + (0 + 0) + 1) 0 d d6 _ ltac:(clear; lia) ltac:(clear; lia) MF6
                       (au18_mfA_sd_t d6 _ PC6)) ].
    - (* ===== rc <> Z_OK: DSL_LIBERR ; the clamp tail with s4 = 1 ===== *)
      replace (rcv =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact RN).
      apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      eapply (W.au18F_s16 _ RNG3 (ac_s1 F) (V_A F) _ _ _ _ _ _ _ _ (wz (Z.of_N 18)) (wz (ac_fr F + 160))
                iw0 iw8 iw16 iw24 iw32 iw36 iw40 iw44 mT FRT fcT);
        [exact G14a| exact G14b| clear - G14e G14c; lia| exact PER| exact PNR| exact PCR
        | apply au18_cap; clear - EMR; lia| apply au18_cap; clear - NMR; lia| apply au18_cap; clear - CMR; lia
        | exact MIT| exact S336| exact C232f| exact C360f| exact S368| exact IREC| exact RST| exact RIT| |].
      + intros _.
        pose proof (minvc_swap18 (librepH HA) librep hp AI glob_shzA F RNG3 d6 st3 mT cT (CLOSE_ERR HA) MCT) as MCTL.
        change DSL_LIBERR with 1.
        rewrite AU18_ACCT_clamp.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG3 cT FRT fcT WFCT mT (Z.of_N 18) 1);
          [clear; lia| clear; lia| | exact VT| exact MIT| ].
        * split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FPT| exact PSLTb].
        * change (Z.min 1 2) with 1.
          eapply (E15.exit_hnA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS 18%N F RNG RNG3 d d6 st3 m mT cT 1);
            [ exact AOK | exact S1SP | exact SLT47 | exact FRMT | clear; lia | exact NOK | exact NLE | exact NSK | exact FPK03 | exact MCTL
            | exact PSLTb | exact PSCT | exact PRAT | exact DI6
            | apply (AU_A18_lib.au18_mfA_arm_frame (1 + (0 + 0) + 1)); [clear; lia| exact MF6] ].
      + intros mR RZ. exfalso. rewrite Z_to_bv_unsigned in RZ. unfold bv_wrap, bv_modulus in RZ.
        change (2 ^ Z.of_N 64) with (2^64) in RZ. clear - RZ RCR RN. Z.div_mod_to_equations. lia.
    Optimize Proof.
  Qed.

  Theorem hdr_AU18 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA 18%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP SLT FP [c MC] PSL PSC DI ROOM RV NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AS.
    pose proof LAWS as [_ _ GSF _ _ _ _ _ _ _ _ _ _].
    destruct (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV0 & VIM & VAB
                       & SMF0 & SMF2 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) <= 2^47)
      by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & X & _); exact X).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1SP) as VS.
    unfold ARM_STACK_A in ALS.
    destruct ROOM as [RM PLP].
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    (* ---- the accounting after the op; the op = ZArmsGen.op_inf_header; want_inf first ---- *)
    apply A_hsiteA.implMDA_bindD_cps.
    match goal with |- context [DslRunD.dtD_step ?T 18%N d] => change (DslRunD.dtD_step T 18%N d) with (zstepD 18%N d) end.
    rewrite Z18. unfold ZArmsGen.op_inf_header.
    apply A_hsiteA.implMDA_bindD_cps.
    (* ==== the machine: +0x1b70 sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_inf ==== *)
    apply A_zallocA.implMDA_prefix.
    unfold arm_regsA. rewrite <- AU18_ENTRY_arm.
    pose proof PSC as (_ & _ & _ & (j4 & P4) & _ & _ & _ & _ & _ & _ & _ & _ & Z4 & W4).
    destruct (AU_A18_libF.au18_cb32_c8 _ _ _ P4) as (w0 & r24 & HC0 & HR24).
    unfold AF.A_SCR4 in HC0.
    eapply (W.au18F_s0 _ RNG (ac_s1 F) (V_A F) w0 m FR fc);
      [lia| lia| exact MI| exact HC0| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    intros m1 HC1 MU1 WM1 MI1.
    replace (ac_s1 F + 512) with (ac_s1 F + 504 + 8) in MU1 by lia.
    set (hn := ac_s1 F + 504) in *.
    assert (MC1 : MemInvAc librep hp AI glob_shzA F RNG d s m1 c)
      by (apply (HN.minvc_hnA librep hp AI glob_shzA LR_FRAMEc GSF F RNG d s m m1 c hn AS MC MU1 WM1 MI1); unfold hn; lia).
    destruct (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m1 c) MC1) as (LA1 & LBL1 & errv1 & MO1).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ01 & SW1 & _).
    (* hn's zero shadow at m1: pscratchA's SCR4 shadow at m, the store misses the shadow band *)
    assert (HSZ1 : shz0 psegs m1 hn 8).
    { assert (HSZ : shz0 psegs m hn 8).
      { eapply (ShadowKitA.shz0_sub psegs m (ac_s1 F + AF.A_SCR4) 32 hn 8); [unfold AF.A_SCR4; lia| unfold hn, AF.A_SCR4; lia| lia
                                                                     | unfold hn, AF.A_SCR4; lia| unfold AF.A_SCR4; lia| exact Z4]. }
      unfold shz0, u8ro in *. eapply Frame.bytes_at_transport; [exact HSZ| exact MU1|].
      rewrite repeat_length. cbn [disjoint_from]. split; [| exact I].
      rewrite A_minvA.nshz_val by (unfold hn; lia). rewrite A_minvA.shadow_of_div. unfold SHB, hn.
      clear - ALO ALS AL S1SP SLT47. Z.div_mod_to_equations. lia. }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ==== want_inf(V, hn) (the ED.3 site) ==== *)
    eapply ImplAKit.implMDA_mono.
    { eapply (WISITE F RNG d s m1 c LA1 LBL1 errv1 hn).
      - exact AS.
      - exact FP.
      - exact MO1.
      - exact DI.
      - exact SMF0.
      - exact SMF3.
      - apply atraces_inA; [exact ATR| left; reflexivity].
      - exact PLP.
      - exact RM.
      - exact RV.
      - exact S1SP.
      - unfold StackA.stk_shz0 in *.
        eapply (ShadowKitA.shz0_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SZ01];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A in *; lia.
      - unfold ShadowWrA.stk_shw in *.
        eapply (ShadowKitA.shw_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SW1];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A in *; lia.
      - right. split; [reflexivity|]. split; [exists (wz 0); exact HC1|]. split; [exact HSZ1|]. unfold hn. split; lia.
      - unfold W.P_AU18_RET_WI. vm_compute. reflexivity.
      - exact FRM. }
    cbv beta. intros [w d1] st1 RNG1 ms1 [FPK1 PO1].
    unfold WI3.wiA_postA3 in PO1. cbv beta iota in PO1.
    destruct PO1 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m2 & c1 & pv
                     & -> & FRM1 & MC2 & PR12 & DI1 & MF1 & BW1 & HNC2 & HNSH2 & WRES).
    cbn [fst snd]. cbv beta.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W.P_AU18_RET_WI) by (unfold W.P_AU18_RET_WI; cbn; lia).
    assert (PVR : 0 <= pv < 2^64) by (destruct w as [[[[? ?] ?] ?]|]; [destruct WRES as (X & _); lia| lia]).
    (* ---- the frame facts so far: presFA over winHnA, hn's shadow byte, from m ---- *)
    pose proof (HN.presFA_hnA AI F RNG s LA LBL m m m1 hn AS HP MU1 WM1 ltac:(unfold hn; lia) ltac:(unfold hn; lia)) as PR01.
    assert (PRw02 : presFA AI F (H15.winHnA F) m m2).
    { eapply (ASpPres.presFA_trans AI).
      - eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m m1 PR01). intros x X. apply (H15.hnwin_hnA F hn x); [reflexivity| exact X].
      - eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m1 m2 PR12). intros x X. apply (H15.hnwin_hnA F hn x); [reflexivity| exact X]. }
    assert (KS02 : H15.bkeepA m m2 (shadow_of hn)).
    { eapply H15.bkeepA_trans; [eapply (H15.bkeepA_storeA m m1 hn MU1 WM1); unfold hn; lia|].
      exact (HNSH2 ltac:(unfold hn; lia)). }
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG1 RNG1 d1 st1 m2 c1 AS MC2 FPK1 FP) as FP1.
    pose proof FP1 as (FSTK1 & _).
    assert (PLP1 : 0 < Z.of_nat (length (d_prog d1))) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF1); unfold zlength in PLP; exact PLP).
    pose proof (H15.pslotsA_presF15 AI F m m2 AOK S1SP SLT47 PRw02 PSL) as PSL2.
    destruct w as [[[[slot hnv] z] ist]|].
    2: { (* ===== NULL: no stream; ret DSL_SKIP; +0x1b84 bnez a0 falls to the clamp tail with s4 = 2 ===== *)
      subst pv.
      destruct (HNC2 ltac:(unfold hn; lia)) as (w' & HW2 & _).
      cbv iota.
      apply A_hsiteA.implMDA_retD'.
      eapply (W.au18F_s1 _ RNG1 (V_A F) 0 m2 FR1 fc1); [lia| intros _| intros PNZ; exfalso; exact (PNZ eq_refl)].
      cbv beta. cbn [fst snd]. change DSL_SKIP with 2.
      rewrite AU18_ACCT_clamp.
      pose proof (ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG1 d1 st1 m2 c1 AS MC2 PLP1) as (WFC2 & _).
      destruct (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG1 d1 st1 m2 c1) MC2) as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (V2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG1 c1 FR1 fc1 WFC2 m2 (Z.of_N 18) 2);
        [lia| lia| | exact V2| exact MI2| ].
      - split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP1| exact PSL2].
      - change (Z.min 2 2) with 2.
        eapply (E15.exit_hnA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS 18%N F RNG RNG1 d d1 st1 m m2 c1 2);
          [ exact AOK | exact S1SP | exact SLT47 | exact FRM1 | lia | exact NOK | exact NLE | exact NSK | exact FPK1 | exact MC2
          | exact PSL2
          | exact (H15.pscratchA_hnA AI F m m2 w' AOK S1SP SLT47 PRw02 HW2 KS02 PSC)
          | exact (ASpPres.presFA_weaken AI F (H15.winHnA F) (winArmA F) m m2 PRw02 (H15.winHnA_arm F))
          | exact DI1
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.arm_frame_mfA1 d d1 MF1) ]. }
    cbv iota.
    (* ===== a stream: slot [slot] holds (z, ist) with n = hnv; the hn cell holds hnv ===== *)
    destruct WRES as (PVP & SLT' & HNR & NTH1 & PWS1).
    destruct (HNC2 ltac:(unfold hn; lia)) as (w' & HW2 & ->).
    destruct (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG1 d1 st1 m2 c1) MC2) as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2
                       & MI2 & STK2 & AUX2 & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & VH2 & PEN2).
    (* the slot word s1 + 168 (SCR1's last 8 bytes) at m, kept outside winHnA *)
    pose proof PSC as ((j1 & P1) & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m (ac_s1 F + AF.A_SCR1) [] 64 j1 [] [56%nat; 8%nat] P1 eq_refl) as SP1.
    cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in SP1.
    pose proof SP1 as [[WF1 _] _]. cbn [cells_wf cell_wf] in WF1. destruct WF1 as [_ [L8 _]].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_T0.rw_cells_app_inv m (ac_s1 F + AF.A_SCR1)
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 56 (firstn 56 j1)]
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (firstn 8 (skipn 56 j1))] SP1) as (_ & C168).
    change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 56 (firstn 56 j1)])) with 56 in C168.
    apply AU_A18_libF.au18_cb8_c8 in C168; [| exact L8].
    unfold AF.A_SCR1 in C168. replace (ac_s1 F + 112 + 56) with (ac_s1 F + 168) in C168 by lia.
    (* ==== h := dsl_zalloc(V, 80) (+0x1b80 li s4,2 ; bnez a0 ; mv s3,a0 ; li a1,80 ; mv a0,s10 ; jal dsl_zalloc) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    apply A_zallocA.implMDA_prefix.
    eapply (W.au18F_s1 _ RNG1 (V_A F) pv m2 FR1 fc1); [lia| intros PZ; lia| intros _].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    change GzHeader.SIZEOF_gz_header with (Z.to_N 80).
    eapply ImplAKit.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zalloc_siteA_r2_proof.zalloc_siteA_r2_proof RESV librep hp AI glob_shzA
                MSETF LR_FRAMEc LR_ARENA (LW.al_gs_frame _ _ LAWS) (LW.al_aci_dslc _ _ LAWS) (LW.al_aci_errno _ _ LAWS)
                ACI_GOTSTD ACI_STDC (LW.al_aci_auxv _ _ LAWS) (LW.al_aci_file _ _ LAWS) (LW.al_aci_buf _ _ LAWS)
                F RNG1 d1 st1 m2 c1 LA2 LBL2 errv2 (ac_sp F) 80 FR1 fc1).
      - exact AS.
      - exact FP1.
      - exact MO2.
      - exact RV.
      - exact STK2.
      - unfold A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK. lia.
      - lia.
      - clear - A32 S1SP. Z.div_mod_to_equations. lia.
      - unfold StackA.stk_shz0 in *.
        eapply (ShadowKitA.shz0_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SZ02];
          unfold A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *; lia.
      - lia. }
    cbv beta. intros [ok d2] st2 RNG2 ms2 [FPLE2 PO2].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zalloc_siteA_r2.zallocA_siteA_post in PO2. cbv beta iota in PO2.
    destruct PO2 as (z0 & z1 & z2 & za0 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & z3 & z4 & z5 & z6 & m3 & -> & COM3 & VH3 & RES3).
    cbn [fst snd]. cbv beta.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W.P_AU18_RET_ZH) by (unfold W.P_AU18_RET_ZH; cbn; lia).
    pose proof COM3 as (MI3 & ST3 & ERR3 & AUX3 & SOE3 & AEF3 & SO3 & PAY3 & CFG3 & SPC3 & RT3 & SZS3 & SWS3 & SZV3 & GS3 & KEEP3
                        & PR23 & ZP3).
    assert (PRw03 : presFA AI F (H15.winHnA F) m m3).
    { eapply (ASpPres.presFA_trans AI); [exact PRw02|].
      eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m2 m3 PR23). intros x X. left. exact X. }
    assert (KS03 : H15.bkeepA m m3 (shadow_of hn))
      by (eapply H15.bkeepA_trans; [exact KS02| exact (H15.hnsh_presF AI F m2 m3 AOK S1SP SLT47 PR23)]).
    pose proof (H15.hn_cell_presF AI F m2 m3 _ AOK S1SP SLT47 PR23 HW2) as HW3.
    assert (C168_3 : rw_cells psegs m3 (ac_s1 F + 168) [C8 (le_bytes_to_word (firstn 8 (skipn 56 j1)))]).
    { eapply LF.rw_cells_presFA; [exact PRw03| |exact C168]. intros a Ha.
      change (Z.of_nat _) with 8 in Ha. apply LF.aclient_stk; [lia|].
      intros [X|X]; [unfold winVA in X; lia| unfold AF.A_SCR4 in X; lia]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_r _ _ _ _ FPK1 FPLE2) as FPK2.
    destruct ok.
    2: { (* ===== refused: ret DSL_SKIP; +0x1b9c bnez a0 falls to the clamp tail (s4 = 2) ===== *)
      destruct RES3 as (-> & -> & V3 & CH3 & SCR3 & HP3 & LR3).
      pose proof (AU_A18_inv.zfalse_minvo18 librep hp AI glob_shzA LAWS F RNG1 RNG2 d1 st1 st2 m2 m3 c1 LA2 LBL2 errv2
                    (ac_sp F) MO2 AS FPLE2 COM3 VH3 V3 CH3 SCR3 HP3 LR3) as MO3.
      assert (MC3 : MemInvAc librep hp AI glob_shzA F RNG2 d1 st2 m3 c1)
        by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG2 d1 st2 m3 c1)); exists LA2, LBL2, errv2; exact MO3).
      cbn [negb].
      apply A_hsiteA.implMDA_retD'.
      pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG2 RNG2 d1 st2 m3 c1 AS MC3 FPK2 FP) as FP3.
      pose proof FP3 as (FSTK3 & _).
      eapply (AU_A18_walkG.au18G_s2a _ RNG2 (ac_s1 F) (V_A F) 0 _ m3 FR1 fc1);
        [lia| lia| lia| exact MI3| exact C168_3| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]
        | intros _| intros ? NZ; exfalso; lia].
      cbv beta. cbn [fst snd]. change DSL_SKIP with 2.
      rewrite AU18_ACCT_clamp.
      pose proof (ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG2 d1 st2 m3 c1 AS MC3 PLP1) as (WFC3 & _).
      pose proof (H15.pslotsA_presF15 AI F m m3 AOK S1SP SLT47 PRw03 PSL) as PSL3.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG2 c1 FR1 fc1 WFC3 m3 (Z.of_N 18) 2);
        [lia| lia| | exact V3| exact MI3| ].
      - split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP3| exact PSL3].
      - change (Z.min 2 2) with 2.
        eapply (E15.exit_hnA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS 18%N F RNG RNG2 d d1 st2 m m3 c1 2);
          [ exact AOK | exact S1SP | exact SLT47 | exact FRM1 | lia | exact NOK | exact NLE | exact NSK | exact FPK2 | exact MC3
          | exact PSL3
          | exact (H15.pscratchA_hnA AI F m m3 _ AOK S1SP SLT47 PRw03 HW3 KS03 PSC)
          | exact (ASpPres.presFA_weaken AI F (H15.winHnA F) (winArmA F) m m3 PRw03 (H15.winHnA_arm F))
          | exact DI1
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.arm_frame_mfA1 d d1 MF1) ]. }
    (* ===== granted: the header block (ph, Ah, 96), its payload q = Ah + 16 zeroed ===== *)
    destruct RES3 as (ph & Ah & -> & -> & ABR3 & LIVE3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & HZ3 & RA3 & RS3).
    set (dG := A_zallocA.zgrantA d1 ph (16 + 80)) in *.
    set (cG := set_arena c1 Ah (mv_live c1 + (16 + 80))) in *.
    set (LA3 := (ph, Ah, 16 + 80) :: LA2) in *.
    pose proof (AU_A18_inv.zgrant_minvo18 librep hp AI glob_shzA LAWS LR_ARENA F RNG1 RNG2 d1 st1 st2 m2 m3 c1 LA2 LBL2 errv2
                  (ac_sp F) 80 ph Ah MO2 AS FPLE2 COM3 VH3 V3 REL3 WF3 CH3 SCR3 HP3 LR3) as MO3.
    assert (ABO2 : arena_blocks_ofA d1 LA2) by (eapply A_minvA.arena_chain_blocks_ofA; exact CH2).
    assert (SUB3 : incl LA2 LA3) by (intros x Hx; right; exact Hx).
    (* the pin from d1 / c1 (igethdr_siteA_r2's pre-grant state) *)
    assert (PC1 : d_pc d1 <= d_fe d1).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MF1) as Q1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MF1) as Q2. clear - Q1 Q2; lia. }
    pose proof (pin18_grant d1 d1 c1 c1 [] ph Ah 80 (mv_live c1 + (16 + 80)) (pin18_refl d1 c1 DI1 PC1) ltac:(clear; lia) LIVE3)
      as PING.
    assert (MC3 : MemInvAc librep hp AI glob_shzA F RNG2 dG st2 m3 cG)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG2 dG st2 m3 cG)); exists LA3, LBL2, errv2; exact MO3).
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG2 RNG2 dG st2 m3 cG AS MC3 FPK2 FP) as FP3.
    pose proof FP3 as (FSTK3 & _).
    assert (PLPG : 0 < Z.of_nat (length (d_prog dG))) by exact PLP1.
    (* the four-word chain restarts at m3 (AU_A15_hn's facts there) *)
    pose proof (H15.pscratchA_hnA AI F m m3 _ AOK S1SP SLT47 PRw03 HW3 KS03 PSC) as PSC3.
    pose proof (H15.pslotsA_presF15 AI F m m3 AOK S1SP SLT47 PRw03 PSL) as PSL3.
    pose proof (ASpPres.presFA_weaken AI F (H15.winHnA F) (winArmA F) m m3 PRw03 (H15.winHnA_arm F)) as PRA3.
    pose proof PSC3 as (_ & _ & (j3 & P3) & _).
    pose proof P3 as [[WF0 _] _]. cbn [cells_wf cell_wf] in WF0. destruct WF0 as [L0 _].
    apply AU_A18_libF.au18_cb8_c8 in P3; [| exact L0].
    unfold AF.A_SCR3 in P3.
    pose proof MO3 as (_ & _ & _ & _ & _ & HP3' & _).
    (* ==== the model reads em, nm, cm (three dsl_bounded = six dsl_u8) ==== *)
    cbn [negb].
    destruct (A_hsiteS.u8DA dG) as [b0 dG1] eqn:EU0.
    destruct (A_hsiteS.u8DA dG1) as [b1 dG2] eqn:EU1.
    destruct (A_hsiteS.u8DA dG2) as [b2 dG3] eqn:EU2.
    destruct (A_hsiteS.u8DA dG3) as [b3 dG4] eqn:EU3.
    destruct (A_hsiteS.u8DA dG4) as [b4 dG5] eqn:EU4.
    destruct (A_hsiteS.u8DA dG5) as [b5 dG6] eqn:EU5.
    pose proof (pin18_u8 _ _ _ _ _ _ _ (pin18_u8 _ _ _ _ _ _ _ (pin18_u8 _ _ _ _ _ _ _ (pin18_u8 _ _ _ _ _ _ _
                  (pin18_u8 _ _ _ _ _ _ _ (pin18_u8 _ _ _ _ _ _ _ PING EU0) EU1) EU2) EU3) EU4) EU5) as PING6.
    assert (EB1 : ArmKitM1A.boundedDA 256 dG = (Z.to_N (b0 + 256 * b1) mod 257, dG2)%N)
      by (unfold ArmKitM1A.boundedDA, ArmKitM1A.u16DA; rewrite EU0, EU1; reflexivity).
    assert (EB2 : ArmKitM1A.boundedDA 128 dG2 = (Z.to_N (b2 + 256 * b3) mod 129, dG4)%N)
      by (unfold ArmKitM1A.boundedDA, ArmKitM1A.u16DA; rewrite EU2, EU3; reflexivity).
    assert (EB3 : ArmKitM1A.boundedDA 128 dG4 = (Z.to_N (b4 + 256 * b5) mod 129, dG6)%N)
      by (unfold ArmKitM1A.boundedDA, ArmKitM1A.u16DA; rewrite EU4, EU5; reflexivity).
    apply (A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_bounded Lz 256) (ArmKitM1A.boundedDA 256));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|]. rewrite EB1. cbn [fst snd].
    apply (A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_bounded Lz 128) (ArmKitM1A.boundedDA 128));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|]. rewrite EB2. cbn [fst snd].
    apply (A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_bounded Lz 128) (ArmKitM1A.boundedDA 128));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|]. rewrite EB3. cbn [fst snd].
    apply A_zallocA.implMDA_prefix.
    (* the model post-predicate as one name through the stores and the six reads (unfolded at extra18) *)
    match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ ?P _ => set (PMa := P) end.
    (* ==== +0x1b9c bnez a0 ; mv s2,a0 ; sd s3,168(s1) (walkG.au18G_s2a) ==== *)
    destruct ABR3 as (ABK3 & AN3 & AT3 & A16).
    eapply (AU_A18_walkG.au18G_s2a _ RNG2 (ac_s1 F) (V_A F) (Ah + 16) _ m3 FR1 fc1);
      [lia| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK3; lia
      | exact MI3| exact C168_3| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]
      | intros QZ; exfalso; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK3; lia| ].
    intros m4 _ C168_4 MU4 WM4 MI4.
    replace (ac_s1 F + 176) with (ac_s1 F + 168 + 8) in MU4 by lia.
    pose proof (HN.minvo_hnA librep hp AI glob_shzA LR_FRAMEc GSF F RNG2 dG st2 m3 m4 cG LA3 LBL2 errv2 (ac_s1 F + 168)
                  AS MO3 MU4 WM4 MI4 ltac:(lia) ltac:(lia)) as MO4.
    pose proof (AU_A18_inv.librep_munchA librep LR_FRAMEc LA2 LBL2 m3 m4 _ d1 (pws c1) MU4 WM4
                  (AU_A18_inv.apart_stackV AI F RNG2 (psa_m st2) LA2 LA3 LBL2 m3 [(ac_s1 F + 168, ac_s1 F + 168 + 8)] AS HP3' SUB3
                     ltac:(constructor; [left; cbn [fst snd]; lia| constructor])) LR3 ABO2) as LR4.
    pose proof (HN.presFA_hnA AI F RNG2 st2 LA3 LBL2 m3 m3 m4 (ac_s1 F + 168) AS HP3' MU4 WM4 ltac:(lia) ltac:(lia)) as PR34.
    pose proof (AU_A18_frame.fr18_store AI F m3 m3 m4 (ac_s1 F + 168) AOK S1SP SLT47 (or_introl eq_refl)
                  (AU_A18_frame.fr18_refl AI F m3) PR34 MU4 WM4) as FR4.
    assert (HW4 : rw_cells psegs m4 hn [C8 (wz hnv)]).
    { eapply Frame.rw_cells_transport; [exact HW3| exact MU4| exact WM4|].
      change (Z.of_nat (cells_size [C8 (wz hnv)])) with 8. cbn [disjoint_from]. unfold hn. split; [lia| exact I]. }
    assert (P3_4 : rw_cells psegs m4 (ac_s1 F + 360) [C8 (le_bytes_to_word j3)]).
    { eapply Frame.rw_cells_transport; [exact P3| exact MU4| exact WM4|].
      change (Z.of_nat (cells_size [C8 (le_bytes_to_word j3)])) with 8. cbn [disjoint_from]. split; [lia| exact I]. }
    pose proof MO4 as (_ & _ & _ & _ & _ & HP4 & _).
    (* ==== +0x1bac sd s6,360(s1) ; mv a0,s10 ; jal dsl_u8 (walkG.au18G_s2b) ==== *)
    eapply (AU_A18_walkG.au18G_s2b _ RNG2 (ac_s1 F) (V_A F) _ m4 FR1 fc1);
      [lia| lia| exact MI4| exact P3_4| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]| ].
    intros m5 C360_5 MU5 WM5 MI5.
    replace (ac_s1 F + 368) with (ac_s1 F + 360 + 8) in MU5 by lia.
    pose proof (HN.minvo_hnA librep hp AI glob_shzA LR_FRAMEc GSF F RNG2 dG st2 m4 m5 cG LA3 LBL2 errv2 (ac_s1 F + 360)
                  AS MO4 MU5 WM5 MI5 ltac:(lia) ltac:(lia)) as MO5.
    pose proof (AU_A18_inv.librep_munchA librep LR_FRAMEc LA2 LBL2 m4 m5 _ d1 (pws c1) MU5 WM5
                  (AU_A18_inv.apart_stackV AI F RNG2 (psa_m st2) LA2 LA3 LBL2 m4 [(ac_s1 F + 360, ac_s1 F + 360 + 8)] AS HP4 SUB3
                     ltac:(constructor; [left; cbn [fst snd]; lia| constructor])) LR4 ABO2) as LR5.
    pose proof (HN.presFA_hnA AI F RNG2 st2 LA3 LBL2 m4 m4 m5 (ac_s1 F + 360) AS HP4 MU5 WM5 ltac:(lia) ltac:(lia)) as PR45.
    pose proof (AU_A18_frame.fr18_store AI F m3 m4 m5 (ac_s1 F + 360) AOK S1SP SLT47
                  (or_intror (or_intror (or_introl eq_refl))) FR4 PR45 MU5 WM5) as FR5.
    assert (HW5 : rw_cells psegs m5 hn [C8 (wz hnv)]).
    { eapply Frame.rw_cells_transport; [exact HW4| exact MU5| exact WM5|].
      change (Z.of_nat (cells_size [C8 (wz hnv)])) with 8. cbn [disjoint_from]. unfold hn. split; [lia| exact I]. }
    assert (C168_5 : rw_cells psegs m5 (ac_s1 F + 168) [C8 (wz pv)]).
    { eapply Frame.rw_cells_transport; [exact C168_4| exact MU5| exact WM5|].
      change (Z.of_nat (cells_size [C8 (wz pv)])) with 8. cbn [disjoint_from]. split; [lia| exact I]. }
    (* ==== the six dsl_u8 calls (u8step18) and the walk between them (au18F_s3 .. s7) ==== *)
    assert (PU0 : d_prog dG1 = d_prog dG) by (unfold A_hsiteS.u8DA in EU0; destruct (d_fe dG <=? d_pc dG); inversion EU0; reflexivity).
    assert (PU1 : d_prog dG2 = d_prog dG1) by (unfold A_hsiteS.u8DA in EU1; destruct (d_fe dG1 <=? d_pc dG1); inversion EU1; reflexivity).
    assert (PU2 : d_prog dG3 = d_prog dG2) by (unfold A_hsiteS.u8DA in EU2; destruct (d_fe dG2 <=? d_pc dG2); inversion EU2; reflexivity).
    assert (PU3 : d_prog dG4 = d_prog dG3) by (unfold A_hsiteS.u8DA in EU3; destruct (d_fe dG3 <=? d_pc dG3); inversion EU3; reflexivity).
    assert (PU4 : d_prog dG5 = d_prog dG4) by (unfold A_hsiteS.u8DA in EU4; destruct (d_fe dG4 <=? d_pc dG4); inversion EU4; reflexivity).
    #[local] Ltac rpc R := unfold R; cbn; lia.
    eapply (u8step18 F RNG2 dG d1 st2 m5 cG LA3 LA2 LBL2 errv2 W.P_AU18_RET_U0);
      [exact AOK| exact FP3| exact MO5| exact SUB3| exact LR5| exact ABO2| exact PLPG| rpc W.P_AU18_RET_U0| rpc W.P_AU18_RET_U0| ].
    intros m6 y1 y11 y12 y13 y14 y15 MO6 LR6 PR56 BR0 KB56. rewrite EU0 in MO6, BR0 |- *. cbn [fst snd] in MO6, BR0 |- *.
    pose proof (AU_A18_frame.fr18_callee AI F m3 m5 m6 AOK S1SP SLT47 FR5 PR56) as FR6.
    eapply (W.au18F_s3 _ RNG2 (V_A F) m6 FR1 fc1).
    eapply (u8step18 F RNG2 dG1 d1 st2 m6 _ LA3 LA2 LBL2 errv2 W.P_AU18_RET_U1);
      [exact AOK| exact FP3| exact MO6| exact SUB3| exact LR6| exact ABO2| rewrite PU0; exact PLPG| rpc W.P_AU18_RET_U1| rpc W.P_AU18_RET_U1| ].
    intros m7 y1' y11' y12' y13' y14' y15' MO7 LR7 PR67 BR1 KB67. rewrite EU1 in MO7, BR1 |- *. cbn [fst snd] in MO7, BR1 |- *.
    pose proof (AU_A18_frame.fr18_callee AI F m3 m6 m7 AOK S1SP SLT47 FR6 PR67) as FR7.
    pose proof FP3 as (_ & _ & FIMG3 & _).
    pose proof MO7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _).
    (* +0x1bc4: extra_max := (b0 + 256 b1) mod 257 -> s8 ; dsl_u8 *)
    eapply (W.au18F_s4 _ RNG2 (V_A F) b0 b1 m7 FR1 fc1); [exact MI7| lia| lia| exact FIMG3| intros y11a y12a].
    eapply (u8step18 F RNG2 dG2 d1 st2 m7 _ LA3 LA2 LBL2 errv2 W.P_AU18_RET_U2);
      [exact AOK| exact FP3| exact MO7| exact SUB3| exact LR7| exact ABO2| rewrite PU1, PU0; exact PLPG
      | rpc W.P_AU18_RET_U2| rpc W.P_AU18_RET_U2| ].
    intros m8 y1b y11b y12b y13b y14b y15b MO8 LR8 PR78 BR2 KB78. rewrite EU2 in MO8, BR2 |- *. cbn [fst snd] in MO8, BR2 |- *.
    pose proof (AU_A18_frame.fr18_callee AI F m3 m7 m8 AOK S1SP SLT47 FR7 PR78) as FR8.
    (* +0x1bf4: s6 := b2 ; dsl_u8 *)
    eapply (W.au18F_s5 _ RNG2 (V_A F) m8 FR1 fc1).
    eapply (u8step18 F RNG2 dG3 d1 st2 m8 _ LA3 LA2 LBL2 errv2 W.P_AU18_RET_U3);
      [exact AOK| exact FP3| exact MO8| exact SUB3| exact LR8| exact ABO2| rewrite PU2, PU1, PU0; exact PLPG
      | rpc W.P_AU18_RET_U3| rpc W.P_AU18_RET_U3| ].
    intros m9 y1c y11c y12c y13c y14c y15c MO9 LR9 PR89 BR3 KB89. rewrite EU3 in MO9, BR3 |- *. cbn [fst snd] in MO9, BR3 |- *.
    pose proof (AU_A18_frame.fr18_callee AI F m3 m8 m9 AOK S1SP SLT47 FR8 PR89) as FR9.
    (* +0x1c00: s5 := b3 ; dsl_u8 *)
    eapply (W.au18F_s6 _ RNG2 (V_A F) m9 FR1 fc1).
    eapply (u8step18 F RNG2 dG4 d1 st2 m9 _ LA3 LA2 LBL2 errv2 W.P_AU18_RET_U4);
      [exact AOK| exact FP3| exact MO9| exact SUB3| exact LR9| exact ABO2| rewrite PU3, PU2, PU1, PU0; exact PLPG
      | rpc W.P_AU18_RET_U4| rpc W.P_AU18_RET_U4| ].
    intros m10 y1d y11d y12d y13d y14d y15d MO10 LR10 PR910 BR4 KB910. rewrite EU4 in MO10, BR4 |- *. cbn [fst snd] in MO10, BR4 |- *.
    pose proof (AU_A18_frame.fr18_callee AI F m3 m9 m10 AOK S1SP SLT47 FR9 PR910) as FR10.
    (* +0x1c0c: s3 := b4 ; dsl_u8 *)
    eapply (W.au18F_s7 _ RNG2 (V_A F) m10 FR1 fc1).
    eapply (u8step18 F RNG2 dG5 d1 st2 m10 _ LA3 LA2 LBL2 errv2 W.P_AU18_RET_U5);
      [exact AOK| exact FP3| exact MO10| exact SUB3| exact LR10| exact ABO2| rewrite PU4, PU3, PU2, PU1, PU0; exact PLPG
      | rpc W.P_AU18_RET_U5| rpc W.P_AU18_RET_U5| ].
    intros m11 y1e y11e y12e y13e y14e y15e MO11 LR11 PR1011 BR5 KB1011. rewrite EU5 in MO11, BR5 |- *. cbn [fst snd] in MO11, BR5 |- *.
    pose proof (AU_A18_frame.fr18_callee AI F m3 m10 m11 AOK S1SP SLT47 FR10 PR1011) as FR11.
    (* the four words' cells at m5 (232 from pscratchA at m3), then through the six calls *)
    pose proof PSC3 as (_ & (j2 & P2) & _).
    pose proof P2 as [[WF2' _] _]. cbn [cells_wf cell_wf] in WF2'. destruct WF2' as [L2' _].
    apply AU_A18_libF.au18_cb8_c8 in P2; [| exact L2']. unfold AF.A_SCR2 in P2.
    assert (P2_4 : rw_cells psegs m4 (ac_s1 F + 232) [C8 (le_bytes_to_word j2)]).
    { eapply Frame.rw_cells_transport; [exact P2| exact MU4| exact WM4|].
      change (Z.of_nat (cells_size [C8 (le_bytes_to_word j2)])) with 8. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (P2_5 : rw_cells psegs m5 (ac_s1 F + 232) [C8 (le_bytes_to_word j2)]).
    { eapply Frame.rw_cells_transport; [exact P2_4| exact MU5| exact WM5|].
      change (Z.of_nat (cells_size [C8 (le_bytes_to_word j2)])) with 8. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (CL5 : AU_A18_frame.cells18 F m5 (wz pv) (le_bytes_to_word j2) (wz (Z.of_N 18)) (wz hnv))
      by (unfold AU_A18_frame.cells18, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4; unfold hn in HW5;
          split; [exact C168_5|]; split; [exact P2_5|]; split; [exact C360_5| exact HW5]).
    pose proof (AU_A18_frame.cells18_callee AI F m5 m6 _ _ _ _ AOK S1SP SLT47 PR56 CL5) as CL6.
    pose proof (AU_A18_frame.cells18_callee AI F m6 m7 _ _ _ _ AOK S1SP SLT47 PR67 CL6) as CL7.
    pose proof (AU_A18_frame.cells18_callee AI F m7 m8 _ _ _ _ AOK S1SP SLT47 PR78 CL7) as CL8.
    pose proof (AU_A18_frame.cells18_callee AI F m8 m9 _ _ _ _ AOK S1SP SLT47 PR89 CL8) as CL9.
    pose proof (AU_A18_frame.cells18_callee AI F m9 m10 _ _ _ _ AOK S1SP SLT47 PR910 CL9) as CL10.
    pose proof (AU_A18_frame.cells18_callee AI F m10 m11 _ _ _ _ AOK S1SP SLT47 PR1011 CL10) as CL11.
    (* ==== the three conditional buffers: extra18, name18, comm18 ==== *)
    unfold PMa. clear PMa.
    eapply (extra18 F RNG2 dG6 d1 st2 m3 m11 _ [(ph, Ah, 16 + 80)] LA2 LBL2 errv2 b0 b1 _ _ _ _ _ _ FR1 fc1);
      [exact AOK| exact S1SP| exact SLT47| exact FP3| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]
      | exact RV| exact MO11| exact LR11| exact ABO2| exact FR11| exact CL11| lia| lia| ].
    intros eok em dE sE RNGE mE cE LAgE pe yE1 yE5 yE6 yE7 yE10 yE11 yE12 yE13 yE14 yE15 yE16 yE17 yE28 yE29 yE30 yE31
           EEM FPLEE MOE LRE FRE CLE KBE OUTE.
    assert (EMR : 0 <= em < 257) by (rewrite EEM; apply Z.mod_pos_bound; reflexivity).
    assert (EPE : exists preE, LAgE = preE ++ LA2 /\ In (ph, Ah, 16 + 80) preE /\ pin18 dE d1 cE c1 preE).
    { destruct OUTE as [(_ & -> & -> & -> & _)|(_ & _ & p & A & -> & -> & -> & _ & _ & LV & _)].
      - exists [(ph, Ah, 16 + 80)]. split; [reflexivity|]. split; [left; reflexivity| exact PING6].
      - exists ((p, A, 16 + em) :: [(ph, Ah, 16 + 80)]). split; [reflexivity|]. split; [right; left; reflexivity|].
        apply pin18_grant; [exact PING6| clear - EMR; lia| exact LV]. }
    destruct EPE as (preE & -> & HBE & PINE).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_r _ _ _ _ FPK2 FPLEE) as FPKE.
    assert (MCE : MemInvAc librep hp AI glob_shzA F RNGE dE sE mE cE)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNGE dE sE mE cE)); exists (preE ++ LA2), LBL2, errv2; exact MOE).
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNGE RNGE dE sE mE cE AS MCE FPKE FP) as FPE.
    eapply (name18 F RNGE dE d1 sE m3 mE cE preE LA2 LBL2 errv2 b2 b3 _ _ FR1 fc1);
      [exact AOK| exact S1SP| exact SLT47| exact FPE| exact RV| exact MOE| exact LRE| exact ABO2| exact FRE| lia| lia| ].
    intros nok nm dN sN RNGN mN cN LAgN pn yN1 yN5 yN6 yN7 yN10 yN11 yN12 yN13 yN14 yN15 yN16 yN17 yN28 yN29 yN30 yN31
           ENM FPLEN MON LRN FRN PRN KBN OUTN.
    assert (NMR : 0 <= nm < 129) by (rewrite ENM; apply Z.mod_pos_bound; reflexivity).
    assert (EPN : exists preN, LAgN = preN ++ LA2 /\ incl preE preN /\ pin18 dN d1 cN c1 preN).
    { destruct OUTN as [(_ & -> & -> & -> & _)|(_ & _ & p & A & -> & -> & -> & _ & _ & LV & _)].
      - exists preE. split; [reflexivity|]. split; [apply incl_refl| exact PINE].
      - exists ((p, A, 16 + nm) :: preE). split; [reflexivity|]. split; [intros x Hx; right; exact Hx|].
        apply pin18_grant; [exact PINE| clear - NMR; lia| exact LV]. }
    destruct EPN as (preN & -> & SUBN & PINN).
    pose proof (AU_A18_frame.cells18_callee AI F mE mN _ _ _ _ AOK S1SP SLT47 PRN CLE) as CLN.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_r _ _ _ _ FPKE FPLEN) as FPKN.
    assert (MCN : MemInvAc librep hp AI glob_shzA F RNGN dN sN mN cN)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNGN dN sN mN cN)); exists (preN ++ LA2), LBL2, errv2; exact MON).
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNGN RNGN dN sN mN cN AS MCN FPKN FP) as FPN.
    eapply (comm18 F RNGN dN d1 sN m3 mN cN preN LA2 LBL2 errv2 b4 b5 _ _ FR1 fc1);
      [exact AOK| exact S1SP| exact SLT47| exact FPN| exact RV| exact MON| exact LRN| exact ABO2| exact FRN| lia| lia| ].
    intros cok cm dC sC RNGC mC cC LAgC pc yC1 yC5 yC6 yC7 yC10 yC11 yC12 yC13 yC14 yC15 yC16 yC17 yC28 yC29 yC30 yC31
           ECM FPLEC MOC LRC FRC PRC KBC OUTC.
    assert (CMR : 0 <= cm < 129) by (rewrite ECM; apply Z.mod_pos_bound; reflexivity).
    assert (EPC : exists preC, LAgC = preC ++ LA2 /\ incl preN preC /\ pin18 dC d1 cC c1 preC).
    { destruct OUTC as [(_ & -> & -> & -> & _)|(_ & _ & p & A & -> & -> & -> & _ & _ & LV & _)].
      - exists preN. split; [reflexivity|]. split; [apply incl_refl| exact PINN].
      - exists ((p, A, 16 + cm) :: preN). split; [reflexivity|]. split; [intros x Hx; right; exact Hx|].
        apply pin18_grant; [exact PINN| clear - CMR; lia| exact LV]. }
    destruct EPC as (preC & -> & SUBC & PINC).
    pose proof (AU_A18_frame.cells18_callee AI F mN mC _ _ _ _ AOK S1SP SLT47 PRC CLN) as CLC.
    (* the header's zeroed payload from m3 to mC *)
    assert (HB3 : In (ph, Ah, 16 + 80) LA3) by (left; reflexivity).
    destruct (AU_A18_inv.blk_far_stackV AI F RNG2 (psa_m st2) LA3 LBL2 m3 (ph, Ah, 16 + 80) AS HP3' HB3) as (HF1 & HF2 & HF3).
    unfold ab3_addr, ab3_size in HF1, HF2, HF3. cbn [fst snd] in HF1, HF2, HF3.
    assert (HZS : Z.of_nat (cells_size [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]) = 80) by reflexivity.
    assert (HZ5 : rw_cells psegs m5 (Ah + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
    { eapply Frame.rw_cells_transport; [| exact MU5| exact WM5| rewrite HZS; cbn [disjoint_from]; split; [clear - HF1 ALS S1SP; lia| exact I]].
      eapply Frame.rw_cells_transport; [exact HZ3| exact MU4| exact WM4| rewrite HZS; cbn [disjoint_from]; split; [clear - HF1 ALS S1SP; lia| exact I]]. }
    assert (HZB : forall LAx, In (ph, Ah, 16 + 80) LAx -> In (ph, Ah, 16 + 80) LAx /\ ab3_addr (ph, Ah, 16 + 80) <= Ah + 16
                  /\ Ah + 16 + Z.of_nat (cells_size [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])
                     <= ab3_addr (ph, Ah, 16 + 80) + ab3_size (ph, Ah, 16 + 80)).
    { intros LAx H. split; [exact H|]. rewrite HZS. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    destruct (HZB _ HB3) as (_ & HZB1 & HZB2).
    pose proof (KB1011 _ _ _ HB3 HZB1 HZB2 (KB910 _ _ _ HB3 HZB1 HZB2 (KB89 _ _ _ HB3 HZB1 HZB2 (KB78 _ _ _ HB3 HZB1 HZB2
                  (KB67 _ _ _ HB3 HZB1 HZB2 (KB56 _ _ _ HB3 HZB1 HZB2 HZ5)))))) as HZ11.
    pose proof (KBE _ _ _ HB3 HZB1 HZB2 HZ11) as HZE.
    pose proof (KBN _ _ _ ltac:(apply in_or_app; left; exact HBE) HZB1 HZB2 HZE) as HZN.
    pose proof (KBC _ _ _ ltac:(apply in_or_app; left; apply SUBN; exact HBE) HZB1 HZB2 HZN) as HZC.
    (* ==== from the fill entry on: fill18 (     split) ==== *)
    exact (fill18 F RNG d m s0 RNGN RNGC RNGE d1 _ dE dN dC sE sN sC m3 mE mN mC _ c1 cE cN cC LA2 LBL2 preE preN preC errv2
             ph Ah eok nok cok em nm cm pe pn pc b0 b1 b2 b3 b4 b5 slot z ist hnv pv FR1 fc1
             yC1 yC5 yC6 yC7 yC10 yC11 yC12 yC13 yC14 yC15 yC16 yC17 yC28 yC29 yC30 yC31
             AOK AS S1SP SLT SLT47 FP SMF0 SMF3 NOK NLE NSK RM PLP FRM1 ABK3 HF1 ABO2 BR0 BR1 BR2 BR3 BR4 BR5 EEM ENM ECM EMR NMR CMR
             CLC FPKN FPLEC FRC HBE HZC KBC KBN LRC MF1 MOC MOE MON NTH1 OUTE OUTN OUTC PC1 PINC PRA3 PSC3 PSL3 PVR PWS1 SLT'
             SUBC SUBN).
  Qed.
End ArmAU18P.

(* ====================================================================== *)
(** ** the row statement Seg.AU_A18.AU_A18_stmt at the AU instance (AU_A15_proof's RA-1 ed.2 form): librep :=
    LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, librepH := LibRepA.librepAH (same four),
    hp := LibRepA.hpA. hdr_AU18 there; its library laws from the representation laws RL (LibRepAP.LIB_LAWS_A_ok); CLOSE_ERR
    by definition (librepA = exists HA, librepAH HA); every site hypothesis is its published statement at the instance;
    CLOSE_OK (the site file's igethdr_close_okA at the instance) is the one law kept as a hypothesis; lifted by
    ArmBudA.arm_stmtAxB_of0 *)
(* ====================================================================== *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation LIBAH := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAH
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section ArmAU18I.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  Hypothesis Z18 : zstepD 18%N = ZArmsGen.op_inf_header (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis RL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis WISITE : WI3.want_inf_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  Hypothesis IGHSITE : IGH.igethdr_siteA_r2_stmt LIBA LIBAH HPA AI glob_shzA.
  Hypothesis NSITE_H : forall HA, NS.note_siteA_r2_stmt (LIBAH HA) HPA AI glob_shzA.
  Hypothesis CLOSE_OK : IGH.igethdr_close_okA LIBA LIBAH.
  Hypothesis BK18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 18%N.
  Hypothesis BKK18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 18%N.

  Theorem AU_A18_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A18.AU_A18_stmt
                           RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _ RL) as LL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A18.AU_A18_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK18| exact BKK18|].
    eapply (hdr_AU18 RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA LIBAH HPA AI glob_shzA);
      first [ exact Z18 | exact LAWS | exact MSETF | exact ACI_GOTSTD | exact ACI_STDC | exact WISITE | exact IGHSITE
            | exact NSITE_H | exact CLOSE_OK
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_frameA _ _ LL)
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_vmA _ _ LL)
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_arenaA _ _ LL)
            | exact (fun m d ps LA LBL H => proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_staticsA _ _ LL m d ps LA LBL H)))
            | exact (fun HA m d ps LA LBL (H : LIBAH HA m d ps LA LBL) => ex_intro _ HA H) ].
  Qed.
End ArmAU18I.
