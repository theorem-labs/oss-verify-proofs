(*                     (api r2          PLAIN, pin            , lps         ): the machine pieces of ARM 18 (OP_INF_HEADER)
   INLINED in target_run on r2,                 11-15 text                             (              ,           ) with the
   r2 offsets, the r2 frame (Tr2/PSpFrame: V = SPF + 520, hn = SPF + 280, frame 1328) and the r2 registers.
   Read off the r2 plain pin's target_run (                               , symbol + offset only).
   THIS TEXT: the addresses, the shared helpers and the first piece. The other pieces:
     A18_grant.v  +0xddc the NULL test, the header's live-cap compare, malloc ; +0xe18 memset, the chain link
     A18_rd.v     +0xe54 .. +0x2b60 the six operand bytes (three u16, zero past the frame end), seven paths
     A18_opt.v    +0x2b60 .. +0x38d4 em = u16 % 257, nm = u16 % 129, cm = u16 % 129 and their three conditional
                  inlined zallocs
     A18_tl.v     +0x38d4 the header's fields, inflateGetHeader ; the note ; the ihdr record ; j +0x3acc
     +0xdcc sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_inf                                 (oih_s0)
   The 11-15 helpers of P_u16_u64 / PA_mut / P_aflag (obyte, u16_fun, u16_val, u16_pc, u8_pre) are image-free definitions
   of image-dependent 11-15 modules not built for r2; they are restated here word for word (same bodies).
   RAW MACHINE LEVEL: no model, no invariant, no Section. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Export P_u16_u64 P_aflag PA_mut.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_IH_ENTRY : Z := (addr! (AddrP.f_target_run + 0xdcc)).      (** = P_ARM_ENTRY 18 *)
Definition P_IH_RET_WI : Z := (addr! (AddrP.f_target_run + 0xddc)).     (** ra of the jal want_inf *)
Definition P_IH_RET_MAL0 : Z := (addr! (AddrP.f_target_run + 0xe18)).   (** ra of the header's jal tramp_alloc_raw_malloc *)
Definition P_IH_RET_MS0 : Z := (addr! (AddrP.f_target_run + 0xe30)).    (** ra of the header's jal memset *)
Definition P_IH_RD0 : Z := (addr! (AddrP.f_target_run + 0xe54)).        (** the first operand byte's test (bltu a3,a2) *)
Definition P_IH_MOD0 : Z := (addr! (AddrP.f_target_run + 0x2b60)).      (** em := u16 % 257 (auipc ; ld a2 = C257) *)
Definition P_IH_RET_MAL1 : Z := (addr! (AddrP.f_target_run + 0x31c0)).  (** ra of the extra buffer's jal malloc *)
Definition P_IH_RET_MS1 : Z := (addr! (AddrP.f_target_run + 0x31d4)).   (** ra of the extra buffer's jal memset *)
Definition P_IH_MOD1 : Z := (addr! (AddrP.f_target_run + 0x37b8)).      (** nm := u16 % 129 (auipc ; ld s5 = C129) *)
Definition P_IH_AL2 : Z := (addr! (AddrP.f_target_run + 0x37f4)).       (** the name buffer's grant (sd s6,64(sp)) *)
Definition P_IH_RET_MAL2 : Z := (addr! (AddrP.f_target_run + 0x3808)).  (** ra of the name buffer's jal malloc *)
Definition P_IH_RET_MS2 : Z := (addr! (AddrP.f_target_run + 0x381c)).   (** ra of the name buffer's jal memset *)
Definition P_IH_MOD2 : Z := (addr! (AddrP.f_target_run + 0x3850)).      (** cm := u16 % 129 (or a0,s11,s6) *)
Definition P_IH_RET_MAL3 : Z := (addr! (AddrP.f_target_run + 0x3894)).  (** ra of the comment buffer's jal malloc *)
Definition P_IH_RET_MS3 : Z := (addr! (AddrP.f_target_run + 0x38a8)).   (** ra of the comment buffer's jal memset *)
Definition P_IH_FILL : Z := (addr! (AddrP.f_target_run + 0x38d4)).      (** the header's fields (add s2,s1,16) *)
Definition P_IH_RET_GH : Z := (addr! (AddrP.f_target_run + 0x3924)).    (** ra of the jal inflateGetHeader *)
Definition P_IH_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x3950)).  (** ra of the jal dsl_note (the header line) *)
Definition P_IH_FMT : Z := AddrP.a_target_run_87.   (** "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d\n" *)
Definition P_IH_C257 : Z := AddrP.a_target_run_62.  (** the rodata word 0x00ff00ff00ff0100: x / 257 = mulhu x C257 *)
Definition P_IH_C129 : Z := AddrP.a_target_run_86.  (** the rodata word 0x01fc07f01fc07f02: x / 129 = mulhu x C129 *)

Lemma P_IH_ENTRY_arm : P_IH_ENTRY = P_ARM_ENTRY 18.
Proof. vm_compute. reflexivity. Qed.

(** the operand helpers: obyte / u16_fun from the r2 Tr2/Sp/P_u16_u64, u8_pre from Tr2/Sp/P_aflag (      ), u16_val /
    u16_pc from Tr2/Sp/PA_mut (           ), all in       (     no copies) *)

(** V after one, two, three inline u16 reads (dsl_bounded's u16: two bytes, each 0 past the frame end) *)
Definition vr1IH (v : vmc) (P : list byte) : vmc := set_pc v (u16_pc v P).
Definition vr2IH (v : vmc) (P : list byte) : vmc := vr1IH (vr1IH v P) P.
Definition vr3IH (v : vmc) (P : list byte) : vmc := vr1IH (vr2IH v P) P.

(** the inline operand reads (11-15 P_infhdrO_head.ofunIH1 / ofunIH, unchanged) *)
Ltac ofunIH1 :=
  repeat match goal with
  | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
                                   | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
  end; cbn [fst snd mv_pc mv_frame_end set_pc].
Ltac ofunIH := unfold vr3IH, vr2IH, vr1IH, u16_val, u16_pc, u16_fun, obyte;
  do 8 ofunIH1; rewrite ?Z.add_0_r, ?Z.mul_0_r, ?Z.add_0_r;
  repeat match goal with |- context [?a + ?b + ?c] => is_Zlit b; is_Zlit c; let e := eval vm_compute in (b + c) in
                           replace (a + b + c) with (a + e) by lia end.

(** the byte facts nth_error_in leaves (zbyte_at P i = bv_unsigned b), all rewritten *)
Ltac zbIH := repeat match goal with H : zbyte_at _ _ = _ |- _ => progress rewrite H end.

Lemma land_ones64_IH : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx.
Qed.

(** zstep leaves `sll r,r,8` of a byte as a land with the all-ones mask *)
Lemma shl8_IH : forall h, 0 <= h < 256 -> Z.land (Z.shiftl h 8) 18446744073709551615 = 256 * h.
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2 by lia. rewrite land_ones64_IH by lia. lia.
Qed.

(** the fresh zeroed (16 + n)-byte block as two header words + the n-byte payload *)
Lemma zero_block_splitIH : forall m A n, 0 <= n ->
  rw_cells psegs m A [CB (Z.to_nat (16 + n)) (repeat (Z_to_bv 8 0) (Z.to_nat (16 + n)))] ->
  rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
  /\ rw_cells psegs m (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
Proof.
  intros m A n N0 H0.
  assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
                                  ++ [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
  { eapply rw_cells_recast; [exact H0| | |].
    - cbn. repeat split; try reflexivity. apply repeat_length.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. rewrite <- !repeat_app. f_equal. lia.
    - cbn [cells_size csize app]. lia. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
Qed.

(** +0xdcc: hn := 0 at sp + 280 ; want_inf(V, &hn) *)
Lemma oih_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 280) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 0)] -> munch [(SP + 280, SP + 288)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 (SP + 280)) x12 x13
                      x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_want_inf) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold P_IH_ENTRY, P_IH_RET_WI in *.
  pose proof (munch_refl [(SP + 280, SP + 288)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.
