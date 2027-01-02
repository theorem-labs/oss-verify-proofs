(*                       target_run segment P_A19 = ARM 19 (inf_prime) on the frozen r2 build          (PLAIN pin            ,
   lps         ), proof of Tr2/Seg/P_A19.P_A19_stmt (arm_stmtPxB 19).
   Route: the 11-15 proof         D17b/DP/Sp/P_primeO.v (Section Arm19O, prime_O) and P_primeO_head.v (op19_s0 .. op19_s3),
   read from their plain-tactic sources in w2 D17b/DP/Sp; the same steps with the r2 offsets, frame and registers.
   The r2 arm (symbol + offset only; read off the frozen plain pin by             ):
     target_run+0x1054  add a0,sp,520 ; li a1,0 ; jal want_inf                                      (a19_s0)
     target_run+0x1060  the bits byte inline (b mod 19 by clang's reciprocal, then - 1, into s0) and the value's two bytes
                        inline (lo in a3, hi << 8 in s1) through +0x1b88 .. +0x1bd0; sd s3,264(sp) (the op, at +0x1ba4);
                        the NULL test (to +0x2470); or s1,s1,a3 ; mv a1,s0 ; mv a2,s1 ; jal inflatePrime   (a19_s1)
     target_run+0x1be4  mv s2,a0 ; the fmt (AddrP.a_target_run_32) ; add a0,sp,520 ; mv a2,s0 ; mv a3,s1 ; mv a4,s2 ;
                        jal dsl_note                                                                  (a19_s2)
     target_run+0x1c04  snez s11,s2 ; j +0x3960                                                       (a19_s3)
     target_run+0x3960 (generic, rc in s11) and target_run+0x2470 (SKIP, rc 2): the accounting tail, row P_H1_ACCT, taken as
                              's site statements acct_post_t3788b_r2 / acct_post_t26c0_r2 (RULING R3.5; proved by       ).
   11-15 -> r2: V SPF+536 -> SPF+520; op word SPF+288 -> SPF+264; SKIP +0x26c0 -> +0x2470; generic +0x3788 -> +0x3960.
   Structure: the walk pieces a19_s0 .. a19_s3; local pure lemmas (RULING    , each named and sourced as in 11-15); the core
   prime_O_r2 : Tr2/ArmStmtP.arm_stmtP .. 19 (11-15 prime_O); the top P_A19_proof : P_A19_stmt by ArmBud_r2.arm_stmtPxB_of0 (   ).
   Section Arm19r2 Hypotheses (the 11-15 Arm19O Hypotheses carried to r2,         R1     R3 R7    ; sources in each comment):
   LR_FRAME, LR_VM, TW, want_inf_site_stmtO_r2, inflatePrime_siteP_r2, note_siteG_r2, acct_post_t3788b_r2, acct_post_t26c0_r2,
   Z19, BK19, BKK19. librep / hp / zstepD / zkill_* / zser_* stay free (R7). Print Assumptions P_A19_proof: the 13 kernel
   primitives (PrimInt63 / PrimString / PrimArray) only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Znumtheory.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Bytes Mem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A19.
(* the core (       image-free 11-15 modules; w2: the r2 frame library;                the shared site statements,     root) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad KitFacts ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.   (* not imported: Printf_model.dir has a field d_t *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_inf_site_stmtO_r2 inflatePrime_siteP_r2 note_siteG_r2
     acct_tailK_r2 acct_post_r2 ArmBud_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** r2 code points of arm 19 (symbol + offset)                         *)
(* ===================================================================== *)
Definition P19_ENTRY : Z := (addr! (AddrP.f_target_run + 0x1054)).        (** = P_ARM_ENTRY 19 *)
Definition P19_RET_WI : Z := (addr! (AddrP.f_target_run + 0x1060)).       (** ra of the jal want_inf *)
Definition P19_RET_IPRIME : Z := (addr! (AddrP.f_target_run + 0x1be4)).   (** ra of the jal inflatePrime *)
Definition P19_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x1c04)).     (** ra of the jal dsl_note *)
Definition P19_T3960 : Z := (addr! (AddrP.f_target_run + 0x3960)).        (** the generic pre-tail (rc in s11) *)
Definition P19_T2470 : Z := (addr! (AddrP.f_target_run + 0x2470)).        (** the SKIP pre-tail (rc 2) *)
Definition P19_WANT_INF : Z := AddrP.f_want_inf.
Definition P19_INFLATEPRIME : Z := AddrP.f_inflatePrime.
Definition P19_NOTE : Z := AddrP.f_dsl_note.
Definition P19_FMT : Z := AddrP.a_target_run_32.   (** "inf_prime bits=%d val=%d rc=%d\n" (                      match) *)

Lemma P19_ENTRY_arm : P19_ENTRY = P_ARM_ENTRY 19.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** the operand reads of arm 19, in index form (the 11-15 u8_val / u8_pc / u16_fun / obyte bodies)  *)
(* ===================================================================== *)
Definition a19_ob (fe : Z) (P : list byte) (pc : Z) : Z * Z :=
  if pc <? fe then (zbyte_at P pc, pc + 1) else (0, pc).
(** the bits byte (dsl_choice(V, 19): the byte mod 19, 0 past the frame end), then - 1 *)
Definition a19_bits (v : vmc) (P : list byte) : Z := fst (a19_ob (mv_frame_end v) P (mv_pc v)) mod 19 - 1.
Definition a19_pc1 (v : vmc) (P : list byte) : Z := snd (a19_ob (mv_frame_end v) P (mv_pc v)).
(** the value (dsl_u16(V): lo + 256 hi, each 0 past the frame end) and the cursor after it *)
Definition a19_u16 (fe : Z) (P : list byte) (pc0 : Z) : Z * Z :=
  let '(a, pc1) := a19_ob fe P pc0 in
  let '(b, pc2) := a19_ob fe P pc1 in
  (a + 256 * b, pc2).
Definition a19_val (v : vmc) (P : list byte) : Z := fst (a19_u16 (mv_frame_end v) P (a19_pc1 v P)).
Definition a19_pc3 (v : vmc) (P : list byte) : Z := snd (a19_u16 (mv_frame_end v) P (a19_pc1 v P)).

(** what the walk needs about V and the payload (the 11-15 [u8_pre] body) *)
Definition a19_pre (vA : Z) (v : vmc) (payload : list byte) : Prop :=
  vmc_wf v /\ vA mod 8 = 0 /\ 0 < vA /\ vA + VSIZE <= 2^64
  /\ Z.of_nat (length payload) = mv_prog_len v /\ mv_pc v <= mv_frame_end v /\ mv_frame_end v <= mv_prog_len v
  /\ 0 < mv_prog v /\ (mv_prog v + mv_prog_len v <= vA \/ vA + VSIZE <= mv_prog v).

Lemma a19_ob_range : forall fe P pc, pc <= fe -> 0 <= fst (a19_ob fe P pc) < 256 /\ pc <= snd (a19_ob fe P pc) <= fe.
Proof.
  intros fe P pc H. unfold a19_ob. destruct (Z.ltb_spec pc fe); cbn [fst snd].
  - pose proof (zbyte_at_range P pc). lia.
  - lia.
Qed.

Lemma a19_u16_bounds : forall fe P pc0, pc0 <= fe ->
  0 <= fst (a19_u16 fe P pc0) < 2^16 /\ pc0 <= snd (a19_u16 fe P pc0) <= fe.
Proof.
  intros fe P pc0 H0. unfold a19_u16.
  pose proof (a19_ob_range fe P pc0 H0) as [R1 P1]. destruct (a19_ob fe P pc0) as [a pc1]; cbn [fst snd] in R1, P1.
  pose proof (a19_ob_range fe P pc1 ltac:(lia)) as [R2 P2]. destruct (a19_ob fe P pc1) as [b pc2]; cbn [fst snd] in R2, P2.
  cbn [fst snd]. lia.
Qed.

Lemma a19_bits_range : forall v P, -1 <= a19_bits v P <= 17.
Proof. intros v P. unfold a19_bits. pose proof (Z.mod_pos_bound (fst (a19_ob (mv_frame_end v) P (mv_pc v))) 19 ltac:(lia)). lia. Qed.

Lemma a19_pc_mono : forall v P, mv_pc v <= mv_frame_end v ->
  mv_pc v <= a19_pc1 v P <= mv_frame_end v /\ a19_pc1 v P <= a19_pc3 v P <= mv_frame_end v.
Proof.
  intros v P H. unfold a19_pc3, a19_pc1. pose proof (a19_ob_range (mv_frame_end v) P (mv_pc v) H) as [_ B1].
  pose proof (a19_u16_bounds (mv_frame_end v) P (snd (a19_ob (mv_frame_end v) P (mv_pc v))) ltac:(lia)) as [_ B2]. lia.
Qed.

(** [slli hi,8] (64-bit) then [or lo], as zstep leaves it (a land with the all-ones mask) *)
Lemma a19_lor_bytes : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (Z.shiftl hi 8) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2^8) with 256. rewrite Z.mod_small by lia. apply lor_bytes; lia.
Qed.

(** unfold the operand reads and decide their [<?] tests from the context *)
Ltac a19fun := unfold a19_pc3, a19_val, a19_pc1, a19_bits, a19_u16, a19_ob;
  repeat first
  [ match goal with
    | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
                                     | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
    end
  | progress cbn [fst snd mv_pc mv_frame_end set_pc] ]; rewrite ?Z.add_0_r, ?Z.mul_0_r, ?Z.add_0_r;
  repeat match goal with |- context [?a + ?b + ?c] => is_Zlit b; is_Zlit c; let e := eval vm_compute in (b + c) in
                           replace (a + b + c) with (a + e) by lia end.

(* ===================================================================== *)
(** ** the machine pieces                                                 *)
(* ===================================================================== *)

(** +0x1054: want_inf(V, NULL) *)
Lemma a19_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P19_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P19_WANT_INF) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P19_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P19_ENTRY, P19_WANT_INF, P19_RET_WI in *.
  zstep. zstep. zstep. exact K.
Qed.

(** +0x1060: back from want_inf (a0 = the stream word): the bits byte, the value's two bytes, the op save, the NULL test,
    inflatePrime's arguments *)
Lemma a19_s1 : forall (Q : machine_state -> Prop) (SP pv op : Z) (v : vmc) (P : list byte) (w0 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= op < 2^64 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> a19_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  rw_cells psegs m (SP + 264) [C8 w0] ->
  (* s = NULL: the SKIP pre-tail +0x2470 *)
  (forall (m' : word -> option byte) (z8 z9 z11 z12 z13 z14 z15 : word),
     pv = 0 ->
     VAT psegs m' (SP + 520) (set_pc v (a19_pc3 v P)) ->
     u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 op)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 264, SP + 272)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 z8 z9 (Z_to_bv 64 pv) z11 z12 z13 z14 z15 x16 x17
                      x18 (Z_to_bv 64 op) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P19_T2470) fc None m' (seg_rom psegs))) ->
  (* s <> NULL: at inflatePrime's entry, a1 = bits, a2 = value *)
  (forall (m' : word -> option byte) (z13 z14 z15 : word),
     pv <> 0 ->
     VAT psegs m' (SP + 520) (set_pc v (a19_pc3 v P)) ->
     u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 op)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 264, SP + 272)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P19_RET_IPRIME) (Z_to_bv 64 SP) x3 x4 x5 x6 x7
                      (Z_to_bv 64 (a19_bits v P)) (Z_to_bv 64 (a19_val v P))
                      (Z_to_bv 64 pv) (Z_to_bv 64 (a19_bits v P)) (Z_to_bv 64 (a19_val v P)) z13 z14 z15 x16 x17
                      x18 (Z_to_bv 64 op) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P19_INFLATEPRIME) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P19_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR OPR V PB MI PRE PLO OPC KS KC.
  unfold P19_RET_WI, P19_RET_IPRIME, P19_INFLATEPRIME, P19_T2470 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 264, SP + 272)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* ld a2 = pc ; ld a1 = fe ; bgeu pc, fe *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: { (* ===== no byte at all: bits = -1, the value 0, the cursor unchanged ===== *)
    br_t B1. clear B1.
    (* +0x1b88: li s0,-1 ; bgeu (taken) ; +0x10a4: li a3,0 ; j +0x1ba4 ; sd s3,264(sp) ; bgeu (taken) ; li s1,0 ; beqz a0 *)
    zstep. zstep. br_t B2. clear B2. zstep. zstep. zstep. zstep. br_t B3. clear B3. zstep. zstep.
    replace (-1) with (a19_bits v P) by (a19fun; reflexivity).
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. br_t B4. clear B4.
      eapply KS; [reflexivity| | exact PB| eassumption| eassumption| exact MU| exact WM].
      a19fun. vat_close. eassumption.
    - br_f B4. clear B4.
      (* +0x1bd4: or s1,s1,a3 ; mv a1,s0 ; mv a2,s1 ; jal inflatePrime *)
      zstep. rewrite ?Z.lor_0_l. zstep. zstep. zstep.
      replace (Z_to_bv 64 0) with (Z_to_bv 64 (a19_val v P)) by (a19fun; reflexivity).
      eapply KC; [exact PNZ| | exact PB| eassumption| eassumption| exact MU| exact WM].
      a19fun. vat_close. eassumption. }
  (* ===== the bits byte, inline ===== *)
  br_f B1. clear B1.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
  pose proof (zbyte_at_range P (mv_pc v)) as BR0.
  (* +0x106c: ld a3 = prog ; add ; addi a2 = pc+1 ; sd pc *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
  (* lbu ; li 27 ; mul ; srli 9 ; li 19 ; mul ; subw ; zext.b ; addi -1 *)
  zstep. do 8 zstep.
  rewrite <- ?ZB.
  set (bb := zbyte_at P (mv_pc v)) in *.
  (* b mod 19: clang's reciprocal division of a byte by 19, checked on all 256 values *)
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255 + -1)] =>
    let Fb := (eval pattern bb in (Z.land e 255)) in
    lazymatch Fb with ?f _ =>
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 19)) ltac:(vm_compute; reflexivity) bb BR0) as E19;
      cbv beta in E19; apply Z.eqb_eq in E19; rewrite E19
    end
  end.
  replace (bb mod 19 + -1) with (a19_bits v P) by (subst bb; a19fun; reflexivity).
  (* bltu pc+1, fe *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
  2: { (* ===== no value byte: the value 0, the cursor pc+1 ===== *)
    br_f B2. clear B2.
    (* +0x10a4: li a3,0 ; j +0x1ba4 ; sd s3,264(sp) ; bgeu (taken) ; li s1,0 ; beqz a0 *)
    zstep. zstep. zstep. zstep. br_t B3. clear B3. zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. br_t B4. clear B4.
      eapply KS; [reflexivity| | exact PB| eassumption| eassumption| exact MU| exact WM].
      a19fun. vat_close. eassumption.
    - br_f B4. clear B4.
      zstep. rewrite ?Z.lor_0_l. zstep. zstep. zstep.
      replace (Z_to_bv 64 0) with (Z_to_bv 64 (a19_val v P)) by (a19fun; reflexivity).
      eapply KC; [exact PNZ| | exact PB| eassumption| eassumption| exact MU| exact WM].
      a19fun. vat_close. eassumption. }
  (* ===== the low value byte ===== *)
  br_t B2. clear B2.
  destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  (* +0x1b90: ld a3 = prog ; add ; addi a2 = pc+2 ; sd pc *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  (* lbu a3 *)
  zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
  (* +0x1ba4: sd s3,264(sp) ; bgeu pc+2, fe *)
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v + 2) (mv_frame_end v)) as [LT3|GE3].
  2: { (* ===== no high byte: the value = the low byte, the cursor pc+2 ===== *)
    br_t B3. clear B3.
    (* +0x1bcc: li s1,0 ; beqz a0 *)
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. br_t B4. clear B4.
      eapply KS; [reflexivity| | exact PB| eassumption| eassumption| exact MU| exact WM].
      a19fun. vat_close. eassumption.
    - br_f B4. clear B4.
      zstep. rewrite ?Z.lor_0_l. zstep. zstep. zstep.
      replace (bv_unsigned b1) with (a19_val v P) by (a19fun; rewrite ?ZB1; lia).
      eapply KC; [exact PNZ| | exact PB| eassumption| eassumption| exact MU| exact WM].
      a19fun. vat_close. eassumption. }
  (* ===== the high value byte ===== *)
  br_f B3. clear B3.
  destruct (nth_error_in P (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  (* +0x1bac: ld a1 = prog ; add a4 = pc+3 ; sd pc ; add a1 ; lbu s1 ; sll 8 ; bnez a0 *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
  zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B4. clear B4.
    (* j +0x2470 *)
    zstep.
    eapply KS; [reflexivity| | exact PB| eassumption| eassumption| exact MU| exact WM].
    a19fun. vat_close. eassumption.
  - br_t B4. clear B4.
    (* +0x1bd4: or s1,s1,a3 ; mv a1,s0 ; mv a2,s1 ; jal inflatePrime *)
    zstep. rewrite (a19_lor_bytes (bv_unsigned b1) (bv_unsigned b2)) by lia. zstep. zstep. zstep.
    replace (bv_unsigned b1 + 256 * bv_unsigned b2) with (a19_val v P) by (a19fun; rewrite ?ZB1, ?ZB2; lia).
    eapply KC; [exact PNZ| | exact PB| eassumption| eassumption| exact MU| exact WM].
    a19fun. vat_close. eassumption.
Qed.

(** +0x1be4: back from inflatePrime (a0 = rc): s2 = rc; the note's arguments (a1 = fmt, a2 = bits, a3 = value, a4 = rc) *)
Lemma a19_s2 : forall (Q : machine_state -> Prop) (SP : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P19_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P19_FMT)
                   x8 x9 rc x15 x16 x17 rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P19_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P19_RET_IPRIME) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P19_RET_IPRIME, P19_RET_NOTE, P19_NOTE, P19_FMT in *.
  (* mv s2,a0 ; auipc a0 ; add a1,a0,fmt ; add a0,sp,520 ; mv a2,s0 ; mv a3,s1 ; mv a4,s2 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(** (11-15 P_primeO_head.land64_nz19) *)
Lemma a19_land64_nz : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** +0x1c04: s11 := (s2 != 0), then j +0x3960 *)
Lemma a19_s3 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P19_T3960) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P19_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P19_T3960, P19_RET_NOTE in *.
  (* sltu x27,x0,x18 ; j +0x3960 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (a19_land64_nz rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

(* ===================================================================== *)
(** ** local pure lemmas (            small, under the 11-15 name, each with its 11-15 source; no built r2 twin)  *)
(* ===================================================================== *)
#[local] Abbreviation DS19 := (dstate bptr DslZlib.zt DslZlib.zobj).
Open Scope dmd_scope.

(** (11-15 D17b/DP/Sp/P_arm_lib.v:76) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS19) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 D17b/DP/Sp/PA_lib.v:49) *)
Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS19 -> A * DS19)
    (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS19) st Q ms,
  (forall st0, f d st0 = mret (g d) st0) ->
  implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
Proof.
  intros A B f g k d st Q ms RUN H.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
  - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v:105) *)
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v:109) *)
Lemma implMD_modify_bind : forall {B} (f : DS19 -> DS19) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS19) st Q ms,
  implM psegs (k tt (f d)) st Q ms -> implM psegs (bindD (DslPrimD.modify f) k d) st Q ms.
Proof.
  intros B f k d st Q ms H0. unfold DslPrimD.modify.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = st /\ ms' = ms).
  - apply implMD_modify. apply evt_done. auto.
  - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v:101) *)
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
(** (11-15 D17b/DP/Sp/P_infO_lib.v:139) *)
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].

(** (11-15 D17b/DP/Sp/P_infO_lib.v:111) *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** (11-15 D17b/DP/Sp/P_primeO.v:91) *)
Lemma snez_rc_okZ : forall r, (if r =? 0 then 0 else 1) = ZArmsD.rc_okZ r.
Proof. intros r. unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. destruct (r =? 0); reflexivity. Qed.

(** (11-15 D17b/DP/Sp/PA_model.v:66, :71, :78) *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.

(** the note's line (11-15 D17b/DP/Sp/P_primeO.v:64-77) *)
Definition prime_lineO (bits value rc : Z) : list Z :=
  s"inf_prime bits=" ++ sdecZ bits ++ s" val=" ++ sdecZ value ++ s" rc=" ++ sdecZ rc ++ nl.
Lemma prime_lineO_len : forall b v r, 1 <= zlength (prime_lineO b v r) <= 239.
Proof.
  intros b v r. unfold prime_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length b) as L1. pose proof (sdecZ_length v) as L2. pose proof (sdecZ_length r) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ b). generalize dependent (sdecZ v). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma prime_lineO_bytes : forall b v r, Forall (fun ch => 0 <= ch < 256) (prime_lineO b v r).
Proof.
  intros b v r. unfold prime_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** (11-15 D17b/DslSpec/ArmGrowP.v:38, :48; that module reaches the image through EquivD -> DPImgFacts) *)
Lemma hstore_dinv : forall (d : DS19) i kind (o' : DslZlib.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0 : forall k (d0 d : DS19) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** a note over       's [vnote_d_r2] (= 11-15 PA_model.vnote_d, word for word): the 11-15 PA_model.v:172 / :183 proofs *)
Lemma vnote_d_r2_mf : forall fold l (d : DS19), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_r2_dinv : forall fold l (d : DS19), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d_r2. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.

(* ===================================================================== *)
(** ** the model's operand reads (ArmD/A26D u8D / choiceD / u16D) against the walk's index form         *)
(* ===================================================================== *)
Lemma a19_sd_pc_id : forall (d : DS19), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.

Lemma a19_u8D_at : forall (d : DS19) x, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= x ->
  u8D (sd_pc d x) = (fst (a19_ob (d_fe d) (to_bytes (d_prog d)) x), sd_pc d (snd (a19_ob (d_fe d) (to_bytes (d_prog d)) x))).
Proof.
  intros d x FB X0. unfold u8D, a19_ob. destruct d. cbn [sd_pc DState.d_prog DState.d_fe DState.d_pc] in *.
  destruct (Z.leb_spec d_fe x) as [LE|LT].
  - replace (x <? d_fe) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
  - replace (x <? d_fe) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
    rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.

Lemma a19_ob_pc : forall fe P pc, pc <= snd (a19_ob fe P pc).
Proof. intros fe P pc. unfold a19_ob. destruct (pc <? fe); cbn [snd]; lia. Qed.

(** choice(19) then u16, as the walk reads them: the bits byte, the value, the cursor *)
Lemma a19_ops : forall (d : DS19), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  choiceD 19 d = ((Z.to_N (fst (a19_ob (d_fe d) (to_bytes (d_prog d)) (d_pc d))) mod 19)%N,
                  sd_pc d (snd (a19_ob (d_fe d) (to_bytes (d_prog d)) (d_pc d))))
  /\ u16D (sd_pc d (snd (a19_ob (d_fe d) (to_bytes (d_prog d)) (d_pc d))))
     = (fst (a19_u16 (d_fe d) (to_bytes (d_prog d)) (snd (a19_ob (d_fe d) (to_bytes (d_prog d)) (d_pc d)))),
        sd_pc d (snd (a19_u16 (d_fe d) (to_bytes (d_prog d)) (snd (a19_ob (d_fe d) (to_bytes (d_prog d)) (d_pc d)))))).
Proof.
  intros d FB P0. set (P := to_bytes (d_prog d)). set (fe := d_fe d).
  pose proof (a19_ob_pc fe P (d_pc d)) as Q1.
  split.
  - unfold choiceD. rewrite <- (a19_sd_pc_id d) at 1. rewrite (a19_u8D_at d (d_pc d) FB P0). reflexivity.
  - set (p1 := snd (a19_ob fe P (d_pc d))) in *.
    pose proof (a19_ob_pc fe P p1) as Q2.
    unfold u16D. rewrite (a19_u8D_at d p1 FB ltac:(lia)). cbn [fst snd]. fold P fe.
    rewrite (a19_u8D_at d (snd (a19_ob fe P p1)) FB ltac:(lia)). cbn [fst snd]. fold P fe.
    unfold a19_u16. destruct (a19_ob fe P p1) as [a p2]. cbn [fst snd]. destruct (a19_ob fe P p2) as [b p3]. reflexivity.
Qed.

Lemma a19_vm_wf_sd_pc : forall (d : DS19) x, vm_wf d -> d_op_off d <= x -> x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W H1 H2. destruct W. destruct d; constructor; cbn in *; try assumption; lia. Qed.
Lemma a19_dinv_sd_pc : forall (d : DS19) x, dinv d -> d_op_off d <= x -> x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x [W L A H0 B I] H1 H2. pose proof (a19_vm_wf_sd_pc d x W H1 H2) as W'.
  destruct d; constructor; cbn in *; assumption.
Qed.
Lemma a19_mf_sd_pc : forall (d : DS19) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x H. destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.

(* ===================================================================== *)
(** ** frame lemmas over the r2 vocabulary (   )                                                        *)
(* ===================================================================== *)
Section Frame19.
  Context {rc : runConstT}.

  (** (11-15 D17b/DP/Sp/PA_hnO.v:67) cells at/above SPF outside the window ride across a [presP] *)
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

  (** the arm-19 window: the op word and V *)
  Definition W19 (F : actxP) (a : Z) : Prop := (ac_sp F + P_HN_OFF <= a < ac_sp F + P_HN_OFF + 8) \/ winVP F a.
  Lemma W19_arm : forall F a, W19 F a -> winArmP F a.
  Proof. intros F a [H|H]; unfold winArmP, winVP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF, P_V_OFF in *; lia. Qed.

  (** (11-15 D17b/DP/Sp/P_primeO.v:98 presP_W17V over the r2 window) a munch inside W19 keeps everything presP protects *)
  Lemma presP_W19 : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 272) \/ (ac_sp F + 520 <= fst iv /\ snd iv <= ac_sp F + 1168)) W ->
    presP F (W19 F) m m'.
  Proof.
    intros F st L m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ W19 F x)) -> outside W x).
    { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. unfold W19, winVP, P_HN_OFF, P_V_OFF in H1. lia. }
    unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT. right. split; assumption.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ L)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT. left. lia.
    - unfold ralloc_static in NU. apply OUT. left. lia.
  Qed.

  (** (11-15 D17b/DP/Sp/PA_minv.v:138 pconsts_transport, the     form: the band and the prime cell each disjoint) *)
  Lemma pconsts_transport : forall F m m' W,
    PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_sp F + P_BAND_OFF) 184 -> disjoint_from W (ac_sp F + P_PRIME_OFF) 8 -> PCONSTS_any F m'.
  Proof.
    intros F m m' W (af & rp & PA & PB) MU WM D1 D2. exists af, rp. split.
    - eapply rw_cells_transport; [exact PA| exact MU| exact WM|]. rewrite const_cells_size. exact D1.
    - eapply rw_cells_transport; [exact PB| exact MU| exact WM| exact D2].
  Qed.

  (** the scratch bands ride across a [presP] of W19; the op word comes back as the hn band *)
  Lemma pscratch_W19 : forall F m m' (w : word),
    pactx_ok F -> pscratch F m -> presP F (W19 F) m m' -> rw_cells psegs m' (ac_sp F + P_HN_OFF) [C8 w] -> pscratch F m'.
  Proof.
    intros F m m' w AOK ((scr & S0) & _ & (hl & S2) & (loc & S3)) PR HN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    unfold pscratch. split; [| split; [| split]].
    - exists scr. eapply (rw_cells_presP_keepO F (W19 F) m m'); [exact S0| exact PR| lia| cbn; lia|].
      intros a Ha X. unfold W19, winVP, P_HN_OFF, P_V_OFF in X. cbn in Ha. lia.
    - exists (cells_bytes [C8 w]).
      eapply rw_cells_recast; [exact HN| cbn; split; [reflexivity| exact I]| cbn [cells_bytes cbytes app]; rewrite !app_nil_r; reflexivity| reflexivity].
    - exists hl. eapply (rw_cells_presP_keepO F (W19 F) m m'); [exact S2| exact PR| unfold P_S_OFF; lia| unfold P_S_OFF; cbn; lia|].
      intros a Ha X. unfold W19, winVP, P_HN_OFF, P_V_OFF, P_S_OFF in X, Ha. cbn in Ha. lia.
    - exists loc. eapply (rw_cells_presP_keepO F (W19 F) m m'); [exact S3| exact PR| unfold P_LOCALS_OFF; lia| unfold P_LOCALS_OFF; cbn; lia|].
      intros a Ha X. unfold W19, winVP, P_HN_OFF, P_V_OFF, P_LOCALS_OFF in X, Ha. cbn in Ha. lia.
  Qed.

  (** (11-15 D17b/DP/Sp/PA_lib.v:73 u8_pre_ofA, with the walk's [a19_pre]) *)
  Lemma a19_pre_ofA : forall (hp : option DslZlib.zobj -> Z -> Prop) F (d : DS19) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ a19_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof.
    intros hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| Lia.lia].
    unfold a19_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.
End Frame19.

(* ===================================================================== *)
(** ** (11-15 D17b/DP/Sp/PA_fr_lib.v:347 minvc_reframe) the opened relation through the walk's stores, V's record named:
                 's Tr2/Pf/P_fr_lib.minv_reframe with the conclusion MemInvPc at [c'] (its proof, word for word)  *)
(* ===================================================================== *)
Section Reframe19.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS19 -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Lemma minvc_reframe : forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                            (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                            arena_blocks_of d LA -> librep m' d ps LA LBL)
                              (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                            d_arena d' = d_arena d -> librep m d' ps LA LBL)
      F (d d' : DS19) st m m' W (c c' : vmc) LA LBL errv,
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    rauxv_ok m (ac_ab F) ->
    PCONSTS_any F m' ->
    pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + 1168) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvPc librep hp F d' st m' c'.
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' LA LBL errv V REL WF CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND
           AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHC. apply (AMU_vm m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (AMU_frame m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.
End Reframe19.

(* ===================================================================== *)
(** ** ARM 19 on r2: the 11-15 Section Arm19O (P_primeO.v l.119-155) carried to r2 (        R1,    , R3, R7,    )      *)
(* ===================================================================== *)
Section Arm19r2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS19 -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the arm_machP fields lr_frame, lr_vm (11-15: srep_def_frame .. trep_fp l.131-141, used as LR_FRAME / LR_VM l.157-158) *)
  Hypothesis LR_FRAME : lr_frame_law librep.
  Hypothesis LR_VM : lr_vm_law librep.
  (** 11-15 l.149 *)
  Hypothesis TW : F_printf_iface.towrite_stmt.
  (** 11-15 l.153 (WI) *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  (** 11-15 l.151 (ZI, the zi_prime call) with the LibRepP re-file l.400-461 (R7) *)
  Hypothesis inflatePrime_siteP_r2 : inflatePrime_siteP_r2_stmt librep hp.
  (** 11-15 A_noteGO.note_siteG (used l.472) *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  (** 11-15 ACCT l.159 (P_infO_lib.acct_from_tailK) with og_t3788 / og_t26c0 / tail_generic / tail_rc2 (row P_H1_ACCT, R3.5) *)
  Hypothesis acct_post_t3788b_r2 : acct_post_t3788b_r2_stmt librep hp.
  Hypothesis acct_post_t26c0_r2 : acct_post_t26c0_r2_stmt librep hp.
  (** 11-15 l.155 (R4: r2 dsl.c l.1330-1339 = ZArmsGen.op_inf_prime) *)
  Hypothesis Z19 : zstepD 19%N = ZArmsGen.op_inf_prime raw_malloc raw_free ps_so set_so_ps.

  Theorem prime_O_r2 : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 19%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof PSCR as (_ & (hn0 & SB1) & _ & _). unfold P_HN_OFF in SB1.
    (* ---- the model: split off the accounting; the arm's own step is op_inf_prime ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 19%N d) with (zstepD 19%N d).
    rewrite Z19. unfold ZArmsGen.op_inf_prime.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- P19_ENTRY_arm. unfold wz in *.
    (* ==== +0x1054: want_inf(V, NULL) ==== *)
    apply implM_prefix'. eapply (a19_s0 _ (ac_sp F) m FR fc); [lia| lia|]. apply evt_done.
    eapply implMD_bind.
    { pose proof want_inf_site_stmtO_r2 as WIs. unfold want_inf_site_stmtO_r2_stmt, P_V_OFF in WIs.
      eapply (WIs F d st m c LA LBL errv 0);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
              | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even P19_RET_WI) by (unfold P19_RET_WI; cbn; lia).
    (* ---- open the invariant at m2 ---- *)
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (a19_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & _ & PTOP2).
    pose proof REL2 as (F1 & F2 & F3 & F4 & F5 & Frest).
    set (P := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegs m2 (mv_prog c2) P) by (rewrite F1; exact PAY2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    pose proof (vw_prog _ WF2) as FB2. pose proof (vw_cur _ WF2) as CUR2.
    (* the op word [SPF+264, +272) at m2 (want_inf passed hn = NULL: its window is V) *)
    assert (SB1m2 : rw_cells psegs m2 (ac_sp F + 264) [CB 8 hn0]).
    { eapply (rw_cells_presP_keepO F (hnWinO F 0) m m2); [exact SB1| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[X _]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| apply X; reflexivity]. }
    pose proof (rw_cells_cb_words m2 (ac_sp F + 264) [] 1 hn0 [] SB1m2) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw.
    set (w264 := zjunk _) in SBw.
    (* ==== b <- dsl_choice 19 ;; value <- dsl_u16 (the model), in the walk's index form ==== *)
    eapply (implMD_run_bind (DslPrimD.dsl_choice 19) (choiceD 19)); [intros st0; apply dsl_choice_run|].
    destruct (a19_ops d2 FB2 ltac:(lia)) as [EC EU]. fold P in EC, EU.
    rewrite EC. cbn [fst snd].
    eapply (implMD_run_bind DslPrimD.dsl_u16 u16D); [intros st0; apply dsl_u16_run|].
    rewrite EU. cbn [fst snd].
    set (ob1 := a19_ob (d_fe d2) P (d_pc d2)) in *.
    set (pc1 := snd ob1) in *.
    set (u2 := a19_u16 (d_fe d2) P pc1) in *.
    assert (EPC3 : a19_pc3 c2 P = snd u2) by (unfold a19_pc3, a19_pc1; rewrite F3, F5; reflexivity).
    assert (EVAL : a19_val c2 P = fst u2) by (unfold a19_val, a19_pc1; rewrite F3, F5; reflexivity).
    assert (OB1R : 0 <= fst ob1 < 256 /\ d_pc d2 <= pc1 <= d_fe d2) by (apply a19_ob_range; exact PC2).
    assert (U2R : 0 <= fst u2 < 2^16 /\ pc1 <= snd u2 <= d_fe d2) by (apply a19_u16_bounds; lia).
    set (bits := -1 + Z.of_N (Z.to_N (fst ob1) mod 19)) in *.
    assert (EB : a19_bits c2 P = bits).
    { unfold a19_bits. rewrite F3, F5. fold ob1. subst bits. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 19) with 19. lia. }
    assert (BTR : -2^31 <= bits < 2^31) by (rewrite <- EB; pose proof (a19_bits_range c2 P); lia).
    assert (VR' : -2^31 <= fst u2 < 2^31) by lia.
    set (d4 := sd_pc d2 (snd u2)) in *.
    set (c4 := set_pc c2 (snd u2)) in *.
    assert (WF4 : vm_wf d4) by (apply a19_vm_wf_sd_pc; [exact WF2| lia| lia]).
    assert (DI4 : dinv d4) by (apply a19_dinv_sd_pc; [exact DI2| lia| lia]).
    assert (MF24 : mf 0 d2 d4) by (apply a19_mf_sd_pc; lia).
    assert (MF04 : mf 1 d d4) by exact (mf_trans 1 0 d d2 d4 MF2 MF24 ltac:(lia) ltac:(lia)).
    assert (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4) by (subst d4 c4; vm_rel_from REL2).
    assert (OB4 : d_out_bytes d4 + 239 < 2^63) by (change (d_out_bytes d4) with (d_out_bytes d2); pose proof (mf_out_bytes _ _ _ MF2); lia).
    (* ==== +0x1060: the bits byte, the value's two bytes, sd s3,264(sp), the NULL test ==== *)
    apply implM_prefix'.
    eapply (a19_s1 _ (ac_sp F) pv 19 c2 P (Z_to_bv 64 w264) m2 FR2 fc2);
      [lia| lia| exact PVR| lia| exact V2| exact PB2| exact MEMI2| exact PRE2
      | rewrite F1, F2; clear -PTOP2 CE ALO AL; unfold zlength in *; lia| exact SBw| |].
    - (* ===== want_inf gave NULL: SKIP (+0x2470 -> the accounting tail, rc 2) ===== *)
      intros m4 z8 z9 z11 z12 z13 z14 z15 PV0 V4 PB4 MI4 OPC4 MU24 WM24.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU24| exact WM24| cbn; lia]).
      assert (BAND4 : PCONSTS_any F m4)
        by (eapply pconsts_transport; [exact BAND2| exact MU24| exact WM24| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      assert (V4' : VAT psegs m4 (ac_sp F + P_V_OFF) c4) by (subst c4; rewrite <- EPC3; exact V4).
      assert (MC4 : MemInvPc librep hp F d4 st2 m4 c4).
      { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d2 d4 st2 m2 m4 _ c2 c4 LA2 LBL2 errv2);
          try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2
                    | exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND4| exact MU24| exact WM24
                    | exact MI4| exact ST4| exact V4'| exact REL4| exact WF4| reflexivity].
        all: try (eapply arena_chain_blocks_of; exact CH2).
        all: try (unfold wbelow; repeat (apply Forall_cons; [cbn; lia|]); apply Forall_nil).
        all: unfold zlength in *; lia. }
      assert (PR04 : presP F (W19 F) m m4).
      { eapply presP_trans.
        - eapply presP_mono; [| exact PR2]. intros a [X|[X _]]; [right; exact X| exfalso; apply X; reflexivity].
        - eapply (presP_W19 F st2 (LA2 ++ LBL2) m2 m4 _); [exact HP2| exact AOK| exact MU24| exact WM24|].
          repeat (apply Forall_cons; [cbn; lia|]). apply Forall_nil. }
      pose proof (pscratch_W19 F m m4 (Z_to_bv 64 19) AOK PSCR PR04 OPC4) as PSCR4.
      assert (PRA4 : presP F (winArmP F) m m4) by (eapply presP_mono; [exact (W19_arm F)| exact PR04]).
      assert (AF4 : arm_frame d d4) by (eapply mf_arm_frame; [exact MF04| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      eapply (acct_post_t26c0_r2 LR_FRAME LR_VM F 19%N d d4 m m4 st2 c4).
      + unfold acct_pre.
        refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC4 (conj PSCR4 (conj PRA4 (conj DI4 (conj AF4 FRM2))))))))))); lia.
      + exact OPC4.
    - (* ===== want_inf gave the stream at pv: inflatePrime ===== *)
      intros m4 z13 z14 z15 PNZ V4 PB4 MI4 OPC4 MU24 WM24.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite EB, EVAL.
      destruct (InflateApi2.inflatePrime_m ist bits (fst u2)) as [ist' rcv] eqn:EPR.
      (* hstore: the model re-files the slot *)
      unfold ZArmsGen.hstore. apply implMD_modify_bind. cbv beta.
      set (e' := {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hnv |}) in *.
      set (d5 := sd_h d4 (set_nthN slot (d_h d4) e')) in *.
      (* the relation at m4 for d4, V's record c4 *)
      assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU24| exact WM24| cbn; lia]).
      assert (BAND4 : PCONSTS_any F m4)
        by (eapply pconsts_transport; [exact BAND2| exact MU24| exact WM24| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      assert (V4' : VAT psegs m4 (ac_sp F + P_V_OFF) c4) by (subst c4; rewrite <- EPC3; exact V4).
      assert (MC4 : MemInvPc librep hp F d4 st2 m4 c4).
      { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d2 d4 st2 m2 m4 _ c2 c4 LA2 LBL2 errv2);
          try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2
                    | exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND4| exact MU24| exact WM24
                    | exact MI4| exact ST4| exact V4'| exact REL4| exact WF4| reflexivity].
        all: try (eapply arena_chain_blocks_of; exact CH2).
        all: try (unfold wbelow; repeat (apply Forall_cons; [cbn; lia|]); apply Forall_nil).
        all: unfold zlength in *; lia. }
      assert (PR04 : presP F (W19 F) m m4).
      { eapply presP_trans.
        - eapply presP_mono; [| exact PR2]. intros a [X|[X _]]; [right; exact X| exfalso; apply X; reflexivity].
        - eapply (presP_W19 F st2 (LA2 ++ LBL2) m2 m4 _); [exact HP2| exact AOK| exact MU24| exact WM24|].
          repeat (apply Forall_cons; [cbn; lia|]). apply Forall_nil. }
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by exact NTH.
      assert (PWSL4 : nthN slot (pws c4) 0 = pv) by exact PWSL.
      rewrite <- PWSL4.
      (* ==== inflatePrime (the shared call site, R7) ==== *)
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (inflatePrime_siteP_r2 F d4 st2 m4 c4 slot hnv z ist bits (fst u2));
          [exact AOK| exact MC4| exact DI4| exact SLT| exact NTH4| exact BTR| exact VR'| vm_compute; reflexivity| exact FRM2]. }
      cbv beta. intros ms5 PO5. rewrite EPR in PO5.
      destruct PO5 as (y0 & y1 & y2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & y3 & y4 & y5 & y6 & FR5 & fc5 & m5 & -> & FRM5 & RC5 & MC5 & PR45).
      assert (OPC5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 19)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m4 m5); [exact OPC4| exact PR45| lia| cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      assert (OB5 : d_out_bytes d5 + 239 < 2^63) by (change (d_out_bytes d5) with (d_out_bytes d4); exact OB4).
      assert (PC5 : d_pc d5 <= d_fe d5) by (change (d_pc d5) with (snd u2); change (d_fe d5) with (d_fe d2); lia).
      assert (DI5 : dinv d5) by (apply hstore_dinv; [exact DI4| reflexivity| unfold K_INF; lia| exact HNR]).
      assert (MF05 : mf 1 d d5) by exact (mf_trans 1 0 d d4 d5 MF04 (hstore_mf0 0 d2 d4 _ MF24) ltac:(lia) ltac:(lia)).
      (* ==== +0x1be4: s2 = rc; the note's arguments ==== *)
      rewrite (ret_pc_even P19_RET_IPRIME) by (unfold P19_RET_IPRIME; cbn; lia).
      eapply (a19_s2 _ (ac_sp F) (Z_to_bv 64 rcv) m5 FR5 fc5); [lia| lia|].
      apply evt_done.
      unfold P19_NOTE, P19_FMT.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st2 m5 c4 Printf_zfmts.ZF_inf_prime_bits (prime_lineO bits (fst u2) rcv)
                  [Printf_model.PA_i bits; Printf_model.PA_i (fst u2); Printf_model.PA_i rcv] AddrP.a_target_run_32 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [li17 BTR|]; split; [li17 VR'|]; split; [li17 RC5| exact I]
          | unfold prime_lineO, nl; apply U_zlines.zline_inf_prime; [exact BTR| exact VR'| exact RC5]
          | vm_compute; reflexivity
          | apply prime_lineO_len
          | apply prime_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB5
          | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6.
      pose proof (prime_lineO_len bits (fst u2) rcv) as LL1.
      assert (DI6 : dinv (vnote_d_r2 true (prime_lineO bits (fst u2) rcv) d5)) by (apply vnote_d_r2_dinv; [lia| exact OB5| exact DI5]).
      assert (MF06 : mf 2 d (vnote_d_r2 true (prime_lineO bits (fst u2) rcv) d5))
        by exact (mf_trans 1 1 d d5 _ MF05 (vnote_d_r2_mf true (prime_lineO bits (fst u2) rcv) d5 ltac:(lia) PC5) ltac:(lia) ltac:(lia)).
      rewrite (ret_pc_even P19_RET_NOTE) by (unfold P19_RET_NOTE; cbn; lia).
      (* the op word at m6 (the note writes below SPF, V's output words and stdout) *)
      assert (OPC6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 19)]).
      { eapply rw_cells_transport; [exact OPC5| exact MU6| exact WM6| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
      assert (PR06 : presP F (W19 F) m m6).
      { eapply presP_trans; [exact PR04|]. eapply presP_trans.
        - eapply presP_mono; [| exact PR45]. intros a X. right. exact X.
        - eapply presP_mono; [| exact PR6]. intros a X. right. exact X. }
      pose proof (pscratch_W19 F m m6 (Z_to_bv 64 19) AOK PSCR PR06 OPC6) as PSCR6.
      assert (PRA6 : presP F (winArmP F) m m6) by (eapply presP_mono; [exact (W19_arm F)| exact PR06]).
      assert (AF6 : arm_frame d (vnote_d_r2 true (prime_lineO bits (fst u2) rcv) d5))
        by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (RCB : 0 <= ZArmsD.rc_okZ rcv <= 2) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      (* ==== ret (ZArmsD.rc_okZ rc), the accounting: +0x1c04 snez s11,s2 ; +0x3960 ; the generic tail ==== *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (a19_s3 _ rcv m6 FR6 fc6); [exact RC5|].
      rewrite snez_rc_okZ.
      eapply (acct_post_t3788b_r2 LR_FRAME LR_VM F 19%N d _ m m6 st6 _ (ZArmsD.rc_okZ rcv)).
      + unfold acct_pre.
        refine (conj AOK (conj NOK (conj NLE (conj NSK (conj RCB (conj _ (conj MC6 (conj PSCR6 (conj PRA6 (conj DI6 (conj AF6 FRM6))))))))))); lia.
      + exact OPC6.
  Qed.

  (** RULING      the budget lift through the shared ArmBud_r2 *)
  Hypothesis BK19 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 19%N.
  Hypothesis BKK19 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 19%N.

  Theorem P_A19_proof : P_A19_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A19_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 19%N).
    - apply arm_stmtPx_of. exact prime_O_r2.
    - exact BK19.
    - exact BKK19.
  Qed.
End Arm19r2.
