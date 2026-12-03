(*                       the MACHINE pieces of ARM 15 (OP_INF_RESET) inlined in target_run on the r2 PLAIN pin (api r2
           ,            , lps         ), over the r2 vocabulary (D17b/DP/Tr2/PSpFrame). Port of the 11-15
   D17b/DP/Sp/P_resetO_head.v (op15_s0 / op15_s1 / op15_r2 / op15_note / op15_r0back / op15_r2back / op15_hsjoin /
   op15_post) and of the K_INF hset copy of                      (Site_2d08), by symbol plus offset. r2 changes:
   - V at SPF+520 (11-15: +536), hn at SPF+280 (11-15: +296);
   - which = byte & 1 (dsl_choice 2; 11-15: byte mod 3 by clang's reciprocal), no inflateResetKeep branch;
   - entry target_run+0x98c: sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_inf          (a15_s0)
   - target_run+0x99c: the which byte, NULL test, WB_OF hn, dispatch: which 0 -> jal inflateReset at +0x1748;
     which 1 -> +0x9d4; NULL -> +0x1758 li s11,2 ; j +0x3acc (the accounting tail P_ACCT)               (a15_s1)
   - target_run+0x9d4: mv s11,s6 ; mv s6,s10 ; mv s10,s3 ; the base and mode bytes into s3 = nwb ; jal inflateReset2
     at +0x2ef4 (the mode arms at +0x3a0c / +0x3a18 / +0x3a20, as 11-15's +0x37a0 / +0x37ac / +0x37b4)  (a15_r2)
   - the inlined dsl_hset loop target_run+0x3204 .. +0x3228, hit +0x39d0, join +0x39d8                  (a15_hset)
   - the note target_run+0x39e8 (fmt AddrP.a_target_run_89), back at +0x3a04: snez s11,s4 ; j +0x3ac8 ;
     add s4,sp,712 ; P_ACCT (the r2 arms hand s4 = SPF+712 to the accounting tail; 11-15 reloaded the prime) (a15_post)
   The operand byte model comes from       's built                 Small pure helpers without a built r2 twin (wi_wbP and
   the windowBits byte identities of H_wantinfP, the hn-byte cells of P_resetO_head) are restated here under their 11-15
   names (RULING    ), each with its source. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.   (* image-free (     ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag.                                      
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** arm 15's cut points (symbol plus offset)                           *)
(* ===================================================================== *)
Definition P_A15_ENTRY : Z := (addr! (AddrP.f_target_run + 0x98c)).     (** = P_ARM_ENTRY 15 *)
Definition P_A15_RET_WI : Z := (addr! (AddrP.f_target_run + 0x99c)).    (** ra of the jal want_inf *)
Definition P_A15_W1 : Z := (addr! (AddrP.f_target_run + 0x9d4)).        (** which = 1: the Reset2 path *)
Definition P_A15_RET_R0 : Z := (addr! (AddrP.f_target_run + 0x174c)).   (** ra of the jal inflateReset *)
Definition P_A15_RET_R2 : Z := (addr! (AddrP.f_target_run + 0x2ef8)).   (** ra of the jal inflateReset2 *)
Definition P_A15_HS_LOOP : Z := (addr! (AddrP.f_target_run + 0x3204)).  (** the inlined dsl_hset's loop head *)
Definition P_A15_HS_JOIN : Z := (addr! (AddrP.f_target_run + 0x39d8)).  (** its join (s4 = 0): mv s2,s3 *)
Definition P_A15_RESTORE : Z := (addr! (AddrP.f_target_run + 0x39dc)).  (** mv s3,s10 ; mv s10,s6 ; mv s6,s11 *)
Definition P_A15_NOTE_AT : Z := (addr! (AddrP.f_target_run + 0x39e8)).  (** the note's arguments *)
Definition P_A15_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x3a04)). (** the note's return address *)
Definition P_A15_FMT : Z := AddrP.a_target_run_89.                       (** "inf_reset which=%u wb=%d rc=%d\n" *)

Lemma P_A15_ENTRY_arm : P_A15_ENTRY = P_ARM_ENTRY 15.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** small pure helpers (   )                                          *)
(* ===================================================================== *)
(** (Lib/CellBridge.le8_Z_to_bv, 11-15 l.76: CellBridge is not built in w2) *)
Lemma le8_Z_to_bv : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Z_to_le_bytes_mod 8 v 64). lia.
Qed.

(** (P_resetO_head.rw_cells_C8_lo / rw_cells_C1_C8, 11-15 D17b/DP/Sp/P_resetO_head.v l.44-62) *)
Lemma rw_cells_C8_lo : forall m A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (v ≫ 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite le8_Z_to_bv in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.
Lemma rw_cells_C1_C8 : forall m A v, rw_cells psegs m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (v ≫ 8))] ->
  rw_cells psegs m A [C8 (Z_to_bv 64 v)].
Proof.
  intros m A v [[WF BA] WR].
  split; [split|].
  - cbn [cells_wf cell_wf]. split; exact I.
  - cbn [cells_bytes cbytes]. rewrite le8_Z_to_bv. cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.
(** lbu ; addw -64 of the hn byte = WB_OF hn (P_resetO_head.wb_of_lbu, l.64) *)
Lemma wb_of_lbu : forall hnv, bv_swrap 32 (bv_unsigned (Z_to_bv 8 hnv) + -64) = DslZlib.WB_OF hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  pose proof (Z.mod_pos_bound hnv 256 ltac:(lia)) as B. rewrite swrap32_id by lia. lia.
Qed.

(** the operand byte: u8_val / u8_pc / u8_pre / u8_val_range / u8_pre_next are       's built r2 twin
    D17b/DP/Tr2/Sp/P_aflag (11-15 D17b/DP/Sp/P_aflag.v l.26-53), imported above (   ,    ) *)

(** the Reset2 path's windowBits from the two choice bytes (D17b/DP/Sp/H_wantinfP.v l.45: wi_wbP) *)
Definition wi_wbP (v : vmc) (P : list byte) : Z :=
  ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (u8_val (set_pc v (u8_pc v)) P mod 5)).

(** brute-force byte identities (H_wantinfP.v l.205-242: checkNP, mode5P_expr, wbP_m*, land7P) *)
Fixpoint checkNP (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNP k' f end.
Lemma checkNP_sound : forall k f, checkNP k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNP] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.
Definition mode5P_expr (b : Z) : Z :=
  b + - Z.land (Z.shiftr (b * 3689348814741910324) 64) 18446744073709551615
    + - Z.land (Z.shiftl (Z.land (Z.shiftr (b * 3689348814741910324) 64) 18446744073709551615) 2) 18446744073709551615.
Lemma mode5P_eq : forall b, 0 <= b < 256 -> mode5P_expr b = b mod 5.
Proof.
  intros b Hb. apply Z.eqb_eq. apply (checkNP_sound 256 (fun x => mode5P_expr x =? x mod 5)); [vm_compute; reflexivity| exact Hb].
Qed.
Lemma wbP_k8 : forall k, 0 <= k < 8 -> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7.
Proof. intros k Hk. lia. Qed.
Lemma wbP_m2 : forall k, 0 <= k < 8 -> Z_to_bv 64 (bv_swrap 32 (k + 24)) = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) 2%N).
Proof. intros k Hk. destruct (wbP_k8 k Hk) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity. Qed.
Lemma wbP_m1 : forall k, 0 <= k < 8 -> Z_to_bv 64 (bv_swrap 32 (18446744073709551608 - k)) = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) 1%N).
Proof. intros k Hk. destruct (wbP_k8 k Hk) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity. Qed.
Lemma wbP_m0 : forall k, 0 <= k < 8 -> Z_to_bv 64 (bv_swrap 32 (k + 8)) = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) 0%N).
Proof. intros k Hk. destruct (wbP_k8 k Hk) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity. Qed.
Lemma wbP_m34 : forall k md, 0 <= k < 8 -> 3 <= md <= 4 ->
  Z_to_bv 64 (Z.land (Z.land (bv_swrap 32 (Z.b2z (0 <? md + -3) + -1)) 18446744073709551615) (Z.lor k 40))
  = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) (Z.to_N md)).
Proof.
  intros k md Hk Hm. assert (E : md = 3 \/ md = 4) by lia.
  destruct E as [->| ->]; destruct (wbP_k8 k Hk) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.
Qed.
Lemma land7P : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
(** r2: which = byte & 1 *)
Lemma land1P : forall b, 0 <= b -> Z.land b 1 = b mod 2.
Proof. intros b Hb. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

(** (P_resetO_head.land64_nz15 / nwb64O, l.392-406) *)
Lemma land64_nz15 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.
Lemma nwb64O : forall x, -2^31 <= x + 64 < 2^31 -> Z_to_bv 64 (bv_swrap 32 (Z.land x 18446744073709551615 + 64)) = Z_to_bv 64 (x + 64).
Proof.
  intros x Hx. f_equal. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N N.sub].
  Z.div_mod_to_equations. lia.
Qed.

(* ===================================================================== *)
(** ** +0x98c: hn := 0 at SPF+280 ; want_inf(V, &hn)                     *)
(* ===================================================================== *)
Lemma a15_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 280) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 0)] -> munch [(SP + 280, SP + 288)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_A15_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 (SP + 280)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_want_inf) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_A15_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold P_A15_ENTRY, P_A15_RET_WI in *.
  pose proof (munch_refl [(SP + 280, SP + 288)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(* ===================================================================== *)
(** ** +0x99c: back from want_inf (a0 = the stream word): which, NULL, WB_OF hn, the dispatch *)
(* ===================================================================== *)
Lemma a15_s1 : forall (Q : machine_state -> Prop) (SP pv hnv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
  (* NULL: s11 = 2, the accounting tail *)
  (forall (m' : word -> option byte) (z10 z11 z12 z13 z14 : word),
     pv = 0 -> VAT psegs m' (SP + 520) (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) z10 z11 z12 z13 z14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  (* which = 0: inflateReset(pv) *)
  (forall (m' : word -> option byte) (z8 z11 z12 z13 z14 : word),
     pv <> 0 -> u8_val v P mod 2 = 0 -> VAT psegs m' (SP + 520) (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_A15_RET_R0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 z8 (Z_to_bv 64 pv) (Z_to_bv 64 pv) z11 z12 z13 z14 x15 x16 x17
                      (Z_to_bv 64 (DslZlib.WB_OF hnv)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_inflateReset) fc None m' (seg_rom psegs))) ->
  (* which = 1: the Reset2 path at +0x9d4 (a0 = prog, a1 = fe, a2 = the cursor, a3 = the cursor - 1) *)
  (forall (m' : word -> option byte) (z14 : word),
     pv <> 0 -> u8_val v P mod 2 = 1 -> VAT psegs m' (SP + 520) (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 1) (Z_to_bv 64 pv) (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v))
                      (Z_to_bv 64 (u8_pc v)) (Z_to_bv 64 (mv_pc v)) z14 x15 x16 x17
                      (Z_to_bv 64 (DslZlib.WB_OF hnv)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_A15_W1) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_A15_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR V PB MI PRE PLO HN KS K0 K1.
  unfold P_A15_RET_WI, P_A15_RET_R0, P_A15_W1, P_ACCT in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (u8_val_range v P) as BR.
  vat_open V.
  (* ld a3 = pc ; ld a1 = fe ; mv s1,a0 ; bgeu a3,a1 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: { (* ===== no byte: which = 0 ===== *)
    br_t B1. clear B1.
    assert (EU0 : u8_val v P = 0) by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    assert (EP0 : u8_pc v = mv_pc v) by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite EU0 in K0, K1. rewrite EP0 in KS, K0, K1. change (0 mod 2) with 0 in K0, K1.
    (* +0x1738: beqz s1 *)
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. br_t B2. clear B2.
      (* +0x1758: li s11,2 ; j +0x3acc *)
      zstep. zstep.
      eapply KS; [reflexivity| | exact PB| eassumption| eassumption| exact MU| exact WM].
      vat_close. eassumption.
    - br_f B2. clear B2.
      (* +0x173c: lbu a0,280(sp) ; addw s2,a0,-64 ; mv a0,s1 ; jal inflateReset *)
      pose proof (rw_cells_C8_lo _ _ _ HN) as HN1.
      zstep. clear HN1. zstep. rewrite wb_of_lbu. zstep. zstep.
      eapply K0; [exact PNZ| reflexivity| | exact PB| eassumption| eassumption| exact MU| exact WM].
      vat_close. eassumption. }
  (* ===== the which byte, inline ===== *)
  br_f B1. clear B1.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
  pose proof (zbyte_at_range P (mv_pc v)) as BR0.
  (* +0x9ac: ld a0 = prog ; add a2 = pc+1 ; sd pc *)
  zstep. zstep. zstep.
  assert (EU : u8_val v P = zbyte_at P (mv_pc v)) by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
  assert (EP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
  rewrite EU in K0, K1. rewrite EP in KS, K0, K1.
  (* +0x9b8: beqz s1 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t B2. clear B2.
    (* +0x1758: li s11,2 ; j +0x3acc *)
    zstep. zstep.
    eapply KS; [reflexivity| | exact PB| eassumption| eassumption| exact MU| exact WM].
    vat_close. eassumption.
  - br_f B2. clear B2.
    (* +0x9bc: add a4 ; lbu s0 (the which byte) ; lbu a4,280(sp) ; and s0,s0,1 ; addw s2,a4,-64 *)
    zstep.
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    zstep.
    pose proof (rw_cells_C8_lo _ _ _ HN) as HN1.
    zstep. clear HN1. zstep. zstep. rewrite wb_of_lbu.
    rewrite <- ?ZB.
    set (bb := zbyte_at P (mv_pc v)) in *.
    rewrite ?(land1P bb) by lia.
    pose proof (Z.mod_pos_bound bb 2 ltac:(lia)) as WR.
    (* +0x9d0: beqz s0 *)
    zstep.
    destruct (Z.eq_dec (bb mod 2) 0) as [W0|W1].
    + br_t B3. clear B3.
      (* +0x1744: mv a0,s1 ; jal inflateReset *)
      zstep. zstep.
      eapply K0; [exact PNZ| exact W0| | exact PB| eassumption| eassumption| exact MU| exact WM].
      vat_close. eassumption.
    + br_f B3. clear B3.
      assert (W1' : bb mod 2 = 1) by lia. rewrite W1'.
      eapply K1; [exact PNZ| exact W1'| | exact PB| eassumption| eassumption| exact MU| exact WM].
      vat_close. eassumption.
Qed.

(* ===================================================================== *)
(** ** +0x9d4: s11 := s6, s6 := s10, s10 := s3 ; the Reset2 choices (base, mode) ; jal inflateReset2 *)
(* ===================================================================== *)
Lemma a15_r2 : forall (Q : machine_state -> Prop) (SP pv : Z) (v : vmc) (P : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 1 <= mv_pc v ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P ->
  (forall (m' : word -> option byte) (y12 y13 y14 : word),
     VAT psegs m' (SP + 520) (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_A15_RET_R2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (wi_wbP v P)) y12 y13 y14 x15 x16 x17
                      x18 (Z_to_bv 64 (wi_wbP v P)) x20 x21 x26 x23 x24 x25 x19 x22 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_inflateReset2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v))
                   (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1)) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_A15_W1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PC1 V PB MI PRE K.
  unfold P_A15_W1, P_A15_RET_R2 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s11,s6 ; mv s6,s10 ; mv s10,s3 *)
  zstep. zstep. zstep.
  (* the join at +0x2eec: mv a0,s1 ; mv a1,s3 ; jal inflateReset2 *)
  assert (KK : forall (mx : word -> option byte) (z10 z11 z12 z13 w19 : word), w19 = Z_to_bv 64 (wi_wbP v P) ->
    VAT psegs mx (SP + 520) (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> u8ro psegs mx (mv_prog v) P -> mem_inv psegs mx ->
    munch [(SP + 520 + 16, SP + 520 + 24)] m mx -> wmono psegs m mx ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) z10 z11 z12 z13 x14 x15 x16 x17
                     x18 w19 x20 x21 x26 x23 x24 x25 x19 x22 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x2eec))) fc None mx (seg_rom psegs))).
  { intros mx z10 z11 z12 z13 w19 -> V2 PB2 MI2 MU2 WM2. do 3 zstep.
    eapply (K mx); [exact V2| exact PB2| exact MI2| exact MU2| exact WM2]. }
  vat_open V.
  (* +0x9e0: bltu pc, fe *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_t B1. try clear B1.
    (* +0x9e8: add a2 = prog + pc ; add a3 = pc + 1 ; sd pc ; lbu b0 ; andi s3,b0,7 ; mv a2,a3 *)
    zstep. zstep. zstep.
    replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in * by lia.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    zstep. zstep.
    assert (U0 : u8_val v P = bv_unsigned b0) by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT); exact ZB0).
    assert (UP0 : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    assert (K8 : 0 <= Z.land (bv_unsigned b0) 7 < 8) by (rewrite land7P by lia; apply Z.mod_pos_bound; lia).
    (* +0xa00: bgeu pc+1, fe *)
    zstep.
    destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
    + br_f B2. try clear B2.
      (* +0xa04 j +0x2eac: add a1 = pc+2 ; add a0 = prog + pc+1 ; auipc ; sd pc ; ld magic ; lbu b1 ; mulhu ; slli ; sub ; sub *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      try replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in * by lia.
      destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
      zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
      zstep. zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
        lazymatch R with context [Z_to_bv 64 (bv_unsigned b1 + ?r1 + ?r2)] => change (bv_unsigned b1 + r1 + r2) with (mode5P_expr (bv_unsigned b1)) end end.
      rewrite (mode5P_eq (bv_unsigned b1)) by lia.
      assert (U1 : u8_val (set_pc v (u8_pc v)) P = bv_unsigned b1).
      { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_lt _ _) LT2). exact ZB1. }
      assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v + 2).
      { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_lt _ _) LT2). lia. }
      assert (EW : wi_wbP v P = ZArmsGen.iwb_of (8 + Z.land (bv_unsigned b0) 7) (Z.to_N (bv_unsigned b1 mod 5))).
      { unfold wi_wbP. rewrite U0, U1, land7P by lia. reflexivity. }
      assert (V2 : forall mx, VAT psegs mx (SP + 520) (set_pc (set_pc v (mv_pc v + 1)) (mv_pc v + 2)) ->
                     VAT psegs mx (SP + 520) (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v))))) by (intros mx H; rewrite UP1, UP0; exact H).
      pose proof (Z.mod_pos_bound (bv_unsigned b1) 5 ltac:(lia)) as MR. set (md := bv_unsigned b1 mod 5) in *.
      (* li a1,2 ; beq md,2 *)
      zstep. zstep.
      destruct (Z.eq_dec md 2) as [E2|N2].
      * br_t B3. try clear B3.
        (* +0x3a18: addiw s3,s3,24 ; j join *)
        zstep. zstep.
        eapply KK; [rewrite EW, E2; exact (wbP_m2 _ K8)| apply V2; vat_close; eassumption| eassumption ..].
      * br_f B3. try clear B3. zstep. zstep.
        destruct (Z.eq_dec md 1) as [E1|N1].
        -- br_t B4. try clear B4.
           (* +0x3a0c: li a0,-8 ; subw s3,a0,s3 ; j join *)
           zstep. zstep. zstep.
           eapply KK; [rewrite EW, E1; exact (wbP_m1 _ K8)| apply V2; vat_close; eassumption| eassumption ..].
        -- br_f B4. try clear B4. zstep.
           destruct (Z.eq_dec md 0) as [E0|N0].
           ++ br_f B5. try clear B5.
              (* +0x2ee8: addiw s3,s3,8 ; falls into the join *)
              zstep.
              eapply KK; [rewrite EW, E0; exact (wbP_m0 _ K8)| apply V2; vat_close; eassumption| eassumption ..].
           ++ br_t B5. try clear B5.
              (* +0x3a20: addi a0,-3 ; snez ; ori a1,s3,40 ; addiw a0,-1 ; and s3 ; j join *)
              do 6 zstep.
              eapply KK; [rewrite EW; exact (wbP_m34 _ md K8 ltac:(lia))| apply V2; vat_close; eassumption| eassumption ..].
    + br_t B2. try clear B2.
      (* +0xa08: j +0x2ee8 ; addiw s3,s3,8 *)
      zstep. zstep.
      assert (U1 : u8_val (set_pc v (u8_pc v)) P = 0).
      { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE2). reflexivity. }
      assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v + 1).
      { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE2). reflexivity. }
      assert (EW : wi_wbP v P = ZArmsGen.iwb_of (8 + Z.land (bv_unsigned b0) 7) 0%N).
      { unfold wi_wbP. rewrite U0, U1, land7P by lia. reflexivity. }
      eapply KK; [rewrite EW; exact (wbP_m0 _ K8)| rewrite UP1, UP0; vat_close; eassumption| eassumption ..].
  - br_f B1. try clear B1.
    (* +0x9e4: j +0x2ea4 ; li s3,0 ; bgeu (taken) ; addiw s3,s3,8 *)
    zstep. zstep. zstep. br_t B2. try clear B2. zstep.
    assert (U0 : u8_val v P = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    assert (UP0 : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    assert (U1 : u8_val (set_pc v (u8_pc v)) P = 0).
    { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity. }
    assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v).
    { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity. }
    assert (EW : wi_wbP v P = 8) by (unfold wi_wbP; rewrite U0, U1; reflexivity).
    eapply KK; [rewrite EW; apply bv_eq; vm_compute; reflexivity| rewrite UP1, UP0; vat_close; eassumption| eassumption ..].
Qed.
