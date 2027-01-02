(*                       ARM 26 (OP_CHECKSUM) of the r2 PLAIN pin (api         ,            ), machine pieces 3: THE TWENTY
   CHECKSUM CALLS, target_run+0x1c9c .. target_run+0x1e00.                 11-15                            (the evtRP
   wrappers l.230-261, Section Calls26O / calls26O l.263-445) with the r2 offsets and register roles, over the site
   record CkCallDP_r2.ck_callDP_r2 (the 11-15 CkCallDP lemmas carried to r2; 11-15 hypothesis CK).
   r2 registers: s11 = n, s1 = cut, s2 = the statics pointer (sc_in = 8(s2)) until the twentieth call's arguments; the
   four frame words the calls leave at [SP + 48, SP + 80): a2, a1, cz (crc32_z's), c (crc32's) (11-15: five words at
   [SP + 56, SP + 96)); the band [SP, SP + 48) is not written and is handed back as it came.
   The value ranges (11-15 PA_a26.vA26_ranges, l.338: cks model facts) are a premise VR of the section here.
   The values vA26_* are PA_a26's (       twin, piece           ;     switch). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import CkCallDP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_a26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P26_CALLS3 : Z := (addr! (AddrP.f_target_run + 0x1c9c)).   (** = P_A26_W1.P26_CALLS *)
Definition P26_AGREE3 : Z := (addr! (AddrP.f_target_run + 0x1e00)).   (** = P_A26_W2.P26_AGREE *)
Definition P26_RA20 : Z := (addr! (AddrP.f_target_run + 0x1dfc)).     (** ra of the twentieth call *)

(** the values the segment computes: PA_a26.vA26_* (       twin;     switch) *)

Section Calls26.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Hypothesis CK : ck_callDP_r2.

  (** the leaves with the RESULT as a variable (11-15 P_cksumO_head.v l.230-261): the combine models must never stand
      unfolded next to the machine state *)
  Lemma crc32_combine_evtRP : forall (res : Z) (ra : word) (usp crc1 crc2 len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    res = crc32_combine crc1 crc2 len2 ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrP.img_hi <= lo -> lo <= usp ->
    evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
        (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 DP_CRC32_COMBINE) fc None m (seg_rom psegs)).
  Proof. intros until t6. intros ->. apply (ckc_crc32_combine CK). Qed.

  Lemma crc32_combine_gen_evtRP : forall (res : Z) (ra : word) (usp len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    res = crc32_combine_gen len2 ->
    0 <= len2 < 2 ^ 63 ->
    mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrP.img_hi <= lo -> lo <= usp ->
    evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
        (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 DP_CRC32_COMBINE_GEN) fc None m (seg_rom psegs)).
  Proof. intros until t6. intros ->. apply (ckc_crc32_combine_gen CK). Qed.

  Lemma crc32_combine_op_evtRP : forall (res : Z) (ra : word) (usp crc1 crc2 op lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    res = crc32_combine_op crc1 crc2 op ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
    mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrP.img_hi <= lo -> lo <= usp ->
    evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
        (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 DP_CRC32_COMBINE_OP) fc None m (seg_rom psegs)).
  Proof. intros until t6. intros ->. apply (ckc_crc32_combine_op CK). Qed.

  Variables (SP lo pin n : Z) (staged : list byte) (cut : Z).
  Hypothesis LEN : Z.of_nat (length staged) = n.
  Hypothesis LO : AddrP.img_hi <= lo.
  Hypothesis LOSP : lo + 128 <= SP.
  Hypothesis SPHI : SP + 1328 <= 2^47.
  Hypothesis PIN1 : 1 <= pin.
  Hypothesis PINB : pin + 8192 <= lo.        (** the sc_in block is a heap block: below the stack *)
  Hypothesis NB : n <= 8192.
  Hypothesis CUT : 0 <= cut <= n.

  #[local] Notation vA := (vA26_a staged).
  #[local] Notation vC := (vA26_c pin staged).
  #[local] Notation vA1 := (vA26_a1 staged cut).
  #[local] Notation vA2 := (vA26_a2 staged cut).
  #[local] Notation vC1 := (vA26_c1 pin staged cut).
  #[local] Notation vC2 := (vA26_c2 pin staged cut).
  #[local] Notation vAC := (vA26_ac n staged cut).

  Hypothesis VR : 0 <= vA < 2^32 /\ 0 <= vC < 2^32 /\ 0 <= vA1 < 2^32 /\ 0 <= vA2 < 2^32
                  /\ 0 <= vC1 < 2^32 /\ 0 <= vC2 < 2^32 /\ 0 <= crc32_combine_gen (n - cut) < 2^32 /\ crc32_combine_gen (n - cut) mod 2^32 <> 0.

  (** the frame words the calls leave at 48 .. 80(sp): a2, a1, c (crc32_z's), c (crc32's) *)
  Definition ck_words (m : word -> option byte) : Prop :=
    rw_cells psegs m (SP + 48) [C8 (Z_to_bv 64 vA2); C8 (Z_to_bv 64 vA1); C8 (Z_to_bv 64 vC); C8 (Z_to_bv 64 vC)].

  Lemma calls26_r2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (jl jf : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    stk psegs m lo SP -> mem_inv psegs m ->
    rw_cells psegs m SP [CB 48 jl] ->
    rw_cells psegs m (SP + 48) [CB 32 jf] ->
    rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 pin)] ->
    bytes_at psegs m pin staged ->
    (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (vcc vgen vcg : Z),
       vcc = crc32_combine vC1 vC2 (n - cut) -> vgen = crc32_combine_gen (n - cut) -> vcg = crc32_combine_op vC1 vC2 vgen ->
       stk psegs m' lo SP -> mem_inv psegs m' -> munch [(lo, SP + 80)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' SP [CB 48 jl] ->
       ck_words m' ->
       rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 pin)] -> bytes_at psegs m' pin staged ->
       evt psegs Q (MS (mkR (Z_to_bv 64 P26_RA20) (Z_to_bv 64 SP) x3 x4 y5 y6 y7
                        (Z_to_bv 64 vgen) (Z_to_bv 64 cut) (Z_to_bv 64 vcg) y11 y12 y13 y14 y15 y16 y17
                        (Z_to_bv 64 vAC) (Z_to_bv 64 vA) (Z_to_bv 64 vcg) (Z_to_bv 64 vC2) (Z_to_bv 64 vA) x23
                        (Z_to_bv 64 vcc) x25 (Z_to_bv 64 vC1) (Z_to_bv 64 n) y28 y29 y30 y31)
             F (Z_to_bv 64 P26_AGREE3) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 cut) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 PDSL_STATICS) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 n) x28 x29 x30 x31)
          F (Z_to_bv 64 P26_CALLS3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ST MI LOWB FR SC BY K.
    unfold P26_CALLS3, P26_AGREE3, P26_RA20, ck_words in *.
    destruct VR as (Ra & Rc & Ra1 & Ra2 & Rc1 & Rc2 & Rg & Gnz).
    pose proof (munch_refl [(lo, SP + 80)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* the payload facts for the calls *)
    assert (BYS : forall mx, bytes_at psegs mx pin staged ->
              bytes_at psegs mx pin (firstn (Z.to_nat cut) staged) /\ bytes_at psegs mx (pin + cut) (skipn (Z.to_nat cut) staged)).
    { intros mx B. rewrite <- (firstn_skipn (Z.to_nat cut) staged) in B. apply (proj1 (bytes_at_app _ _ _ _ _)) in B. destruct B as [B1 B2].
      rewrite length_firstn in B2. replace (Z.of_nat (Nat.min (Z.to_nat cut) (length staged))) with cut in B2 by lia.
      split; [exact B1| exact B2]. }
    assert (L1 : Z.of_nat (length (firstn (Z.to_nat cut) staged)) = cut) by (rewrite length_firstn; lia).
    assert (L2 : Z.of_nat (length (skipn (Z.to_nat cut) staged)) = n - cut) by (rewrite length_skipn; lia).
    (* the four frame words, the statics' pointer cell *)
    pose proof (rw_cells_split_CB psegs m (SP + 48) [] 32 jf [] [8; 8; 8; 8]%nat FR ltac:(reflexivity)) as FR4.
    cbn [mk_CB_cells app] in FR4. clear FR.
    unfold PDSL_STATICS in *.
    let t := eval vm_compute in (AddrP.d_dsl_alloc_armed + 8) in change (AddrP.d_dsl_alloc_armed + 8) with t in *.
    (* 1: adler32(0, NULL, 0): li a0,0 ; li a1,0 ; li a2,0 ; jal *)
    zstep. zstep. zstep. zstep.
    call (ckc_adler32_null CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1cac))) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 2: adler32(1, sc_in, n): ld a1,8(s2) ; sext.w s0,s11 ; mv a2,s0 ; jal *)
    zstep. zstep. rewrite ?Z.add_0_r, ?(swrap32_id n) by lia. zstep. zstep.
    call (ckc_adler32 CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1cbc))) SP 1 pin n n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. fold vA.
    (* mv s3,a0 ; 3: adler32_z(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call (ckc_adler32_z_null CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1cd0))) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 4: adler32_z(1, sc_in, n): ld a1,8(s2) ; mv a2,s11 ; jal *)
    zstep. zstep. zstep.
    call (ckc_adler32_z CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1cdc))) SP 1 pin n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | exact ST | exact LO | lia | lia | intros; lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. fold vA.
    (* mv s6,a0 ; 5: crc32(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call (ckc_crc32_null CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1cf0))) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 6: crc32(0, sc_in, n): ld a1,8(s2) ; mv a2,s0 ; jal *)
    zstep. zstep. zstep.
    call (ckc_crc32 CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1cfc))) SP 0 pin n n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. fold vC.
    (* sd a0,72(sp) ; 7: crc32_z(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call (ckc_crc32_z_null CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1d10))) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 8: crc32_z(0, sc_in, n): ld a1,8(s2) ; mv a2,s11 ; jal *)
    zstep. zstep. zstep.
    call (ckc_crc32_z CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1d1c))) SP 0 pin n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | exact ST | exact LO | lia | lia | intros; lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. fold vC.
    (* sd a0,64(sp) ; 9: adler32(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call (ckc_adler32_null CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1d30))) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 10: adler32(1, sc_in, cut): ld a1,8(s2) ; mv a2,s1 ; jal *)
    zstep. zstep. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    call (ckc_adler32 CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1d3c))) SP 1 pin cut cut lo (firstn (Z.to_nat cut) staged));
      [exact BYa | exact L1 | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. clear BYa BYb. fold vA1.
    (* mv s4,a0 ; sd a0,56(sp) ; 11: adler32(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    call (ckc_adler32_null CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1d54))) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 12: adler32(1, sc_in + cut, n - cut): ld a1,8(s2) ; sub s0,s11,s1 ; add a1,a1,s1 ; subw s5,s11,s1 ; mv a2,s5 ; jal *)
    zstep. zstep. zstep. zstep. rewrite ?(swrap32_id (n - cut)) by lia. zstep. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    call (ckc_adler32 CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1d6c))) SP 1 (pin + cut) (n - cut) (n - cut) lo (skipn (Z.to_nat cut) staged));
      [exact BYb | exact L2 | lia | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. clear BYa BYb. fold vA2.
    (* mv s8,a0 ; sd a0,48(sp) ; 13: crc32(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    call (ckc_crc32_null CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1d84))) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 14: crc32(0, sc_in, cut): ld a1,8(s2) ; mv a2,s1 ; jal *)
    zstep. zstep. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    call (ckc_crc32 CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1d90))) SP 0 pin cut cut lo (firstn (Z.to_nat cut) staged));
      [exact BYa | exact L1 | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. clear BYa BYb. fold vC1.
    (* mv s10,a0 ; 15: crc32(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call (ckc_crc32_null CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1da4))) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 16: crc32(0, sc_in + cut, n - cut): ld a1,8(s2) ; add a1,a1,s1 ; mv a2,s5 ; jal *)
    zstep. zstep. zstep. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    call (ckc_crc32 CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1db4))) SP 0 (pin + cut) (n - cut) (n - cut) lo (skipn (Z.to_nat cut) staged));
      [exact BYb | exact L2 | lia | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. clear BYa BYb. fold vC2.
    (* mv s5,a0 ; 17: adler32_combine(a1, a2, n - cut): mv a0,s4 ; mv a1,s8 ; mv a2,s0 ; jal *)
    zstep. zstep. zstep. zstep. zstep.
    call (ckc_adler32_combine CK F fc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1dc8))) SP vA1 vA2 (n - cut) lo);
      [lia | lia | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI. fold vAC.
    (* mv s2,a0 ; 18: crc32_combine(c1, c2, n - cut): mv a0,s10 ; mv a1,s5 ; mv a2,s0 ; jal; the combine models stay FOLDED *)
    zstep. zstep. zstep. zstep. zstep.
    assert (exists v, v = crc32_combine vC1 vC2 (n - cut)) as [vcc Ecc] by (eexists; reflexivity).
    call (crc32_combine_evtRP vcc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1ddc))) SP vC1 vC2 (n - cut) lo);
      [exact Ecc | lia | lia | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
    (* mv s8,a0 ; 19: crc32_combine_gen(n - cut): mv a0,s0 ; jal *)
    zstep. zstep. zstep.
    assert (exists v, v = crc32_combine_gen (n - cut)) as [vgen Egen] by (eexists; reflexivity).
    assert (RG : 0 <= vgen < 2^32 /\ vgen mod 2^32 <> 0) by (rewrite Egen; split; [exact Rg| exact Gnz]).
    call (crc32_combine_gen_evtRP vgen (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1de8))) SP (n - cut) lo);
      [exact Egen | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
    (* mv s0,a0 ; 20: crc32_combine_op(c1, c2, gen): mv a0,s10 ; mv a1,s5 ; mv a2,s0 ; jal *)
    zstep. zstep. zstep. zstep. zstep.
    assert (exists v, v = crc32_combine_op vC1 vC2 vgen) as [vcg Ecg] by (eexists; reflexivity).
    call (crc32_combine_op_evtRP vcg (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1dfc))) SP vC1 vC2 vgen lo);
      [exact Ecg | lia | lia | lia | exact (proj2 RG) | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
    (* mv s4,a0 *)
    zstep.
    eapply K; [exact Ecc| exact Egen| exact Ecg| exact ST| exact MI| exact MU| exact WM| eassumption| eassumption| eassumption| exact BY].
  Qed.
End Calls26.
