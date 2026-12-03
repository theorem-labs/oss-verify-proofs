(*              (Part D,           ): deflateInit2_ LAYER A, the parameter checks that FAIL (Deflate.di_bad = true):
   the entry, `strm->msg = Z_NULL`, then every path through the level / windowBits / strategy tests and segment 0b's
   tests (ZdInitRawU.init2_seg0 / init2_seg0b take the passing branches) to the shared exit at + 0x310 with
   a0 = Z_STREAM_ERROR, and the epilogue (ZdInitRawU.init2_ret). No hook call, no other store.
   zlib 1.4 (                 ; read in the 1.4 UBSan ELF, deflateInit2_ at deflateSetDictionary+0x80): STATEMENT CHANGES on code facts:
   the frame is 80 bytes (bad_post's munch, init2_bad's stack premise) and the shared exit is at + 0x320 (fill_window+0x6c;
   the offset map had written + 0x328 by position). The tests and their branch directions are those of 1.3.1. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require Import ZdInitCellU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdInitRawU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** what di_bad = true says: windowBits below -15, the strategy out of range, or segment 0b's tests fail *)
Lemma di_bad_cases : forall level wb ml st0, di_bad level Z_DEFLATED wb ml st0 = true ->
  wb < -15 \/ st0 < 0 \/ 4 < st0
  \/ ~ (0 <= di_level level <= 9 /\ 1 <= ml <= 9 /\ 8 <= di_wb wb <= 15 /\ (di_wb wb = 8 -> di_wrap wb = 1)).
Proof.
  (*           (G09 speed,     ): no case search over every comparison (3.0 - 3.6 s u). The first three disjuncts are decided
     directly; under the fourth's negation each of di_bad's eleven tests is rewritten to false, with di_level / di_wb / di_wrap
     kept folded (they are atoms of the statement), so di_bad reads false = true. *)
  intros level wb ml st0 H.
  destruct (Z_lt_le_dec wb (-15)) as [W|W]; [left; exact W| right].
  destruct (Z_lt_le_dec st0 0) as [S1|S1]; [left; exact S1| right].
  destruct (Z_lt_le_dec 4 st0) as [S2|S2]; [left; exact S2| right].
  intros (L & M & B & WR). revert H.
  unfold di_bad, di_chk, MAX_MEM_LEVEL, Z_FIXED, Z_DEFLATED.
  rewrite (proj2 (Z.ltb_ge wb (-15)) W), Bool.andb_false_r.
  rewrite (proj2 (Z.ltb_ge ml 1) ltac:(lia)), (proj2 (Z.ltb_ge 9 ml) ltac:(lia)).
  rewrite (proj2 (Z.ltb_ge (di_wb wb) 8) ltac:(lia)), (proj2 (Z.ltb_ge 15 (di_wb wb)) ltac:(lia)).
  rewrite (proj2 (Z.ltb_ge (di_level level) 0) ltac:(lia)), (proj2 (Z.ltb_ge 9 (di_level level)) ltac:(lia)).
  rewrite (proj2 (Z.ltb_ge st0 0) ltac:(lia)), (proj2 (Z.ltb_ge 4 st0) ltac:(lia)).
  (* the reflect destruct turns `di_wb wb =? 8` into true / false itself *)
  destruct (Z.eqb_spec (di_wb wb) 8) as [E|E]; [rewrite (proj2 (Z.eqb_eq _ _) (WR E)) |]; cbn; discriminate.
Qed.

(** addiw a2,ml,-10 then bltu a2,-9: the test of memLevel in [1, 9], for any int memLevel (the 32-bit wrap included) *)
Lemma swrap32_range : forall z, -2^31 <= bv_swrap 32 z < 2^31.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(** the walker's form: the register holds ml mod 2^64; the 32-bit add wraps only below -2^31 + 10 *)
Lemma swrap_ml_eq : forall ml, -2^31 <= ml < 2^31 ->
  bv_swrap 32 (ml mod 18446744073709551616 + -10) = if ml <? -2^31 + 10 then ml - 10 + 2^32 else ml - 10.
Proof.
  intros ml H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  destruct (Z.ltb_spec ml (-2^31 + 10)); Z.div_mod_to_equations; lia.
Qed.

(** the shared exit (+ 0x310) with a0 = Z_STREAM_ERROR: the epilogue *)
Definition bad_post (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv : Z) (ms' : machine_state) : Prop :=
  exists (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' : word),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-2)) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m1 (seg_rom psegs)
    /\ mem_inv psegs m1 /\ stk psegs m1 lo (bv_unsigned sp) /\ rw_cells psegs m1 pv ZdInitRawU.zs_msg0
    /\ munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56)] m m1 /\ wmono psegs m m1.

Ltac bad_exit :=
  eapply evt_cut; [eapply ZdInitRawU.init2_ret; [eassumption| lia| unfold ZdInitRawU.di_frame; eassumption]|];
  let ms := fresh "ms" in let E := fresh "E" in let STx := fresh "STx" in
  intros ms (E & STx); subst ms; apply evt_done; unfold bad_post;
  do 11 eexists; split; [reflexivity|];
  split; [eassumption|]; split; [exact STx|]; split; [eassumption|]; split; eassumption.

(** segment 0b's tests from + 0xf8 when they fail: on to + 0x310, a0 kept *)
Lemma init2_seg0b_bad : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a6 : word) (lv w ml st0 f : Z),
  -2^31 <= lv < 2^31 -> 0 <= w < 2^31 - 16 -> -2^31 <= ml < 2^31 -> (f = 0 \/ f = 1) ->
  ~ (0 <= lv <= 9 /\ 1 <= ml <= 9 /\ 8 <= w <= 15 /\ (w = 8 -> f = 0)) ->
  (forall (t1' a2' : word),
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1' t2 s0 s1 a0 (Z_to_bv 64 lv) a2' (Z_to_bv 64 w) (Z_to_bv 64 ml) (Z_to_bv 64 st0) a6
                (Z_to_bv 64 f) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x320))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 lv) (Z_to_bv 64 8) (Z_to_bv 64 w) (Z_to_bv 64 ml)
             (Z_to_bv 64 st0) a6 (Z_to_bv 64 f) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0xfc))) fc None m (seg_rom psegs)).
Proof.
  intros until f. intros LR WR MR FR BAD K.
  (* li t1,9 ; bltu t1,level *)
  zstep. zstep.
  destruct (Z_le_gt_dec 0 lv) as [L0|L0]; [destruct (Z_le_gt_dec lv 9) as [L9|L9]|].
  2-3: br_t B0; apply K.
  br_f B0. try clear B0.
  (* li t1,8 ; bne method,8 *)
  zstep. zstep. br_f B1. try clear B1.
  (* addiw a2,ml,-10 ; li t1,-9 ; bltu a2,t1 *)
  zstep. rewrite (swrap_ml_eq ml MR). destruct (Z.ltb_spec ml (-2^31 + 10)) as [MW|MW].
  { zstep. zstep. br_t B2. apply K. }
  zstep. zstep.
  destruct (Z_le_gt_dec 1 ml) as [M1|M1]; [destruct (Z_le_gt_dec ml 9) as [M9|M9]|].
  2-3: br_t B2; apply K.
  br_f B2. try clear B2.
  (* addiw a2,w,-16 ; li t1,-8 ; bltu a2,t1 *)
  zstep. try rewrite (Z.mod_small w 18446744073709551616) by lia. rewrite ZdInitRawU.swrap_id32 by lia. zstep. zstep.
  destruct (Z_le_gt_dec 8 w) as [W8|W8]; [destruct (Z_le_gt_dec w 15) as [W15|W15]|].
  2-3: br_t B3; apply K.
  br_f B3. try clear B3.
  (* addi a2,w,-8 ; seqz ; and a7 ; bnez *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec w 8) as [E8|E8].
  - subst w. assert (F1 : f = 1) by (destruct FR as [->| ->]; [exfalso; apply BAD; lia| reflexivity]).
    subst f. zstep. first [br_t B4| idtac]. apply K.
  - exfalso. apply BAD. lia.
Qed.

Ltac seg0b_go :=
  eapply init2_seg0b_bad; [lia| lia| lia| first [left; reflexivity| right; reflexivity]| lia| intros ? ?; bad_exit].

(** the entry on parameters deflateInit2_ refuses: Z_STREAM_ERROR, strm->msg = Z_NULL, nothing else written *)
Lemma init2_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv level wb ml st0 : Z),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m pv ZdInitRawU.zs_fresh -> 0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) ->
  -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
  di_bad level Z_DEFLATED wb ml st0 = true ->
  evt psegs (bad_post m F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb)
             (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 AddrU.d_lit_zlib_version) (Z_to_bv 64 112)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflateInit2_) fc None m (seg_rom psegs)).
Proof.
  intros until st0. intros MI ST LOSP ZS PV0 PVH PV8 PVS LR WR MR SR DB.
  pose proof (di_bad_cases _ _ _ _ DB) as DBC. clear DB.
  unfold ZdInitRawU.zs_fresh in ZS. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  carve_frame 80%nat ST.
  (* prologue (1.4): addi sp,-80 ; nine sd ; mv t0,a0 *)
  do 11 zstep.
  (* li a0,-6 ; beqz version ; li t1,112 ; bne stream_size ; lbu ; li a7,'1' ; bne *)
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. zstep. br_f B2. try clear B2.
  (* li a0,-2 ; beqz strm ; andi ; bnez (alignment trap) *)
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f_by B4 ltac:(apply B4; apply land7_mod8; lia). try clear B4.
  (* ld zalloc ; sd zero,48 (msg) ; beqz ; ld zfree ; beqz *)
  zstep. zstep. zstep. br_f B5. try clear B5.
  zstep. zstep. br_f B6. try clear B6.
  (* li a7,-1 ; beq level,-1 *)
  zstep. zstep.
  unfold di_level, di_wrap, di_wb in DBC.
  destruct (Z.eq_dec level (-1)) as [L1|L1].
  - (* Z_DEFAULT_COMPRESSION: li a1,6 ; bgez wb *)
    br_t B7. try clear B7. zstep. zstep.
    rewrite (proj2 (Z.eqb_eq level Z_DEFAULT_COMPRESSION) L1) in DBC. cbv beta iota in DBC.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    + (* raw: li a7,-15 ; bltu wb,-15 *)
      br_f B8. try clear B8. zstep. zstep.
      destruct (Z_lt_le_dec wb (-15)) as [W15|W15]; [br_t B9; bad_exit|].
      br_f B9. try clear B9.
      (* li s4,0 ; negw ; li a7,1 ; li t1,4 ; bgeu 4,strategy *)
      zstep. zstep. rewrite ZdInitRawU.negw_small by lia. zstep. zstep. zstep.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in DBC. cbv beta iota in DBC.
      destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
      2-3: br_f B10; zstep; bad_exit.
      br_t B10. try clear B10. seg0b_go.
    + br_t B8. try clear B8.
      (* li a7,16 ; bltu wb,16 *)
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      * (* gzip: addiw wb,-16 ; li s4,2 ; li a7,1 ; li t1,4 ; bgeu 4,strategy *)
        br_f B9. try clear B9.
        zstep. try rewrite (Z.mod_small wb 18446744073709551616) by lia. rewrite ZdInitRawU.swrap_id32 by lia.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_f B10; zstep; bad_exit.
        br_t B10. try clear B10. seg0b_go.
      * (* zlib: li a7,0 ; li s4,1 ; li t1,4 ; bltu 4,strategy *)
        br_t B9. try clear B9.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_t B10; bad_exit.
        br_f B10. try clear B10. seg0b_go.
  - br_f B7. try clear B7.
    rewrite (proj2 (Z.eqb_neq level Z_DEFAULT_COMPRESSION) L1) in DBC. cbv beta iota in DBC.
    (* bltz wb *)
    zstep.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    + br_t B8. try clear B8. zstep. zstep.
      destruct (Z_lt_le_dec wb (-15)) as [W15|W15]; [br_t B9; bad_exit|].
      br_f B9. try clear B9.
      zstep. zstep. rewrite ZdInitRawU.negw_small by lia. zstep. zstep. zstep.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in DBC. cbv beta iota in DBC.
      destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
      2-3: br_f B10; zstep; bad_exit.
      br_t B10. try clear B10. seg0b_go.
    + br_f B8. try clear B8.
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      * br_f B9. try clear B9.
        zstep. try rewrite (Z.mod_small wb 18446744073709551616) by lia. rewrite ZdInitRawU.swrap_id32 by lia.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_f B10; zstep; bad_exit.
        br_t B10. try clear B10. seg0b_go.
      * br_t B9. try clear B9.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_t B10; bad_exit.
        br_f B10. try clear B10. seg0b_go.
Qed.
