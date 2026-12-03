(*                        (row A_S01_T,    ;           's relabel/e12 base,       ): THE r2 ASan
   D17b/DUA/Tr2/Sp/A_tr_T2.v. The 11-15 walk (header below) REWRITTEN FOR THE r2 CODE, target_run+0x2dc .. +0x36c
   (                                 ; symbol + offset only):
     +0x2dc auipc a1 ; ld a0,-1244(a1) (the seed constant) ; sd a0,360(s1) ; beqz s4 (config_len = 0: +0x33c li s3,0) ;
     srli a0,s6,3 ; add a0,a0,s8 ; lb a0,0(a0) ; beqz a0 (config[0]'s shadow byte; else j to an __asan_report) ;
     +0x300 lbu s3,0(s6) ; li a0,1 ; beq s4,a0 (-> +0x340) ;
     addi a0,s6,1 ; srli a2,a0,3 ; ld a3,456(s1) (SHB, frame word 57) ; add a2,a2,a3 ; lb a2,0(a2) ; beqz a2 ;
     +0x328 lbu a0,0(a0) ; ld a1,-1244(a1) ; xor a0,a0,a1 ; sd a0,360(s1) ; j ;
     +0x340 li a0,3 ; srli s2,s3,2 ; sd s5,56(s1) ; sd s6,328(s1) ; sd s10,40(s1) ; bltu s4,a0 (-> +0x364 li a0,0 ;
     li a1,0) else addi a0,s6,2 ; addi a1,s4,-2 ; j ; +0x36c jal tramp_alloc_extend (DAImg.paef_extend_entry).
   WHAT DIFFERS FROM 11-15: config_len in s4 and cfgA in s6 (11-15 s9 / s4); config[1]'s shadow base reloaded from frame
   word 57 (premise nth 57 ws = SHB); the walk ALSO stores the frame words 7 (56) := Fr (s5), 41 (328) := cfgA (s6) and
   5 (40) := V's shadow address (s10) (11-15 stored 5 and 7 in part 2); the return label is target_run+0x370.
   The continuation keeps words 43, 44, 57, 70. *)
(* s5,           , WITH ArmStmtA r4 (the conjunct `ac_sp F - 32 <= al_top`;             's ruling (A) on my note
   -2336): THE REAL FRAME's FOOTPRINT HERE IS 672 BYTES (`rng RNG S1 672`) WHERE THE EDITION BEFORE HAD 704: the frame's
   last 32 bytes can lie above al_top, and fpA's first clause gives no more. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 DRAFT of
   DUA/Sp/A_tr_T2, WRITTEN ANEW FOR THE ORIGINAL's CODE;           's method and tactics as in the patched text.
   target_run's prologue on the ORIGINAL ASan image, part 3a: from __asan_set_shadow_00's return to                 's
   entry. WHAT IT LEAVES: the frame word 45 (360) := the seed (the constant, xor config[1] when config_len >= 2);
   s3 = c0 = config[0] (0 when config_len = 0), s2 = c0 >> 2;                 's arguments (NULL, 0 when
   config_len < 3, else config + 2, config_len - 2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_T0 A_tr_T1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** tramp_alloc_extend's return address (the jal at target_run+0x36c) *)
Definition A_TR_T2RA : Z := AddrA.f_target_run + 0x370.

(** the seed constant target_run loads (dsl.c's rng xor; the 64-bit golden-ratio constant) *)
Definition A_RNG_XOR : Z := 11400714819323198485.

(** c0 and the seed as target_run computes them from the config bytes *)
Definition t2_c0A (L : Z) (cfg : list byte) : Z := if L =? 0 then 0 else zbyte_at cfg 0.
Definition t2_seedA (L : Z) (cfg : list byte) : Z := if L <? 2 then A_RNG_XOR else Z.lxor (zbyte_at cfg 1) A_RNG_XOR.

Section TrT2.
Context {rc : runConstT}.

Lemma A_tr_T2 : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 cfgA Lc Fr VSH : Z) (cfg : list byte) (ws : list Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s7 s9 s11 t3 t4 t5 t6 : word),
  ATOP + 8192 <= S1 -> S1 + 704 <= 2^47 ->
  length ws = 75%nat -> rw_cells psegs m S1 (zcells ws) -> nth 57 ws 0 = SHB ->
  u8ro psegs m cfgA cfg -> Z.of_nat (length cfg) = Lc -> cfgA mod 8 = 2 -> 0 < cfgA -> cfgA + Lc <= ATOP ->
  u8ro psegs m (shadow_of cfgA) [Z_to_bv 8 0] -> shadow_of cfgA + 1 <= S1 ->
  mem_inv psegs m -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG S1 672 -> rng RNG cfgA Lc -> rng RNG (shadow_of cfgA) 1 ->
  (forall (m' : word -> option byte) (ws' : list Z) (a2' a3' : word),
     length ws' = 75%nat ->
     nth 45 ws' 0 = t2_seedA Lc cfg -> nth 7 ws' 0 = Fr -> nth 41 ws' 0 = cfgA -> nth 5 ws' 0 = VSH ->
     nth 70 ws' 0 = nth 70 ws 0 -> nth 57 ws' 0 = SHB -> nth 43 ws' 0 = nth 43 ws 0 -> nth 44 ws' 0 = nth 44 ws 0 ->
     rw_cells psegs m' S1 (zcells ws') ->
     u8ro psegs m' cfgA cfg -> u8ro psegs m' (shadow_of cfgA) [Z_to_bv 8 0] ->
     munch [(S1, S1 + 600)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 A_TR_T2RA) (Z_to_bv 64 S1) gp tp t0 t1 t2 s0 (Z_to_bv 64 S1)
                (Z_to_bv 64 (if Lc <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if Lc <? 3 then 0 else Lc - 2)) a2' a3' a4 a5 a6 a7
                (Z_to_bv 64 (Z.shiftr (t2_c0A Lc cfg) 2)) (Z_to_bv 64 (t2_c0A Lc cfg)) (Z_to_bv 64 Lc) (Z_to_bv 64 Fr)
                (Z_to_bv 64 cfgA) s7 (Z_to_bv 64 SHB) s9 (Z_to_bv 64 VSH) s11 t3 t4 t5 t6)
           F (Z_to_bv 64 paef_extend_entry) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q
    (MS (mkR ra (Z_to_bv 64 S1) gp tp t0 t1 t2 s0 (Z_to_bv 64 S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 Lc)
             (Z_to_bv 64 Fr) (Z_to_bv 64 cfgA) s7 (Z_to_bv 64 SHB) s9 (Z_to_bv 64 VSH) s11 t3 t4 t5 t6)
        F (Z_to_bv 64 A_TR_T1END) fc None m (seg_rom psegs)).
Proof.
  intros until t6. intros AS1 S147 LW FWS W57 CB CL C8 C0 CT SC SCS MI RIMG RS1 RC RSC K.
  unfold shadow_of in RSC.
  unfold A_TR_T1END, A_TR_T2RA, paef_extend_entry in *.
  pose proof (@ATOP_lo rc) as AL.
  pose proof (munch_refl [(S1, S1 + 600)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold shadow_of in SC, SCS. pose proof SCS as SCS'. unfold SHB in SCS'.
  (* the 75 frame words, each as its own cell; word 57 is the shadow base *)
  rewrite (zs_nth_eta ws) in FWS. rewrite LW in FWS. unfold zcells in FWS. cbn [seq map] in FWS.
  rewrite W57 in FWS.
  (* auipc a1 ; ld a0,-1244(a1) ; sd a0,360(s1) ; beqz s4 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec Lc 0) as [L0|L0].
  - brF_t B0. clear B0.
    (* li s3,0 *)
    zstep.
    replace (t2_c0A Lc cfg) with 0 in K by (unfold t2_c0A; rewrite (proj2 (Z.eqb_eq _ _) L0); reflexivity).
    replace (t2_seedA Lc cfg) with A_RNG_XOR in K by (unfold t2_seedA; rewrite (proj2 (Z.ltb_lt Lc 2) ltac:(lia)); reflexivity).
    replace (Lc <? 3) with true in K by (symmetry; apply Z.ltb_lt; lia).
    (* li a0,3 ; srli s2,s3,2 ; sd s5,56(s1) ; sd s6,328(s1) ; sd s10,40(s1) ; bltu s4,a0 (taken) ; li a0,0 ; li a1,0 ; jal *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    brF_t B3. clear B3. zstep. zstep. zstep.
    lazymatch type of FWS with rw_cells _ ?mm _ ?cs => let ws' := zs_of cs in eapply (K mm ws') end.
    all: try reflexivity.
    all: eassumption.
  - brF_f B0. clear B0.
    pose proof (u8ro_read psegs _ _ [Z_to_bv 8 0] 0 (Z_to_bv 8 0) (wa (Z.shiftr cfgA 3 + SHB + 0)) SC eq_refl ltac:(lia) eq_refl)
      as RS0.
    rewrite Z.add_0_r in RS0.
    (* srli a0,s6,3 ; add a0,a0,s8 ; lb a0,0(a0) ; beqz a0 *)
    zstep. zstep. zstep. zstep. if_true.
    destruct (nth_error_in cfg 0 ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ cfgA cfg 0 b0 (wa (cfgA + 0)) CB NB0 ltac:(lia) eq_refl) as RD0.
    replace (wa (cfgA + 0)) with (wa cfgA) in RD0 by (f_equal; lia).
    (* lbu s3,0(s6) ; li a0,1 ; beq s4,a0 *)
    zstep. zstep. zstep.
    replace (t2_c0A Lc cfg) with (bv_unsigned b0) in K by (unfold t2_c0A; rewrite (proj2 (Z.eqb_neq _ _) L0), ZB0; reflexivity).
    destruct (Z.eq_dec Lc 1) as [L1|L1].
    + brF_t B1. clear B1.
      replace (t2_seedA Lc cfg) with A_RNG_XOR in K by (unfold t2_seedA; rewrite (proj2 (Z.ltb_lt Lc 2) ltac:(lia)); reflexivity).
      replace (Lc <? 3) with true in K by (symmetry; apply Z.ltb_lt; lia).
      (* li a0,3 ; srli s2,s3,2 ; the three frame words ; bltu s4,a0 (taken) ; li a0,0 ; li a1,0 ; jal *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      brF_t B3. clear B3. zstep. zstep. zstep.
      lazymatch type of FWS with rw_cells _ ?mm _ ?cs => let ws' := zs_of cs in eapply (K mm ws') end.
      all: try reflexivity.
      all: eassumption.
    + brF_f B1. clear B1.
      (* addi a0,s6,1 ; srli a2,a0,3 ; ld a3,456(s1) ; add a2,a2,a3 ; lb a2,0(a2) ; beqz a2 *)
      assert (E1 : Z.shiftr (cfgA + 1) 3 = Z.shiftr cfgA 3) by (rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      zstep. zstep. rewrite E1.
      zstep. zstep. zstep. zstep. if_true.
      destruct (nth_error_in cfg 1 ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegs _ cfgA cfg 1 b1 (wa (cfgA + 1)) CB NB1 ltac:(lia) eq_refl) as RD1.
      (* lbu a0,0(a0) ; ld a1,-1244(a1) ; xor ; sd a0,360(s1) ; j *)
      zstep. zstep. zstep. zstep. zstep.
      replace (t2_seedA Lc cfg) with (Z.lxor (bv_unsigned b1) A_RNG_XOR) in K
        by (unfold t2_seedA; rewrite (proj2 (Z.ltb_ge Lc 2) ltac:(lia)), ZB1; reflexivity).
      (* li a0,3 ; srli s2,s3,2 ; sd s5,56(s1) ; sd s6,328(s1) ; sd s10,40(s1) ; bltu s4,a0 *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      destruct (Z.ltb_spec Lc 3) as [L3|L3].
      * brF_t B3. clear B3. zstep. zstep. zstep.
        lazymatch type of FWS with rw_cells _ ?mm _ ?cs => let ws' := zs_of cs in eapply (K mm ws') end.
        all: try reflexivity.
        all: eassumption.
      * brF_f B3. clear B3. (* addi a0,s6,2 ; addi a1,s4,-2 ; j ; jal *)
        zstep. zstep. zstep. zstep.
        replace (Lc - 2) with (Lc + -2) in K by lia.
        lazymatch type of FWS with rw_cells _ ?mm _ ?cs => let ws' := zs_of cs in eapply (K mm ws') end.
        all: try reflexivity.
        all: eassumption.
Qed.
End TrT2.
