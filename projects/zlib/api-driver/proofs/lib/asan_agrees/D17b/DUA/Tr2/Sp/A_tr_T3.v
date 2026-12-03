(*                        (row A_S01_T,    ;           's relabel/e12 base,       ): THE r2 ASan
   D17b/DUA/Tr2/Sp/A_tr_T3.v. The 11-15 walk (header below) REWRITTEN FOR THE r2 CODE, target_run+0x370 .. +0x540, ending
   at the repeat head target_run+0x544 (`sd a0,480(s1)`) (                                 ; symbol + offset only):
     +0x370 andi a0,s3,3 ; sd a0,368(s1) ; andi a1,s2,6 ; auipc a0 ; lbu a3,252(a0) (dsl_alloc_armed) ; li a2,1024 ;
     addi a4,s9,400 ; sd a4,64(s1) ; addi s10,s9,480 ; auipc a4 ; sd a4,184(s1) ; ld s6,456(s1) ; beqz a3 (armed: not
     taken) ; sb zero,252(a0) ; li a0,1 ; ld a3,184(s1) ; sb a0,260(a3) (fa_ready := 1) ;
     +0x3b4 .. +0x540: 100 instructions, the flag word 256 := 0, li a0,0, and the frame's constants (r2
     ArmStmtA.aflo_cells,                              ), ending with sd s4,336 ; sd s8,520 ; sd s3,392 ; sd s2,408.
   WHAT DIFFERS FROM 11-15: r2's frame layout (aflo_cells r2: words 24 .. 560, one flag word 256, the repeat counter 480);
   the fake frame's base in s9 (11-15 s5); config_len in s4 (11-15 s9); SHB from frame word 57 into s6; the registers
   at the repeat head as r2 ArmStmtA.arm_regsA fixes them: s6 = SHB, s8 = Fr + 160, s9 = V + 576, s10 = V = Fr + 480,
   s11 = V + 192, with a0 = 0, s2 = 0x8010, s3 = 0x2010, s5 = 1; t3_TA / t3_XA over r2's atrsA / ascrA (at_j16 new,
   at_f248 gone, at_rep = word 60; the scratch words 14 .. 22, 31, 53). Premises from the parts before: the frame words
   5, 7, 41, 57, 70 (A_tr_T1 / A_tr_T2). *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 DRAFT of
   DUA/Sp/A_tr_T3, WRITTEN ANEW FOR THE ORIGINAL's CODE;           's method and tactics as in the patched text.
   target_run's prologue on the ORIGINAL ASan image, part 3b: from                 's return to the repeat head.
   WHAT IT LEAVES: the frame's 71 low words in the form of the arm contract (ArmStmtA.aflo_cells) with the run's
   words named by [t3_TA] and the arms' scratch words by [t3_XA] (as they were); dsl_alloc_armed = 0, fa_ready = 1. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_T0 A_tr_T2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation atrsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.atrsA.
Local Notation ascrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ascrA.
Local Notation ATRSA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ATRSA.
Local Notation ASCRA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ASCRA.
Local Notation aflo_cells := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.aflo_cells.

(** the repeat head: `sd a0,480(s1)` (a0 = the repeat counter: 0 from the prologue, rep + 1 from RE's back edge) *)
Definition A_TR_REP : Z := AddrA.f_target_run + 0x544.

(** the run's words at the repeat head, over the frame words [ws] at tramp_alloc_extend's return (r2 atrsA order:
    at_j0 at_j8 at_j16 at_f256 at_repeats at_step_max at_terse at_cfg at_cfg_len at_pay at_pay_len at_seed at_c03
    at_rep at_j544 at_j552) *)
Definition t3_TA (ws : list Z) (cfgA Lc c0 : Z) : atrsA :=
  ATRSA (nth 0 ws 0) (nth 1 ws 0) (nth 2 ws 0) 0
        (Z.land c0 3 + 1) (Z.shiftl 1024 (Z.land (Z.shiftr c0 2) 6)) (Z.land (Z.shiftr c0 2) 1)
        cfgA Lc (nth 43 ws 0) (nth 44 ws 0) (nth 45 ws 0) (Z.land c0 3)
        (nth 60 ws 0) (nth 68 ws 0) (nth 69 ws 0).
(** the arms' scratch words: as they were (r2 ascrA: 112 .. 176, 248, 424) *)
Definition t3_XA (ws : list Z) : ascrA :=
  ASCRA (nth 14 ws 0) (nth 15 ws 0) (nth 16 ws 0) (nth 17 ws 0) (nth 18 ws 0) (nth 19 ws 0) (nth 20 ws 0)
        (nth 21 ws 0) (nth 22 ws 0) (nth 31 ws 0) (nth 53 ws 0).

Lemma wz_eqT : forall a b, a mod 2^64 = b mod 2^64 -> Z_to_bv 64 a = Z_to_bv 64 b.
Proof.
  intros a b E. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). exact E.
Qed.
Lemma c8_cons_eqT : forall a b (l l' : list cell), Z_to_bv 64 a = Z_to_bv 64 b -> l = l' ->
  C8 (Z_to_bv 64 a) :: l = C8 (Z_to_bv 64 b) :: l'.
Proof. intros a b l l' E EL. rewrite E, EL. reflexivity. Qed.
Lemma land_6_63T : forall x, Z.land (Z.land x 6) 63 = Z.land x 6.
Proof. intros x. rewrite <- Z.land_assoc. reflexivity. Qed.
(*      (           ): the walk is THREE lemmas, A_tr_T3 (+0x370 .. +0x40c), A_tr_T3_b (+0x410 .. +0x494) and
   A_tr_T3_c (+0x498 .. +0x540, the contract's form), joined by the frame lists t3_L1 / t3_L2. *)

(** r2 (           ,      split): the frame after part A (target_run+0x410) and after part B (+0x498), over the frame
    words [ws] at tramp_alloc_extend's return; the stored words in the contract's forms (r2 ArmStmtA.aflo_cells), word 57
    the shadow base, the others as they were *)
Definition t3_L1 (ws : list Z) (Fr c0 : Z) : list cell :=
    [C8 (Z_to_bv 64 (nth 0 ws 0)); C8 (Z_to_bv 64 (nth 1 ws 0)); C8 (Z_to_bv 64 (nth 2 ws 0));
     C8 (Z_to_bv 64 (nth 3 ws 0)); C8 (Z_to_bv 64 (nth 4 ws 0)); C8 (Z_to_bv 64 (nth 5 ws 0));
     C8 (Z_to_bv 64 (nth 6 ws 0)); C8 (Z_to_bv 64 (nth 7 ws 0)); C8 (Z_to_bv 64 (Fr + 400));
     C8 (Z_to_bv 64 (Fr + 96)); C8 (Z_to_bv 64 (nth 10 ws 0)); C8 (Z_to_bv 64 (nth 11 ws 0));
     C8 (Z_to_bv 64 (Fr + 208)); C8 (Z_to_bv 64 (Fr + 64)); C8 (Z_to_bv 64 (nth 14 ws 0));
     C8 (Z_to_bv 64 (nth 15 ws 0)); C8 (Z_to_bv 64 (nth 16 ws 0)); C8 (Z_to_bv 64 (nth 17 ws 0));
     C8 (Z_to_bv 64 (nth 18 ws 0)); C8 (Z_to_bv 64 (nth 19 ws 0)); C8 (Z_to_bv 64 (nth 20 ws 0));
     C8 (Z_to_bv 64 (nth 21 ws 0)); C8 (Z_to_bv 64 (nth 22 ws 0)); C8 (Z_to_bv 64 (AddrA.p_target_run__394));
     C8 (Z_to_bv 64 (nth 24 ws 0)); C8 (Z_to_bv 64 (Fr + 192)); C8 (Z_to_bv 64 (Fr + 32));
     C8 (Z_to_bv 64 (nth 27 ws 0)); C8 (Z_to_bv 64 (Fr + 144)); C8 (Z_to_bv 64 (Fr + 128));
     C8 (Z_to_bv 64 (Fr + 176)); C8 (Z_to_bv 64 (nth 31 ws 0)); C8 (Z_to_bv 64 (0)); C8 (Z_to_bv 64 (nth 33 ws 0));
     C8 (Z_to_bv 64 (nth 34 ws 0)); C8 (Z_to_bv 64 (nth 35 ws 0)); C8 (Z_to_bv 64 (nth 36 ws 0));
     C8 (Z_to_bv 64 (nth 37 ws 0)); C8 (Z_to_bv 64 (nth 38 ws 0));
     C8 (Z_to_bv 64 (Z.shiftl 1024 (Z.land (Z.shiftr c0 2) 6))); C8 (Z_to_bv 64 (Z.land (Z.shiftr c0 2) 1));
     C8 (Z_to_bv 64 (nth 41 ws 0)); C8 (Z_to_bv 64 (nth 42 ws 0)); C8 (Z_to_bv 64 (nth 43 ws 0));
     C8 (Z_to_bv 64 (nth 44 ws 0)); C8 (Z_to_bv 64 (nth 45 ws 0)); C8 (Z_to_bv 64 (Z.land c0 3));
     C8 (Z_to_bv 64 (nth 47 ws 0)); C8 (Z_to_bv 64 (nth 48 ws 0)); C8 (Z_to_bv 64 (nth 49 ws 0));
     C8 (Z_to_bv 64 (nth 50 ws 0)); C8 (Z_to_bv 64 (nth 51 ws 0)); C8 (Z_to_bv 64 (nth 52 ws 0));
     C8 (Z_to_bv 64 (nth 53 ws 0)); C8 (Z_to_bv 64 (nth 54 ws 0)); C8 (Z_to_bv 64 (nth 55 ws 0));
     C8 (Z_to_bv 64 (nth 56 ws 0)); C8 (Z_to_bv 64 (SHB)); C8 (Z_to_bv 64 (nth 58 ws 0));
     C8 (Z_to_bv 64 (nth 59 ws 0)); C8 (Z_to_bv 64 (nth 60 ws 0)); C8 (Z_to_bv 64 (nth 61 ws 0));
     C8 (Z_to_bv 64 (nth 62 ws 0)); C8 (Z_to_bv 64 (nth 63 ws 0)); C8 (Z_to_bv 64 (nth 64 ws 0));
     C8 (Z_to_bv 64 (nth 65 ws 0)); C8 (Z_to_bv 64 (nth 66 ws 0)); C8 (Z_to_bv 64 (nth 67 ws 0));
     C8 (Z_to_bv 64 (nth 68 ws 0)); C8 (Z_to_bv 64 (nth 69 ws 0)); C8 (Z_to_bv 64 (nth 70 ws 0));
     C8 (Z_to_bv 64 (nth 71 ws 0)); C8 (Z_to_bv 64 (nth 72 ws 0)); C8 (Z_to_bv 64 (nth 73 ws 0));
     C8 (Z_to_bv 64 (nth 74 ws 0))].
Definition t3_L2 (ws : list Z) (Fr c0 : Z) : list cell :=
    [C8 (Z_to_bv 64 (nth 0 ws 0)); C8 (Z_to_bv 64 (nth 1 ws 0)); C8 (Z_to_bv 64 (nth 2 ws 0));
     C8 (Z_to_bv 64 (nth 3 ws 0)); C8 (Z_to_bv 64 (nth 4 ws 0)); C8 (Z_to_bv 64 (nth 5 ws 0));
     C8 (Z_to_bv 64 (nth 6 ws 0)); C8 (Z_to_bv 64 (nth 7 ws 0)); C8 (Z_to_bv 64 (Fr + 400));
     C8 (Z_to_bv 64 (Fr + 96)); C8 (Z_to_bv 64 (nth 10 ws 0)); C8 (Z_to_bv 64 (nth 11 ws 0));
     C8 (Z_to_bv 64 (Fr + 208)); C8 (Z_to_bv 64 (Fr + 64)); C8 (Z_to_bv 64 (nth 14 ws 0));
     C8 (Z_to_bv 64 (nth 15 ws 0)); C8 (Z_to_bv 64 (nth 16 ws 0)); C8 (Z_to_bv 64 (nth 17 ws 0));
     C8 (Z_to_bv 64 (nth 18 ws 0)); C8 (Z_to_bv 64 (nth 19 ws 0)); C8 (Z_to_bv 64 (nth 20 ws 0));
     C8 (Z_to_bv 64 (nth 21 ws 0)); C8 (Z_to_bv 64 (nth 22 ws 0)); C8 (Z_to_bv 64 (AddrA.p_target_run__394));
     C8 (Z_to_bv 64 (nth 24 ws 0)); C8 (Z_to_bv 64 (Fr + 192)); C8 (Z_to_bv 64 (Fr + 32));
     C8 (Z_to_bv 64 (nth 27 ws 0)); C8 (Z_to_bv 64 (Fr + 144)); C8 (Z_to_bv 64 (Fr + 128));
     C8 (Z_to_bv 64 (Fr + 176)); C8 (Z_to_bv 64 (nth 31 ws 0)); C8 (Z_to_bv 64 (0)); C8 (Z_to_bv 64 (A_ZCAP_80));
     C8 (Z_to_bv 64 (nth 34 ws 0)); C8 (Z_to_bv 64 (nth 35 ws 0)); C8 (Z_to_bv 64 (A_ZCAP_4010));
     C8 (Z_to_bv 64 (A_ZCAP_2010)); C8 (Z_to_bv 64 (16400));
     C8 (Z_to_bv 64 (Z.shiftl 1024 (Z.land (Z.shiftr c0 2) 6))); C8 (Z_to_bv 64 (Z.land (Z.shiftr c0 2) 1));
     C8 (Z_to_bv 64 (nth 41 ws 0)); C8 (Z_to_bv 64 (nth 42 ws 0)); C8 (Z_to_bv 64 (nth 43 ws 0));
     C8 (Z_to_bv 64 (nth 44 ws 0)); C8 (Z_to_bv 64 (nth 45 ws 0)); C8 (Z_to_bv 64 (Z.land c0 3));
     C8 (Z_to_bv 64 (AddrA.d_ihdr)); C8 (Z_to_bv 64 (nth 48 ws 0)); C8 (Z_to_bv 64 (nth 49 ws 0));
     C8 (Z_to_bv 64 (nth 50 ws 0)); C8 (Z_to_bv 64 (nth 51 ws 0)); C8 (Z_to_bv 64 (nth 52 ws 0));
     C8 (Z_to_bv 64 (nth 53 ws 0)); C8 (Z_to_bv 64 (AddrA.d_dsl____str__3)); C8 (Z_to_bv 64 (A_ZCAP_8010));
     C8 (Z_to_bv 64 (nth 56 ws 0)); C8 (Z_to_bv 64 (SHB)); C8 (Z_to_bv 64 (nth 58 ws 0));
     C8 (Z_to_bv 64 (nth 59 ws 0)); C8 (Z_to_bv 64 (nth 60 ws 0)); C8 (Z_to_bv 64 (nth 61 ws 0));
     C8 (Z_to_bv 64 (nth 62 ws 0)); C8 (Z_to_bv 64 (nth 63 ws 0)); C8 (Z_to_bv 64 (A_ZCAP_CMP));
     C8 (Z_to_bv 64 (nth 65 ws 0));
     C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslBytes.fnv_prime));
     C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslBytes.fnv_basis));
     C8 (Z_to_bv 64 (nth 68 ws 0)); C8 (Z_to_bv 64 (nth 69 ws 0)); C8 (Z_to_bv 64 (nth 70 ws 0));
     C8 (Z_to_bv 64 (nth 71 ws 0)); C8 (Z_to_bv 64 (nth 72 ws 0)); C8 (Z_to_bv 64 (nth 73 ws 0));
     C8 (Z_to_bv 64 (nth 74 ws 0))].

(** a cell fact carried across a munch window it misses *)
Local Ltac carry MUx WMx H :=
  lazymatch type of MUx with munch ?W ?m0 ?m1 =>
    apply (rw_cells_transport psegs W m0 m1 _ _) in H;
    [| exact MUx| exact WMx| cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split;
                            try exact I; lia] end.

Section TrT3.
Context {rc : runConstT}.

(** part B, target_run+0x410 .. +0x494 (34 instructions): the live-cap and scratch-size constants, &ihdr, .str.3, the
    FNV basis (ld from the image) and prime; it reads no register set before it, and leaves s2 = 0x8010, s3 = 0x2010,
    s5 = 1 *)
Lemma A_tr_T3_b : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 Fr c0 : Z) (ws : list Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  ATOP + 8192 <= S1 -> S1 + 704 <= 2^47 ->
  rw_cells psegs m S1 (t3_L1 ws Fr c0) ->
  mem_inv psegs m -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG S1 672 ->
  (forall (m' : word -> option byte) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' : word),
     rw_cells psegs m' S1 (t3_L2 ws Fr c0) ->
     munch [(S1, S1 + 568)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q
       (MS (mkR ra (Z_to_bv 64 S1) gp tp t0' t1' t2' s0 (Z_to_bv 64 S1) a0 a1' a2' a3' a4' a5' a6' a7'
                (Z_to_bv 64 0x8010) (Z_to_bv 64 0x2010) s4 (Z_to_bv 64 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrA.f_target_run + 0x498)) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q
    (MS (mkR ra (Z_to_bv 64 S1) gp tp t0 t1 t2 s0 (Z_to_bv 64 S1) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrA.f_target_run + 0x410)) fc None m (seg_rom psegs)).
Proof.
  intros until t6. intros AS1 S147 FWS MI RIMG RS1 K.
  pose proof (@ATOP_lo rc) as AL.
  pose proof (munch_refl [(S1, S1 + 568)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold t3_L1 in FWS.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep.
  lazymatch type of FWS with rw_cells _ ?mm _ ?cs =>
    assert (EB : cs = t3_L2 ws Fr c0) end.
  { abstract (unfold t3_L2; repeat (apply c8_cons_eqT;
            [ first [ reflexivity
                    | (apply (f_equal (Z_to_bv 64)); lia)
                    | (apply wz_eqT; reflexivity)
                    | (lazymatch goal with |- ?G => idtac "UNSOLVED-CELL" G end; fail 1) ] | ]);
    reflexivity). }
  rewrite EB in FWS. clear EB.
  eapply K; eassumption.
Qed.

(** part C, target_run+0x498 .. +0x540 (43 instructions): the frame's fake-frame and V addresses, repeats from
    config[0] & 3 (ld 368), 32 from 64 (ld 64), the four scratch-static bases, config_len, 520 / 392 / 408; then the
    repeat head target_run+0x544, the frame in the contract's form (r2 ArmStmtA.aflo_cells) *)
Lemma A_tr_T3_c : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 Fr cfgA Lc c0 : Z) (ws : list Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s11 t3 t4 t5 t6 : word),
  ATOP + 8192 <= S1 -> S1 + 704 <= 2^47 -> 0 <= c0 < 256 -> AddrA.img_hi <= Fr -> Fr + 2048 <= ATOP ->
  length ws = 75%nat ->
  nth 5 ws 0 = shadow_of Fr + 60 -> nth 7 ws 0 = Fr -> nth 70 ws 0 = Fr -> nth 41 ws 0 = cfgA ->
  rw_cells psegs m S1 (t3_L2 ws Fr c0) ->
  mem_inv psegs m -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG S1 672 ->
  (forall (m' : word -> option byte) (a1' : word),
     rw_cells psegs m' S1
       (aflo_cells Fr (t3_TA ws cfgA Lc c0) (t3_XA ws) ++ zcells [nth 71 ws 0; nth 72 ws 0; nth 73 ws 0; nth 74 ws 0]) ->
     munch [(S1, S1 + 568)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q
       (MS (mkR ra (Z_to_bv 64 S1) gp tp t0 t1 t2 s0 (Z_to_bv 64 S1) a0 a1' a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 0x8010) (Z_to_bv 64 0x2010) (Z_to_bv 64 Lc) s5 s6 s7
                (Z_to_bv 64 (Fr + 160)) (Z_to_bv 64 (Fr + 1056)) (Z_to_bv 64 (Fr + 480)) (Z_to_bv 64 (Fr + 672)) t3 t4 t5 t6)
           F (Z_to_bv 64 A_TR_REP) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q
    (MS (mkR ra (Z_to_bv 64 S1) gp tp t0 t1 t2 s0 (Z_to_bv 64 S1) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 0x8010) (Z_to_bv 64 0x2010) (Z_to_bv 64 Lc) s5 s6 s7
             (Z_to_bv 64 (Fr + 160)) (Z_to_bv 64 Fr) (Z_to_bv 64 (Fr + 480)) s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrA.f_target_run + 0x498)) fc None m (seg_rom psegs)).
Proof.
  intros until t6. intros AS1 S147 C0R FI FT LW N5 N7 N70 N41 FWS MI RIMG RS1 K.
  unfold A_TR_REP in *.
  pose proof (@ATOP_lo rc) as AL.
  pose proof (munch_refl [(S1, S1 + 568)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold t3_L2 in FWS.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. zstep.
  lazymatch type of FWS with rw_cells _ ?mm _ ?cs =>
    assert (EC : cs = aflo_cells Fr (t3_TA ws cfgA Lc c0) (t3_XA ws)
                      ++ zcells [nth 71 ws 0; nth 72 ws 0; nth 73 ws 0; nth 74 ws 0]) end.
  { abstract (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.aflo_cells, t3_TA, t3_XA;
    cbn [map app zcells
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_j0 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_j8 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_j16 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_f256 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_repeats OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_step_max OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_terse
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_cfg OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_cfg_len OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_pay OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_pay_len OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_seed OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_c03 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_rep
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_j544 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.at_j552 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ax_112 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ax_120 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ax_128 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ax_136 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ax_144 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ax_152
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ax_160 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ax_168 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ax_176 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ax_248 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ax_424];
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.A_V_OFF with 480;
    rewrite ?N5, ?N7, ?N70, ?N41, ?land_6_63T;
    repeat (apply c8_cons_eqT;
            [ first [ reflexivity
                    | (apply (f_equal (Z_to_bv 64)); lia)
                    | (apply wz_eqT; reflexivity)
                    | (lazymatch goal with |- ?G => idtac "UNSOLVED-CELL" G end; fail 1) ] | ]);
    reflexivity). }
  rewrite EC in FWS. clear EC.
  eapply K; eassumption.
Qed.

Lemma A_tr_T3 : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 Fr cfgA Lc c0 : Z) (ws : list Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (fa : byte)
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word),
  ATOP + 8192 <= S1 -> S1 + 704 <= 2^47 -> 0 <= c0 < 256 -> 0 <= Lc < 2^63 -> AddrA.img_hi <= Fr -> Fr + 2048 <= ATOP ->
  length ws = 75%nat -> rw_cells psegs m S1 (zcells ws) ->
  nth 5 ws 0 = shadow_of Fr + 60 -> nth 7 ws 0 = Fr -> nth 70 ws 0 = Fr -> nth 41 ws 0 = cfgA -> nth 57 ws 0 = SHB ->
  rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)] -> rw_cells psegs m AddrA.d_fa_ready [C1 fa] ->
  mem_inv psegs m -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG S1 672 ->
  (forall (m' : word -> option byte) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' : word),
     rw_cells psegs m' S1
       (aflo_cells Fr (t3_TA ws cfgA Lc c0) (t3_XA ws) ++ zcells [nth 71 ws 0; nth 72 ws 0; nth 73 ws 0; nth 74 ws 0]) ->
     rw_cells psegs m' AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 0)] -> rw_cells psegs m' AddrA.d_fa_ready [C1 (Z_to_bv 8 1)] ->
     munch [(S1, S1 + 568); (AddrA.d_dsl_alloc_armed, AddrA.d_dsl_alloc_armed + 1); (AddrA.d_fa_ready, AddrA.d_fa_ready + 1)]
       m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q
       (MS (mkR ra (Z_to_bv 64 S1) gp tp t0' t1' t2' s0 (Z_to_bv 64 S1) (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                (Z_to_bv 64 0x8010) (Z_to_bv 64 0x2010) (Z_to_bv 64 Lc) (Z_to_bv 64 1) (Z_to_bv 64 SHB) s7
                (Z_to_bv 64 (Fr + 160)) (Z_to_bv 64 (Fr + 1056)) (Z_to_bv 64 (Fr + 480)) (Z_to_bv 64 (Fr + 672)) t3 t4 t5 t6)
           F (Z_to_bv 64 A_TR_REP) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q
    (MS (mkR ra (Z_to_bv 64 S1) gp tp t0 t1 t2 s0 (Z_to_bv 64 S1) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 (Z.shiftr c0 2)) (Z_to_bv 64 c0) (Z_to_bv 64 Lc) s5 s6 s7 s8 (Z_to_bv 64 Fr) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 A_TR_T2RA) fc None m (seg_rom psegs)).
Proof.
  intros until t6. intros AS1 S147 C0R LcR FI FT LW FWS N5 N7 N70 N41 N57 ARM FAR MI RIMG RS1 K.
  unfold A_TR_T2RA in *.
  pose proof (@ATOP_lo rc) as AL.
  pose proof (munch_refl [(S1, S1 + 568); (AddrA.d_dsl_alloc_armed, AddrA.d_dsl_alloc_armed + 1);
                          (AddrA.d_fa_ready, AddrA.d_fa_ready + 1)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* the 75 frame words, each as its own cell; word 57 is the shadow base *)
  rewrite (zs_nth_eta ws) in FWS. rewrite LW in FWS. unfold zcells in FWS. cbn [seq map] in FWS.
  rewrite N57 in FWS.
  (* andi a0,s3,3 ; sd a0,368(s1) ; andi a1,s2,6 ; auipc a0 ; lbu a3,252(a0) ; li a2,1024 ; addi a4,s9,400 ;
     sd a4,64(s1) ; addi s10,s9,480 ; auipc a4 ; sd a4,184(s1) ; ld s6,456(s1) ; beqz a3 (armed: not taken) *)
  zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. if_false.
  (* sb zero,252(a0) ; li a0,1 ; ld a3,184(s1) ; sb a0,260(a3) (fa_ready := 1) *)
  zstep; try rewrite le1_Z; try mem_after_store.
  zstep. zstep.
  zstep; try rewrite le1_Z; try mem_after_store.
  (* +0x3b4 .. +0x40c: sd zero,256 ; li a0,0 ; the fake frame's local addresses ; addi s8,s9,160 ; terse ; step_max *)
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. zstep.
  lazymatch type of FWS with rw_cells _ ?mm _ ?cs =>
    assert (EA : cs = t3_L1 ws Fr c0) end.
  { abstract (unfold t3_L1; rewrite ?land_6_63T; repeat (apply c8_cons_eqT;
            [ first [ reflexivity
                    | (apply (f_equal (Z_to_bv 64)); lia)
                    | (apply wz_eqT; reflexivity)
                    | (lazymatch goal with |- ?G => idtac "UNSOLVED-CELL" G end; fail 1) ] | ]);
    reflexivity). }
  rewrite EA in FWS. clear EA.
  (* part B *)
  eapply (A_tr_T3_b RNG Q S1 Fr c0 ws); [lia| lia| exact FWS| eassumption| exact RIMG| exact RS1|].
  intros mB t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b FWSb MUb WMb MIb. clear FWS.
  carry MUb WMb ARM. carry MUb WMb FAR.
  lazymatch type of MUb with munch _ ?mk0 ?mk1 =>
    assert (MUw : munch [(S1, S1 + 568); (AddrA.d_dsl_alloc_armed, AddrA.d_dsl_alloc_armed + 1);
                         (AddrA.d_fa_ready, AddrA.d_fa_ready + 1)] mk0 mk1)
      by (eapply munch_weaken; [| exact MUb]; unfold sub_fp; cbn [outside]; intros; lia) end.
  pose proof (munch_trans _ _ _ _ MU MUw) as MU2. pose proof (wmono_trans _ _ _ _ WM WMb) as WM2.
  clear MU WM MUb WMb MUw. rename MU2 into MU. rename WM2 into WM.
  (* part C *)
  eapply (A_tr_T3_c RNG Q S1 Fr cfgA Lc c0 ws); [lia| lia| lia| lia| lia| exact LW| exact N5| exact N7| exact N70| exact N41|
                                                exact FWSb| eassumption| exact RIMG| exact RS1|].
  intros mC a1c FWSc MUc WMc MIc. clear FWSb.
  carry MUc WMc ARM. carry MUc WMc FAR.
  lazymatch type of MUc with munch _ ?mk0 ?mk1 =>
    assert (MUw : munch [(S1, S1 + 568); (AddrA.d_dsl_alloc_armed, AddrA.d_dsl_alloc_armed + 1);
                         (AddrA.d_fa_ready, AddrA.d_fa_ready + 1)] mk0 mk1)
      by (eapply munch_weaken; [| exact MUc]; unfold sub_fp; cbn [outside]; intros; lia) end.
  pose proof (munch_trans _ _ _ _ MU MUw) as MU2. pose proof (wmono_trans _ _ _ _ WM WMc) as WM2.
  clear MU WM MUc WMc MUw. rename MU2 into MU. rename WM2 into WM.
  eapply K; eassumption.
Qed.
End TrT3.
