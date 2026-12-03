(*           EDITS (              the AU speed edition of          by the Both route,                   , the     's        order):      speed, proof only, statements unchanged, carried from          's DUA edition           the 9 saves one per sentence with the far cell facts hidden and re-carried once (retr1); nshz_al side goals given directly; the nothing-to-free path one guarded step per sentence per goal (                    , PERGOAL=9, run on the AU block at its AU offset) *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_ir2F.v (unit-d (               ),           ;             's cut
                                     ): the both re-walk of DUA/Zi/A_ir2F.v against       's Both/DUA/Zi/A_ir2Stmt
   (statements as the template's; A_IR2_RA_ZF + 0x1a0). The both inflateReset2 (       , 203 instructions) keeps the
   ASan frame (80) and register roles and adds UBSan's alignment checks: strm & 7 (+ 0x2c), state & 7 (+ 0x94), and at
   the windowBits leaves' meeting point (+ 0x128) state == 0 and state & 7 again, each to `unimp`; they close on
   airA_geo's `pv mod 8 = 0`, `0 < S`, `S mod 8 = 0` (no new premise). The mode test is `li a7,32 ; bgeu` (ASan
   `li a7,31 ; bltu`); the code points + 0x138 / + 0x150 / + 0x198 move to + 0x154 / + 0x16c / + 0x1b4; at the zfree
   call `mv s7,a0` comes before the shadow check of pv + 80. Steps marked "both" differ from the template; the other
   comments are the template's and describe the ASan image. *)
(* pc-inflate (ASan inflate API ring,           item 2): the walks of DUA/Zi/A_ir2Stmt, inflateReset2 on the set-16
   dsl ASan image in the footprint form (A_irkF's state check; the windowBits decode; the window free cut at the zfree
   hook; the tail call into inflateReset). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_ir2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irF.   (* airA_ok, for air2A_run_ok *)From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.

(*                speed, proof only (            ): zstep re-proves, on EVERY store, the disjointness of every visible
   rw_cells fact from the store (Lib/Tac transport_chunks), with lia over a context holding three placement disjunctions.
   A run of stores therefore hides the cell facts it does not touch (hide = an id wrapper zstep does not match) and
   carries each across the whole run once afterwards with [retr1], over a munch / wmono pair that zstep kept up to date
   through the run (Lib/Frame rw_cells_transport). *)
Local Ltac retr1 H MU WM :=
  unfold id in H;
  lazymatch type of MU with munch ?W ?m0 ?m1 =>
  lazymatch type of H with
  | rw_cells ?segs m0 ?A ?cs =>
      let H' := fresh "H" in
      pose proof (rw_cells_transport segs W m0 m1 A cs H MU WM
                    ltac:(cbn [disjoint_from cells_size csize Nat.add length]; repeat split; try exact I; lia)) as H';
      clear H; rename H' into H
  end end.

(** srlw s4,a1,4 on a nonnegative int *)
Lemma srlw4 : forall w, 0 <= w < 2 ^ 31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 w) 4) = Z.shiftr w 4.
Proof.
  intros w H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  rewrite (Z.mod_small w) by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16.
  ZBridge.mlia.
Qed.
(** and x,x,-8 clears the low three bits; and x,x,15 keeps the low four *)
Lemma land_m8 : forall x, Z.land x (-8) = x / 8 * 8.
Proof.
  intros x. change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land. rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma land_15 : forall x, Z.land x 15 = x mod 16.
Proof. intros x. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_m8u : forall x, 0 <= x < 2 ^ 64 -> Z.land x 18446744073709551608 = x / 8 * 8.
Proof.
  intros x H. change 18446744073709551608 with (Z.land (-8) (Z.ones 64)). rewrite Z.land_assoc, land_m8.
  rewrite Z.land_ones by lia. apply Z.mod_small. Z.div_mod_to_equations. lia.
Qed.
(** negw a1,a1 on a small negative int *)
Lemma negw_small : forall w, - 2 ^ 31 < w < 0 -> bv_swrap 32 (0 - w mod 18446744073709551616) = - w.
Proof.
  intros w H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  Z.div_mod_to_equations. lia.
Qed.
(** the windowBits leaves: refused / accepted, with the stored values *)
Lemma ir2_neg_ok : forall w, -15 <= w < 0 -> 8 <= - w -> ir2_ok w /\ ir2_wrap w = 0 /\ ir2_bits w = - w.
Proof.
  intros w H H8. unfold ir2_ok, ir2_wrap, ir2_bits. rewrite (proj2 (Z.ltb_lt w 0)) by lia.
  refine (conj (conj _ _) (conj eq_refl eq_refl)); lia.
Qed.
Lemma ir2_neg_bad : forall w, w < 0 -> (w < -15 \/ - w < 8) -> ~ ir2_ok w.
Proof. intros w H H8 [OK1 OK2]. unfold ir2_bits in OK2. rewrite (proj2 (Z.ltb_lt w 0)) in OK2 by lia. lia. Qed.
Lemma ir2_big_bad : forall w, 48 <= w -> ~ ir2_ok w.
Proof.
  intros w H [OK1 OK2]. unfold ir2_bits in OK2.
  rewrite (proj2 (Z.ltb_ge w 0)), (proj2 (Z.ltb_ge w 48)) in OK2 by lia. lia.
Qed.
Lemma ir2_pos_ok : forall w, 0 <= w < 48 -> (w mod 16 = 0 \/ 8 <= w mod 16) ->
  ir2_ok w /\ ir2_wrap w = Z.shiftr w 4 + 5 /\ ir2_bits w = Z.land w 15.
Proof.
  intros w H H8. unfold ir2_ok, ir2_wrap, ir2_bits. rewrite (proj2 (Z.ltb_ge w 0)), (proj2 (Z.ltb_lt w 48)) by lia.
  pose proof (Z.mod_pos_bound w 16 ltac:(lia)). rewrite land_15.
  refine (conj (conj _ _) (conj eq_refl eq_refl)); lia.
Qed.
Lemma ir2_pos_bad : forall w, 0 <= w < 48 -> 0 < w mod 16 < 8 -> ~ ir2_ok w.
Proof.
  intros w H H8 [OK1 OK2]. unfold ir2_bits in OK2.
  rewrite (proj2 (Z.ltb_ge w 0)), (proj2 (Z.ltb_lt w 48)), land_15 in OK2 by lia. lia.
Qed.

(** lw of a small nonnegative word *)
Lemma sx32_small : forall x, 0 <= x < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 x)) = x.
Proof.
  intros x H. unfold sx32. rewrite (unsigned_lit x) by lia. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  ZBridge.mlia.
Qed.

(** the error return from         (both:        , + 0x23c): li a0,-2 ; the 9 restores ; add sp,sp,80 ; ret; then Kbad *)
Local Ltac ir2_bad FR ST KB NOK MU WM MI RT m0 sp :=
  zstep; do 10 zstep; release_frame FR ST sp; zstep; apply evtF_done;
  replace (sp + -80 + 80) with sp by lia;
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    eapply KB; [ exact NOK | exact MU | exact WM | exact MI
               | apply (rt_cellsA_eq_on m0 mf RT); intros xx Hxx; apply MU; cbn [outside]; repeat split; try exact I; lia
               | exact ST ]
  end.

Section Walk.
Context {rc : runConstT}.

Lemma air2A_enter_ok : air2A_enter.
Proof.
  unfold air2A_enter.
  intros RNG F fc sp lo pv S w Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane
    back rqw rqb wb wsz whv wnx W
    x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT CELLS ZA ZF ZFE MR WR WBR WBW WWR KB KG KW.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (SZ0 & TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IR2 in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 80, sp)] m) as MU1.
  pose proof (munch_refl [(sp - 80, sp); (S + 16, S + 24); (S + 64, S + 72)] m) as MU2.
  pose proof (wmono_refl psegs m) as WM.
  hide AW.
  (* the stack-window shadow inflateReset reads (A_irStmt: below its 144-byte frame), as an atom SSTK with its 512
     bytes *)
  destruct (shStkF 144 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  set (SSTK := shadow_of (sp - 144 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096))) by reflexivity. clearbody SSTK. clear ESTK.
  (* PROLOGUE: the frame, the 9 saves (apart from the strm and the state), beqz a0 *)
  (* both: the facts UBSan's inserted alignment checks close on (strm & 7, state & 7) *)
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  zstep. carve_frame 80%nat ST.
  hide TI. hide TOZS. hide AD. hide RQW. hide RQB. hide WIN. hide SB1. hide SB2. hide SB3. hide SB4. hide SB5. hide SB6. hide SB7.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  retr1 TI MU1 WM. retr1 TOZS MU1 WM. retr1 AD MU1 WM. retr1 RQW MU1 WM. retr1 RQB MU1 WM. retr1 WIN MU1 WM.
  retr1 SB1 MU1 WM. retr1 SB2 MU1 WM. retr1 SB3 MU1 WM. retr1 SB4 MU1 WM. retr1 SB5 MU1 WM. retr1 SB6 MU1 WM. retr1 SB7 MU1 WM.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  zstep. brF_f K0. clear K0.
  (* both: and a2,a0,7 ; bnez -> unimp *)
  zstep. zstep. brF_f KTa. clear KTa.
  (* inflateStateCheck. auipc ; ld GOT ; ld s2 = SHB ; add a2,a0,64 ; srl a3 ; add a3 ; lbu shadow(pv + 64) ; bnez ;
     ld zalloc ; beqz *)
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* add a2,a0,72 ; srl a5 ; add ; lbu shadow(pv + 72) ; bnez ; ld zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* add a3,a0,56 ; srl a6 ; add ; lbu shadow(pv + 56) ; bnez ; ld state ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* both: and a7,a4,7 ; bnez -> unimp *)
  zstep. zstep. brF_f KTb. clear KTb.
  (* srl a7,a4,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; bne a7,a0 *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  (* add a4,a4,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw mode ; lui ; addi ; addw ; li 31 ; bltu (both: li 32 ; bgeu) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K5. clear K5.
  (* lbu a4,0(a6) (shadow(pv + 56) again) ; bnez ; ld s3 = state ; bltz a1 *)
  zstep. zstep. if_false. zstep. zstep.
  (* THE windowBits DECODE: three accepted leaves end at         with s4 = ir2_wrap w and a1 = ir2_bits w; the four
     refused leaves take the error return *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KN; zify_cond KN end.
  (* w < 0: li a3,-15 ; bltu a1,a3 *)
  1: (assert (WN : w < 0) by (clear - KN WR; Z.div_mod_to_equations; lia); clear KN; zstep; zstep;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K15; zify_cond K15 end).
  (* w < -15: refused *)
  1: (assert (NOK : ~ ir2_ok w) by (apply ir2_neg_bad; [exact WN| left; clear - K15 WN WR; Z.div_mod_to_equations; lia]);
      ir2_bad FR ST KB NOK MU1 WM MI RT m sp).
  (* -15 <= w < 0: li s4,0 ; negw a1,a1 ; and a3,a1,-8 ; li a4,8 ; bne a3,a4 *)
  1: (assert (W15 : -15 <= w) by (clear - K15 WN WR; Z.div_mod_to_equations; lia); clear K15;
      assert (EB : ir2_bits w = - w) by (unfold ir2_bits; rewrite (proj2 (Z.ltb_lt w 0)) by lia; reflexivity);
      zstep;
      replace (Z_to_bv 64 0) with (Z_to_bv 64 (ir2_wrap w))
        by (unfold ir2_wrap; rewrite (proj2 (Z.ltb_lt w 0)) by lia; reflexivity);
      zstep; rewrite (negw_small w) by lia; rewrite <- EB;
      zstep; zstep; zstep;
      rewrite ?(Z.mod_small (ir2_bits w)) by lia; rewrite (land_m8u (ir2_bits w)) by lia;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KB8; zify_cond KB8 end).
  (* -w < 8: refused *)
  1: (assert (NOK : ~ ir2_ok w) by (apply ir2_neg_bad; [exact WN| right; clear - KB8 WN W15 EB; Z.div_mod_to_equations; lia]);
      ir2_bad FR ST KB NOK MU1 WM MI RT m sp).
  (* 8 <= -w: accepted *)
  1: (assert (OKW : ir2_ok w) by (split; [lia| right; clear - KB8 WN W15 EB; Z.div_mod_to_equations; lia]);
      assert (BR : 0 <= ir2_bits w <= 15) by lia; clear KB8 EB W15 WN).
  (* w >= 0: li a3,48 ; srlw s4,a1,4 ; bgeu a1,a3 *)
  2: (assert (WP : 0 <= w) by (clear - KN WR; Z.div_mod_to_equations; lia); clear KN;
      zstep; zstep; zstep; rewrite (srlw4 w) by lia;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K48; zify_cond K48 end).
  (* w >= 48: add s4,5 ; bnez a1 ; and a3,a1,-8 ; li a4,8 ; bne a3,a4 (taken): refused *)
  2: (pose proof (ir2_big_bad w K48) as NOK;
      zstep; zstep; brF_t KZ; clear KZ; zstep; zstep; zstep;
      brF_t_by KB8 ltac:(rewrite ?(Z.mod_small w) in KB8 by lia; rewrite ?(land_m8u w) in KB8 by lia;
                         clear - KB8 K48 WR; Z.div_mod_to_equations; lia);
      clear KB8; ir2_bad FR ST KB NOK MU1 WM MI RT m sp).
  (* w < 48: and a1,a1,15 ; add s4,5 ; bnez a1 *)
  2: (assert (EB : ir2_bits w = Z.land w 15)
        by (unfold ir2_bits; rewrite (proj2 (Z.ltb_ge w 0)), (proj2 (Z.ltb_lt w 48)) by lia; reflexivity);
      assert (EW : ir2_wrap w = Z.shiftr w 4 + 5) by (unfold ir2_wrap; rewrite (proj2 (Z.ltb_ge w 0)) by lia; reflexivity);
      assert (BR : 0 <= ir2_bits w <= 15) by (rewrite EB, land_15; pose proof (Z.mod_pos_bound w 16 ltac:(lia)); lia);
      zstep; rewrite <- EB; zstep; rewrite <- EW; zstep;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KZ; zify_cond KZ end).
  (* bits <> 0: and a3,a1,-8 ; li a4,8 ; bne a3,a4 *)
  2: (zstep; zstep; zstep; rewrite ?(Z.mod_small (ir2_bits w)) by lia; rewrite (land_m8u (ir2_bits w)) by lia;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KB8; zify_cond KB8 end).
  (* bits in 1 .. 7: refused *)
  2: (assert (NOK : ~ ir2_ok w)
        by (intros [_ [OK2|OK2]]; clear - OK2 KZ KB8 BR; Z.div_mod_to_equations; lia);
      ir2_bad FR ST KB NOK MU1 WM MI RT m sp).
  (* bits in 8 .. 15: accepted (falls through to        ) *)
  2: (assert (OKW : ir2_ok w) by (split; [lia| right; clear - KZ KB8 BR; Z.div_mod_to_equations; lia]);
      clear KZ KB8 EB EW K48 WP).
  (* bits = 0: j        ; accepted *)
  3: (assert (OKW : ir2_ok w) by (split; [lia| left; clear - KZ BR; Z.div_mod_to_equations; lia]);
      clear KZ EB EW K48 WP; zstep).
  (* ALL THREE at        . add s1,s3,88 ; srl s5 ; add s5 ; lbu shadow(S + 88) ; bnez ; ld a3 = window ; add s0,s3,68 ;
     beqz a3 *)
  (* both, first (+ 0x128 .. + 0x130): beqz s3 -> unimp ; and a3,s3,7 ; bnez -> unimp *)
  all: (zstep; brF_f KTc; clear KTc; zstep; zstep; brF_f KTd; clear KTd;
        zstep; zstep; zstep; sh_atx ESVS SVS S (S + 88) 11; sh_rd SZS 11; zstep; zstep; if_false; zstep; zstep; zstep;
        lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KWZ; zify_cond KWZ end).
  (* window <> NULL (       ; both + 0x154): srl a4,s0,3 ; add ; lb shadow(S + 68) ; bnez ; lw a4 = wbits ; beq a4,a1 *)
  all: let pw := eval vm_compute in (AddrAU.f_inflateReset2 + 0x154) in
       lazymatch goal with
       | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pw) _ _ _ _) =>
           zstep; zstep; sh_atx ESVS SVS S (S + 68) 8; sh_rd SZS 8; zstep; rewrite ?(sxb_small 0) by lia;
           zstep; if_false; zstep; zstep;
           lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KWB; zify_cond KWB end
       | _ => idtac
       end.
  all: try (rewrite (sx32_small wb) in KWB by (pose proof (WBW KWZ); lia)).
  (* wbits differ (       ): lbu shadow(pv + 72) via a5 ; bnez ; mv s6,a1 ; add a1,a0,80 ; srl ; add ; lbu shadow(pv + 80) ;
     bnez ; mv s7,a0 ; ld a2 = zfree ; ld a0 = opaque ; mv a1,a3 ; jalr a2: KW *)
  all: let pd := eval vm_compute in (AddrAU.f_inflateReset2 + 0x16c) in
       lazymatch goal with
       | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pd) _ _ _ _) =>
           (* both: lbu ; bnez ; mv s6,a1 ; mv s7,a0 ; add a0,a0,80 ; srl ; add ; lbu shadow(pv + 80) ; bnez ;
              ld a2,0(a2) (zfree, a2 = pv + 72) ; ld a0,0(a0) (opaque) ; mv a1,a3 ; jalr a2 *)
           sh_rd SZP 9; zstep; zstep; if_false; zstep; zstep; zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 80) 10; sh_rd SZP 10;
           zstep; zstep; if_false; zstep; zstep; zstep; zstep;
           replace (ret_pc (Z_to_bv 64 zfh)) with (Z_to_bv 64 zfh) by (symmetry; apply ret_pc_even; [lia| exact ZFE]);
           replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880)
             by (pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]);
           lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
             eapply KW; [ exact OKW | exact KWZ | lia | exact MU1 | exact WM | exact MI
                        | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU1; cbn [outside]; repeat split;
                          try exact I; lia
                        | exact ST | unfold air2A_frame; exact FR | ] end
       | _ => idtac
       end.
  (* nothing to free (       ; both + 0x1b4): add a2,s3,16 ; srl ; add ; lb shadow(S + 16) ; bnez ; sw s4 -> wrap ; zlib 1.4:
     add a2,s3,20 ; srl ; add ; lb shadow(S + 20) ; bnez ; sw s4 -> reqwrap ; srl a2,s0,3 ; add ; lb shadow(S + 68) ;
     bnez ; sw a1 -> wbits ; zlib 1.4: add a2,s3,64 ; srl ; add ; lb shadow(S + 64) ; bnez ; sw a1 -> reqbits ; the 9
     restores ; add sp,sp,80 ; j inflateReset: Kgo *)
  (*                speed (                    , l.309-329 of the base): the block below, one step per sentence on the
     evtF goals; first a check that every evtF goal is at the block's pc, so the guard picks exactly its goals *)
  all: let pn := eval vm_compute in (AddrAU.f_inflateReset2 + 0x1b4) in lazymatch goal with | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pn) _ _ _ _) => idtac | |- evtF _ _ _ _ => fail "guard_split: an evtF goal off the block pc" | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => clear MU1 | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => sh_atx ESVS SVS S (S + 16) 2 | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => sh_rd SZS 2 | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => rewrite ?(sxb_small 0) by lia | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => if_false | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => unhide SM | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => unhide SST | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => unhide SPV | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => sh_atx ESVS SVS S (S + 20) 2 | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => sh_rd SZS 2 | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => rewrite ?(sxb_small 0) by lia | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => if_false | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => sh_atx ESVS SVS S (S + 68) 8 | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => sh_rd SZS 8 | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => rewrite ?(sxb_small 0) by lia | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => if_false | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => sh_atx ESVS SVS S (S + 64) 8 | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => sh_rd SZS 8 | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => rewrite ?(sxb_small 0) by lia | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => if_false | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => hide SM | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => hide SST | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => hide SPV | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => release_frame FR ST sp | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => release_frame FR ST sp | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => release_frame FR ST sp | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => release_frame FR ST sp | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => release_frame FR ST sp | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => release_frame FR ST sp | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => release_frame FR ST sp | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => release_frame FR ST sp | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => release_frame FR ST sp | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => zstep | _ => idtac end.
  all: lazymatch goal with |- evtF _ _ _ _ => replace (sp + -80 + 80) with sp by lia | _ => idtac end.
  1: lazymatch goal with |- evtF _ _ _ _ => (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => eapply KG; [ exact OKW | first [left; exact KWZ | right; exact KWB] | exact MU2 | exact WM | exact MI | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia | exact ST | ] end) | _ => idtac end. 2: lazymatch goal with |- evtF _ _ _ _ => (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => eapply KG; [ exact OKW | first [left; exact KWZ | right; exact KWB] | exact MU2 | exact WM | exact MI | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia | exact ST | ] end) | _ => idtac end. 3: lazymatch goal with |- evtF _ _ _ _ => (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => eapply KG; [ exact OKW | first [left; exact KWZ | right; exact KWB] | exact MU2 | exact WM | exact MI | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia | exact ST | ] end) | _ => idtac end. 4: lazymatch goal with |- evtF _ _ _ _ => (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => eapply KG; [ exact OKW | first [left; exact KWZ | right; exact KWB] | exact MU2 | exact WM | exact MI | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia | exact ST | ] end) | _ => idtac end. 5: lazymatch goal with |- evtF _ _ _ _ => (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => eapply KG; [ exact OKW | first [left; exact KWZ | right; exact KWB] | exact MU2 | exact WM | exact MI | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia | exact ST | ] end) | _ => idtac end. 6: lazymatch goal with |- evtF _ _ _ _ => (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => eapply KG; [ exact OKW | first [left; exact KWZ | right; exact KWB] | exact MU2 | exact WM | exact MI | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia | exact ST | ] end) | _ => idtac end. 7: lazymatch goal with |- evtF _ _ _ _ => (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => eapply KG; [ exact OKW | first [left; exact KWZ | right; exact KWB] | exact MU2 | exact WM | exact MI | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia | exact ST | ] end) | _ => idtac end. 8: lazymatch goal with |- evtF _ _ _ _ => (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => eapply KG; [ exact OKW | first [left; exact KWZ | right; exact KWB] | exact MU2 | exact WM | exact MI | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia | exact ST | ] end) | _ => idtac end. 9: lazymatch goal with |- evtF _ _ _ _ => (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => eapply KG; [ exact OKW | first [left; exact KWZ | right; exact KWB] | exact MU2 | exact WM | exact MI | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia | exact ST | ] end) | _ => idtac end.
  (* the cells handed on: A_irStmt.airA's, re-folded *)
  all: lazymatch type of MI with mem_inv _ ?mf =>
         unfold air2A_cells, airA_cells;
         refine (conj _ (conj TI (conj TOZS (conj AD (conj _ (conj _ (conj _ (conj RQW (conj RQB (conj WIN _))))))))));
         [ unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; rewrite N512; unfold id in ESSTK; rewrite <- ESSTK; exact SZ0
         | unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
           unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP
         | unhide AW; exact (A_uwbodyF.asan_win_wmono m mf (pv + 40) 16 AW WM)
         | unfold airk_state0; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); assumption
         | unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
           unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS ]
       end.
Qed.

Lemma air2A_zf_ok : air2A_zf.
Proof.
  unfold air2A_zf.
  intros RNG F fc sp lo pv S w Q m jk tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx
    sane back rqw rqb wb wsz whv wnx W x1 x8 x9 x18 x19 x20 x21 x22 x23
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT FR CELLS OKW WR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (SZ0 & TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  unfold air2A_frame in FR.
  unfold A_IR2_RA_ZF in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 80, sp); (S + 16, S + 24); (S + 64, S + 72); (S + 88, S + 96)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  hide AW.
  destruct (shStkF 144 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  set (SSTK := shadow_of (sp - 144 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096))) by reflexivity. clearbody SSTK. clear ESTK.
  (* lbu shadow(S + 88) via s5 ; bnez ; sd zero -> window ; mv a0,s7 ; mv a1,s6 *)
  sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11. zstep. zstep. if_false.
  unhide SM. unhide SST. unhide SPV. zstep. zstep. zstep.
  (* add a2,s3,16 ; srl ; add ; lb shadow(S + 16) ; bnez ; sw s4 -> wrap *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  (* zlib 1.4: add a2,s3,20 ; srl ; add ; lb shadow(S + 20) ; bnez ; sw s4 -> reqwrap *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 20) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  (* srl a2,s0,3 ; add ; lb shadow(S + 68) ; bnez ; sw a1 -> wbits *)
  zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  (* zlib 1.4: add a2,s3,64 ; srl ; add ; lb shadow(S + 64) ; bnez ; sw a1 -> reqbits *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 64) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  hide SM. hide SST. hide SPV.
  (* the 9 restores ; add sp,sp,80 ; j inflateReset *)
  do 10 zstep. release_frame FR ST sp. zstep.
  replace (sp - 80 + 80) with sp by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    eapply K; [ exact MU | exact WM | exact MI
              | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU; cbn [outside];
                unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia
              | exact ST | ] end.
  unfold air2A_cells, airA_cells.
  refine (conj _ (conj TI (conj TOZS (conj AD (conj _ (conj _ (conj _ (conj RQW (conj RQB (conj WIN _)))))))))).
  - unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; rewrite N512; unfold id in ESSTK;
    rewrite <- ESSTK; exact SZ0.
  - unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
    unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP.
  - unhide AW. lazymatch goal with |- _ ?mf _ _ => exact (A_uwbodyF.asan_win_wmono m mf (pv + 40) 16 AW WM) end.
  - unfold airk_state0; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); assumption.
  - unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
    unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS.
Qed.

(** [air2A_run] (      's composite, both layer): air2A_enter's go continuation, then inflateReset's airA; the bad
    and the window-free continuations cannot be taken (w is accepted; nothing to free) *)
Lemma air2A_run_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2Stmt.air2A_run.
Proof.
  unfold air2A_run.
  intros MSETF RNG F fc sp lo pv S w Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx
    sane back rqw rqb wb wsz whv wnx W
    x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT WSR CELLS VALS ZF2 WR WBR WBL OKW DISJ K.
  pose proof VALS as VALS0. destruct VALS0 as (ZA & ZF & _ & _ & _ & _ & _ & MR & _ & _ & _ & WW).
  eapply air2A_enter_ok;
    [ exact GEO | exact FP | exact ST | exact MI | exact RT | exact CELLS | exact ZA | exact ZF | exact ZF2 | exact MR
    | exact WR | exact WBR | exact WBL | exact WW | | | ].
  - (* Kbad: windowBits refused, but w is accepted *)
    intros NOK. exfalso. exact (NOK OKW).
  - (* Kgo: at inflateReset's entry with the new pair; airA runs to the return *)
    intros _ _ m1 a1 a2 a3 a4 a5 a6 a7 MU1 WM1 MI1 RT1 ST1 C1.
    destruct C1 as (SZ1 & CELLS1).
    eapply (A_irF.airA_ok MSETF);
      [ exact GEO | exact FP | exact ST1 | exact MI1 | exact RT1 | exact SZ1 | exact WSR | exact CELLS1 | exact VALS
      | left; reflexivity | ].
    intros m' t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 MU' WM' MI' RT' ST' SZ' C'.
    eapply K; [ | exact (wmono_trans psegs _ _ _ WM1 WM') | exact MI' | exact RT' | exact ST' | exact SZ' | exact C' ].
    destruct GEO as (LO & SP16 & SPH & SPL & _).
    eapply munch_trans; [ eapply munch_weaken; [| exact MU1] | eapply munch_weaken; [| exact MU'] ];
      unfold sub_fp; intros xx Hxx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *;
      cbn [outside] in *.
    + destruct Hxx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & _).
      repeat split; try exact I; first [ clear - H1 LO; lia | clear - H7; lia | clear - H9; lia ].
    + destruct Hxx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & _).
      repeat split; try exact I;
        first [ exact H1 | exact H2 | exact H3 | exact H4 | exact H5 | exact H6 | exact H8 | exact H10 | exact H11
              | exact H12 | exact H13 | clear - H7; lia | clear - H9; lia ].
  - (* KW: a window to free, but the window is NULL or wbits is already the new bits *)
    intros _ WNZ WNE. exfalso. destruct DISJ as [D|D]; [exact (WNZ D) | exact (WNE D)].
Qed.
End Walk.
