(*            (shared C5               , rules                ):                         ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET +      (         ,                              helper, item ICOPY;            row 29;           ):
                     (                  ): port_r4 +            , then retarget_r5 +            , one file per call:
   NO image literal (every address goes through AddrA names, which the port maps to AddrAU); no 6-8 digit decimal
   that is an image value (only 2^23 and listing line numbers in comments);                                       
   inflateCopy api-driver.asan-ubsan vs                EQUAL (338/338), so the 17b Both code offsets hold on AU.
   The data the walks read (the .got shadow-base cell, image bytes) come from the placed AU image facts (DAUImg,
   RtCellsA), so the AU build checks them; no image-data literal stands in the text.
   NO STATEMENT CHANGED.     , proof text only: aicA_enter_ok's prologue `do 13 zstep` / `do 9 zstep` one store per
   sentence, its closing lazymatch block one fact per sentence (fixed names SZP1 / SZS1 / RT1, absent before), its Qed
   (1.9 s u) cut at the pv + 56 block into the Section lemma aicA_enter_t1 (statement = the goal as a       build printed
   it,                 +          , image numerals as AddrAU names, KHIGH by LibA.Shadow.KHIGH); aicA_ms_ok's `all:`
   chain one step per sentence, its three stores per goal. *)
(* BOTH-image text Both/DUA/Zi/A_icF.v (unit-d (               ),           ;             's cut
                                     ): the both walks of nine of the ten pieces of       's Both/DUA/Zi/A_icStmt
   (aicA_mc2 is Both/DUA/Zi/A_icF2), re-walked against the both inflateCopy (       , 352 instructions,
   l.121462-      ;                                       ). The both code differs at every cut: dest stays in s1 and
   the slot is written once (after the memset, with the shadow address of S + 88); the failure tail sets its code in
   a1; UBSan checks to `unimp` (+ 0x4a0): source & 7, state & 7, the mode `li 32 ; bgeu`, state == 0 / & 7 after the
   memset, wbits < 32, dest & 7 before the stores and copy & 7 before the state memcpy.
   The template's comments (ASan, zlib 1.4: pc-inflate's walks,             's 1.4 edition) describe the ASan image;
   the comments marked "both" are this image's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*            addr! in the      cut lemma *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_icStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the frame's slot, whatever it holds, as 8 bytes *)
Lemma aicA_frame_cb : forall sp (m : word -> option byte) c0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize c0 = 8%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_frame sp m c0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
Proof.
  intros sp m c0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 CS FR. unfold aicA_frame in *.
  pose proof (rw_cells_merge psegs m (sp - 112) [] [c0] _ FR) as M. cbn [app cells_size] in M.
  rewrite CS in M. exists (cells_bytes [c0]). exact M.
Qed.

(** inflateStateCheck's mode test as inflateCopy compiles it at 1.4 (lw; addw -16180; li 31; bltu); both: the same
    `lw ; lui ; add ; addw`, then `li 32 ; bgeu` *)
Lemma mode_chk2 : forall mode, 16180 <= mode <= 16211 ->
  bv_swrap 32 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 mode)) + 18446744073709535436) = mode - 16180.
Proof.
  intros mode H. unfold sx32. rewrite (unsigned_lit mode) by lia. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  ZBridge.mlia.
Qed.

(** the window's size as the both inflateCopy computes it for zalloc (lw wbits; li a2,1; sllw a1,a2,a1) *)
Lemma sllw_pow2 : forall w, 0 <= w <= 23 -> bv_swrap 32 (Z.shiftl 1 (w mod 32)) = 2 ^ w.
Proof.
  intros w H.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  rewrite (Z.mod_small w 32) by lia. rewrite Z.shiftl_1_l.
  assert (P : 0 < 2 ^ w <= 2 ^ 23) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_le_mono_r; lia]).
  rewrite Z.mod_small by lia. lia.
Qed.

(** patch 02's two outcomes *)
Lemma rebaseA_out : forall S C p, p < S + 1384 \/ S + 7156 < p -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.rebaseA S C p = p.
Proof.
  intros S C p H. unfold rebaseA.
  destruct (Z.leb_spec (S + 1384) p); destruct (Z.leb_spec p (S + 7156)); cbn [andb]; try reflexivity. lia.
Qed.
Lemma rebaseA_in : forall S C p, S + 1384 <= p <= S + 7156 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.rebaseA S C p = C + (p - (S + 1384)) + 1384.
Proof.
  intros S C p H. unfold rebaseA.
  rewrite (proj2 (Z.leb_le _ _) (proj1 H)), (proj2 (Z.leb_le _ _) (proj2 H)). cbn [andb]. lia.
Qed.

(** the shared epilogue (both + 0x250): mv a0,a1 ; the 13 restores ; add sp,sp,112 ; ret *)
Local Ltac ic_ret FR ST sp := do 15 zstep; release_frame FR ST sp; zstep; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.

Section Walk.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** both: the failure tail from + 0x1f8 with dest in s1, the slot not read: and a1,s1,7 ; bnez -> unimp ; li s0,0 ;
    li a1,-4 ; dest->state := 0 (+ 0x244) ; j ; mv a0,a1 and the epilogue (l.121588-      , l.121608-      ). The
    slot as 8 bytes: aicA_zf has a word there, aicA_za0 bytes *)
Lemma aicA_tail_ok : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z)
    (Q : machine_state -> Prop) (m : word -> option byte)
    (j56 jk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_fp RNG sp pv pd ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 jk) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pd + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j56] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pd 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_fail_post Q F fc sp lo pd m (-4) x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 pd) y10 y11 y12 y13 y14 y15 y16 y17
             y18 y19 y20 y21 y22 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_IC_RA_ZF) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv pd Q m j56 jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR D56 SZD K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  unfold A_IC_RA_ZF, aicA_frame, aicA_fail_post, aicA_ret in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PDM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (land7_mod8 pd ltac:(lia) PD8) as PD7.
  unfold shz0 in SZD. rewrite (nshz_al pd 112) in SZD by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZD.
  unfold shadow_of in SZD, RPDS |- *. unfold SHB in SZD, RPDS |- *.
  assert (SVDB : 2147450880 <= Z.shiftr pd 3 + 2147450880 /\ Z.shiftr pd 3 + 2147450880 + 14 <= 17594333495296)
    by first [ (clear - PVR SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
         | (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ].
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVD := Z.shiftr pd 3 + 2147450880) in *.
  assert (ESVD : id (SVD = Z.shiftr pd 3 + 2147450880)) by reflexivity. clearbody SVD.
  pose proof (munch_refl [(pd + 56, pd + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* both: and a1,s1,7 ; bnez -> unimp *)
  zstep. zstep. brF_f KT0. clear KT0.
  (* both: li s0,0 ; li a1,-4 ; add a0,s1,56 ; srl ; add ; lbu shadow(pd + 56) ; beqz (taken) ; sd s0 -> dest->state ;
     j ; then mv a0,a1 and the epilogue *)
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVD SVD pd (pd + 56) 7. sh_rd SZD 7. zstep. zstep. if_true. zstep. zstep.
  ic_ret FR ST sp.
  replace (sp - 112 + 112) with sp by lia.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact D56].
Qed.

(** back from zfree: the failure tail; both: the slot holds a word (the shadow address written after the memset) *)
Lemma aicA_zf_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_zf.
Proof.
  unfold aicA_zf.
  intros RNG F fc sp lo pv pd Q m j56 slot x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR D56 SZD K.
  destruct (aicA_frame_cb sp m (C8 slot) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 eq_refl FR) as (jk & FRk).
  exact (aicA_tail_ok RNG F fc sp lo pv pd Q m j56 jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31
           GEO FP ST MI FRk D56 SZD K).
Qed.

(** back from zalloc with NULL: both: beqz a0 (taken) to the failure tail at + 0x1f8 (l.121542) *)
Lemma aicA_za0_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_za0.
Proof.
  unfold aicA_za0.
  intros RNG F fc sp lo pv pd Q m j56 jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR D56 SZD K.
  pose proof FP as (RIMG & _).
  unfold A_IC_RA_ZA.
  zstep. if_true.
  exact (aicA_tail_ok RNG F fc sp lo pv pd Q m j56 jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y1 y3 y4 y5 y6 y7 y8 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29
           y30 y31 GEO FP ST MI FR D56 SZD K).
Qed.

(** both: and a0,s0,7 ; bnez -> unimp ; lui a0,0x2 ; addw a2 = 7176 ; mv a0,s0 ; mv a1,s2 ; jal __asan_memcpy
    (l.121634-      ) *)
Lemma aicA_mc1_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_mc1.
Proof.
  unfold aicA_mc1.
  intros RNG F fc sp S C Q m
    y1 y3 y4 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 CR CA8 K.
  unfold A_IC_RA_M1, A_IC_RA_M2, A_MEMCPY in *.
  pose proof (land7_mod8 C ltac:(lia) CA8) as C7.
  zstep. zstep. brF_f KT0. clear KT0.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** both: mv s4,a0 ; mv a0,s1 ; mv a1,s8 ; bnez s4 (taken, + 0x29c) ; and a0,a0,7 ; bnez -> unimp ; li a2,112 ;
    mv a0,s1 ; jal __asan_memcpy (l.121576-      , l.121629-      ) *)
Lemma aicA_zwW_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_zwW.
Proof.
  unfold aicA_zwW.
  intros RNG F fc sp lo pv pd W' Q m
    y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y25 y26 y27 y28 y29 y30 y31
    GEO FP W0 K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & _).
  unfold A_IC_RA_ZW, A_IC_RA_M1, A_MEMCPY in *.
  unfold amem_rng, HIGHMEM_LO, SHB in PDM.
  pose proof (land7_mod8 pd ltac:(lia) PD8) as PD7.
  zstep. zstep. zstep. zstep. brF_t K0. clear K0.
  zstep. zstep. brF_f KT0. clear KT0.
  zstep. zstep. zstep. exact K.
Qed.

(** both: mv s4,a0 ; mv a0,s1 ; mv a1,s8 ; bnez s4 (not taken) ; lbu shadow(pv + 72) via s9 ; bnez ;
    lbu shadow(pv + 80) via s11 ; bnez ; ld a2 = zfree ; ld a0 = opaque ; mv a1,s0 ; jalr a2 (l.121576-      ) *)
Lemma aicA_zw0_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_zw0.
Proof.
  unfold aicA_zw0.
  intros RNG F fc sp lo pv pd C zfh opq Q m
    y1 y3 y4 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y23 y24 y26 y28 y29 y30 y31
    GEO FP MI ZS SZP ZF ZFE ZO C0 K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & _).
  destruct FP as (RIMG & RSTK & RPV & RPVS & _).
  unfold A_IC_RA_ZW, A_IC_RA_ZF in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by first [ (clear - PV0 PV8; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ].
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS |- *. unfold SHB in SZP, RPVS |- *.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by first [ (clear - PVR SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
         | (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ].
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVP SVP pv (pv + 80) 10.
  zstep. zstep. zstep. zstep. if_false.
  sh_rd SZP 9. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  replace (ret_pc (Z_to_bv 64 zfh)) with (Z_to_bv 64 zfh) by (symmetry; apply ret_pc_even; [lia| exact ZFE]).
  replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  exact K.
Qed.

(** both (+ 0x46c): mv a0,s1 ; add a2,s0,88 ; srl a1 ; add a1 ; lbu shadow(C + 88) ; bnez ; sd s4 -> copy->window ;
    add a0,a0,56 ; srl ; add ; lbu shadow(pd + 56) ; beqz (taken) ; sd s0 -> dest->state ; j ; mv a0,a1 (a1 = the
    shadow byte, 0) and the epilogue (l.121745-      , l.121607-      ) *)
Lemma aicA_mc3_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_mc3.
Proof.
  unfold aicA_mc3.
  intros RNG F fc sp lo pv pd C W' Q m j88 j56 slot x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP BC ST MI FR C88 SZC D56 SZD WR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  destruct BC as (C0 & C8' & CM & CI & CLO & CPV & CPD & RC & RCS).
  destruct (aicA_frame_cb sp m (C8 slot) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 eq_refl FR) as (jk & FRk).
  clear FR. rename FRk into FR.
  unfold A_IC_RA_M3, aicA_frame, aicA_ret in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PDM, CM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZC, SZD. rewrite (nshz_al C 7176) in SZC by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al pd 112) in SZD by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (7176 / 8)) with 897%nat in SZC. change (Z.to_nat (112 / 8)) with 14%nat in SZD.
  unfold shadow_of in SZC, SZD, RCS, RPDS |- *. unfold SHB in SZC, SZD, RCS, RPDS |- *.
  change (7176 / 8) with 897 in RCS.
  assert (SVCB : 2147450880 <= Z.shiftr C 3 + 2147450880 /\ Z.shiftr C 3 + 2147450880 + 897 <= 17594333495296)
    by first [ (clear - PVR SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
         | (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ].
  assert (SVDB : 2147450880 <= Z.shiftr pd 3 + 2147450880 /\ Z.shiftr pd 3 + 2147450880 + 14 <= 17594333495296)
    by first [ (clear - PVR SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
         | (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ].
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVC := Z.shiftr C 3 + 2147450880) in *.
  assert (ESVC : id (SVC = Z.shiftr C 3 + 2147450880)) by reflexivity. clearbody SVC.
  set (SVD := Z.shiftr pd 3 + 2147450880) in *.
  assert (ESVD : id (SVD = Z.shiftr pd 3 + 2147450880)) by reflexivity. clearbody SVD.
  pose proof (munch_refl [(C + 88, C + 96); (pd + 56, pd + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* both: mv a0,s1 ; add a2,s0,88 ; srl a1 ; add a1 ; lbu shadow(C + 88) ; bnez ; sd s4 -> copy->window *)
  zstep. zstep. zstep. zstep. sh_atx ESVC SVC C (C + 88) 11. sh_rd SZC 11. zstep. zstep. if_false. zstep.
  (* add a0,a0,56 ; srl ; add ; lbu shadow(pd + 56) ; beqz (taken) ; sd s0 -> dest->state ; j ; then the epilogue *)
  zstep. zstep. zstep. sh_atx ESVD SVD pd (pd + 56) 7. sh_rd SZD 7. zstep. zstep. if_true. zstep. zstep.
  ic_ret FR ST sp.
  replace (sp - 112 + 112) with sp by lia.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact C88 | exact D56].
Qed.

(** both: the prologue (an 112-byte frame, the 13 saves), dest <> NULL, inflateStateCheck(source) with UBSan's
    source & 7 / state & 7 checks and the mode test `li 32 ; bgeu`; mv s1,a0 (dest stays in s1: no slot store);
    the zalloc call (l.121462-      ) *)
  (**                (AU speed edition): a Qed cut of the theorem below, its goal 1 of 1 at the cut line; the
      statement is the proof state there (printed by a       build), its proof the original tactics *)
  Lemma aicA_enter_t1 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S : Z),
    forall (Q : machine_state -> Prop),
    forall (m : word -> option byte),
    forall (zah zfh opq mode : Z),
    forall (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= sp + -112 - 4096),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : 0 <= pv /\ pv + 112 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= pv /\ pv + 112 <= 2 ^ 47),
    forall (PVA : pv + 112 <= lo \/ sp <= pv),
    forall (PI : AddrAU.img_hi <= pv),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd /\ pd + 112 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= pd /\ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo \/ sp <= pd),
    forall (PDI : AddrAU.img_hi <= pd),
    forall (PDV : pd + 112 <= pv \/ pv + 112 <= pd),
    forall (LI : AddrAU.img_hi <= lo),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RSTK : rng RNG (sp + -112 - 4096) (112 + 4096)),
    forall (RPV : rng RNG pv 112),
    forall (SVP : Z),
    forall (RPVS : rng RNG SVP 14),
    forall (RPD : rng RNG pd 112),
    forall (RPDS : rng RNG (shadow_of pd) 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= S /\ S + 7176 <= 2 ^ 47),
    forall (SI : AddrAU.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPV : pv + 112 <= S \/ S + 7176 <= pv),
    forall (SPD : pd + 112 <= S \/ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (m0 : word -> option byte),
    forall (MI : mem_inv psegs m0),
    forall (RT : RtCellsA.rt_cellsA m),
    forall (ZS : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)]),
    forall (SZP : u8ro psegs m0 SVP (repeat (Z_to_bv 8 0) 14)),
    forall (SS : rw_cells psegs m0 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (ZA : 0 < zah < 2 ^ 64),
    forall (ZAE : zah mod 2 = 0),
    forall (ZF : 0 < zfh < 2 ^ 64),
    forall (ZO : 0 <= opq < 2 ^ 64),
    forall (MR : 16180 <= mode <= 16211),
    forall (K : forall (m' : word -> option byte) (jk : list byte) (a4 a5 : word), munch [(sp + -112, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> RtCellsA.rt_cellsA m' -> stk psegs m' lo (sp + -112) -> rw_cells psegs m' (sp + -112) [CB 8 jk; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)] -> shz0 psegs m' pv 112 -> rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> shz0 psegs m' S 7176 -> evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrAU.f_inflateCopy + 320)) (Z_to_bv 64 (sp + -112)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pd) (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 7176) (Z_to_bv 64 zah) a4 a5 x16 x17 (Z_to_bv 64 S) (Z_to_bv 64 7176) (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 pv) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (shadow_of (pv + 80))) x28 x29 x30 x31) F (Z_to_bv 64 zah) fc None m' (seg_rom psegs))),
    forall (GOT : rw_cells psegs m0 AddrAU.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address)]),
    forall (SHV : rw_cells psegs m0 AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)]),
    forall (LO0 : 0 <= lo),
    forall (SPR : 0 <= sp <= 2 ^ 47),
    forall (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47),
    forall (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47),
    forall (SR : 0 < S /\ S + 7176 <= 2 ^ 47),
    forall (PV7 : Z.land pv 7 = 0),
    forall (S7 : Z.land S 7 = 0),
    forall (SVPB : 2147450880 <= SVP /\ SVP + 14 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVP : id (SVP = (Z.shiftr pv 3) + 2147450880)),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (MU : munch [(sp + -112, sp)] m m0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (sp + -112)),
    forall (junk : list byte),
    forall (FR : rw_cells psegs m0 (sp + -112) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 (firstn 64 (firstn 72 (firstn 80 (firstn 88 (firstn 96 (firstn 104 junk))))))))))))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (RD : ov_read_bytes psegs m0 (wa (SVP + 8)) 1 = Some [Z_to_bv 8 0]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVP + 9)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some x15) TEmpty) (Some x7) (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some x19) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some x17) TEmpty) (Some x9) (TNode TEmpty (Some (Z_to_bv 64 (SVP + 9))) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some (Z_to_bv 64 (pv + 72))) TEmpty) (Some x13) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x16) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (Z_to_bv 64 (pv + 64))) TEmpty) (Some (Z_to_bv 64 zfh)) (TNode TEmpty (Some x28) TEmpty))) (Some (Z_to_bv 64 (sp + -112))) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some (Z_to_bv 64 (SVP + 8))) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f_inflateCopy + 0x8c))) fc None m0 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S Q m zah zfh opq mode x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI PD0 PD8 PDM PDA PDI PDV LI RIMG RSTK RPV SVP RPVS RPD RPDS S0 S8 SM SI SLO SPV SPD RS SVS RSS m0 MI RT ZS SZP SS SZS ZA ZAE ZF ZO MR K GOT SHV LO0 SPR PVR PDR SR PV7 S7 SVPB SVSB HN14 HN897 ESVP ESVS MU WM ST junk FR RD RD0.
  (* add a2,a1,56 ; srl a4 ; add a4 ; lbu shadow(pv + 56) ; bnez ; ld state ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  (* both: and a5,a3,7 ; bnez -> unimp *)
  zstep. zstep. brF_f KT2. clear KT2.
  (* srl a5,a3,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; bne a5,a1 (not taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K5. clear K5.
  (* add a3,a3,8 ; srl ; add ; lb shadow(S + 8) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
  (* lw mode ; lui ; add ; addw ; both: li 32 ; bgeu *)
  zstep. zstep. zstep. zstep. rewrite (mode_chk2 mode) by lia.
  zstep. zstep. brF_f K6. clear K6.
  (* lbu shadow(pv + 56) via a4 ; bnez ; both: lbu shadow(pv + 64) via s10 ; bnez ; mv s1,a0 (dest) *)
  sh_rd SZP 7. zstep. zstep. if_false. sh_rd SZP 8. zstep. zstep. if_false. zstep.
  (* both: add s6,a1,80 ; srl s11 ; add s11 ; lbu shadow(pv + 80) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
  (* both: ld a3 = zalloc ; ld a0 = opaque ; mv s8,a1 ; ld s2 = state ; lui ; addw s3 = 7176 ; li a1,1 ; mv a2,s3 ;
     jalr a3 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite ret_pc_even by lia.
  (*      (         ): the 11-15 one-sentence lazymatch (3.5 s u) one fact per sentence; the facts' names are fresh in
     the 11-15 text, fixed here (none of SZP1 / SZS1 / RT1 exists in this context) *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegs mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by first [ (clear - PV0 PV8; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]; change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP) end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZS1 : shz0 psegs mm S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176) by first [ (clear - S0 S8; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]; change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS) end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mm)
      by (apply (rt_cellsA_eq_on m mm RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia) end.
  replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1 | exact SS
            | exact SZS1].
  Qed.

Lemma aicA_enter_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_enter.
Proof.
  unfold aicA_enter.
  intros RNG F fc sp lo pv pd S Q m zah zfh opq mode
    x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP BS ST MI RT ZS SZP SS SZS ZA ZAE ZF ZO MR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  destruct BS as (S0 & S8 & SM & SI & SLO & SPV & SPD & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IC, A_IC_RA_ZA, aicA_frame in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, PDM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47) by (clear - PD0 PDM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by first [ (clear - PV0 PV8; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ].
  rewrite (nshz_al S 7176) in SZS by first [ (clear - S0 S8; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ].
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by first [ (clear - PVR SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
         | (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ].
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by first [ (clear - PVR SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
         | (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ].
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* PROLOGUE: the frame, the 13 saves ; beqz a0 (dest) *)
  zstep. carve_frame 112%nat ST.
  (*      (         ): the 11-15 `do 13 zstep` (10.8 s u) one store per sentence *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. brF_f K0. clear K0.
  (* both: auipc ; ld GOT ; ld s7 = SHB ; beqz a1 (source) ; and a2,a1,7 ; bnez -> unimp *)
  zstep. zstep. zstep. zstep. brF_f K1. clear K1.
  zstep. zstep. brF_f KT1. clear KT1.
  (* both: add s4,a1,64 ; srl s10 ; add s10 ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* both: add s5,a1,72 ; srl s9 ; add s9 ; lbu shadow(pv + 72) ; bnez ; ld zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  1: exact (aicA_enter_t1 RNG F fc sp lo pv pd S Q m zah zfh opq mode x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI PD0 PD8 PDM PDA PDI PDV LI RIMG RSTK RPV SVP RPVS RPD RPDS S0 S8 SM SI SLO SPV SPD RS SVS RSS m0 MI RT ZS SZP SS SZS ZA ZAE ZF ZO MR K GOT SHV LO0 SPR PVR PDR SR PV7 S7 SVPB SVSB HN14 HN897 ESVP ESVS MU WM ST junk FR RD RD0).
Qed.

(** both: beqz a0 (not taken) ; mv s0,a0 ; li a1,0 ; mv a2,s3 ; jal __asan_memset (l.121542-      ) *)
Lemma aicA_zaC_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_zaC.
Proof.
  unfold aicA_zaC.
  intros RNG F fc sp C Q m
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 C0 K.
  unfold A_IC_RA_ZA, A_IC_RA_MS, A_MEMSET in *.
  zstep. brF_f K0. clear K0. zstep. zstep. zstep. zstep. exact K.
Qed.

(** back from the memset (both, + 0x154): beqz s2 -> unimp ; and a2,s2,7 ; bnez -> unimp ; s3 := S + 88 ; its shadow
    checked ; state->window read ; THE SLOT := the shadow address of S + 88 ; no window (+ 0x290): memcpy(dest, source,
    112)'s entry ; a window: wbits (< 32 checked) and the window's zalloc (l.121547-      , l.121626-      ) *)
Lemma aicA_ms_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_ms.
Proof.
  unfold aicA_ms.
  intros RNG F fc sp lo pv pd S W wbits zah opq Q m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y25 y28 y29 y30 y31
    GEO FP BS ST MI FR ZAC OPC SZP W88 SZS WR ZA ZAE ZO WB K0 KW.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  destruct BS as (S0 & S8 & SM & SI & SLO & SPV & SPD & RS & RSS).
  unfold A_IC_RA_MS, A_IC_RA_ZW, A_IC_RA_M1, A_MEMCPY, aicA_frame in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, PDM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  pose proof (land7_mod8 S ltac:(lia) S8) as S7. pose proof (land7_mod8 pd ltac:(lia) PD8) as PD7.
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by first [ (clear - PV0 PV8; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ].
  rewrite (nshz_al S 7176) in SZS by first [ (clear - S0 S8; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ].
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by first [ (clear - PVR SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
         | (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ].
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by first [ (clear - PVR SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
         | (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ].
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 80) 10.
  pose proof (munch_refl [(sp - 112, sp - 104)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  destruct (Z.eq_dec W 0) as [W0|W0]; [clear WB| destruct (WB W0) as (WBC & WBR); clear WB].
  (* both: beqz s2 -> unimp ; and a2,s2,7 ; bnez -> unimp ; add s3,s2,88 ; srl a2 ; add a3 ;
     lbu shadow(S + 88) ; bnez ; ld a2 = window ; sd a3 -> THE SLOT ; beqz a2.
          (         ): the 11-15 one `all:` chain (3.9 s u, 2 goals) one step per sentence *)
  all: zstep. all: brF_f KT0. all: clear KT0. all: zstep. all: zstep. all: brF_f KT1. all: clear KT1.
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVS SVS S (S + 88) 11. all: sh_rd SZS 11. all: zstep. all: zstep.
  all: if_false.
  1: zstep. 2: zstep. 1: zstep. 2: zstep. 1: zstep. 2: zstep.   (* per goal: one of these was 2.3 s u over both *)
  all: replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  - (* both: no window (+ 0x290): mv a0,s1 ; mv a1,s8 ; li s4,0 ; and a0,a0,7 ; bnez -> unimp ; li a2,112 ; mv a0,s1 ;
       jal __asan_memcpy *)
    subst W. if_true. zstep. zstep. zstep. zstep. zstep. brF_f KT2. clear KT2. zstep. zstep. zstep.
    replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    eapply K0; [reflexivity | exact MU | exact WM | exact MI | exact ST | exact FR].
  - (* a window (both, + 0x180): add a0,s2,68 ; srl a1 ; add a1 ; lb shadow(S + 68) ; bnez ; lw a1 = wbits ; li a0,32 ;
       bgeu a1,a0 -> unimp ; lbu shadow(pv + 80) via s11 ; bnez ; lbu shadow(pv + 64) via s10 ; bnez *)
    brF_f K1. clear K1.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
    zstep. if_false.
    zstep. rewrite ?(sx32_small wbits) by lia. zstep. zstep. brF_f KT2. clear KT2.
    sh_rd SZP 10. zstep. zstep. if_false. sh_rd SZP 8. zstep. zstep. if_false.
    (* both: ld a3 = zalloc ; ld a0 = opaque ; li a2,1 ; sllw a1,a2,a1 ; li a2,1 ; jalr a3 *)
    zstep. zstep. zstep. zstep. rewrite (sllw_pow2 wbits) by lia.
    zstep. zstep. rewrite ret_pc_even by lia.
    replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    eapply KW; [exact W0 | exact MU | exact WM | exact MI | exact ST | exact FR].
Qed.

End Walk.
