(*                      (                     ;                   /       ;     , ICOPY's import chain): r2 edition
   D17b/DUA/Tr2/Zi/A_icF =           's e12x base (          the 11-15         D17b/DUA/Zi/A_icF.v through relabel_a1 +
   repath_a1) and the counted rule file                                                    speed, proof text only (the
   prologue's 13-step zstep run one sentence per step; `clear -` before the lias of the nshz_al side conditions and the
   shadow-bound asserts; aicA_enter_ok's closing lazymatch one sentence per step). NO STATEMENT CHANGED. The 11-15 header follows. *)
(*        (                ),            (G2, the ASan ORIGINAL image;             's order of       , item 3):
   Orig/DUA/Zi/A_icF.v: THE WALKS OF Orig/DUA/Zi/A_icStmt (mine, restated for the original), the out-of-line inflateCopy
   of the ORIGINAL dsl ASan image (inflateCopy = [a1115];                          l.122882-      ; offsets and
   listing lines:                                              ), in the footprint form (A_i2F's recipe).
                   patched                (pc-inflate;             's 1.4 edition): the helper lemmas (aicA_frame_cb,
   mode_chk2, sllw_pow, rebaseA_out, rebaseA_in) are its text word for word; every walk is RE-DONE against the
   original's listing for the nine pieces here (mc2 has its own text, A_icF2, as in the patched tree).
   NEW HERE: rebaseA_in2 and the three rebase_dcA lemmas (the original's ONE test on lencode moves distcode too:
   A_icStmt (4)); aicA_ftail, the failure tail from + 0x1f4 that the original's two failure paths share (the patched
   image's zalloc failure jumped to the zfree return address instead). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitF A_rkKitA A_icStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the frame's slot, whatever it holds, as 8 bytes *)
Lemma aicA_frame_cb : forall sp (m : word -> option byte) c0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27,
  csize c0 = 8%nat -> aicA_frame sp m c0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  exists j, aicA_frame sp m (CB 8 j) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
Proof.
  intros sp m c0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 CS FR. unfold aicA_frame in *.
  pose proof (rw_cells_merge psegs m (sp - 112) [] [c0] _ FR) as M. cbn [app cells_size] in M.
  rewrite CS in M. exists (cells_bytes [c0]). exact M.
Qed.

(** inflateStateCheck's mode test as inflateCopy compiles it at 1.4 (lw; lui; add; addw; li 31; bltu) *)
Lemma mode_chk2 : forall mode, 16180 <= mode <= 16211 ->
  bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 mode)) + 18446744073709535436) = mode - 16180.
Proof.
  intros mode H. unfold sx32. rewrite (unsigned_lit mode) by lia. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  ZBridge.mlia.
Qed.

(** the window's size as inflateCopy computes it for zalloc (lwu wbits; li 1; sllw) *)
Lemma sllw_pow : forall w, 0 <= w <= 23 ->
  bv_swrap 32 (Z.shiftl 1 (bv_unsigned (zx32 (Z_to_bv 64 w)) mod 32)) = 2 ^ w.
Proof.
  intros w H. unfold zx32. rewrite (unsigned_lit w) by lia. rewrite ?Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  rewrite ?(Z.mod_small w (2^64)) by lia. rewrite ?(Z.mod_small w (2^32)) by lia.
  replace ((w mod 2 ^ 64) mod 32) with w by (rewrite !Z.mod_small by lia; reflexivity).
  rewrite Z.shiftl_1_l.
  assert (P : 0 < 2 ^ w <= 2 ^ 23) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_le_mono_r; lia]).
  rewrite Z.mod_small by lia. lia.
Qed.

(** lencode's two outcomes *)
Lemma rebaseA_out : forall S C p, p < S + 1384 \/ S + 7156 < p -> rebaseA S C p = p.
Proof.
  intros S C p H. unfold rebaseA.
  destruct (Z.leb_spec (S + 1384) p); destruct (Z.leb_spec p (S + 7156)); cbn [andb]; try reflexivity. lia.
Qed.
Lemma rebaseA_in : forall S C p, S + 1384 <= p <= S + 7156 -> rebaseA S C p = C + (p - (S + 1384)) + 1384.
Proof.
  intros S C p H. unfold rebaseA.
  rewrite (proj2 (Z.leb_le _ _) (proj1 H)), (proj2 (Z.leb_le _ _) (proj2 H)). cbn [andb]. lia.
Qed.
(** the same in the order the original computes it (sub a2,a2,a3 ; add a2,a4,a2) *)
Lemma rebaseA_in2 : forall S C p, S + 1384 <= p <= S + 7156 -> rebaseA S C p = C + 1384 + (p - (S + 1384)).
Proof.
  intros S C p H. unfold rebaseA.
  rewrite (proj2 (Z.leb_le _ _) (proj1 H)), (proj2 (Z.leb_le _ _) (proj2 H)). cbn [andb]. reflexivity.
Qed.

(** distcode's two outcomes at the ORIGINAL: both decided by LENCODE (no patch 02) *)
Lemma rebase_dcA_out : forall S C lc dc, lc < S + 1384 \/ S + 7156 < lc -> rebase_dcA S C lc dc = dc.
Proof.
  intros S C lc dc H. unfold rebase_dcA.
  destruct (Z.leb_spec (S + 1384) lc); destruct (Z.leb_spec lc (S + 7156)); cbn [andb]; try reflexivity. lia.
Qed.
(** in the order the original computes it (sub a5,a4,a3 ; add a1,a5,a1) *)
Lemma rebase_dcA_in : forall S C lc dc, S + 1384 <= lc <= S + 7156 ->
  rebase_dcA S C lc dc = C + 1384 - (S + 1384) + dc.
Proof.
  intros S C lc dc H. unfold rebase_dcA.
  rewrite (proj2 (Z.leb_le _ _) (proj1 H)), (proj2 (Z.leb_le _ _) (proj2 H)). cbn [andb]. lia.
Qed.
(** THE BRIDGE TO THE PATCHED FORM: when lencode and distcode are both inside the source's codes[] or both outside,
    the original's distcode is what patch 02's own test of distcode gives. The both-or-neither premise is the
    model's to supply (it is not a fact of the machine). *)
Lemma rebase_dcA_same : forall S C lc dc,
  (S + 1384 <= lc <= S + 7156 <-> S + 1384 <= dc <= S + 7156) -> rebase_dcA S C lc dc = rebaseA S C dc.
Proof.
  intros S C lc dc H. unfold rebase_dcA, rebaseA.
  destruct (Z.leb_spec (S + 1384) lc); destruct (Z.leb_spec lc (S + 7156));
    destruct (Z.leb_spec (S + 1384) dc); destruct (Z.leb_spec dc (S + 7156)); cbn [andb]; try reflexivity; lia.
Qed.

(** the shared epilogue from inflateCopy + 0x214: mv a0,a2 ; the 13 restores ; add sp,sp,112 ; ret *)
Local Ltac ic_ret FR ST sp := do 15 zstep; release_frame FR ST sp; zstep; apply evtF_done.

Section Walk.
Context {rc : runConstT}.

(** the failure tail from + 0x1f4 with s0 = 0, a0 = dest and the result code in a2: dest->state := 0, the epilogue
    (l.123007-      , l.123015-      ) *)
Lemma aicA_ftail : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd rcv : Z)
    (Q : machine_state -> Prop) (m : word -> option byte)
    (j0 j56 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 y9 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd ->
  stk psegs m lo (sp - 112) -> mem_inv psegs m ->
  aicA_frame sp m (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  rw_cells psegs m (pd + 56) [CB 8 j56] -> shz0 psegs m pd 112 ->
  aicA_fail_post Q F fc sp lo pd m rcv x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  evtF psegs RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 0) y9 (Z_to_bv 64 pd) y11 (Z_to_bv 64 rcv)
             y13 y14 y15 y16 y17 y18 y19 y20 y21 (Z_to_bv 64 SHB) y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 (AddrA.f_inflateCopy + 0x1f4)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv pd rcv Q m j0 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y9 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR D56 SZD K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  unfold aicA_frame, aicA_fail_post, aicA_ret in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PDM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZD. rewrite (nshz_al pd 112) in SZD by (clear - PD0 PD8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZD.
  unfold shadow_of in SZD, RPDS |- *. unfold SHB in SZD, RPDS |- *.
  assert (SVDB : 2147450880 <= Z.shiftr pd 3 + 2147450880 /\ Z.shiftr pd 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PD0 PDM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVD := Z.shiftr pd 3 + 2147450880) in *.
  assert (ESVD : id (SVD = Z.shiftr pd 3 + 2147450880)) by reflexivity. clearbody SVD.
  pose proof (munch_refl [(pd + 56, pd + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* add a0,a0,56 ; srl a1 ; add a1 ; lbu shadow(pd + 56) ; bnez (not taken) ; sd s0 -> dest->state ; j + 0x214 ;
     then the epilogue *)
  zstep. zstep. zstep. sh_atx ESVD SVD pd (pd + 56) 7. sh_rd SZD 7. zstep. zstep. if_false. zstep. zstep.
  ic_ret FR ST sp.
  replace (sp - 112 + 112) with sp by lia.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact D56].
Qed.

(** back from zfree (+ 0x1e0): li s0,0 ; mv a0,s7 ; li a2,-4 ; j + 0x1f4: the failure tail (l.123002-      ) *)
Lemma aicA_zf_ok : aicA_zf.
Proof.
  unfold aicA_zf.
  intros RNG F fc sp lo pv pd Q m j0 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR D56 SZD K.
  pose proof FP as (RIMG & _).
  unfold A_IC_RA_ZF.
  zstep. zstep. zstep. zstep.
  eapply (aicA_ftail RNG F fc sp lo pv pd (-4) Q m j0 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27); eassumption.
Qed.

(** back from zalloc with NULL: li a2,-4 ; beqz a0 (taken) ; + 0x254: li s0,0 ; mv a0,s7 ; j + 0x1f4: the failure
    tail (l.122959-      , l.123031-      ) *)
Lemma aicA_za0_ok : aicA_za0.
Proof.
  unfold aicA_za0.
  intros RNG F fc sp lo pv pd Q m j0 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR D56 SZD K.
  pose proof FP as (RIMG & _).
  unfold A_IC_RA_ZA.
  zstep. zstep. if_true. zstep. zstep. zstep.
  eapply (aicA_ftail RNG F fc sp lo pv pd (-4) Q m j0 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27); eassumption.
Qed.

Lemma aicA_mc1_ok : aicA_mc1.
Proof.
  unfold aicA_mc1.
  intros RNG F fc sp S C Q m
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 K.
  unfold A_IC_RA_M1, A_IC_RA_M2, A_MEMCPY in *.
  (* lui a0,0x2 ; addw a2 = 7176 ; mv a0,s0 ; mv a1,s1 ; jal __asan_memcpy *)
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

Lemma aicA_zwW_ok : aicA_zwW.
Proof.
  unfold aicA_zwW.
  intros RNG F fc sp pv pd W' Q m
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y25 y26 y27 y28 y29 y30 y31
    W0 K.
  unfold A_IC_RA_ZW, A_IC_RA_M1, A_MEMCPY in *.
  (* mv s4,a0 ; mv a0,s7 ; mv a1,s8 ; bnez s4 (taken) ; + 0x270: li a2,112 ; jal __asan_memcpy *)
  zstep. zstep. zstep. zstep. brF_t K0. clear K0. zstep. zstep. exact K.
Qed.

Lemma aicA_zw0_ok : aicA_zw0.
Proof.
  unfold aicA_zw0.
  intros RNG F fc sp lo pv pd C zfh opq Q m
    y1 y3 y4 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y22 y23 y24 y26 y28 y29 y30 y31
    GEO FP ST MI ZS SZP ZF ZFE ZO C0 K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & _).
  destruct FP as (RIMG & RSTK & RPV & RPVS & _).
  unfold A_IC_RA_ZW, A_IC_RA_ZF in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS |- *. unfold SHB in SZP, RPVS |- *.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PV0 PVM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVP SVP pv (pv + 80) 10.
  (* mv s4,a0 ; mv a0,s7 ; mv a1,s8 ; bnez s4 (not taken) *)
  zstep. zstep. zstep. zstep. if_false.
  (* lbu shadow(pv + 72) via s9 ; bnez ; lbu shadow(pv + 80) via s11 ; bnez ; ld a2 = zfree ; ld a0 = opaque ;
     mv a1,s0 ; jalr a2 *)
  sh_rd SZP 9. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  replace (ret_pc (Z_to_bv 64 zfh)) with (Z_to_bv 64 zfh) by (symmetry; apply ret_pc_even; [lia| exact ZFE]).
  replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  exact K.
Qed.

(** back from the window's memcpy (+ 0x398): mv a0,s7 ; then from + 0x39c: copy->window := s4, dest->state := s0,
    the result code = the shadow byte of copy + 88 just read as zero, the epilogue (l.123112-      , l.123007-      ,
    l.123015-      ) *)
Lemma aicA_mc3_ok : aicA_mc3.
Proof.
  unfold aicA_mc3.
  intros RNG F fc sp lo pv pd C W' Q m j0 j88 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP BC ST MI FR C88 SZC D56 SZD WR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  destruct BC as (C0 & C8 & CM & CI & CLO & CPV & CPD & RC & RCS).
  unfold A_IC_RA_M3, aicA_frame, aicA_ret in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PDM, CM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZC, SZD. rewrite (nshz_al C 7176) in SZC by (clear - C0 C8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al pd 112) in SZD by (clear - PD0 PD8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (7176 / 8)) with 897%nat in SZC. change (Z.to_nat (112 / 8)) with 14%nat in SZD.
  unfold shadow_of in SZC, SZD, RCS, RPDS |- *. unfold SHB in SZC, SZD, RCS, RPDS |- *.
  change (7176 / 8) with 897 in RCS.
  assert (SVCB : 2147450880 <= Z.shiftr C 3 + 2147450880 /\ Z.shiftr C 3 + 2147450880 + 897 <= 17594333495296)
    by (clear - C0 CM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVDB : 2147450880 <= Z.shiftr pd 3 + 2147450880 /\ Z.shiftr pd 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PD0 PDM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVC := Z.shiftr C 3 + 2147450880) in *.
  assert (ESVC : id (SVC = Z.shiftr C 3 + 2147450880)) by reflexivity. clearbody SVC.
  set (SVD := Z.shiftr pd 3 + 2147450880) in *.
  assert (ESVD : id (SVD = Z.shiftr pd 3 + 2147450880)) by reflexivity. clearbody SVD.
  pose proof (munch_refl [(C + 88, C + 96); (pd + 56, pd + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv a0,s7 ; add a1,s0,88 ; srl a2 ; add a2 ; lbu shadow(C + 88) ; bnez ; sd s4 -> copy->window ; j + 0x1f4 *)
  zstep. zstep. zstep. zstep. sh_atx ESVC SVC C (C + 88) 11. sh_rd SZC 11. zstep. zstep. if_false. zstep. zstep.
  (* add a0,a0,56 ; srl a1 ; add a1 ; lbu shadow(pd + 56) ; bnez ; sd s0 -> dest->state ; j + 0x214 ; the epilogue *)
  zstep. zstep. zstep. sh_atx ESVD SVD pd (pd + 56) 7. sh_rd SZD 7. zstep. zstep. if_false. zstep. zstep.
  ic_ret FR ST sp.
  replace (sp - 112 + 112) with sp by lia.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact C88 | exact D56].
Qed.

Lemma aicA_enter_ok : aicA_enter.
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
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IC, A_IC_RA_ZA, aicA_frame in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, PDM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47) by (clear - PD0 PDM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PV0 PVM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (clear - S0 SM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* PROLOGUE: the frame, the 13 saves (the slot 0(sp) is not written) ; beqz a0 (dest) *)
  zstep. carve_frame 112%nat ST.
  (* r2 (         ,     ): the 13 saves one sentence per step *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. brF_f K0. clear K0.
  (* auipc ; ld GOT ; ld s6 = SHB ; li a2,-2 ; beqz a1 (source) *)
  zstep. zstep. zstep. zstep. zstep. brF_f K1. clear K1.
  (* add s4,a1,64 ; srl s10 ; add s10 ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* add s3,a1,72 ; srl s9 ; add s9 ; lbu shadow(pv + 72) ; bnez ; ld zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* add a3,a1,56 ; srl a5 ; add a5 ; lbu shadow(pv + 56) ; bnez ; ld state ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  (* srl a6,a4,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; bne a6,a1 (not taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K5. clear K5.
  (* add a4,a4,8 ; srl ; add ; lb shadow(S + 8) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
  (* lw mode ; lui ; add ; addw ; li 31 ; bltu *)
  zstep. zstep. zstep. zstep. rewrite (mode_chk2 mode) by lia.
  zstep. zstep. brF_f_by K6 ltac:(Z.div_mod_to_equations; lia). clear K6.
  (* lbu shadow(pv + 56) via a5 ; bnez ; lbu shadow(pv + 64) via s10 ; bnez ; mv s7,a0 (dest) *)
  sh_rd SZP 7. zstep. zstep. if_false. sh_rd SZP 8. zstep. zstep. if_false. zstep.
  (* add s5,a1,80 ; srl s11 ; add s11 ; lbu shadow(pv + 80) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
  (* mv s8,a1 ; ld a4 = zalloc ; ld s1 = state ; ld a0 = opaque ; lui ; addw s2 = 7176 ; li a1,1 ; mv a2,s2 ; jalr a4 *)
  do 9 zstep. rewrite ret_pc_even by lia.
  (* r2 (         ,     ): the 11-15 one-sentence lazymatch (3.6 s u) as one sentence per step, its lias over the facts
     they need (the proof's steps and order as 11-15) *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZP1 : shz0 psegs mm pv 112) end.
  { unfold shz0; rewrite (nshz_al pv 112) by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
    change (Z.to_nat (112 / 8)) with 14%nat.
    unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP. }
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZS1 : shz0 psegs mm S 7176) end.
  { unfold shz0; rewrite (nshz_al S 7176) by (clear - S0 S8; Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat.
    unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS. }
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mm) end.
  { apply (rt_cellsA_eq_on m _ RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia. }
  replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv);
        [exact PV8 | clear - PV0; lia | exact E' | clear - PV0; lia | clear - PV0; lia]).
  replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv);
        [exact PV8 | clear - PV0; lia | exact E' | clear - PV0; lia | clear - PV0; lia]).
  replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv);
        [exact PV8 | clear - PV0; lia | exact E' | clear - PV0; lia | clear - PV0; lia]).
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1 | exact SS
            | exact SZS1].
Qed.

Lemma aicA_zaC_ok : aicA_zaC.
Proof.
  unfold aicA_zaC.
  intros RNG F fc sp C Q m
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 C0 K.
  unfold A_IC_RA_ZA, A_IC_RA_MS, A_MEMSET in *.
  (* li a2,-4 ; beqz a0 (not taken) ; mv s0,a0 ; li a1,0 ; mv a2,s2 ; jal __asan_memset *)
  zstep. zstep. brF_f K0. clear K0. zstep. zstep. zstep. zstep. exact K.
Qed.

(** back from the memset: state->window read; no window: memcpy(dest, source, 112)'s entry; a window: the window's
    zalloc (l.122965-      , l.123034-      ) *)
Lemma aicA_ms_ok : aicA_ms.
Proof.
  unfold aicA_ms.
  intros RNG F fc sp lo pv pd S W wbits zah opq Q m
    y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31
    GEO FP BS ST MI ZAC OPC SZP W88 SZS WR ZA ZAE ZO WB K0 KW.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  destruct BS as (S0 & S8 & SM & SI & SLO & SPV & SPD & RS & RSS).
  unfold A_IC_RA_MS, A_IC_RA_ZW, A_IC_RA_M1, A_MEMCPY in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, PDM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PV0 PVM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (clear - S0 SM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 80) 10.
  destruct (Z.eq_dec W 0) as [W0|W0]; [clear WB| destruct (WB W0) as (WBC & WBR); clear WB].
  all: (* add s2,s1,88 ; srl a0 ; add a3 ; lbu shadow(S + 88) ; bnez ; ld a2 = window ; beqz a2 *)
       zstep; zstep; zstep; sh_atx ESVS SVS S (S + 88) 11; sh_rd SZS 11; zstep; zstep; if_false;
       zstep; zstep.
  - (* no window (+0x260): mv a0,s7 ; mv a1,s8 ; mv s10,a3 ; li s4,0 ; li a2,112 ; jal __asan_memcpy *)
    subst W. if_true. do 6 zstep.
    replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
    replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    eapply K0; reflexivity.
  - (* a window: lbu shadow(pv + 64) via s10 ; bnez ; lbu shadow(pv + 80) via s11 ; bnez *)
    brF_f K1. clear K1.
    sh_rd SZP 8. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false.
    (* mv s10,a3 ; add a0,s1,68 ; srl ; add ; lb shadow(S + 68) ; ld a4 = zalloc ; ld a3 = opaque ; bnez a1 ;
       lwu a0 = wbits ; li a1,1 ; sllw ; li a2,1 ; mv a0,a3 ; jalr a4 *)
    zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
    zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. rewrite (sllw_pow wbits) by lia.
    zstep. zstep. zstep. rewrite ret_pc_even by lia.
    replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
    replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    eapply KW; exact W0.
Qed.

End Walk.
