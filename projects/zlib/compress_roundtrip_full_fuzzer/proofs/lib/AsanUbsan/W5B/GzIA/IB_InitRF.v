(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5B/GzIA/IB_InitRF: IB_InitR's segments with the stream in the held FAKE FRAME (       ,           ,
                        ; the B twin of g-residue's IA_InitRF).  NEW.
    [ii_w1RF] / [ii_w2aRF] / [ii_w2bRF] are [ii_w1R] / [ii_w2aR] / [ii_w2bR] with the chunk premise
    [In (Sg, ng) (rt_live RT S)] swapped for the frame premise [In (Sf, kf) (rt_frames RT S)]
    ([Sf <= S /\ S + 112 <= Sf + fs_size kf - 8]), and the stream's shadow a [zsh] premise carried across the
    stores by ZA_kit's hooks.  The definitions stay in IB_InitR (Required).
    B14 combined 1.4 edition (            ,           , DEV;                      , after        's
                      ): made from             's 1.4 R text; the state is 7176 bytes.
    r2 (                              ): IB_InitR r2's [ibr_strm1] / [ibr_strm2] take the allocator words; these
    walks are inflateInit2_'s, so they state them at the round trip's pair (IBR_ZALLOC, IBR_ZFREE). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Asan.P.Z_dinit_kit Asan.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview Asan.A.ZG_drep
  Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dresetA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtIinitJ14B_cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation bosegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Notation wz := (Z_to_bv 64).

Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ib_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.

Section IINITRF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section MidF.
Variables (sp lo S Sf : Z) (kf : nat) (gp tp : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte).
Hypothesis LO : lo + 80 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo.
Hypothesis RG : Sf <= S /\ S + 112 <= Sf + fs_size kf - 8.
Hypothesis SSH : S + 112 <= shad S \/ shad S + 14 <= S.
Hypothesis SHL : shad S + 14 <= lo.

(** the entry to rt_zalloc's entry: the version and stream_size checks, UBSan's strm alignment, msg := NULL, zalloc /
    zfree kept (both non-NULL), the indirect call [jalr a3] (B14 1.4:        ) with a0 = opaque (NULL), a1 = 1,
    a2 = 7176 (B14 1.4; also in s2), ra =        ; s8 := strm *)
Lemma ii_w1RF : forall (Σ : rts RT) (wb : Z) (ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (jmsg jstate : word) (jrest : list byte) (vb : byte) F fc (m : mem),
  stk bosegs m lo sp -> client_consts m -> mem_inv bosegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sf, kf) (rt_frames RT Σ) ->
  ro_cells bosegs m (shad IBR_ZVERSION) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) ->
  ro_cells bosegs m IBR_ZVERSION [C1 (Z_to_bv 8 49)] ->
  rw_cells bosegs m S (ibr_strm0 ni ai ti no ao to p1 p2 jmsg jstate jrest) ->
  zsh bosegs m S 14 ->
  evt bosegs (fun ms => exists (m1 : mem) (x4 x5 x6 x7 : word),
      ms = MS (mkR (wz IB_IINIT_RA1) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 0) (wz 1) (wz 7176) (wz IBR_ZALLOC)
                   x4 x5 x6 x7 (wz 7176) s3 (wz wb) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB))
                   (wz S) s9 s10 s11 t3 t4 t5 t6)
              F (wz IBR_ZALLOC) fc None m1 (seg_rom bosegs)
      /\ munch [(sp - 80, sp); (S + 48, S + 88)] m m1 /\ wmono bosegs m m1 /\ mem_inv bosegs m1 /\ stk bosegs m1 lo (sp + -80)
      /\ rw_cells bosegs m1 (sp + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bosegs m1 S (ibr_strm1 IBR_ZALLOC IBR_ZFREE ni ai ti no ao to p1 p2 jstate jrest))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz wb) (wz IBR_ZVERSION) (wz 112) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IB_INFLATE_INIT2) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RG SSH SHL.
  intros until m. intros STK CC MI HA LOW ING VB VBOK VBY CELLS ZSH.
  unfold IB_INFLATE_INIT2, IB_IINIT_RA1, IBR_ZVERSION, IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry,
    RtImageB.rtb_zfree_entry, ib_saved in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RG as (RG1 & RG2).
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range 135424 ltac:(lia)) as SRV. unfold SHB, K_HIGH_SHADOW_hi in SRV.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU80 : bv_unsigned (wz (sp + -80)) = sp + -80) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 80, sp); (S + 48, S + 88)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(sp - 80, sp); (S + 48, S + 88)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists Sf, kf. split; [exact ING| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  apply P.Z_dinit_kit.box in VBOK.
  (* no GOT read on this path: zcalloc / zcfree are reached pc-relative at 1.4, and only when zalloc / zfree are NULL *)
  unfold ibr_strm0, zs_pub in CELLS. cbn [app] in CELLS.
  unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  carve_frame 80%nat STK.
  apply (rw_cells_split_CB bosegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame; version != NULL *)
  zstep. do 10 zstep.
  zstep. zstep. brF.
  (* the shadow base, version[0]'s shadow *)
  zstep. zstep. clear G1. zstep.
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (VBR : ov_read_bytes bosegs mm (wz (Z.shiftr 135424 3 + SHB)) 1 = Some [vb])
      by (apply (ro_cells_read_at bosegs mm (shad 135424) [C1 vb] 0%nat (C1 vb) 1); [exact VB| reflexivity| reflexivity| unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia]) end.
  zstep. clear VBR VB. apply P.Z_dinit_kit.unbox in VBOK. assert (BB : bv_unsigned vb < 128) by lia. rewrite (sxb_small vb) by lia.
  zstep.
  destruct VBOK as [H0 | H1];
    [ rewrite H0; if_false
    | ifT; zstep; change (Z.land 135424 7) with 0; zstep; ifT_s ].
  (* stream_size 112, version[0] '1', strm non-NULL *)
  all: zstep; zstep; try brF.
  all: zstep; zstep; zstep; try brF.
  all: zstep; try brF.
  (* UBSan: strm aligned *)
  all: zstep; zstep; try ubrF.
  (* msg = NULL *)
  all: zstep; ck3; sl; zs.
  (* zalloc non-NULL (rt_zalloc): the default stores skipped *)
  all: zstep; ck3; sl; zstep; zstep; zstep; try brT.
  (* zfree non-NULL (rt_zfree): the default store skipped *)
  all: zstep; ck3; sl; zstep; zstep; try brT.
  (* ZALLOC(strm, 1, sizeof(struct inflate_state)): the indirect call of strm->zalloc = rt_zalloc *)
  all: zstep; sl.
  all: zstep; ck3; sl.
  (* B14 1.4: mv s4,a1; ld a3; ld a0; lui; addw s2 (7176); li a1,1; mv a2,s2; jalr a3 *)
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep.
  all: apply evt_done; exn_5; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact STK|]; split; [exact FR|].
  all: unfold ibr_strm1, zs_pub; cbn [app]; exact CELLS.
Qed.

(** B14 1.4: from rt_zalloc's return with the block [A] (       ) to __asan_memset(A, 0, 7176): the NULL check,
    s3 := A, the call (return        ).  No store. *)
Lemma ii_w2aRF : forall (Σ : rts RT) (wb A : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < A -> A + 7176 <= 2 ^ 47 ->
  evt bosegs (fun ms => ms = MS (mkR (wz IBR_MEMSET_RA14) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72))
                                  (wz A) (wz 0) (wz 7176) a3 a4 a5 a6 a7 (wz 7176) (wz A) (wz wb) (wz SHB)
                                  (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz S) s9 s10 s11
                                  t3 t4 t5 t6)
                          F (wz e_asan_memset) fc None m (seg_rom bosegs))
    (MS (mkR (wz IB_IINIT_RA1) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) a1 a2 a3 a4 a5 a6 a7
             (wz 7176) s3 (wz wb) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz S) s9 s10 s11
             t3 t4 t5 t6)
        F (wz IB_IINIT_RA1) fc None m (seg_rom bosegs)).
Proof using LO LOS SPH RS RG.
  intros until m. intros A0 AH.
  unfold IB_IINIT_RA1, IBR_MEMSET_RA14, e_asan_memset in *.
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  zhide.
  (* beqz a0 (not taken); mv s3,a0; li a1,0; mv a2,s2; jal __asan_memset *)
  zstep; try brF.
  zstep. zstep. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** B14 1.4: from __asan_memset's return (       ) to inflateReset2's entry (       , return        ):
    a0 := strm, strm->state = A (S + 56; UBSan: A aligned), a1 := wb, state->strm = strm (A + 0), mode = HEAD (A + 8),
    jal inflateReset2.  The state is the memset's zeros (the window included). *)
Lemma ii_w2bRF : forall (Σ : rts RT) (wb A : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word) (jstate : word)
    (jrest : list byte) F fc (m : mem),
  mem_inv bosegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (Sf, kf) (rt_frames RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  0 < A -> A mod 8 = 0 -> A + 7176 <= lo -> (S + 112 <= A \/ A + 7176 <= S) ->
  rw_cells bosegs m S (ibr_strm1 IBR_ZALLOC IBR_ZFREE ni ai ti no ao to p1 p2 jstate jrest) ->
  rw_cells bosegs m A ibr_head_z14 ->
  zsh bosegs m S 14 -> (A + 7176 <= shad S \/ shad S + 14 <= A) ->
  evt bosegs (fun ms => exists (m1 : mem) (x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x28 x29 x30 x31 : word),
      ms = MS (mkR (wz IBR_IRESET2_RA14) (wz (sp + -80)) gp tp x5 x6 x7 x8 x9 (wz S) (wz wb) x12 x13 x14 x15 x16 x17 x18 x19
                   x20 x21 x22 x23 x24 s9 s10 s11 x28 x29 x30 x31)
              F (wz IBR_IRESET2_14) fc None m1 (seg_rom bosegs)
      /\ munch [(S + 56, S + 64); (A, A + 168)] m m1 /\ wmono bosegs m m1 /\ mem_inv bosegs m1
      /\ rw_cells bosegs m1 S (ibr_strm2 IBR_ZALLOC IBR_ZFREE ni ai ti no ao to p1 p2 A jrest)
      /\ rw_cells bosegs m1 A (ibr_head_1 S))
    (MS (mkR (wz IBR_MEMSET_RA14) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz 7176) (wz A) (wz wb) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz S) s9 s10 s11
             t3 t4 t5 t6)
        F (wz IBR_MEMSET_RA14) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RG SSH SHL.
  intros until m. intros MI HA LOW ING INA A0 A8 ALO SA CELLS GA ZSH ASH.
  unfold IBR_MEMSET_RA14, IBR_IRESET2_RA14, IBR_IRESET2_14 in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RG as (RG1 & RG2).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(S + 56, S + 64); (A, A + 168)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(S + 56, S + 64); (A, A + 168)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Sf, kf; split; [exact ING| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  unfold ibr_strm1, zs_pub in CELLS. cbn [app] in CELLS.
  unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  unfold ibr_head_z14, RtIinitJ14B_cells.ib_cellsA14 in GA.
  zhide.
  (* mv a0,s8; s2 := S + 56; its shadow *)
  zstep. zstep. ck3. sl.
  (* strm->state = state (UBSan: state aligned) *)
  zstep. zs. zstep; try ubrF.
  (* A's shadow; a1 := wb; state->strm = strm *)
  ck3. sl. zstep. zs.
  (* A + 8's shadow; mode = HEAD *)
  zstep. ck3. sl. zstep. zstep. zs.
  (* jal inflateReset2 *)
  zstep.
  apply evt_done. exn_23. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [unfold ibr_strm2, zs_pub, IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry; cbn [app]; exact CELLS
         | unfold ibr_head_1, RtIinitJ14B_cells.ib_cellsA14; first [exact GA | close_cells GA]].
Qed.

(** B14 1.4: from inflateReset2's return with Z_OK (       ) to inflateInit2_'s return.  This is IB_InitT's [ii_w3]
    re-pointed (1.3.1:        ) and moved here, as ASan 1.4 moved IA_InitT's into IA_InitR ([ii_w3R]), so the round
    trip does not Require the gzio tier (IB_InitT, IB_Rep): beqz a0 taken (       ); li s4,0; mv a0,s4; the 10
    restores; add sp,80; ret *)
Lemma ii_w3RF : forall (x1 t0 t1 t2 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 x28 x29 x30 x31 : word)
    (c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  mem_inv bosegs m -> stk bosegs m lo (sp + -80) -> rw_cells bosegs m (sp + -80) (ib_saved c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  evt bosegs (fun ms => ib_ret_fc cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 s9 s10 s11 (wz 0) fc m ms /\ stk bosegs m lo sp)
    (MS (mkR x1 (wz (sp + -80)) gp tp t0 t1 t2 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11
             x28 x29 x30 x31) F (ret_pc (wz IBR_IRESET2_RA14)) fc None m (seg_rom bosegs)).
Proof using LO LOS SPH RS.
  intros until m. intros MI ST FR. unfold IBR_IRESET2_RA14. rewrite (ret_pc_even 0xa093c) by lia.
  unfold ib_saved in FR.
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU80 : bv_unsigned (wz (sp + -80)) = sp + -80) by (apply unsigned_lit; lia).
  zhide.
  (* Z_OK: the branch to [ret = Z_OK] *)
  zstep; try brT.
  zstep. zstep.
  (* the frame popped *)
  do 10 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. split; [unfold ib_ret_fc; exn_15; reflexivity| exact ST].
Qed.
End MidF.
End IINITRF.
