(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR B carry, first pass (mmap-port           ,                     ): W5AC/A/Zr_dresetAR3.v md5
  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* B14 combined 1.4 (                       ): from the b5 copy (md5 of        's w14b5rw text), re-walked over the
   1.4 combined deflateReset (       ) with my ASan 1.4 W5AR edition's forms.  1.4's deflateReset: a 48-byte frame
   saving ra s0 s1 s2 s3 (drR_saved has a scratch word at 0); deflateResetKeep returns to         (bnez on its result,
   not taken); the state in s2 and the result in s3; s0 := s + 5928 (lui; addw 0x728; add) just before the NIL store
   and the CLEAR_HASH memset (return        ).  After it two new stores, slid (5960) := 0 and matches (5928) := 0, then
   1.3.1's lm_init with a0 := s3 before the level check and insert through s0 + 4.  The state's tail is 1.4's
   dsD_cells (five junk groups); the post's state is [LM (set_matches X 0)].  The UBSan checks (the level's bgeu, the
   table pointer's bltu, the head index's overflow / null / alignment checks) are 1.3.1's, unchanged. *)
(** * W5BC.A.Zr_dresetAR3 — deflateReset on the ASan round-trip image (       ) at every geometry: its walk segments
      (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B), step 4)

    gzio's W5A/A/Z_dresetA3.dr_w1 / dr_w2 and Zg_dresetGA.dr_w3g over W5AR/A/ZG_drepG's rep at the state's own sizes:
    - [drR_w1]: entry -> deflateResetKeep's entry (32-byte frame);
    - [drR_w2]: deflateResetKeep's return -> the memset interceptor for CLEAR_HASH: window_size = 2 * w_size, the last
      head entry NIL, memset(head, 0, 2 * hash_size - 2);
    - [drR_w3]: memset's return -> deflateReset's return (the configuration table's row at the state's level, the
      remaining lm_init fields).  NEW. *)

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
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.B.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.A.ZAr_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.A.Zr_dinitAR_w6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.A.Zr_dresetAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dkitG.slia_W5BR_A_ZG_dkitG. (* slia pin (
  applier): winner W5BR/A/ZG_dkitG.v *)
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).
Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.
Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].
Local Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [clear K | exfalso; lia].

(** 1.4: deflateReset's 48-byte frame: a scratch word at 0, then s3 s2 s1 s0 ra *)
Definition drR_saved (j0 : list byte) (s3 s2 s1 s0 ra : word) : list cell := [CB 8 j0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma ro_cells_subR : forall (m : mem) A cs pre mid post, ro_cells asegs m A cs -> cs = pre ++ mid ++ post ->
  ro_cells asegs m (A + Z.of_nat (cells_size pre)) mid.
Proof.
  intros m A cs pre mid post H ->. unfold ro_cells, cells_at in H |- *.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app in H. destruct H as ((W1 & W2) & (B1 & B2)).
  rewrite (cells_bytes_length pre W1) in B2.
  rewrite cells_wf_app in W2. rewrite cells_bytes_app, bytes_at_app in B2. destruct W2 as [W2 _]. destruct B2 as [B2 _].
  split; [exact W2| exact B2].
Qed.

Lemma cfgA_row_tblR : forall (m : mem) l, ro_cells asegs m 0xc0ea0 LIBC_configuration_table -> 0 <= l <= 9 ->
  ro_cells asegs m (0xc0ea0 + l * 16) [C2 (wz (cfg_good l)); C2 (wz (cfg_lazy l)); C2 (wz (cfg_nice l)); C2 (wz (cfg_chain l))].
Proof.
  intros m l T H. unfold cfg_good, cfg_lazy, cfg_nice, cfg_chain.
  assert (C : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; cbn [configuration_table Z.mul Z.add Pos.mul Pos.add].
  - refine (ro_cells_subR m 0xc0ea0 _ (firstn 0 LIBC_configuration_table) _ (skipn 4 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_subR m 0xc0ea0 _ (firstn 5 LIBC_configuration_table) _ (skipn 9 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_subR m 0xc0ea0 _ (firstn 10 LIBC_configuration_table) _ (skipn 14 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_subR m 0xc0ea0 _ (firstn 15 LIBC_configuration_table) _ (skipn 19 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_subR m 0xc0ea0 _ (firstn 20 LIBC_configuration_table) _ (skipn 24 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_subR m 0xc0ea0 _ (firstn 25 LIBC_configuration_table) _ (skipn 29 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_subR m 0xc0ea0 _ (firstn 30 LIBC_configuration_table) _ (skipn 34 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_subR m 0xc0ea0 _ (firstn 35 LIBC_configuration_table) _ (skipn 39 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_subR m 0xc0ea0 _ (firstn 40 LIBC_configuration_table) _ (skipn 44 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_subR m 0xc0ea0 _ (firstn 45 LIBC_configuration_table) _ (skipn 49 LIBC_configuration_table) T _); reflexivity.
Qed.

Section DRR.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.

Section W.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (lo sp : Z).
Variables (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 256 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L (ds_w_size X) (ds_hash_size X) (ds_lit_bufsize X).
Hypothesis BEL : dlay_belowAG L (ds_w_size X) (ds_hash_size X) (ds_lit_bufsize X) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L (ds_w_size X) (ds_hash_size X) (ds_lit_bufsize X)) -> In c (rt_live RT Σ).
Hypothesis HWS : 512 <= ds_w_size X <= 32768.
Hypothesis HHS : 256 <= ds_hash_size X <= 65536.
Hypothesis HHM : ds_hash_size X mod 4 = 0.
Hypothesis HLVX : 0 <= ds_level X <= 9.

Lemma DRR_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma DRR_INh : In (dl_Ah L, 2 * ds_hash_size X) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

Lemma drR_w1 : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0),
  stk asegs me lo sp -> mem_inv asegs me -> client_consts me ->
  evt asegs (fun ms => exists (m1 : mem) (x11 : word) (j0 : list byte),
      ms = MS (mkR (wz 0x88fa4) (wz (sp + -48)) gp tp t0 t1 t2 (wz S) (wz SHB) (wz S) x11 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz ZA_DRESETKEEP_R) fc None m1 (seg_rom asegs)
      /\ munch [(lo, sp)] me m1 /\ wmono asegs me m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -48)
      /\ rw_cells asegs m1 (sp + -48) (drR_saved j0 s3 s2 s1 s0 ra))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DRESET_R) fc None me (seg_rom asegs)).
Proof using ALLOC LO LOS SPH LAY.
  clear HWS HHS HHM BEL LV. intros until fc. intros STK MI CC. unfold ZA_DRESET_R, ZA_DRESETKEEP_R, drR_saved. subst S.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 48%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 6 zstep. zstep. zstep. clear G1. zstep. zstep. zstep.
  apply evt_done. eexists _, _, _.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption| exact FR].
Qed.

Definition drRR (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -48)) gp tp x5 x6 x7 x8 (wz SHB) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31.

Lemma drR_w2 : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (me1 : mem) (h1 h2 h3 h4 h5 : list byte),
  mem_inv asegs me1 ->
  (forall m', munch [(dl_As L, dl_As L + 212); (dl_Ah L + (2 * ds_hash_size X - 2), dl_Ah L + 2 * ds_hash_size X)] me1 m' -> wmono asegs me1 m' -> ART RT Σ m') ->
  stk asegs me1 lo (sp + -48) -> zsh asegs me1 S 14 -> rw_cells asegs me1 (S + 56) [C8 (wz (dl_As L))] ->
  rw_cells asegs me1 (dl_As L) (dsA_cells L X h1 h2 h3 h4 h5) -> dheadG asegs me1 L X ->
  evt asegs (fun ms => exists (m2 : mem) (x13' x14' x15' : word),
      ms = MS (drRR (wz 0x8909c) x5 x6 x7 (wz (dl_As L + 5928)) (wz (dl_Ah L)) (wz 0) (wz (2 * ds_hash_size X - 2)) x13' x14' x15' x16 x17 (wz (dl_As L)) (wz 0) x28 x29 x30 x31)
              F (wz e_asan_memset) fc None m2 (seg_rom asegs)
      /\ munch [(dl_As L, dl_As L + 212); (dl_Ah L + (2 * ds_hash_size X - 2), dl_Ah L + 2 * ds_hash_size X)] me1 m2 /\ wmono asegs me1 m2
      /\ mem_inv asegs m2 /\ stk asegs m2 lo (sp + -48)
      /\ rw_cells asegs m2 (dl_As L) (dsA_cells L (set_window_size X (2 * ds_w_size X)) h1 h2 h3 h4 h5)
      /\ u8arr asegs m2 (dl_Ah L) (firstn (Z.to_nat (2 * ds_hash_size X - 2)) (u16s (av16 (ds_head X) (ds_hash_size X))))
      /\ rw_cells asegs m2 (dl_Ah L + (2 * ds_hash_size X - 2)) [C2 (wz 0)])
    (MS (drRR (wz 0x88fa4) x5 x6 x7 (wz S) (wz 0) x11 x12 x13 x14 x15 x16 x17 s2 s3 x28 x29 x30 x31) F (wz 0x88fa4) fc None me1 (seg_rom asegs)).
Proof using ALLOC AF LO LOS SPH LAY BEL LV HWS HHS HHM.
  intros until h5. intros MI AM STK ZSH SST GA Ghead. unfold drRR, e_asan_memset. subst S.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_sh _ _ _ _ _ LAY) as SEP2. pose proof (lag_Sh _ _ _ _ _ LAY) as SEP3. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4.
  pose proof (lag_zh _ _ _ _ _ LAY) as SEP5. pose proof (lag_zS _ _ _ _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP2, SEP3, SEP4, SEP5, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof DRR_INs as INs. pose proof DRR_INh as INh.
  assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ah L + (2 * ds_hash_size X - 2), dl_Ah L + 2 * ds_hash_size X)] me1) as MU. pose proof (wmono_refl asegs me1) as WM.
  unfold dsA_cells in GA.
  unfold dheadG, u16arr in Ghead. pose proof (av16_zlength (ds_head X) (ds_hash_size X) ltac:(lia)) as LH.
  destruct (u8arr_split3 asegs me1 (dl_Ah L) _ (Z.to_nat (2 * ds_hash_size X - 2)) 2 Ghead ltac:(lia)) as (H1 & H2 & _). clear Ghead.
  replace (dl_Ah L + Z.of_nat (Z.to_nat (2 * ds_hash_size X - 2))) with (dl_Ah L + 2 * ds_hash_size X + -2) in H2 by lia.
  apply boxR in H1.
  zhide.
  (* 1.4: bnez a0 (deflateResetKeep's 0) not taken; then 1.3.1's UBSan alignment checks of strm and s (s now in s2),
     the head index's overflow / null / alignment checks *)
  zstep. brF.
  gF. zstep. al8 (dl_S L). gF.
  zstep. ck3. sl. zstep.
  gF. zstep. al8 (dl_As L). gF.
  zstep. ck3. sl. zstep. ck3. sl. zs.
  zstep. zstep. zs.
  ck3. sl. zstep. zstep. zstep. zstep. zs. sl.
  zs. zstep. zstep. zstep. zstep.
  rewrite ?(idx_srl31R (ds_hash_size X + -1)) by lia.
  replace (dl_Ah L + 2 * (ds_hash_size X + -1)) with (dl_Ah L + 2 * ds_hash_size X + -2) in * by lia.
  gF. zstep. zstep. zstep. gX. gF.
  zstep. match goal with |- context [Z.land ?X 1] => rewrite (land1_mod2 X) by (Z.div_mod_to_equations; lia) end. gF.
  (* 1.4: mv s3,a0; the NIL store's check; s0 := s + 5928 (lui; addw; add) before the store; then the memset call *)
  zstep. ck3. sl. zstep. zstep. zstep. zs.
  zstep. zstep. zstep.
  rewrite ?(idx_srl32R (ds_hash_size X + -1)) by lia. rewrite ?(land_ones32R (ds_hash_size X + -1)) by lia. rewrite ?shl1_twiceR in *.
  apply evt_done. eexists _, _, _, _.
  split; [replace (2 * (ds_hash_size X + -1)) with (2 * ds_hash_size X - 2) by lia; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|].
  split; [unfold dsA_cells; dsred; close_cells GA|].
  split; [| replace (dl_Ah L + (2 * ds_hash_size X - 2)) with (dl_Ah L + 2 * ds_hash_size X + -2) by lia; assumption].
  apply unboxR in H1. apply (u8arr_agree asegs me1 _ _ _ H1). rewrite length_firstn, Nat.min_l by lia.
  apply (agree_iv_of_munch _ me1 _ _ _ MU); [lia| lia| cbn [disjoint_from]; lia].
Qed.

Lemma drR_w3 : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ra : word) F (fc : fcsr0) (me3 : mem) (j0 h1 h2 h3 h4 h5 hd0 hd1 hd2 hd3 hd4 : list byte),
  mem_inv asegs me3 -> (forall m', munch [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] me3 m' -> wmono asegs me3 m' -> ART RT Σ m') ->
  rw_cells asegs me3 (sp + -48) (drR_saved j0 s3 s2 s1 s0 ra) -> stk asegs me3 lo (sp + -48) ->
  rw_cells asegs me3 (dl_As L) (dsA_cells L (set_window_size X (2 * ds_w_size X)) h1 h2 h3 h4 h5) ->
  rw_cells asegs me3 (dl_As L + 5881) (dsD_cells L X hd0 hd1 hd2 hd3 hd4) ->
  ro_cells asegs me3 0xc0ea0 LIBC_configuration_table -> zsh asegs me3 0xc0ea0 20 ->
  evt asegs (fun ms => exists (m4 : mem) (x11' x12' x13' x14' : word),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 (wz 0) x11' x12' x13' x14' x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (ret_pc ra) fc None m4 (seg_rom asegs)
      /\ munch [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] me3 m4 /\ wmono asegs me3 m4 /\ mem_inv asegs m4 /\ stk asegs m4 lo sp
      /\ (exists k1 k2 k3 k4 k5, rw_cells asegs m4 (dl_As L) (dsA_cells L (LM (set_matches X 0)) k1 k2 k3 k4 k5))
      /\ (exists k6, rw_cells asegs m4 (dl_As L + 5881) (dsD_cells L (LM (set_matches X 0)) hd0 hd1 hd2 hd3 k6)))
    (MS (drRR (wz 0x8909c) x5 x6 x7 (wz (dl_As L + 5928)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_As L)) (wz 0) x28 x29 x30 x31) F (wz 0x8909c) fc None me3 (seg_rom asegs)).
Proof using ALLOC AF AXF LO LOS SPH LAY BEL LV HWS HHS HHM HLVX.
  intros until hd4. intros MI AM FR STK GA GD CFG ZT. unfold drRR, drR_saved in *. subst S.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  destruct (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & HAs). cbn [di_top haG] in HAs. unfold ZA_SEGTOP in HAs.
  pose proof DRR_INs as INs.
  assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] me3) as MU. pose proof (wmono_refl asegs me3) as WM.

  assert (SEPzt : dl_As L + 5968 <= shad 790176 \/ shad 790176 + 20 <= dl_As L).
  { pose proof (xf_live_hi RT AXF Σ me3 (dl_As L) 5968 (AM me3 MU WM) INs) as XH. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in XH. unfold shad, SHB. lia. }
  pose proof (cfgA_row_tblR me3 (ds_level X) CFG HLVX) as ROW.
  pose proof (cfg_ranges (ds_level X)) as RTB.
  unfold dsA_cells in GA. unfold dsD_cells in GD. cbn [ds_level ds_w_size ds_hash_size set_window_size] in GA.
  zhide.
  (* 1.4: slid (5960) := 0; matches (5928) := 0 *)
  zstep. ck3. sl. zs.
  ck3. sl. zs.
  (* the level; 1.4: a0 := s3 (0) before its check; then 1.3.1's index checks (bgeu, bltu) *)
  zstep. ck3. zstep. sl. zs.
  zstep. gF.
  zstep. rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16. zstep. zstep. zstep. gF.
  zstep.
  zstep. ck3. sl. zstep. ck3. zstep. sl. rewrite ?zx16_small by lia. zs.
  ck3. sl. zstep. ck3.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (ro_cells_read_at asegs mm (790176 + ds_level X * 16) [C2 (wz (cfg_good (ds_level X))); C2 (wz (cfg_lazy (ds_level X))); C2 (wz (cfg_nice (ds_level X))); C2 (wz (cfg_chain (ds_level X)))]
                  0%nat (C2 (wz (cfg_good (ds_level X)))) 2 (wz (790176 + ds_level X * 16)) ROW eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR0 end.
  zstep. clear HR0. sl. rewrite ?zx16_small by lia. zs.
  zstep. ck3. sl. zstep. ck3. zstep. sl. rewrite ?zx16_small by lia. zs.
  zstep. ck3. sl. zstep. ck3. zstep. sl. rewrite ?zx16_small by lia. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  (* 1.4: insert through s0 + 4 *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. zs. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  do 6 zstep. release_frame FR STK sp. zstep.
  apply evt_done. eexists. do 4 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
  split.
  - do 5 eexists. unfold dsA_cells, LM, clear_hash. dsred. unfold MIN_MATCH.
    close_cells GA.
  - eexists. unfold dsD_cells, LM, clear_hash. dsred. close_cells GD.
Qed.

End W.
End DRR.
