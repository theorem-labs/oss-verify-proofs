
                                                  

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)



From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_dresetA Z_bkit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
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
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Definition ZA_DEFLATE_INIT2 : Z := 0x856cc.

Definition DI_RA1 : Z := 0x858a0.

Definition DI_RA1M : Z := 0x858bc.
Definition DI_RA2 : Z := 0x85a34.
Definition DI_RA3 : Z := 0x85a7c.
Definition DI_RA4 : Z := 0x85ac4.
Definition DI_RA5 : Z := 0x85b50.

Definition zs_rawI (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 dt; CB 4 p3; C8 adl; C8 resv].

Definition zs_rawJ (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 dt; CB 4 p3; C8 adl; C8 resv].


Definition got_lib_cells : list cell := [C8 (wz 0xbda40)].

Definition diA_frame (j0 j1 j2 j3 j4 : list byte) (v40 v48 v56 v64 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; C8 v40; C8 v48; C8 v56; C8 v64;
   C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition diA0 (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz (swrap32 (init_u32 g 8 0))); CB 4 (jp jks 12 4); C8 pPB; C8 (wz (init_u64 g 24 0)); C8 pPO; C8 (wz (init_u64 g 40 0)); C4 (wz (swrap32 (init_u32 g 48 0))); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0)); C1 (Z_to_bv 8 (init_u8 g 72 0)); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz (init_u32 g 80 0)); C4 (wz (init_u32 g 84 0)); C4 (wz (init_u32 g 88 0)); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP; C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz (init_u32 g 132 0)); C4 (wz (init_u32 g 136 0)); C4 (wz (init_u32 g 140 0)); C4 (wz (init_u32 g 144 0)); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0)); C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0)); C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0)); C4 (wz (swrap32 (init_u32 g 196 0))); C4 (wz (swrap32 (init_u32 g 200 0))); C4 (wz (init_u32 g 204 0)); C4 (wz (swrap32 (init_u32 g 208 0)))].
Definition diA2 (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz 42); CB 4 (jp jks 12 4); C8 pPB; C8 (wz (init_u64 g 24 0)); C8 pPO; C8 (wz (init_u64 g 40 0)); C4 (wz 1); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0)); C1 (Z_to_bv 8 (init_u8 g 72 0)); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz 32768); C4 (wz 15); C4 (wz 32767); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP; C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz 32768); C4 (wz 15); C4 (wz 32767); C4 (wz 5); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0)); C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0)); C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0)); C4 (wz (swrap32 (init_u32 g 196 0))); C4 (wz (swrap32 (init_u32 g 200 0))); C4 (wz (init_u32 g 204 0)); C4 (wz (swrap32 (init_u32 g 208 0)))].

Definition diD0 (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz (init_u32 g 5896 0)); C4 (wz (init_u32 g 5900 0)); C4 (wz (init_u32 g 5904 0)); CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0)); C4 (wz (init_u32 g 5928 0)); C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2); C4 (wz (swrap32 (init_u32 g 5940 0))); CB 4 (jp jks 5944 4); C4 (wz 0); C8 (wz (init_u64 g 5944 0)); CB 4 (jp jks 5960 4); C4 (wz 0)].
Definition diD5 (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz 16384); C4 (wz (init_u32 g 5900 0)); C4 (wz (init_u32 g 5904 0)); CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0)); C4 (wz (init_u32 g 5928 0)); C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2); C4 (wz (swrap32 (init_u32 g 5940 0))); CB 4 (jp jks 5944 4); C4 (wz 0); C8 (wz 0); CB 4 (jp jks 5960 4); C4 (wz 0)].
Definition diA6 (lv : Z) (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz 42); CB 4 (jp jks 12 4); C8 pPB; C8 (wz 65536); C8 pPO; C8 (wz (init_u64 g 40 0)); C4 (wz 1); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0)); C1 (Z_to_bv 8 8); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz 32768); C4 (wz 15); C4 (wz 32767); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP; C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz 32768); C4 (wz 15); C4 (wz 32767); C4 (wz 5); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0)); C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0)); C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0)); C4 (wz lv); C4 (wz 0); C4 (wz (init_u32 g 204 0)); C4 (wz (swrap32 (init_u32 g 208 0)))].
Definition diD6 (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz 16384); C4 (wz (init_u32 g 5900 0)); C4 (wz 49149); CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0)); C4 (wz (init_u32 g 5928 0)); C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2); C4 (wz (swrap32 (init_u32 g 5940 0))); CB 4 (jp jks 5944 4); C4 (wz 0); C8 (wz 0); CB 4 (jp jks 5960 4); C4 (wz 0)].

Lemma Zland7_mod8 : forall a, a mod 8 = 0 -> Z.land a 7 = 0.
Proof. intros a H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.

Section DI.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.

Section W.
Variables (S lo sp : Z) (lv V : Z) (gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (p3 : list byte) (adl resv : word).
Hypothesis LO : lo + 176 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ZA_SEGTOP <= S /\ S + 112 <= lo.
Hypothesis SEP9 : S + 112 <= shad S \/ shad S + 14 <= S.

Hypothesis HLV : 0 <= lv <= 9.
Hypothesis HV : 0 < V /\ V + 8 <= ZA_SEGTOP /\ V mod 8 = 0.

Definition di_post1 (ra tp t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem) (jstate dt : word) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (x6 x7 : word) (j0 j1 j2 j3 j4 : list byte),
      
      ms = MS (mkR (wz DI_RA1) (wz (sp + -176)) gp tp (wz S) x6 x7 (wz (S + 48)) (wz (S + 64)) (wz 5968) (wz 1) (wz 5968) (wz ZA_ZCALLOC) (wz 8) (wz 0) (wz 1) (wz 8)
                   s2 (wz 5968) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz 1) (wz 15) (wz (Z.shiftr (S + 64) 3 + SHB)) s9 (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
              F (wz e_malloc) fc None m1 (seg_rom bsegs)
      /\ munch [(lo, sp); (S, S + 112)] me m1 /\ wmono bsegs me m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -176)
      /\ rw_cells bsegs m1 (sp + -176) (diA_frame j0 j1 j2 j3 j4 (wz 0) (wz lv) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m1 S (zs_rawJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv) /\ zsh bsegs m1 S 14.

Lemma di_w1b : forall (ra tp x6 x7 t3 t4 t5 t6 : word) F fc (me m0 : mem) (jmsg jstate dt : word) (j0 j1 j2 j3 j4 j5 j6 j7 j8 : list byte),
  munch [(lo, sp); (S, S + 112)] me m0 -> wmono bsegs me m0 -> mem_inv bsegs m0 -> stk bsegs m0 lo (sp + -176) ->
  ro_cells bsegs m0 0xbe988 got_lib_cells ->
  rw_cells bsegs m0 (sp + -176) ([CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8] ++ skipn 9 (diA_frame j0 j1 j2 j3 j4 (wz 0) (wz 0) (wz 0) (wz 0) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh bsegs m0 S 14 -> rw_cells bsegs m0 S (zs_rawI ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  ro_cells bsegs m0 V [C1 (Z_to_bv 8 49)] ->
  evt bsegs (di_post1 ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz (sp + -176)) gp tp (wz S) x6 x7 s0 s1 (wz (-6)) (wint lv) (wz 8) (wz 15) (wz 8) (wz 0) (wz V) (wz 112)
             s2 s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6)
        F (wz 0x8572c) fc None m0 (seg_rom bsegs)).
Proof using LO LOS SPH RS SEP9 HLV HV.
  intros until j8. intros MU WM MI STK GOTL FR ZSH ZS VBY. cbn [skipn diA_frame app] in FR. unfold di_post1, DI_RA1, e_malloc, diA_frame, got_lib_cells, wint in *.
  replace (lv mod 2 ^ 64) with lv by (symmetry; apply Z.mod_small; lia).
  assert (EUlv : bv_unsigned (wz lv) = lv) by (apply unsigned_lit; lia).
  pose proof HV as (HV0 & HV1 & HV8). unfold ZA_SEGTOP in HV1.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  unfold zs_rawI, zs_pub in ZS. cbn [app] in ZS.
  zhide.
  zstep. zstep. brF.
  zstep. zstep. zstep. brF.
  zstep. zstep. brF.

  zstep. al8 S. gF.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. sl. zstep. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. brF. zstep. sl. zstep. zstep. zs.
  zstep. zstep. if_true. zstep. if_false.
  zstep. zstep. zstep. zstep. if_true.
  zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. if_true. zstep. if_false.
  zstep. sl. zs. zs. zs. zs.
  zstep. zstep. zstep. zstep. sl.
  zstep. zs. zs. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep.
  
  zstep.
  apply evt_done. do 8 eexists.
  split; [unfold ZA_ZCALLOC; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|].
  split; [exact FR|]. split; [unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS| assumption].
Qed.

Lemma di_w1 : forall (ra tp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (me : mem) (jmsg jstate dt : word) (vb : byte),
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me -> ro_cells bsegs me 0xbe988 got_lib_cells ->
  ro_cells bsegs me (shad V) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) -> ro_cells bsegs me V [C1 (Z_to_bv 8 49)] ->
  zsh bsegs me S 14 -> rw_cells bsegs me S (zs_rawI ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  evt bsegs (di_post1 ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wint lv) (wz V) (wz ZS_SIZEOF) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz e_deflateInit_) fc None me (seg_rom bsegs)).
Proof using LO LOS SPH RS SEP9 HLV HV.
  intros until vb. intros STK MI CC GOTL VB VBOK VBY ZSH ZS. unfold e_deflateInit_, ZS_SIZEOF in *.
  pose proof HV as (HV0 & HV1 & HV8). unfold ZA_SEGTOP in HV1. pose proof (shad_range V ltac:(lia)) as SRV. unfold SHB, K_HIGH_SHADOW_hi in SRV.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (S, S + 112)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  apply P.Z_dinit_kit.box in VBOK.
  unfold got_lib_cells in GOTL. unfold zs_rawI, zs_pub in ZS. cbn [app] in ZS.
  carve_frame 176%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 176 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 7 zstep. zstep. zstep.
  do 12 zstep. zstep. zstep. zstep. brF.
  zstep. zstep. clear G1. zstep.

  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (VBR : ov_read_bytes bsegs mm (wz (Z.shiftr V 3 + SHB)) 1 = Some [vb])
      by (apply (ro_cells_read_at bsegs mm (shad V) [C1 vb] 0%nat (C1 vb) 1); [exact VB| reflexivity| reflexivity| unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia]) end.
  zstep. clear VBR VB. apply P.Z_dinit_kit.unbox in VBOK. assert (BB : bv_unsigned vb < 128) by lia. rewrite (sxb_small vb) by lia. zstep.
  lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?rest) =>
    change (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: rest) with ([c0; c1; c2; c3; c4; c5; c6; c7; c8] ++ rest) in FR end.
  destruct VBOK as [H0 | H1].
  - rewrite H0. if_false.
    eapply di_w1b; try eassumption; first [unfold got_lib_cells; exact GOTL| unfold zs_rawI, zs_pub; cbn [app]; exact ZS].
  - ifT. zstep. rewrite (Zland7_mod8 V) by (unfold zal in HV8; exact HV8). zstep. ifT_s.
    eapply di_w1b; try eassumption; first [unfold got_lib_cells; exact GOTL| unfold zs_rawI, zs_pub; cbn [app]; exact ZS].
Qed.

Lemma di_w1b_dflt : lv = 6 -> forall (ra tp x6 x7 t3 t4 t5 t6 : word) F fc (me m0 : mem) (jmsg jstate dt : word) (j0 j1 j2 j3 j4 j5 j6 j7 j8 : list byte),
  munch [(lo, sp); (S, S + 112)] me m0 -> wmono bsegs me m0 -> mem_inv bsegs m0 -> stk bsegs m0 lo (sp + -176) ->
  ro_cells bsegs m0 0xbe988 got_lib_cells ->
  rw_cells bsegs m0 (sp + -176) ([CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8] ++ skipn 9 (diA_frame j0 j1 j2 j3 j4 (wz 0) (wz 0) (wz 0) (wz 0) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh bsegs m0 S 14 -> rw_cells bsegs m0 S (zs_rawI ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  ro_cells bsegs m0 V [C1 (Z_to_bv 8 49)] ->
  evt bsegs (di_post1 ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz (sp + -176)) gp tp (wz S) x6 x7 s0 s1 (wz (-6)) (wint (-1)) (wz 8) (wz 15) (wz 8) (wz 0) (wz V) (wz 112)
             s2 s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6)
        F (wz 0x8572c) fc None m0 (seg_rom bsegs)).
Proof using LO LOS SPH RS SEP9 HLV HV.
  intros ELV. intros until j8. intros MU WM MI STK GOTL FR ZSH ZS VBY. cbn [skipn diA_frame app] in FR. unfold di_post1, DI_RA1, e_malloc, diA_frame, got_lib_cells, wint in *.
  rewrite ELV.
  assert (EUlv : bv_unsigned (wz 6) = 6) by (apply unsigned_lit; lia).
  pose proof HV as (HV0 & HV1 & HV8). unfold ZA_SEGTOP in HV1.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  unfold zs_rawI, zs_pub in ZS. cbn [app] in ZS.
  zhide.
  zstep. zstep. brF.
  zstep. zstep. zstep. brF.
  zstep. zstep. brF.

  zstep. al8 S. gF.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. sl. zstep. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. brF. zstep. sl. zstep. zstep. zs.
  
  zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. if_true.
  zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. if_true. zstep. if_false.
  zstep. sl. zs. zs. zs. zs.
  zstep. zstep. zstep. zstep. sl.
  zstep. zs. zs. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep.
  
  zstep.
  apply evt_done. do 8 eexists.
  split; [unfold ZA_ZCALLOC; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|].
  split; [exact FR|]. split; [unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS| assumption].
Qed.

Lemma di_w1_dflt : lv = 6 -> forall (ra tp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (me : mem) (jmsg jstate dt : word) (vb : byte),
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me -> ro_cells bsegs me 0xbe988 got_lib_cells ->
  ro_cells bsegs me (shad V) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) -> ro_cells bsegs me V [C1 (Z_to_bv 8 49)] ->
  zsh bsegs me S 14 -> rw_cells bsegs me S (zs_rawI ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  evt bsegs (di_post1 ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wint (-1)) (wz V) (wz ZS_SIZEOF) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz e_deflateInit_) fc None me (seg_rom bsegs)).
Proof using LO LOS SPH RS SEP9 HLV HV.
  intros ELV. intros until vb. intros STK MI CC GOTL VB VBOK VBY ZSH ZS. unfold e_deflateInit_, ZS_SIZEOF in *.
  pose proof HV as (HV0 & HV1 & HV8). unfold ZA_SEGTOP in HV1. pose proof (shad_range V ltac:(lia)) as SRV. unfold SHB, K_HIGH_SHADOW_hi in SRV.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (S, S + 112)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  apply P.Z_dinit_kit.box in VBOK.
  unfold got_lib_cells in GOTL. unfold zs_rawI, zs_pub in ZS. cbn [app] in ZS.
  carve_frame 176%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 176 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 7 zstep. zstep. zstep.
  do 12 zstep. zstep. zstep. zstep. brF.
  zstep. zstep. clear G1. zstep.

  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (VBR : ov_read_bytes bsegs mm (wz (Z.shiftr V 3 + SHB)) 1 = Some [vb])
      by (apply (ro_cells_read_at bsegs mm (shad V) [C1 vb] 0%nat (C1 vb) 1); [exact VB| reflexivity| reflexivity| unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia]) end.
  zstep. clear VBR VB. apply P.Z_dinit_kit.unbox in VBOK. assert (BB : bv_unsigned vb < 128) by lia. rewrite (sxb_small vb) by lia. zstep.
  lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?rest) =>
    change (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: rest) with ([c0; c1; c2; c3; c4; c5; c6; c7; c8] ++ rest) in FR end.
  destruct VBOK as [H0 | H1].
  - rewrite H0. if_false.
    eapply (di_w1b_dflt ELV); try eassumption; first [unfold got_lib_cells; exact GOTL| unfold zs_rawI, zs_pub; cbn [app]; exact ZS].
  - ifT. zstep. rewrite (Zland7_mod8 V) by (unfold zal in HV8; exact HV8). zstep. ifT_s.
    eapply (di_w1b_dflt ELV); try eassumption; first [unfold got_lib_cells; exact GOTL| unfold zs_rawI, zs_pub; cbn [app]; exact ZS].
Qed.


Lemma di_w1_any : forall a1, (a1 = wint lv \/ (lv = 6 /\ a1 = wint (-1))) ->
  forall (ra tp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (me : mem) (jmsg jstate dt : word) (vb : byte),
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me -> ro_cells bsegs me 0xbe988 got_lib_cells ->
  ro_cells bsegs me (shad V) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) -> ro_cells bsegs me V [C1 (Z_to_bv 8 49)] ->
  zsh bsegs me S 14 -> rw_cells bsegs me S (zs_rawI ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  evt bsegs (di_post1 ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 (wz V) (wz ZS_SIZEOF) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz e_deflateInit_) fc None me (seg_rom bsegs)).
Proof using LO LOS SPH RS SEP9 HLV HV.
  intros a1 [-> | (ELV & ->)]; [exact di_w1| exact (di_w1_dflt ELV)].
Qed.


Definition diR (x1 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -176)) gp x4 x5 x6 x7 (wz (S + 48)) (wz (S + 64)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (S + 80)) x21 x22 x23 x24 x25
      (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) x28 x29 x30 x31.

Section AfterState.
Variables (As : Z) (jks : list byte) (tp dt : word).
Let g := orc jks.
Hypothesis RAs : 0 < As /\ As mod 16 = 0 /\ As + 5968 <= 2^47 /\ (As + 5968 <= 0x10000 \/ ZA_SEGTOP <= As) /\ As + 5968 <= lo.
Hypothesis SEPs : apart S 112 As 5968.
Hypothesis SEPzs : sh_apart S As 5968.


Lemma di_w2a : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x25 x28 x29 x30 x31 : word) F fc (me : mem),
  evt bsegs (fun ms => ms = MS (diR (wz DI_RA1M) tp x5 x6 x7 (wz As) (wz 0) (wz 5968) x13 x14 x15 x16 x17 (wz As) (wz 5968)
                                   (wz (Z.shiftr (S + 80) 3 + SHB)) (wz 1) (wz 15) (wz (Z.shiftr (S + 64) 3 + SHB)) x25
                                   x28 x29 x30 x31)
                               F (wz e_asan_memset) fc None me (seg_rom bsegs))
    (MS (diR (wz DI_RA1) tp x5 x6 x7 (wz As) x11 x12 x13 x14 x15 x16 x17 x18 (wz 5968)
             (wz (Z.shiftr (S + 80) 3 + SHB)) (wz 1) (wz 15) (wz (Z.shiftr (S + 64) 3 + SHB)) x25 x28 x29 x30 x31)
        F (wz DI_RA1) fc None me (seg_rom bsegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HV RAs SEPs SEPzs.
  intros until me. unfold diR, DI_RA1, DI_RA1M, e_asan_memset.
  pose proof RAs as (RA1 & RA2 & RA3 & RA4 & RA5). unfold ZA_SEGTOP in RA4.
  zstep. zstep. zstep. brF.
  zstep. zstep. zstep. zstep.
  apply evt_done. reflexivity.
Qed.


Lemma di_w2 : forall Σ (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word) F fc (me : mem) (j0 j1 j2 j3 j4 : list byte) (ra jstate : word),
  mem_inv bsegs me -> (forall m', munch [(lo, sp); (S, S + 112); (As, As + 212)] me m' -> wmono bsegs me m' -> ART RT Σ m') -> In (As, 5968) (rt_live RT Σ) ->
  rw_cells bsegs me (sp + -176) (diA_frame j0 j1 j2 j3 j4 (wz 0) (wz lv) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bsegs me S (zs_rawJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv) -> zsh bsegs me S 14 ->
  rw_cells bsegs me As (diA0 g jks (jw jks 0) (jw jks 16) (jw jks 32) (jw jks 56) (jw jks 96) (jw jks 112) (jw jks 120)) ->
  evt bsegs (fun ms => exists (m2 : mem) (x17' : word),
      ms = MS (diR (wz DI_RA2) tp x5 x6 x7 (wz 65536) (wz 32768) (wz 2) (wz ZA_ZCALLOC) (wz 0) (wz (As + 8)) (wz (As + 132)) x17' (wz As) (wz 5968)
                   (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 80)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
              F (wz e_malloc) fc None m2 (seg_rom bsegs)
      /\ munch [(lo, sp); (S, S + 112); (As, As + 212)] me m2 /\ wmono bsegs me m2 /\ mem_inv bsegs m2
      /\ rw_cells bsegs m2 (sp + -176) ([CB 8 j0; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); CB 8 j3; C8 (wz (As + 132)); C8 (wz 0); C8 (wz lv); C8 (wz 8); C8 (wz S)]
                                       ++ skipn 9 (diA_frame j0 j1 j2 j3 j4 (wz 0) (wz lv) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      /\ rw_cells bsegs m2 S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv) /\ zsh bsegs m2 S 14
      /\ rw_cells bsegs m2 As (diA2 g jks (wz S) (jw jks 16) (jw jks 32) (jw jks 56) (jw jks 96) (jw jks 112) (jw jks 120)))
    (MS (diR (wz DI_RA1M) tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz As) (wz 5968)
             (wz (Z.shiftr (S + 80) 3 + SHB)) (wz 1) (wz 15) (wz (Z.shiftr (S + 64) 3 + SHB)) x25 x28 x29 x30 x31)
        F (wz DI_RA1M) fc None me (seg_rom bsegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HV RAs SEPs SEPzs.
  intros until jstate. intros MI AM INs FR ZS ZSH GA. unfold diR, DI_RA1M, DI_RA2, e_malloc, diA_frame in *. subst g.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  pose proof RAs as (RA1 & RA2 & RA3 & RA4 & RA5). unfold ZA_SEGTOP in RA4. pose proof SEPs as SEP1. pose proof SEPzs as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (S, S + 112); (As, As + 212)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS. unfold diA0 in GA.
  zhide.
  
  zstep. zstep. ck3. sl.
  zstep. zs. zstep. al8 As. gF.
  ck3. sl. zstep. zs.
  
  zstep. ck3. sl. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zs.
  
  zstep. ck3. sl.
  zstep. zstep. zstep. zstep. zs. zstep. zstep. sl.
  zs. zstep. zstep. zs. ck3. sl.
  
  zs. zstep. zstep. zs. ck3. sl.
  zstep. zstep. zstep. zstep. zs. zstep. zstep. sl.
  zstep. zstep. zs. ck3. sl.
  zstep. zstep. zstep. zstep. zstep. zs.
  
  zstep. sl. zs. zstep. sl.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists _, _.
  split; [unfold ZA_ZCALLOC; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [cbn [skipn diA_frame app]; exact FR|].
  split; [unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS|]. split; [assumption|].
  unfold diA2. close_cells GA.
Qed.

Lemma di_w3 : forall Σ (Aw : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (me : mem) (j1 j4 : list byte) (ra : word) (pGZ pP pH : word),
  mem_inv bsegs me -> (forall m', munch [(lo, sp); (As, As + 212)] me m' -> wmono bsegs me m' -> ART RT Σ m') -> In (As, 5968) (rt_live RT Σ) -> 0 <= Aw < 2^64 ->
  rw_cells bsegs me (sp + -176) ([CB 8 j1; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); CB 8 j4; C8 (wz (As + 132)); C8 (wz 0); C8 (wz lv); C8 (wz 8); C8 (wz S)]
                                 ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz 0) (wz lv) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh bsegs me S 14 -> rw_cells bsegs me S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv) ->
  rw_cells bsegs me As (diA2 g jks (wz S) (jw jks 16) (jw jks 32) pGZ (jw jks 96) pP pH) ->
  evt bsegs (fun ms => exists (m2 : mem),
      ms = MS (diR (wz DI_RA3) tp x5 x6 x7 (wz 65536) (wz 32768) (wz 2) (wz ZA_ZCALLOC) x14 x15 x16 x17 (wz As) (wz (As + 96))
                   (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 80)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
              F (wz e_malloc) fc None m2 (seg_rom bsegs)
      /\ munch [(lo, sp); (As, As + 212)] me m2 /\ wmono bsegs me m2 /\ mem_inv bsegs m2
      /\ rw_cells bsegs m2 (sp + -176) ([CB 8 j1; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 132)); C8 (wz 0); C8 (wz lv); C8 (wz 8); C8 (wz S)]
                                       ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz 0) (wz lv) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      /\ zsh bsegs m2 S 14 /\ rw_cells bsegs m2 As (diA2 g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) pP pH))
    (MS (diR (wz DI_RA2) tp x5 x6 x7 (wz Aw) x11 x12 x13 x14 x15 x16 x17 (wz As) (wz 5968)
             (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 80)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
        F (wz DI_RA2) fc None me (seg_rom bsegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HV RAs SEPs SEPzs.
  intros until pH. intros MI AM INs RAw FR ZSH ZS GA. unfold diR, DI_RA2, DI_RA3, e_malloc in *. cbn [skipn diA_frame app] in FR |- *. subst g.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  pose proof RAs as (RA1 & RA2 & RA3 & RA4 & RA5). unfold ZA_SEGTOP in RA4. pose proof SEPs as SEP1. pose proof SEPzs as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (As, As + 212)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS. unfold diA2 in GA.
  zhide.
  
  zstep. ck3. sl. zs.
  zstep. sl. zstep. sl. zs.
  zstep. zstep. zstep. sl. zs. zstep.
  zstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact FR|]. split; [assumption|]. unfold diA2. close_cells GA.
Qed.
End AfterState.
End W.
End DI.
