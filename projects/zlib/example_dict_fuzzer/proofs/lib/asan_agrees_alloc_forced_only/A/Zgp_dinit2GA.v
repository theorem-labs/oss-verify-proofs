(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep Zp_dinit_kit Z_dinit_model Zgp_dinit_model2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZA_kit Zp_dimgA ZGp_dkit ZAp_env Zp_trees_iface Z_adler32 ZGp_dinit_kit Zp_dresetA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zgp_dinit_iface2A.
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
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Definition ZA_DEFLATE_INIT2 : Z := 0x858a4.

Definition DI_RA1 : Z := 0x85a64.
Definition DI_RA1M : Z := 0x85a94.
Definition DI_RA2 : Z := 0x85c00.
Definition DI_RA3 : Z := 0x85c48.
Definition DI_RA4 : Z := 0x85c90.
Definition DI_RA5 : Z := 0x85d1c.

Definition zs_rawI (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 dt; CB 4 p3; C8 adl; C8 resv].

Definition zs_rawJ (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 dt; CB 4 p3; C8 adl; C8 resv].

Definition got_lib_cells : list cell := [C8 (wz 0xbc580)].

Definition diA_frame (j0 j1 j2 j3 j4 : list byte) (v40 v48 v56 v64 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; C8 v40; C8 v48; C8 v56; C8 v64;
   C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition diA0 (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz (swrap32 (init_u32 g 8 0))); CB 4 (jp jks 12 4); C8 pPB; C8 (wz (init_u64 g 24 0)); C8 pPO; C8 (wz (init_u64 g 40 0)); C4 (wz (swrap32 (init_u32 g 48 0))); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0)); C1 (Z_to_bv 8 (init_u8 g 72 0)); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz (init_u32 g 80 0)); C4 (wz (init_u32 g 84 0)); C4 (wz (init_u32 g 88 0)); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP; C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz (init_u32 g 132 0)); C4 (wz (init_u32 g 136 0)); C4 (wz (init_u32 g 140 0)); C4 (wz (init_u32 g 144 0)); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0)); C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0)); C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0)); C4 (wz (swrap32 (init_u32 g 196 0))); C4 (wz (swrap32 (init_u32 g 200 0))); C4 (wz (init_u32 g 204 0)); C4 (wz (swrap32 (init_u32 g 208 0)))].
Definition diA2 (ws wb hs ml : Z) (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz 42); CB 4 (jp jks 12 4); C8 pPB; C8 (wz (init_u64 g 24 0)); C8 pPO; C8 (wz (init_u64 g 40 0)); C4 (wz 1); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0)); C1 (Z_to_bv 8 (init_u8 g 72 0)); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz ws); C4 (wz wb); C4 (wz (ws - 1)); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP; C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz hs); C4 (wz (ml + 7)); C4 (wz (hs - 1)); C4 (wz ((ml + 7 + 3 - 1) / 3)); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0)); C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0)); C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0)); C4 (wz (swrap32 (init_u32 g 196 0))); C4 (wz (swrap32 (init_u32 g 200 0))); C4 (wz (init_u32 g 204 0)); C4 (wz (swrap32 (init_u32 g 208 0)))].
Definition diD0 (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz (init_u32 g 5896 0)); C4 (wz (init_u32 g 5900 0)); C4 (wz (init_u32 g 5904 0)); CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0)); C4 (wz (init_u32 g 5928 0)); C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2); C4 (wz (swrap32 (init_u32 g 5940 0))); CB 4 (jp jks 5944 4); C4 (wz 0); C8 (wz (init_u64 g 5944 0)); CB 4 (jp jks 5960 4); C4 (wz 0)].
Definition diD5 (lb : Z) (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz lb); C4 (wz (init_u32 g 5900 0)); C4 (wz (init_u32 g 5904 0)); CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0)); C4 (wz (init_u32 g 5928 0)); C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2); C4 (wz (swrap32 (init_u32 g 5940 0))); CB 4 (jp jks 5944 4); C4 (wz 0); C8 (wz 0); CB 4 (jp jks 5960 4); C4 (wz 0)].
Definition diA6 (lv st ws wb hs ml lb : Z) (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz 42); CB 4 (jp jks 12 4); C8 pPB; C8 (wz (lb * 4)); C8 pPO; C8 (wz (init_u64 g 40 0)); C4 (wz 1); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0)); C1 (Z_to_bv 8 8); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz ws); C4 (wz wb); C4 (wz (ws - 1)); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP; C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz hs); C4 (wz (ml + 7)); C4 (wz (hs - 1)); C4 (wz ((ml + 7 + 3 - 1) / 3)); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0)); C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0)); C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0)); C4 (wz lv); C4 (wz st); C4 (wz (init_u32 g 204 0)); C4 (wz (swrap32 (init_u32 g 208 0)))].
Definition diD6 (lb : Z) (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz lb); C4 (wz (init_u32 g 5900 0)); C4 (wz (3 * (lb - 1))); CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0)); C4 (wz (init_u32 g 5928 0)); C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2); C4 (wz (swrap32 (init_u32 g 5940 0))); CB 4 (jp jks 5944 4); C4 (wz 0); C8 (wz 0); CB 4 (jp jks 5960 4); C4 (wz 0)].

Lemma Zland7_mod8 : forall a, a mod 8 = 0 -> Z.land a 7 = 0.
Proof.
  intros a H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H.
Qed.

Ltac kill_br K := exfalso; zify_cond K; rewrite ?unsigned_lit, ?signed_wz, ?bv_swrap32_id in K by lia;
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite ?Z.land_ones in K by lia; change (Z.ones 64) with 18446744073709551615 in K); lia.
Ltac br_taken := first [ if_true | let K := fresh "K" in if_cases K; [ clear K | kill_br K ] ].
Ltac br_fall := first [ if_false | let K := fresh "K" in if_cases K; [ kill_br K | clear K ] ].

Lemma wba_cases : forall w, 8 <= w <= 15 -> w = 8 \/ w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15.
Proof.
  intros w H. lia.
Qed.

Lemma ml_cases : forall ml, 1 <= ml <= 9 -> ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9.
Proof.
  intros ml H. lia.
Qed.
Ltac enum_ml HML := let H := fresh "EM" in
  destruct (ml_cases _ HML) as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]; rewrite ?H; try apply Z_to_bv_eqm; vm_compute; first [reflexivity | (split; [discriminate | reflexivity])].
Ltac enum_wba HW := let H := fresh "EW" in
  destruct (wba_cases _ HW) as [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; rewrite ?H; try apply Z_to_bv_eqm; vm_compute; first [reflexivity | (split; [discriminate | reflexivity]) | lia].

Section DI.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.

Section W.
Variables (S lo sp : Z) (lva wba ml st V : Z) (gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (p3 : list byte) (adl resv : word).
Hypothesis LO : lo + 176 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ZA_SEGTOP <= S /\ S + 112 <= lo.
Hypothesis SEP9 : S + 112 <= shad S \/ shad S + 14 <= S.

Hypothesis HLVA : lva = -1 \/ 0 <= lva <= 9.
Hypothesis HWBA : 8 <= wba <= 15.
Hypothesis HML : 1 <= ml <= 9.
Hypothesis HST : 0 <= st <= 4.
Hypothesis HV : 0 < V /\ V + 8 <= ZA_SEGTOP /\ V mod 8 = 0.

Definition di_post1 (ra tp t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem) (jstate dt : word) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (x6 x7 : word) (j0 j1 j2 j3 j4 : list byte),
      ms = MS (mkR (wz DI_RA1) (wz (sp + -176)) gp tp (wz S) x6 x7 (wz (S + 48)) (wz (S + 64)) (wz 5968) (wz 1) (wz 5968) (wz ZA_ZCALLOC) (wz ml) (wz st) (wz 1) (wz 8)
                   s2 (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (S + 80)) (wz 1) (wz wba) s7 (wz (Z.shiftr (S + 80) 3 + SHB)) s9 (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
              F (wz e_malloc) fc None m1 (seg_rom asegs)
      /\ munch [(lo, sp); (S, S + 112)] me m1 /\ wmono asegs me m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -176)
      /\ rw_cells asegs m1 (sp + -176) (diA_frame j0 j1 j2 j3 j4 (wz st) (wz (eff_level lva)) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (zs_rawJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv) /\ zsh asegs m1 S 14.

Lemma di_w1c : forall (ra tp x7 t3 t4 t5 t6 : word) F fc (me m0 : mem) (jstate dt : word) (j0 j1 j2 j3 j4 j5 j6 j7 j8 : list byte),
  munch [(lo, sp); (S, S + 112)] me m0 -> wmono asegs me m0 -> mem_inv asegs m0 -> stk asegs m0 lo (sp + -176) ->
  rw_cells asegs m0 (sp + -176) ([CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8] ++ skipn 9 (diA_frame j0 j1 j2 j3 j4 (wz 0) (wz 0) (wz 0) (wz 0) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh asegs m0 S 14 -> rw_cells asegs m0 S (zs_rawJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv) ->
  evt asegs (di_post1 ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz (sp + -176)) gp tp (wz S) (wz 0) x7 (wz (S + 48)) (wz (S + 64)) (wz (-2)) (wz (eff_level lva)) (wz 8) (wz wba) (wz ml) (wz st) (wz (-1)) (wz ZA_ZCFREE)
             s2 (wz (Z.shiftr (S + 64) 3 + SHB)) s4 s5 s6 s7 s8 s9 (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
        F (wz 0x859bc) fc None m0 (seg_rom asegs)).
Proof using LO LOS SPH RS SEP9 HLVA HWBA HML HST HV.
  intros until j8. intros MU WM MI STK FR ZSH ZS. cbn [skipn diA_frame app] in FR. unfold di_post1, DI_RA1, e_malloc, diA_frame in *.
  assert (HEL : 0 <= eff_level lva <= 9) by (unfold eff_level; destruct (Z.eqb_spec lva (-1)); lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS.
  zhide.
  zstep. br_fall.
  zstep. zstep. zstep. zstep. br_taken.
  zstep. zstep. br_fall. zstep. zstep. br_fall. zstep. zstep. br_fall.
  zstep. zstep. zstep. br_fall.
  zstep. zstep. zstep.
  destruct (wba_cases wba HWBA) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E in *.
  all: br_fall.
  all: zstep; zstep; zstep; zstep; br_fall.
  all: zstep; sl; zs; zs; zs.
  all: zstep; zstep; zstep; zstep; sl.
  all: zstep; zs; zstep; zstep; zstep; zstep; zstep; zstep.
  all: zstep; zstep; zstep; zstep.
  all: apply evt_done; do 8 eexists.
  all: split; [unfold ZA_ZCALLOC; reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [assumption|].
  all: split; [exact FR|]; split; [unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS| assumption].
Qed.

Lemma di_w1b : forall (ra tp x6 x7 t3 t4 t5 t6 : word) F fc (me m0 : mem) (jmsg jstate dt : word) (j0 j1 j2 j3 j4 j5 j6 j7 j8 : list byte),
  munch [(lo, sp); (S, S + 112)] me m0 -> wmono asegs me m0 -> mem_inv asegs m0 -> stk asegs m0 lo (sp + -176) ->
  ro_cells asegs m0 0xbd4c8 got_lib_cells ->
  rw_cells asegs m0 (sp + -176) ([CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8] ++ skipn 9 (diA_frame j0 j1 j2 j3 j4 (wz 0) (wz 0) (wz 0) (wz 0) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh asegs m0 S 14 -> rw_cells asegs m0 S (zs_rawI ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  ro_cells asegs m0 V [C1 (Z_to_bv 8 49)] ->
  evt asegs (di_post1 ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz (sp + -176)) gp tp (wz S) x6 x7 s0 s1 (wz (-6)) (wint lva) (wint 8) (wint wba) (wint ml) (wint st) (wz V) (wz 112)
             s2 s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6)
        F (wz 0x85904) fc None m0 (seg_rom asegs)).
Proof using LO LOS SPH RS SEP9 HLVA HWBA HML HST HV.
  intros until j8. intros MU WM MI STK GOTL FR ZSH ZS VBY. cbn [skipn diA_frame app] in FR. unfold got_lib_cells, wint in *.
  replace (8 mod 2 ^ 64) with 8 by reflexivity.
  replace (wba mod 2 ^ 64) with wba by (symmetry; apply Z.mod_small; lia).
  replace (ml mod 2 ^ 64) with ml by (symmetry; apply Z.mod_small; lia).
  replace (st mod 2 ^ 64) with st by (symmetry; apply Z.mod_small; lia).
  pose proof HV as (HV0 & HV1 & HV8). unfold ZA_SEGTOP in HV1.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  unfold zs_rawI, zs_pub in ZS. cbn [app] in ZS.
  zhide.
  zstep. zstep. brF.
  zstep. zstep. zstep. brF.
  zstep. zstep. brF.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. sl. zstep. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. brF. zstep. sl. zstep. zstep. zs.
  zstep. zstep.
  destruct HLVA as [EL | EL].
  - rewrite EL. br_fall. zstep.
    replace (wz 6) with (wz (eff_level lva)) by (rewrite EL; reflexivity).
    eapply di_w1c; try eassumption; first [cbn [skipn diA_frame app]; exact FR | unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS].
  - replace (lva mod 2 ^ 64) with lva by (symmetry; apply Z.mod_small; lia). br_taken.
    replace (wz lva) with (wz (eff_level lva)) by (unfold eff_level; destruct (Z.eqb_spec lva (-1)); [lia| reflexivity]).
    eapply di_w1c; try eassumption; first [cbn [skipn diA_frame app]; exact FR | unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS].
Qed.

Lemma di_w1 : forall (ra tp t0 t1 t2 t3 t4 t5 t6 : word) F fc (me : mem) (jmsg jstate dt : word) (vb : byte),
  stk asegs me lo sp -> mem_inv asegs me -> client_consts me -> ro_cells asegs me 0xbd4c8 got_lib_cells ->
  ro_cells asegs me (shad V) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) -> ro_cells asegs me V [C1 (Z_to_bv 8 49)] ->
  zsh asegs me S 14 -> rw_cells asegs me S (zs_rawI ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  evt asegs (di_post1 ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wint lva) (wint 8) (wint wba) (wint ml) (wint st) (wz V) (wz ZS_SIZEOF) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_DEFLATE_INIT2) fc None me (seg_rom asegs)).
Proof using LO LOS SPH RS SEP9 HLVA HWBA HML HST HV.
  intros until vb. intros STK MI CC GOTL VB VBOK VBY ZSH ZS. unfold ZA_DEFLATE_INIT2, ZS_SIZEOF in *.
  pose proof HV as (HV0 & HV1 & HV8). unfold ZA_SEGTOP in HV1. pose proof (shad_range V ltac:(lia)) as SRV. unfold SHB, K_HIGH_SHADOW_hi in SRV.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (S, S + 112)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  apply P.Zp_dinit_kit.box in VBOK.
  unfold got_lib_cells in GOTL. unfold zs_rawI, zs_pub in ZS. cbn [app] in ZS.
  carve_frame 176%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 176 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  zstep. zstep.
  do 12 zstep. zstep. zstep. zstep. brF.
  zstep. zstep. clear G1. zstep.

  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (VBR : ov_read_bytes asegs mm (wz (Z.shiftr V 3 + SHB)) 1 = Some [vb])
      by (apply (ro_cells_read_at asegs mm (shad V) [C1 vb] 0%nat (C1 vb) 1); [exact VB| reflexivity| reflexivity| unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia]) end.
  zstep. clear VBR VB. apply P.Zp_dinit_kit.unbox in VBOK. assert (BB : bv_unsigned vb < 128) by lia. rewrite (sxb_small vb) by lia. zstep.
  lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?rest) =>
    change (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: rest) with ([c0; c1; c2; c3; c4; c5; c6; c7; c8] ++ rest) in FR end.
  destruct VBOK as [H0 | H1].
  - rewrite H0. if_false.
    eapply di_w1b; try eassumption; first [unfold got_lib_cells; exact GOTL| unfold zs_rawI, zs_pub; cbn [app]; exact ZS].
  - ifT. zstep. rewrite (Zland7_mod8 V) by (unfold zal in HV8; exact HV8). zstep. ifT_s.
    eapply di_w1b; try eassumption; first [unfold got_lib_cells; exact GOTL| unfold zs_rawI, zs_pub; cbn [app]; exact ZS].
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

Lemma sllw1_wb : forall wb, 9 <= wb <= 15 -> bv_swrap 32 (Z.shiftl 1 (wb mod 32)) = Z.shiftl 1 wb.
Proof. intros wb H. assert (wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15) as E by lia.
  destruct E as [E|[E|[E|[E|[E|[E|E]]]]]]; subst wb; vm_compute; reflexivity. Qed.
Lemma zc2_wb : forall wb, 9 <= wb <= 15 ->
  Z.land (Z.land (2 * Z.land (Z.shiftl 1 wb) 18446744073709551615) 18446744073709551615) 4294967295 = 2 * Z.shiftl 1 wb.
Proof. intros wb H. assert (wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15) as E by lia.
  destruct E as [E|[E|[E|[E|[E|[E|E]]]]]]; subst wb; vm_compute; reflexivity. Qed.
Lemma hshift_ml : forall k, 1 <= k <= 9 ->
  Z.shiftr (Z.land (Z.land (k + 9) 255 * 171) 18446744073709551615) 9 = (k + 7 + 3 - 1) / 3.
Proof. intros k H. assert (k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9) as E by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]; subst k; vm_compute; reflexivity. Qed.
Lemma hmask_ml : forall k, 1 <= k <= 9 -> bv_swrap 32 (Z.shiftl 128 (k mod 32)) + -1 = Z.shiftl 1 (k + 7) - 1.
Proof. intros k H. assert (k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9) as E by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]; subst k; vm_compute; reflexivity. Qed.
Lemma hsize_ml : forall k, 1 <= k <= 9 -> bv_swrap 32 (Z.shiftl 128 (k mod 32)) = Z.shiftl 1 (k + 7).
Proof. intros k H. assert (k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9) as E by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]; subst k; vm_compute; reflexivity. Qed.

Lemma di_w2a : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x23 x25 x28 x29 x30 x31 : word) F fc (me : mem),
  evt asegs (fun ms => ms = MS (diR (wz DI_RA1M) tp x5 x6 x7 (wz (As + 8)) (wz 0) (wz 5960) x13 x14 x15 x16 x17 (wz As)
                                   (wz (Z.shiftr (S + 64) 3 + SHB)) (wz 1) (wz (eff_wbits wba)) (wz (As + 8)) (wz (Z.shiftr (S + 80) 3 + SHB)) x25
                                   x28 x29 x30 x31)
                               F (wz e_asan_memset) fc None me (seg_rom asegs))
    (MS (diR (wz DI_RA1) tp x5 x6 x7 (wz As) x11 x12 x13 x14 x15 x16 x17 s2 (wz (Z.shiftr (S + 64) 3 + SHB))
             (wz 1) (wz wba) x23 (wz (Z.shiftr (S + 80) 3 + SHB)) x25 x28 x29 x30 x31)
        F (wz DI_RA1) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLVA HWBA HML HST HV RAs SEPs SEPzs.
  intros until me. unfold diR, DI_RA1, DI_RA1M, e_asan_memset.
  pose proof RAs as (RA1 & RA2 & RA3 & RA4 & RA5). unfold ZA_SEGTOP in RA4.
  zstep. zstep. zstep. brF.
  zstep. zstep.
  destruct (Z.eqb_spec wba 8) as [E8|N8].
  - rewrite E8. br_fall. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. reflexivity.
  - br_taken.
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold eff_wbits. destruct (Z.eqb_spec wba 8); [lia| reflexivity].
Qed.

Lemma di_w2 : forall Σ (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word) F fc (me : mem) (j0 j1 j2 j3 j4 : list byte) (ra jstate : word),
  mem_inv asegs me -> (forall m', munch [(lo, sp); (S, S + 112); (As, As + 212)] me m' -> wmono asegs me m' -> ART RT Σ m') -> In (As, 5968) (rt_live RT Σ) ->
  rw_cells asegs me (sp + -176) (diA_frame j0 j1 j2 j3 j4 (wz st) (wz (eff_level lva)) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells asegs me S (zs_rawJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv) -> zsh asegs me S 14 ->
  rw_cells asegs me As (diA0 g jks (jw jks 0) (jw jks 16) (jw jks 32) (jw jks 56) (jw jks 96) (jw jks 112) (jw jks 120)) ->
  evt asegs (fun ms => exists (m2 : mem) (x17' : word),
      ms = MS (diR (wz DI_RA2) tp x5 x6 x7 (wz (2 * Z.shiftl 1 (eff_wbits wba))) (wz (Z.shiftl 1 (eff_wbits wba))) (wz 2) (wz ZA_ZCALLOC) (wz 0) (wz (Z.shiftr (As + 8) 3 + SHB)) (wz (As + 132)) x17' (wz As) (wz (Z.shiftr (S + 64) 3 + SHB))
                   (wz 1) (wz (As + 80)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
              F (wz e_malloc) fc None m2 (seg_rom asegs)
      /\ munch [(lo, sp); (S, S + 112); (As, As + 212)] me m2 /\ wmono asegs me m2 /\ mem_inv asegs m2
      /\ rw_cells asegs m2 (sp + -176) ([C8 (wz (As + 132)); CB 8 j1; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); CB 8 j4; C8 (wz st); C8 (wz (eff_level lva)); C8 (wz ml); C8 (wz S)]
                                       ++ skipn 9 (diA_frame j0 j1 j2 j3 j4 (wz st) (wz (eff_level lva)) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      /\ rw_cells asegs m2 S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv) /\ zsh asegs m2 S 14
      /\ rw_cells asegs m2 As (diA2 (Z.shiftl 1 (eff_wbits wba)) (eff_wbits wba) (Z.shiftl 1 (ml + 7)) ml g jks (wz S) (jw jks 16) (jw jks 32) (jw jks 56) (jw jks 96) (jw jks 112) (jw jks 120)))
    (MS (diR (wz DI_RA1M) tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz As) (wz (Z.shiftr (S + 64) 3 + SHB))
             (wz 1) (wz (eff_wbits wba)) (wz (As + 8)) (wz (Z.shiftr (S + 80) 3 + SHB)) x25 x28 x29 x30 x31)
        F (wz DI_RA1M) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLVA HWBA HML HST HV RAs SEPs SEPzs.
  intros until jstate. intros MI AM INs FR ZS ZSH GA. unfold diR, DI_RA1M, DI_RA2, e_malloc, diA_frame in *. subst g.
  assert (HEW : 9 <= eff_wbits wba <= 15) by (unfold eff_wbits; destruct (Z.eqb_spec wba 8); lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  pose proof RAs as (RA1 & RA2 & RA3 & RA4 & RA5). unfold ZA_SEGTOP in RA4. pose proof SEPs as SEP1. pose proof SEPzs as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (S, S + 112); (As, As + 212)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS. unfold diA0 in GA.
  zhide.
  zstep. zstep. ck3. sl.
  zs.
  ck3. zstep. sl. zs.
  zstep. zstep. zstep. zstep. sl. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. zs. zstep. zstep. sl.
  zs. zstep. zstep. zs. ck3. sl.
  zs. zstep. zstep. zs. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. zs. zstep. zstep. sl.
  zstep. zstep. zs. ck3. sl.
  zstep. zstep. zstep. zstep. zstep. zs.
  zstep. sl. zs. zstep. sl.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (sllw1_wb (eff_wbits wba) HEW) in *. rewrite (zc2_wb (eff_wbits wba) HEW) in *.
  apply evt_done. eexists _, _.
  split; [unfold ZA_ZCALLOC; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [cbn [skipn diA_frame app]; exact FR|].
  split; [unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS|]. split; [assumption|].
  rewrite (hshift_ml ml HML), (hmask_ml ml HML), (hsize_ml ml HML) in GA.
  unfold diA2. close_cells GA.
Qed.

Lemma di_w3 : forall Σ (Aw : Z) (ws wb hs : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (me : mem) (j1 j4 : list byte) (ra : word) (pGZ pP pH : word),
  0 < ws < 2^31 ->
  mem_inv asegs me -> (forall m', munch [(lo, sp); (As, As + 212)] me m' -> wmono asegs me m' -> ART RT Σ m') -> In (As, 5968) (rt_live RT Σ) -> 0 <= Aw < 2^64 ->
  rw_cells asegs me (sp + -176) ([C8 (wz (As + 132)); CB 8 j1; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); CB 8 j4; C8 (wz st); C8 (wz (eff_level lva)); C8 (wz ml); C8 (wz S)]
                                 ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz (eff_level lva)) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh asegs me S 14 -> rw_cells asegs me S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv) ->
  rw_cells asegs me As (diA2 ws wb hs ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ (jw jks 96) pP pH) ->
  evt asegs (fun ms => exists (m2 : mem),
      ms = MS (diR (wz DI_RA3) tp x5 x6 x7 (wz (2 * ws)) (wz ws) (wz 2) (wz ZA_ZCALLOC) x14 x15 x16 x17 (wz As) (wz (Z.shiftr (S + 64) 3 + SHB))
                   (wz (As + 96)) (wz (As + 80)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
              F (wz e_malloc) fc None m2 (seg_rom asegs)
      /\ munch [(lo, sp); (As, As + 212)] me m2 /\ wmono asegs me m2 /\ mem_inv asegs m2
      /\ rw_cells asegs m2 (sp + -176) ([C8 (wz (As + 132)); CB 8 j1; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz st); C8 (wz (eff_level lva)); C8 (wz ml); C8 (wz S)]
                                       ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz (eff_level lva)) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      /\ zsh asegs m2 S 14 /\ rw_cells asegs m2 As (diA2 ws wb hs ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) pP pH))
    (MS (diR (wz DI_RA2) tp x5 x6 x7 (wz Aw) x11 x12 x13 x14 x15 x16 x17 (wz As) (wz (Z.shiftr (S + 64) 3 + SHB))
             (wz 1) (wz (As + 80)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
        F (wz DI_RA2) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLVA HWBA HML HST HV RAs SEPs SEPzs.
  intros until pH. intros WS MI AM INs RAw FR ZSH ZS GA. unfold diR, DI_RA2, DI_RA3, e_malloc in *. cbn [skipn diA_frame app] in FR |- *. subst g.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  pose proof RAs as (RA1 & RA2 & RA3 & RA4 & RA5). unfold ZA_SEGTOP in RA4. pose proof SEPs as SEP1. pose proof SEPzs as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (As, As + 212)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS. unfold diA2 in GA.
  zhide.
  zstep. ck3. sl. zs.
  zstep. sl. zstep. sl. zs.
  zstep. zstep. zstep. sl. zs. zstep.
  zstep. zstep. zstep. zstep. zstep.
  replace (Z.land (2 * ws) 4294967295) with (2 * ws) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
  apply evt_done. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact FR|]. split; [assumption|]. unfold diA2. close_cells GA.
Qed.
End AfterState.
End W.
End DI.
