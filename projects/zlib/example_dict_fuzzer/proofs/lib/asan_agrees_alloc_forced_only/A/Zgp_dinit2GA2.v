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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zgp_dinit_iface2A Zgp_dinit2GA.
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

Lemma lbuf_ml : forall k, 1 <= k <= 9 -> bv_swrap 32 (Z.shiftl 64 (k mod 32)) = Z.shiftl 1 (k + 6).
Proof. intros k H. assert (k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9) as E by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]; subst k; vm_compute; reflexivity. Qed.
Lemma zc4_ml : forall k, 1 <= k <= 9 ->
  Z.land (Z.land (4 * Z.land (Z.shiftl 1 (k + 6)) 18446744073709551615) 18446744073709551615) 4294967295 = Z.shiftl 1 (k + 6) * 4.
Proof. intros k H. assert (k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9) as E by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]; subst k; vm_compute; reflexivity. Qed.

Section DI2.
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
Variables (As : Z) (jks : list byte) (tp dt : word).
Let g := orc jks.
Hypothesis RAs : 0 < As /\ As mod 16 = 0 /\ As + 5968 <= 2^47 /\ (As + 5968 <= 0x10000 \/ ZA_SEGTOP <= As) /\ As + 5968 <= lo.
Hypothesis SEPs : apart S 112 As 5968.
Hypothesis SEPzs : sh_apart S As 5968.

Local Ltac prep :=
  pose proof (shad_range S ltac:(lia)) as SR; unfold SHB, K_HIGH_SHADOW_hi in SR; pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5); unfold ZA_SEGTOP in RS4;
  pose proof RAs as (RA1 & RA2 & RA3 & RA4 & RA5); unfold ZA_SEGTOP in RA4; pose proof SEPs as SEP1; pose proof SEPzs as SEP4; unfold apart, sh_apart in SEP1, SEP4;
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).

Lemma di_w4 : forall Σ (Aw Ap : Z) (ws wb hs : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (me : mem) (j1 j4 : list byte) (ra : word) (pGZ pH : word),
  0 < hs < 2^31 ->
  mem_inv asegs me -> (forall m', munch [(lo, sp); (As, As + 212)] me m' -> wmono asegs me m' -> ART RT Σ m') -> In (As, 5968) (rt_live RT Σ) -> 0 <= Ap < 2^64 ->
  rw_cells asegs me (sp + -176) ([C8 (wz (As + 132)); CB 8 j1; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz st); C8 (wz (eff_level lva)); C8 (wz ml); C8 (wz S)]
                                 ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz (eff_level lva)) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh asegs me S 14 -> rw_cells asegs me S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv) ->
  rw_cells asegs me As (diA2 ws wb hs ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) (jw jks 112) pH) ->
  evt asegs (fun ms => exists (m2 : mem),
      ms = MS (diR S sp gp (wz DI_RA4) tp x5 x6 x7 (wz (2 * hs)) (wz hs) (wz 2) (wz ZA_ZCALLOC) x14 x15 x16 x17 (wz As) (wz (Z.shiftr (S + 64) 3 + SHB))
                   (wz (As + 96)) (wz (As + 112)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
              F (wz e_malloc) fc None m2 (seg_rom asegs)
      /\ munch [(lo, sp); (As, As + 212)] me m2 /\ wmono asegs me m2 /\ mem_inv asegs m2
      /\ rw_cells asegs m2 (sp + -176) ([C8 (wz (As + 132)); C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz st); C8 (wz (eff_level lva)); C8 (wz ml); C8 (wz S)]
                                       ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz (eff_level lva)) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      /\ zsh asegs m2 S 14 /\ rw_cells asegs m2 As (diA2 ws wb hs ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) (wz Ap) pH))
    (MS (diR S sp gp (wz DI_RA3) tp x5 x6 x7 (wz Ap) x11 x12 x13 x14 x15 x16 x17 (wz As) (wz (Z.shiftr (S + 64) 3 + SHB))
             (wz (As + 96)) (wz (As + 80)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
        F (wz DI_RA3) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLVA HWBA HML HST HV RAs SEPs SEPzs.
  intros until pH. intros HS MI AM INs RAp FR ZSH ZS GA. unfold diR, DI_RA3, DI_RA4, e_malloc in *. cbn [skipn diA_frame app] in FR |- *. subst g. prep.
  pose proof (munch_refl [(lo, sp); (As, As + 212)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS. unfold diA2 in GA.
  zhide.
  zstep. ck3. sl. zs.
  zstep. sl. zstep. sl. zs.
  zstep. zstep. zstep. sl. zs. zstep.
  zstep. zstep. zstep. zstep. zstep.
  replace (Z.land (2 * hs) 4294967295) with (2 * hs) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
  apply evt_done. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact FR|]. split; [assumption|]. unfold diA2. close_cells GA.
Qed.

Lemma di_w5 : forall Σ (Aw Ap Ah : Z) (ws wb hs lb : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (me : mem) (j4 : list byte) (ra : word) (pGZ : word),
  lb = Z.shiftl 1 (ml + 6) ->
  mem_inv asegs me -> (forall m', munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m' -> wmono asegs me m' -> ART RT Σ m') -> In (As, 5968) (rt_live RT Σ) ->
  0 <= Ah < 2^64 ->
  rw_cells asegs me (sp + -176) ([C8 (wz (As + 132)); C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz st); C8 (wz (eff_level lva)); C8 (wz ml); C8 (wz S)]
                                 ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz (eff_level lva)) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh asegs me S 14 -> rw_cells asegs me S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv) ->
  rw_cells asegs me As (diA2 ws wb hs ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) (wz Ap) (jw jks 120)) ->
  rw_cells asegs me (As + 5881) (diD0 g jks (jw jks 5888)) ->
  evt asegs (fun ms => exists (m2 : mem),
      ms = MS (diR S sp gp (wz DI_RA5) tp x5 x6 x7 (wz (lb * 4)) (wz lb) (wz 4) (wz ZA_ZCALLOC) (wz (As + 120)) (wz (Z.shiftr (As + 120) 3 + SHB)) x16 x17 (wz As) (wz (Z.shiftr (As + 120) 3 + SHB))
                   (wz (As + 96)) (wz (As + 112)) (wz (As + 5888)) (wz (Z.shiftr (As + 5896) 3 + SHB)) (wz (As + 5896)) x28 x29 x30 x31)
              F (wz e_malloc) fc None m2 (seg_rom asegs)
      /\ munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m2 /\ wmono asegs me m2 /\ mem_inv asegs m2
      /\ rw_cells asegs m2 (sp + -176) ([C8 (wz (As + 132)); C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz st); C8 (wz (eff_level lva)); C8 (wz (As + 120)); C8 (wz S)]
                                       ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz (eff_level lva)) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      /\ zsh asegs m2 S 14 /\ rw_cells asegs m2 As (diA2 ws wb hs ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) (wz Ap) (wz Ah))
      /\ rw_cells asegs m2 (As + 5881) (diD5 lb g jks (jw jks 5888)))
    (MS (diR S sp gp (wz DI_RA4) tp x5 x6 x7 (wz Ah) x11 x12 x13 x14 x15 x16 x17 (wz As) (wz (Z.shiftr (S + 64) 3 + SHB))
             (wz (As + 96)) (wz (As + 112)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
        F (wz DI_RA4) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLVA HWBA HML HST HV RAs SEPs SEPzs.
  intros until pGZ. intros HLB MI AM INs RAh FR ZSH ZS GA GD. unfold diR, DI_RA4, DI_RA5, e_malloc in *. cbn [skipn diA_frame app] in FR |- *. subst g. prep.
  pose proof (munch_refl [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS. unfold diA2 in GA. unfold diD0 in GD.
  zhide.
  zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zs.
  zstep. zstep. zstep. zstep. zstep. sl.
  zstep. zs.
  zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zs.
  zstep. sl. zs. zstep. sl.
  zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep.
  rewrite (lbuf_ml ml HML) in *. rewrite (zc4_ml ml HML) in *. rewrite <- HLB in *.
  apply evt_done. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact FR|]. split; [assumption|]. split; [unfold diA2; close_cells GA| unfold diD5; close_cells GD].
Qed.

Lemma di_w6 : forall Σ (Aw Ap Ah Ab : Z) (ws wb hs lb : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (me : mem) (ra : word) (pGZ : word),
  128 <= lb <= 32768 ->
  mem_inv asegs me -> (forall m', munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m' -> wmono asegs me m' -> ART RT Σ m') -> In (As, 5968) (rt_live RT Σ) ->
  0 < Aw < 2^64 -> 0 < Ap < 2^64 -> 0 < Ah < 2^64 -> 0 < Ab /\ Ab + lb * 4 < 2^64 -> stk asegs me lo (sp + -176) ->
  rw_cells asegs me (sp + -176) ([C8 (wz (As + 132)); C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz st); C8 (wz (eff_level lva)); C8 (wz (As + 120)); C8 (wz S)]
                                 ++ skipn 9 (diA_frame [] [] [] [] [] (wz st) (wz (eff_level lva)) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh asegs me S 14 -> rw_cells asegs me S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv) ->
  rw_cells asegs me As (diA2 ws wb hs ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) (wz Ap) (wz Ah)) ->
  rw_cells asegs me (As + 5881) (diD5 lb g jks (jw jks 5888)) ->
  evt asegs (fun ms => exists (m2 : mem) (x17' : word),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 (wz S) (wz (As + 72)) (wz 8) (wz st) (wz (eff_level lva)) (wz (3 * (lb - 1))) (wz (lb * 4)) x17' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (wz ZA_DRESET) fc None m2 (seg_rom asegs)
      /\ munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m2 /\ wmono asegs me m2 /\ mem_inv asegs m2 /\ stk asegs m2 lo sp
      /\ zsh asegs m2 S 14 /\ rw_cells asegs m2 S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv)
      /\ rw_cells asegs m2 As (diA6 (eff_level lva) st ws wb hs ml lb g jks (wz S) (wz Ab) (jw jks 32) pGZ (wz Aw) (wz Ap) (wz Ah))
      /\ rw_cells asegs m2 (As + 5881) (diD6 lb g jks (wz (Ab + lb))))
    (MS (diR S sp gp (wz DI_RA5) tp x5 x6 x7 (wz Ab) x11 x12 x13 x14 x15 x16 x17 (wz As) (wz (Z.shiftr (As + 120) 3 + SHB))
             (wz (As + 96)) (wz (As + 112)) (wz (As + 5888)) (wz (Z.shiftr (As + 5896) 3 + SHB)) (wz (As + 5896)) x28 x29 x30 x31)
        F (wz DI_RA5) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLVA HWBA HML HST HV RAs SEPs SEPzs.
  intros until pGZ. intros HLB MI AM INs RAw RAp RAh RAb STK FR ZSH ZS GA GD. unfold diR, DI_RA5, ZA_DRESET in *. cbn [skipn diA_frame app] in FR |- *. subst g. prep.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS. unfold diA2 in GA. unfold diD5 in GD.
  zhide.
  zstep. zstep. zstep. zstep. sl. zstep. zs.
  zstep. zstep. zstep. zstep. sl.
  zstep. ck3. sl. zs. zstep. zs.
  zstep. zstep. sl. zstep. zstep. brF.
  zstep. zstep. sl. zstep. zstep. brF.
  zstep. sl. zstep. zstep. zstep. brF. zstep. brF.
  ck3. sl. zstep. zs.
  zstep. ck3. sl. zstep. zstep. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. replace (le1 (wz 8)) with [Z_to_bv 8 8] by (vm_compute; reflexivity). mem_after_store.
  do 14 zstep. release_frame FR STK sp. zstep.
  assert (E1 : Z.shiftl lb 1 + lb + -3 = 3 * (lb - 1)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  assert (E2 : Z.shiftl lb 2 = lb * 4) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  rewrite ?E1, ?E2 in *.
  apply evt_done. eexists _, _.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
  split; [assumption|]. split; [unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS|].
  split; [unfold diA6; close_cells GA| unfold diD6; close_cells GD].
Qed.
End W.
End DI2.
