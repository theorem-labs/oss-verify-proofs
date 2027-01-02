(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_qcbrec_S.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 145 of its 165 lines of code are new or changed and 508 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzWB/WA_DInit2b.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_dresetA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzWB Require Import WA_DInit2.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Section DI2Z.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.

Section W.
Variables (S lo sp : Z) (lv st V : Z) (gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (p3 : list byte) (adl resv : word).
Hypothesis LO : lo + 176 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ZA_SEGTOP <= S /\ S + 112 <= lo.
Hypothesis SEP9 : S + 112 <= shad S \/ shad S + 14 <= S.
Hypothesis HLV : 0 <= lv <= 9.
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

Lemma di_w4z : forall Σ (Aw Ap : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (me : mem) (j1 j4 : list byte) (ra : word) (pGZ pH : word),
  mem_inv bsegs me -> (forall m', munch [(lo, sp); (As, As + 212)] me m' -> wmono bsegs me m' -> ART RT Σ m') -> In (As, 5968) (rt_live RT Σ) -> 0 <= Ap < 2^64 ->
  rw_cells bsegs me (sp + -176) ([CB 8 j1; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 132)); C8 (wz st); C8 (wz lv); C8 (wz 8); C8 (wz S)]
                                 ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz lv) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh bsegs me S 14 -> rw_cells bsegs me S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv) ->
  rw_cells bsegs me As (diA2z g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) (jw jks 112) pH) ->
  evt bsegs (fun ms => exists (m2 : mem),
      ms = MS (diR S sp gp (wz DI_RA4) tp x5 x6 x7 (wz 65536) (wz 32768) (wz 2) (wz ZA_ZCALLOC) x14 x15 x16 x17 (wz As) (wz (As + 96))
                   (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 112)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
              F (wz e_malloc) fc None m2 (seg_rom bsegs)
      /\ munch [(lo, sp); (As, As + 212)] me m2 /\ wmono bsegs me m2 /\ mem_inv bsegs m2
      /\ rw_cells bsegs m2 (sp + -176) ([C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 132)); C8 (wz st); C8 (wz lv); C8 (wz 8); C8 (wz S)]
                                       ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz lv) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      /\ zsh bsegs m2 S 14 /\ rw_cells bsegs m2 As (diA2z g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) (wz Ap) pH))
    (MS (diR S sp gp (wz DI_RA3) tp x5 x6 x7 (wz Ap) x11 x12 x13 x14 x15 x16 x17 (wz As) (wz (As + 96))
             (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 80)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
        F (wz DI_RA3) fc None me (seg_rom bsegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HST HV RAs SEPs SEPzs.
  intros until pH. intros MI AM INs RAp FR ZSH ZS GA. unfold diR, DI_RA3, DI_RA4, e_malloc in *. cbn [skipn diA_frame app] in FR |- *. subst g. prep.
  pose proof (munch_refl [(lo, sp); (As, As + 212)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS. unfold diA2z in GA.
  zhide.
  zstep. ck3. sl. zs.
  zstep. sl. zstep. sl. zs.
  zstep. zstep. zstep. sl. zs. zstep.
  zstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact FR|]. split; [assumption|]. unfold diA2z. close_cells GA.
Qed.

Lemma di_w5z : forall Σ (Aw Ap Ah : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (me : mem) (j4 : list byte) (ra : word) (pGZ : word),
  mem_inv bsegs me -> (forall m', munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m' -> wmono bsegs me m' -> ART RT Σ m') -> In (As, 5968) (rt_live RT Σ) ->
  0 <= Ah < 2^64 ->
  rw_cells bsegs me (sp + -176) ([C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 132)); C8 (wz st); C8 (wz lv); C8 (wz 8); C8 (wz S)]
                                 ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz lv) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh bsegs me S 14 -> rw_cells bsegs me S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv) ->
  rw_cells bsegs me As (diA2z g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) (wz Ap) (jw jks 120)) ->
  rw_cells bsegs me (As + 5881) (diD0 g jks (jw jks 5888)) ->
  evt bsegs (fun ms => exists (m2 : mem),
      ms = MS (diR S sp gp (wz DI_RA5) tp x5 x6 x7 (wz 65536) (wz 16384) (wz 4) (wz ZA_ZCALLOC) (wz (Z.shiftr (As + 120) 3 + SHB)) x15 x16 x17 (wz As) (wz (Z.shiftr (As + 5896) 3 + SHB))
                   (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 112)) (wz (As + 5888)) (wz (Z.shiftr (As + 120) 3 + SHB)) (wz (As + 5896)) x28 x29 x30 x31)
              F (wz e_malloc) fc None m2 (seg_rom bsegs)
      /\ munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m2 /\ wmono bsegs me m2 /\ mem_inv bsegs m2
      /\ rw_cells bsegs m2 (sp + -176) ([C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 96)); C8 (wz st); C8 (wz lv); C8 (wz (As + 120)); C8 (wz S)]
                                       ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz lv) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      /\ zsh bsegs m2 S 14 /\ rw_cells bsegs m2 As (diA2z g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) (wz Ap) (wz Ah))
      /\ rw_cells bsegs m2 (As + 5881) (diD5 g jks (jw jks 5888)))
    (MS (diR S sp gp (wz DI_RA4) tp x5 x6 x7 (wz Ah) x11 x12 x13 x14 x15 x16 x17 (wz As) (wz (As + 96))
             (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 112)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) x28 x29 x30 x31)
        F (wz DI_RA4) fc None me (seg_rom bsegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HST HV RAs SEPs SEPzs.
  intros until pGZ. intros MI AM INs RAh FR ZSH ZS GA GD. unfold diR, DI_RA4, DI_RA5, e_malloc in *. cbn [skipn diA_frame app] in FR |- *. subst g. prep.
  pose proof (munch_refl [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS. unfold diA2z in GA. unfold diD0 in GD.
  zhide.
  zstep. zstep. zstep. zstep. sl.
  zs. zstep. zstep. zstep. zs.
  zstep. zstep. zstep. zstep. zstep. sl.
  zs.
  zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zs.
  zstep. sl. zs. zstep. sl.
  zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep.
  apply evt_done. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact FR|]. split; [assumption|]. split; [unfold diA2z; close_cells GA| unfold diD5; close_cells GD].
Qed.

Lemma di_w6z : forall Σ (Aw Ap Ah Ab : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (me : mem) (ra : word) (pGZ : word),
  mem_inv bsegs me -> (forall m', munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m' -> wmono bsegs me m' -> ART RT Σ m') -> In (As, 5968) (rt_live RT Σ) ->
  0 < Aw < 2^64 -> 0 < Ap < 2^64 -> 0 < Ah < 2^64 -> 0 < Ab /\ Ab + 65536 < 2^64 -> stk bsegs me lo (sp + -176) ->
  rw_cells bsegs me (sp + -176) ([C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 96)); C8 (wz st); C8 (wz lv); C8 (wz (As + 120)); C8 (wz S)]
                                 ++ skipn 9 (diA_frame [] [] [] [] [] (wz st) (wz lv) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh bsegs me S 14 -> rw_cells bsegs me S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv) ->
  rw_cells bsegs me As (diA2z g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) (wz Ap) (wz Ah)) ->
  rw_cells bsegs me (As + 5881) (diD5 g jks (jw jks 5888)) ->
  evt bsegs (fun ms => exists (m2 : mem) (x17' : word),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 (wz S) (wz (As + 72)) (wz 8) (wz st) (wz lv) (wz 49149) (wz 65536) x17' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (wz ZA_DRESET) fc None m2 (seg_rom bsegs)
      /\ munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m2 /\ wmono bsegs me m2 /\ mem_inv bsegs m2 /\ stk bsegs m2 lo sp
      /\ zsh bsegs m2 S 14 /\ rw_cells bsegs m2 S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv)
      /\ rw_cells bsegs m2 As (diA6z lv st g jks (wz S) (wz Ab) (jw jks 32) pGZ (wz Aw) (wz Ap) (wz Ah))
      /\ rw_cells bsegs m2 (As + 5881) (diD6 g jks (wz (Ab + 16384))))
    (MS (diR S sp gp (wz DI_RA5) tp x5 x6 x7 (wz Ab) x11 x12 x13 x14 x15 x16 x17 (wz As) (wz (Z.shiftr (As + 5896) 3 + SHB))
             (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 112)) (wz (As + 5888)) (wz (Z.shiftr (As + 120) 3 + SHB)) (wz (As + 5896)) x28 x29 x30 x31)
        F (wz DI_RA5) fc None me (seg_rom bsegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HST HV RAs SEPs SEPzs.
  intros until pGZ. intros MI AM INs RAw RAp RAh RAb STK FR ZSH ZS GA GD. unfold diR, DI_RA5, ZA_DRESET in *. cbn [skipn diA_frame app] in FR |- *. subst g. prep.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS. unfold diA2z in GA. unfold diD5 in GD.
  zhide.
  zstep. zstep. zstep. zstep. sl. zstep. zs.
  zstep. zstep. zstep. zstep. sl.
  zstep. ck3. zstep. sl. zs. zstep. zs.
  zstep. zstep. sl. zstep. zstep. brF.
  zstep. zstep. sl. zstep. zstep. brF.
  zstep. sl. zstep. zstep. zstep. brF. zstep. brF.

  zstep. zstep. gdecide_false.
  ck3. sl. zstep. zs.
  zstep. ck3. sl. zstep. zstep. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. replace (le1 (wz 8)) with [Z_to_bv 8 8] by (vm_compute; reflexivity). mem_after_store.
  do 14 zstep. release_frame FR STK sp. zstep.
  apply evt_done. eexists _, _.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
  split; [assumption|]. split; [unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS|].
  split; [unfold diA6z; close_cells GA| unfold diD6; close_cells GD].
Qed.
End W.
End DI2Z.
