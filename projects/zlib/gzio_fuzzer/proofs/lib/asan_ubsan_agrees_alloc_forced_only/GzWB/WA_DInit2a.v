(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_qcbrec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 129 of its 147 lines of code are new or changed and 642 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzWB/WA_DInit2a.v of this fuzz target, with its module paths changed. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_dresetA Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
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

(** the level deflateInit2_ keeps: Z_DEFAULT_COMPRESSION (-1) is 6 *)
Definition lvz (lv : Z) : Z := if lv =? -1 then 6 else lv.

Lemma lvz_range : forall lv, -1 <= lv <= 9 -> 0 <= lvz lv <= 9.
Proof. intros lv H. unfold lvz. destruct (Z.eqb_spec lv (-1)); lia. Qed.

Section DIZ.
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

Hypothesis HLV : -1 <= lv <= 9.
Hypothesis HST : 0 <= st <= 4.
Hypothesis HV : 0 < V /\ V + 8 <= ZA_SEGTOP /\ V mod 8 = 0.

Definition di_post1z (ra tp t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem) (jstate dt : word) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (x6 x7 : word) (j0 j1 j2 j3 j4 : list byte),
      (* 1.4: s3 := 5968, s5 := shadow(S+80), s6 := wrap 2, s7 := windowBits 15, s8 := shadow(S+64); a5 = strategy, a6 = 0 *)
      ms = MS (mkR (wz DI_RA1) (wz (sp + -176)) gp tp (wz S) x6 x7 (wz (S + 48)) (wz (S + 64)) (wz 5968) (wz 1) (wz 5968) (wz ZA_ZCALLOC) (wz 8) (wz st) (wz 0) (wz 8)
                   s2 (wz 5968) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz 2) (wz 15) (wz (Z.shiftr (S + 64) 3 + SHB)) s9 (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
              F (wz e_malloc) fc None m1 (seg_rom bsegs)
      /\ munch [(lo, sp); (S, S + 112)] me m1 /\ wmono bsegs me m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -176)
      /\ rw_cells bsegs m1 (sp + -176) (diA_frame j0 j1 j2 j3 j4 (wz st) (wz (lvz lv)) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m1 S (zs_rawJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv) /\ zsh bsegs m1 S 14.

Lemma di_w1bz : forall (ra tp x6 x7 t3 t4 t5 t6 : word) F fc (me m0 : mem) (jmsg jstate dt : word) (j0 j1 j2 j3 j4 j5 j6 j7 j8 : list byte),
  munch [(lo, sp); (S, S + 112)] me m0 -> wmono bsegs me m0 -> mem_inv bsegs m0 -> stk bsegs m0 lo (sp + -176) ->
  ro_cells bsegs m0 0xc96e8 got_lib_cells ->
  rw_cells bsegs m0 (sp + -176) ([CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8] ++ skipn 9 (diA_frame j0 j1 j2 j3 j4 (wz 0) (wz 0) (wz 0) (wz 0) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh bsegs m0 S 14 -> rw_cells bsegs m0 S (zs_rawI ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  ro_cells bsegs m0 V [C1 (Z_to_bv 8 49)] ->
  evt bsegs (di_post1z ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz (sp + -176)) gp tp (wz S) x6 x7 s0 s1 (wz (-6)) (wint lv) (wz 8) (wz 31) (wz 8) (wz st) (wz V) (wz 112)
             s2 s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6)
        F (wz 0x9b76c) fc None m0 (seg_rom bsegs)).
Proof using LO LOS SPH RS SEP9 HLV HST HV.
  intros until j8. intros MU WM MI STK GOTL FR ZSH ZS VBY. cbn [skipn diA_frame app] in FR. unfold di_post1z, DI_RA1, e_malloc, diA_frame, got_lib_cells, wint in *.
  pose proof HV as (HV0 & HV1 & HV8). unfold ZA_SEGTOP in HV1.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  assert (EUst : bv_unsigned (wz st) = st) by (apply unsigned_lit; lia).
  pose proof (lvz_range lv HLV) as RLZ.
  assert (EUlv : bv_unsigned (wz (lvz lv)) = lvz lv) by (apply unsigned_lit; lia).
  unfold zs_rawI, zs_pub in ZS. cbn [app] in ZS.
  (* level: Z_DEFAULT_COMPRESSION (-1) becomes 6 (0x9b868); then a1 = lvz lv in both cases *)
  destruct (Z.eq_dec lv (-1)) as [E1|E1];
    [ assert (EL : lvz lv = 6) by (unfold lvz; rewrite E1; reflexivity);
      replace (lv mod 2 ^ 64) with 18446744073709551615 by (rewrite E1; reflexivity)
    | assert (EL : lvz lv = lv) by (unfold lvz; destruct (Z.eqb_spec lv (-1)); lia);
      replace (lv mod 2 ^ 64) with (lvz lv) by (rewrite EL; symmetry; apply Z.mod_small; lia) ].
  all: zhide.
  all: zstep; zstep; brF.
  all: zstep; zstep; zstep; brF.
  all: zstep; zstep; brF.

  all: zstep; al8 S; gF.
  all: zstep; ck3; sl; zs.
  all: zstep; ck3; sl; zstep; zstep; brF.
  all: zstep; sl; zstep; zstep; zstep; zs.
  all: ck3; sl; zs.
  all: zstep; ck3; sl; zstep; zstep; brF; zstep; sl; zstep; zstep; zs.
  (* 0x9b860: li a6,-1; bne a1,a6 *)
  all: zstep.
  1: (zstep; first [if_false | brF]; zstep; replace (wz 6) with (wz (lvz lv)) by (rewrite EL; reflexivity)).
  2: (zstep; first [brT | if_true]).
  (* windowBits 31: not negative; not below 16: gzip, a6 = 0, windowBits = 15, wrap = 2 *)
  all: zstep; if_false.
  all: zstep; zstep; zstep; zstep; if_false.
  all: zstep; zstep; zstep.
  (* strategy, level, method, memLevel, windowBits *)
  all: zstep; zstep; brF.
  all: zstep; zstep; brF.
  all: zstep; zstep; if_false.
  all: zstep; zstep; zstep; if_false.
  all: zstep; zstep; zstep; if_false.
  all: zstep; zstep; zstep; zstep; if_true; zstep; if_false.
  (* memLevel, level, strategy and strm to the frame; the state's zcalloc *)
  all: zstep; sl; zs; zs; zs; zs.
  all: zstep; zstep; zstep; zstep; sl.
  all: zstep; zs; zs; zstep; zstep; zstep; zstep.
  all: zstep; zstep; zstep; zstep.
  all: zstep.
  all: apply evt_done; do 8 eexists.
  all: split; [unfold ZA_ZCALLOC; reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [assumption|].
  all: split; [exact FR|]; split; [unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS| assumption].
Qed.

(** gz_init's call: deflateInit2_'s entry, the prologue and the version's first byte (with its shadow check), to the
    parameter code; the flush [di_w1] entered from compress's deflateInit_ instead *)
Lemma di_w1z : forall (ra tp t0 t1 t2 t3 t4 t5 t6 : word) F fc (me : mem) (jmsg jstate dt : word) (vb : byte),
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me -> ro_cells bsegs me 0xc96e8 got_lib_cells ->
  ro_cells bsegs me (shad V) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) -> ro_cells bsegs me V [C1 (Z_to_bv 8 49)] ->
  zsh bsegs me S 14 -> rw_cells bsegs me S (zs_rawI ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  evt bsegs (di_post1z ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wint lv) (wz 8) (wz 31) (wz 8) (wz st) (wz V) (wz ZS_SIZEOF)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_DEFLATE_INIT2) fc None me (seg_rom bsegs)).
Proof using LO LOS SPH RS SEP9 HLV HST HV.
  intros until vb. intros STK MI CC GOTL VB VBOK VBY ZSH ZS. unfold ZA_DEFLATE_INIT2, ZS_SIZEOF in *.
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
  (* 0x9b74c: the frame and the 13 saved registers; t0 := strm; a0 := -6; the version pointer is not NULL *)
  zstep. do 13 zstep.
  zstep. zstep. zstep. brF.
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
    eapply di_w1bz; try eassumption; first [unfold got_lib_cells; exact GOTL| unfold zs_rawI, zs_pub; cbn [app]; exact ZS].
  - ifT. zstep. rewrite (Zland7_mod8 V) by (unfold zal in HV8; exact HV8). zstep. ifT_s.
    eapply di_w1bz; try eassumption; first [unfold got_lib_cells; exact GOTL| unfold zs_rawI, zs_pub; cbn [app]; exact ZS].
Qed.

End W.
End DIZ.
