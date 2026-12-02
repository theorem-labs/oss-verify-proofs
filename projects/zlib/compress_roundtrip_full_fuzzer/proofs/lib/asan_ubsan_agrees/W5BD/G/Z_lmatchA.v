(* W5BD clone (                         ,                       ): W5BR/G/Z_lmatchA.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_lmatchA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_lmatchA.v from live:BOBB/Z_lmatchA.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb f7596f78da4b1600e3361d472087d025 *)
(* [comment removed for export] *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_lmatch_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.LmatchModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (        applier): winner P/Z_dkit.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Notation wz := (Z_to_bv 64).

Definition ZA_LONGEST_MATCH : Z := 0x94690.
Definition LMA_FRAME : Z := 160.
Definition LM_LOOP : Z := 0x948ec.
Definition LM_INNER : Z := 0x949c4.
Definition LM_MIS8 : Z := 0x94c84.
Definition LM_MIS : Z := 0x94c8c.
Definition LM_NEXT : Z := 0x94d34.
Definition LM_EXIT2 : Z := 0x94e08.
Definition LM_EXIT : Z := 0x94e0c.
Definition LM_RET : Z := 0x94e18.
Definition LM_TRAP : Z := 0x94e58.

Definition lm_postA (ra : word) (sp : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0)
    (L : dlay) (wsG hsG lbG : Z) (dF : deflate_state) (res lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bosegs)
    /\ munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] m m'
    /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ stk bosegs m' lo sp
    /\ DSTAGs haI bosegs m' L dF wsG hsG lbG.

Definition lmA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Lemma slti_ge_false : forall k c, 0 <= k < 2 ^ 63 -> c - 9223372036854775808 <= k -> (Z.lxor k 9223372036854775808 <? c) = false.
Proof.
  intros k c Hk Hc. change 9223372036854775808 with (2^63) at 1. rewrite zb_lxor_sign by lia.
  rewrite Z.mod_small by lia. apply Z.ltb_ge. lia.
Qed.
Lemma sgn_add_guard : forall k k' p c, 0 <= k -> 0 <= p -> 0 <= k' < 2 ^ 63 -> c - 9223372036854775808 <= k' ->
  Z.lxor (Z.lxor (Z.b2z (k + p <? p)) (Z.b2z (Z.lxor k' 9223372036854775808 <? c))) 1 = 1.
Proof. intros k k' p c Hk Hp Hk' Hc. rewrite (proj2 (Z.ltb_ge (k + p) p)) by lia. rewrite slti_ge_false by lia. reflexivity. Qed.
Lemma sgn_add_guard' : forall k k' p c, 0 <= k -> 0 <= p -> 0 <= k' < 2 ^ 63 -> c - 9223372036854775808 <= k' ->
  Z.lxor (Z.lxor (Z.b2z (p + k <? p)) (Z.b2z (Z.lxor k' 9223372036854775808 <? c))) 1 = 1.
Proof. intros k k' p c Hk Hp Hk' Hc. rewrite (proj2 (Z.ltb_ge (p + k) p)) by lia. rewrite slti_ge_false by lia. reflexivity. Qed.
(* gzio (patch 541's twin): best_len / prev_length may be 0, so the offset best - 1 may be -1 (a pointer step back) *)
Lemma sgn_add_guard_m1 : forall p k c, -1 <= k < 2 ^ 63 -> c = 9223372036854775808 ->
  Z.lxor (Z.lxor (Z.b2z (p + k <? p)) (Z.b2z (Z.lxor (k mod 18446744073709551616) 9223372036854775808 <? c))) 1 = 1.
Proof.
  intros p k c Hk ->. destruct (Z.eq_dec k (-1)) as [->|Hn].
  - rewrite (proj2 (Z.ltb_lt (p + -1) p)) by lia. vm_compute. reflexivity.
  - rewrite (proj2 (Z.ltb_ge (p + k) p)) by lia. rewrite (Z.mod_small k) by lia. rewrite slti_ge_false by lia. reflexivity.
Qed.
Lemma sgn_add_guard_m1' : forall p k c, -1 <= k < 2 ^ 63 -> c = 9223372036854775808 ->
  Z.lxor (Z.lxor (Z.b2z (k + p <? p)) (Z.b2z (Z.lxor (k mod 18446744073709551616) 9223372036854775808 <? c))) 1 = 1.
Proof. intros p k c Hk Hc. rewrite Z.add_comm. exact (sgn_add_guard_m1 p k c Hk Hc). Qed.
Ltac gS := first [rewrite sgn_add_guard by lia | rewrite sgn_add_guard' by lia | rewrite sgn_add_guard_m1 by lia
                 | rewrite sgn_add_guard_m1' by lia]; gF.

Lemma scan_flag : forall a, 0 < a -> Z.land (Z.b2z (0 <? a)) (Z.lxor (Z.b2z (a + 258 <? 258)) 1) = 1.
Proof. intros a Ha. rewrite (proj2 (Z.ltb_lt 0 a) Ha). rewrite (proj2 (Z.ltb_ge (a + 258) 258)) by lia. reflexivity. Qed.

Ltac pg := match goal with |- ?g => idtac g end.

Section LM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (d : deflate_state) (lo sp : Z).
Context `{SZR : szR d wsG hsG lbG}.
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (me : mem).
Hypothesis Hwb : forall i, 0 <= i < 2 * wsG -> 0 <= arr_get (ds_window d) i < 256.
Hypothesis Hpb : forall i, 0 <= i < wsG -> 0 <= arr_get (ds_prev d) i < 65536.
Hypothesis Hss : 0 <= ds_strstart d /\ ds_strstart d + 258 < 2 * wsG.
Hypothesis Hla : 0 <= ds_lookahead d < 2^31.
Hypothesis HREST : forall m' ms, munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] me m' -> wmono bosegs me m' ->
  dsA bosegs m' L (set_match_start d ms) -> DSTAGs haI bosegs m' L (set_match_start d ms) wsG hsG lbG.
Hypothesis LOsp : lo + 160 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis Bs : dl_As L + 5968 <= lo.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ).
Hypothesis INp : In (dl_Ap L, 2 * wsG) (rt_live RT Σ).
Hypothesis AM : forall m', munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] me m' -> wmono bosegs me m' -> ART RT Σ m'.

Lemma LM_EU160 : bv_unsigned (wz (sp + -160)) = sp + -160. Proof. apply unsigned_lit. lia. Qed.

Lemma lmA_ret : forall (msF res : Z) (x1 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (m : mem)
    (j0 : list byte) (j1 j2 j3 j4 j5 j6 : word) (h1 h2 h3 h4 h5 : list byte),
  rw_cells bosegs m (dl_As L) (dsA_cells L (set_match_start d msF) h1 h2 h3 h4 h5) ->
  rw_cells bosegs m (sp + -160) (CB 8 j0 :: [C8 j1; C8 j2; C8 j3; C8 j4; C8 j5; C8 j6] ++ lmA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -160) ->
  munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] me m -> wmono bosegs me m -> mem_inv bosegs m ->
  0 <= res < 2^32 ->
  evt bosegs (lm_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG (set_match_start d msF) res lo me)
    (MS (mkR x1 (wz (sp + -160)) gp tp x5 x6 x7 x8 x9 x10 x11 (wz res) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz LM_RET) fc None m (seg_rom bosegs)).
Proof using HREST LOsp LOS SPH GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until h5. intros GA FR STK MU WM MI HR. unfold lmA_saved in FR. cbn [app] in FR. unfold LM_RET.
  pose proof LM_EU160 as EU160.
  do 15 zstep.
  release_frame FR STK sp.
  zstep.
  apply evt_done. unfold lm_postA. exn_14. exists m.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  apply HREST; [exact MU| exact WM|]. exists h1, h2, h3, h4, h5. exact GA.
Qed.

Lemma lmA_exit : forall (msF bF : Z) (x1 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (m : mem)
    (j0 : list byte) (j1 j2 j3 j5 j6 : word) (h1 h2 h3 h4 h5 : list byte),
  rw_cells bosegs m (dl_As L) (dsA_cells L (set_match_start d msF) h1 h2 h3 h4 h5) ->
  rw_cells bosegs m (sp + -160) (CB 8 j0 :: [C8 j1; C8 j2; C8 j3; C8 (wz (ds_lookahead d)); C8 j5; C8 j6] ++ lmA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -160) ->
  munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] me m -> wmono bosegs me m -> mem_inv bosegs m ->
  0 <= bF <= 258 ->
  evt bosegs (lm_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG (set_match_start d msF) (if bF <=? ds_lookahead d then bF else ds_lookahead d) lo me)
    (MS (mkR x1 (wz (sp + -160)) gp tp x5 x6 x7 x8 x9 x10 x11 (wz bF) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz LM_EXIT) fc None m (seg_rom bosegs)).
Proof using HREST LOsp LOS SPH Hla GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until h5. intros GA FR STK MU WM MI HB. unfold LM_EXIT.
  pose proof LM_EU160 as EU160.
  unfold lmA_saved in FR. cbn [app] in FR.
  zstep.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (if bF <=? ds_lookahead d then bF else ds_lookahead d) with bF by (destruct (Z.leb_spec bF (ds_lookahead d)); lia).
    eapply lmA_ret; [exact GA| unfold lmA_saved; cbn [app]; exact FR| exact STK| exact MU| exact WM| exact MI| lia].
  - zstep. replace (if bF <=? ds_lookahead d then bF else ds_lookahead d) with (ds_lookahead d) by (destruct (Z.leb_spec bF (ds_lookahead d)); lia).
    eapply lmA_ret; [exact GA| unfold lmA_saved; cbn [app]; exact FR| exact STK| exact MU| exact WM| exact MI| lia].
Qed.

Lemma lmA_exit2 : forall (msF bF : Z) (x1 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (m : mem)
    (j0 : list byte) (j1 j2 j3 j5 j6 : word) (h1 h2 h3 h4 h5 : list byte),
  rw_cells bosegs m (dl_As L) (dsA_cells L (set_match_start d msF) h1 h2 h3 h4 h5) ->
  rw_cells bosegs m (sp + -160) (CB 8 j0 :: [C8 j1; C8 j2; C8 j3; C8 (wz (ds_lookahead d)); C8 j5; C8 j6] ++ lmA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -160) ->
  munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] me m -> wmono bosegs me m -> mem_inv bosegs m ->
  0 <= bF <= 258 ->
  evt bosegs (lm_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG (set_match_start d msF) (if bF <=? ds_lookahead d then bF else ds_lookahead d) lo me)
    (MS (mkR x1 (wz (sp + -160)) gp tp (wz bF) x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz LM_EXIT2) fc None m (seg_rom bosegs)).
Proof using HREST LOsp LOS SPH Hla GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until h5. intros GA FR STK MU WM MI HB. unfold LM_EXIT2.
  zstep.
  eapply lmA_exit; [exact GA| exact FR| exact STK| exact MU| exact WM| exact MI| exact HB].
Qed.

Variables (nice limit : Z).
Definition lmRA (x5 x6 x8 x9 x10 x11 x12 x14 x15 x16 x19 x20 x25 x29 : word) : bvmap 5 word :=
  mkR (wz (dl_Aw L + ds_strstart d)) (wz (sp + -160)) gp tp x5 x6 (wz (dl_Ap L)) x8 x9 x10 x11 x12 (wz (dl_Aw L + ds_strstart d + 1)) x14 x15 x16 (wz SHB)
      (wz (18446744073709551615 - dl_Aw L)) x19 x20 (wz 18446744073709551615) (wz 18446744073709551613) s7
      (wz (Z.shiftr (dl_Aw L + ds_strstart d) 3 + SHB)) x25 (wz (dl_Aw L)) (wz (Z.shiftr (dl_Aw L + ds_strstart d + 1) 3 + SHB)) (wz (ds_w_mask d)) x29 (wz limit)
      (wz (dl_Aw L + ds_strstart d + 258)).

Definition lmA_frame (j0 : list byte) (j1 j2 : word) : list cell :=
  CB 8 j0 :: [C8 j1; C8 j2; C8 (wz (dl_As L + 176)); C8 (wz (ds_lookahead d)); C8 (wz 1); C8 (wz nice)] ++ lmA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Ltac lmA_rdS Gwin i k :=
  pose proof (Hwb (ds_strstart d + i + k) ltac:(lia));
  ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) (ds_strstart d + i + k) ltac:(assumption).
Ltac lmA_rdM Gwin i cur k :=
  pose proof (Hwb (cur + i + k) ltac:(lia));
  ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) (cur + i + k) ltac:(assumption).

Lemma lmA_inner : forall (Q : machine_state -> Prop) (cur : Z) (x8 x9 x12 x20 : word) (m : mem),
  u8arr bosegs m (dl_Aw L) (av8 (ds_window d) (2 * wsG)) ->
  munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] me m -> wmono bosegs me m -> mem_inv bosegs m ->
  0 <= cur < ds_strstart d ->
  (forall v5 v6 v14 v16 v19 v25 v29,
     evt bosegs Q (MS (lmRA v5 v6 x8 x9 (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) (wz cur) x12 v14 (wz (dl_Aw L + cur)) v16 v19 x20 v25 v29)
                     F (wz LM_MIS) fc None m (seg_rom bosegs))) ->
  forall (n : nat) (i : Z) (v5 v6 v10 v14 v16 v19 v29 : word), (1 <= n <= 32)%nat -> i = 8 * (32 - Z.of_nat n) ->
  lm_cmp_loop (S n) (ds_window d) (ds_strstart d + 2 + i) (cur + 2 + i) (ds_strstart d + 258) = lm_len (ds_window d) (ds_strstart d) cur + ds_strstart d ->
  evt bosegs Q (MS (lmRA v5 v6 x8 x9 v10 (wz cur) x12 v14 (wz (dl_Aw L + cur)) v16 v19 x20 (wz i) v29) F (wz LM_INNER) fc None m (seg_rom bosegs)).
Proof using AF AM INw LAY Hwb Hss LOsp LOS SPH GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros Q cur x8 x9 x12 x20 m Gwin MU WM MI Hcur HX.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (av8_zlength (ds_window d) (2 * wsG) ltac:(lia)) as LW.
  induction n as [|n IH]; intros i v5 v6 v10 v14 v16 v19 v29 Hn Hi RES; [lia|].
  pose proof (lm_len_bound (ds_window d) (ds_strstart d) cur) as LB.
  unfold lmRA, LM_INNER, LM_MIS in *.

  zstep. gF. zstep. zstep. gF.

  zstep. ck3. sl. zstep. zstep. ck3. lmA_rdS Gwin i 3. sl. lmA_rdM Gwin i cur 3.
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 3).
    { rewrite (cmp_round_mis _ _ _ _ _ 1%nat) in RES; [change (Z.of_nat 1) with 1 in RES; lia| lia| change (Z.of_nat 1) with 1; intros t Ht; lia|].
      change (Z.of_nat 1) with 1. replace (ds_strstart d + 2 + i + 1) with (ds_strstart d + i + 3) by lia. replace (cur + 2 + i + 1) with (cur + i + 3) by lia. exact K1. }
    replace (wz (dl_Aw L + ds_strstart d + i + 3)) with (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) by (f_equal; lia).
    apply HX. }
  assert (E1 : arr_get (ds_window d) (ds_strstart d + 2 + i + 1) = arr_get (ds_window d) (cur + 2 + i + 1))
    by (replace (ds_strstart d + 2 + i + 1) with (ds_strstart d + i + 3) by lia; replace (cur + 2 + i + 1) with (cur + i + 3) by lia; exact K1).

  gF. gF. zstep. ck3. sl. zstep. ck3. lmA_rdS Gwin i 4. sl. lmA_rdM Gwin i cur 4.
  zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 4).
    { rewrite (cmp_round_mis _ _ _ _ _ 2%nat) in RES; [change (Z.of_nat 2) with 2 in RES; lia| lia| change (Z.of_nat 2) with 2; intros t Ht; assert (C : t = 1) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 2) with 2. replace (ds_strstart d + 2 + i + 2) with (ds_strstart d + i + 4) by lia. replace (cur + 2 + i + 2) with (cur + i + 4) by lia. exact K2. }
    replace (wz (dl_Aw L + ds_strstart d + i + 4)) with (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) by (f_equal; lia).
    apply HX. }
  assert (E2 : arr_get (ds_window d) (ds_strstart d + 2 + i + 2) = arr_get (ds_window d) (cur + 2 + i + 2))
    by (replace (ds_strstart d + 2 + i + 2) with (ds_strstart d + i + 4) by lia; replace (cur + 2 + i + 2) with (cur + i + 4) by lia; exact K2).

  gF. gF. zstep. ck3. sl. zstep. ck3. lmA_rdS Gwin i 5. sl. lmA_rdM Gwin i cur 5.
  zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 5).
    { rewrite (cmp_round_mis _ _ _ _ _ 3%nat) in RES; [change (Z.of_nat 3) with 3 in RES; lia| lia| change (Z.of_nat 3) with 3; intros t Ht; assert (C : t = 1 \/ t = 2) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 3) with 3. replace (ds_strstart d + 2 + i + 3) with (ds_strstart d + i + 5) by lia. replace (cur + 2 + i + 3) with (cur + i + 5) by lia. exact K3. }
    replace (wz (dl_Aw L + ds_strstart d + i + 5)) with (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) by (f_equal; lia).
    apply HX. }
  assert (E3 : arr_get (ds_window d) (ds_strstart d + 2 + i + 3) = arr_get (ds_window d) (cur + 2 + i + 3))
    by (replace (ds_strstart d + 2 + i + 3) with (ds_strstart d + i + 5) by lia; replace (cur + 2 + i + 3) with (cur + i + 5) by lia; exact K3).

  gF. gF. zstep. ck3. sl. zstep. ck3. lmA_rdS Gwin i 6. sl. lmA_rdM Gwin i cur 6.
  zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 6).
    { rewrite (cmp_round_mis _ _ _ _ _ 4%nat) in RES; [change (Z.of_nat 4) with 4 in RES; lia| lia| change (Z.of_nat 4) with 4; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 4) with 4. replace (ds_strstart d + 2 + i + 4) with (ds_strstart d + i + 6) by lia. replace (cur + 2 + i + 4) with (cur + i + 6) by lia. exact K4. }
    replace (wz (dl_Aw L + ds_strstart d + i + 6)) with (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) by (f_equal; lia).
    apply HX. }
  assert (E4 : arr_get (ds_window d) (ds_strstart d + 2 + i + 4) = arr_get (ds_window d) (cur + 2 + i + 4))
    by (replace (ds_strstart d + 2 + i + 4) with (ds_strstart d + i + 6) by lia; replace (cur + 2 + i + 4) with (cur + i + 6) by lia; exact K4).

  gF. gF. zstep. ck3. sl. zstep. ck3. lmA_rdS Gwin i 7. sl. lmA_rdM Gwin i cur 7.
  zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 7).
    { rewrite (cmp_round_mis _ _ _ _ _ 5%nat) in RES; [change (Z.of_nat 5) with 5 in RES; lia| lia| change (Z.of_nat 5) with 5; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 5) with 5. replace (ds_strstart d + 2 + i + 5) with (ds_strstart d + i + 7) by lia. replace (cur + 2 + i + 5) with (cur + i + 7) by lia. exact K5. }
    replace (wz (dl_Aw L + ds_strstart d + i + 7)) with (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) by (f_equal; lia).
    apply HX. }
  assert (E5 : arr_get (ds_window d) (ds_strstart d + 2 + i + 5) = arr_get (ds_window d) (cur + 2 + i + 5))
    by (replace (ds_strstart d + 2 + i + 5) with (ds_strstart d + i + 7) by lia; replace (cur + 2 + i + 5) with (cur + i + 7) by lia; exact K5).

  gF. gF. zstep. ck3. sl. zstep. ck3. lmA_rdS Gwin i 8. sl. lmA_rdM Gwin i cur 8.
  zstep. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 8).
    { rewrite (cmp_round_mis _ _ _ _ _ 6%nat) in RES; [change (Z.of_nat 6) with 6 in RES; lia| lia| change (Z.of_nat 6) with 6; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 6) with 6. replace (ds_strstart d + 2 + i + 6) with (ds_strstart d + i + 8) by lia. replace (cur + 2 + i + 6) with (cur + i + 8) by lia. exact K6. }
    replace (wz (dl_Aw L + ds_strstart d + i + 8)) with (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) by (f_equal; lia).
    apply HX. }
  assert (E6 : arr_get (ds_window d) (ds_strstart d + 2 + i + 6) = arr_get (ds_window d) (cur + 2 + i + 6))
    by (replace (ds_strstart d + 2 + i + 6) with (ds_strstart d + i + 8) by lia; replace (cur + 2 + i + 6) with (cur + i + 8) by lia; exact K6).

  gF. gF. zstep. ck3. sl. zstep. ck3. lmA_rdS Gwin i 9. sl. lmA_rdM Gwin i cur 9.
  zstep. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 9).
    { rewrite (cmp_round_mis _ _ _ _ _ 7%nat) in RES; [change (Z.of_nat 7) with 7 in RES; lia| lia| change (Z.of_nat 7) with 7; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 7) with 7. replace (ds_strstart d + 2 + i + 7) with (ds_strstart d + i + 9) by lia. replace (cur + 2 + i + 7) with (cur + i + 9) by lia. exact K7. }
    replace (wz (dl_Aw L + ds_strstart d + i + 9)) with (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) by (f_equal; lia).
    apply HX. }
  assert (E7 : arr_get (ds_window d) (ds_strstart d + 2 + i + 7) = arr_get (ds_window d) (cur + 2 + i + 7))
    by (replace (ds_strstart d + 2 + i + 7) with (ds_strstart d + i + 9) by lia; replace (cur + 2 + i + 7) with (cur + i + 9) by lia; exact K7).

  gF. gF. zstep. ck3. sl. zstep. ck3. lmA_rdS Gwin i 10. sl. lmA_rdM Gwin i cur 10.
  zstep.
  zstep. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 10).
    { rewrite (cmp_round_mis _ _ _ _ _ 8%nat) in RES; [change (Z.of_nat 8) with 8 in RES; lia| lia| change (Z.of_nat 8) with 8; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 8) with 8. replace (ds_strstart d + 2 + i + 8) with (ds_strstart d + i + 10) by lia. replace (cur + 2 + i + 8) with (cur + i + 10) by lia. exact K8. }
    zstep. zstep.
    replace (wz (dl_Aw L + ds_strstart d + (i + 8) + 2)) with (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) by (f_equal; lia).
    apply HX. }
  assert (E8 : arr_get (ds_window d) (ds_strstart d + 2 + i + 8) = arr_get (ds_window d) (cur + 2 + i + 8))
    by (replace (ds_strstart d + 2 + i + 8) with (ds_strstart d + i + 10) by lia; replace (cur + 2 + i + 8) with (cur + i + 10) by lia; exact K8).
  rewrite cmp_round_all in RES
    by (intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7 \/ t = 8) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption).
  zstep. zstep. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
  -
    replace (i + 10 <? 258) with true in RES by (symmetry; apply Z.ltb_lt; lia).
    apply (IH (i + 8)); [lia| lia| exact RES].
  -
    replace (i + 10 <? 258) with false in RES by (symmetry; apply Z.ltb_ge; lia).
    assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 10) by lia.
    zstep. zstep. zstep.
    replace (wz (dl_Aw L + ds_strstart d + (i + 8) + 2)) with (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) by (f_equal; lia).
    apply HX.
Qed.

Hypothesis Hnice : 0 <= nice <= 258.
Hypothesis Hlimit : 0 <= limit < 2 * wsG.
Hypothesis Hwm : ds_w_mask d = wsG - 1.

Notation Kloop := (fun s' c ch b e1 e => longest_match_loop _ s' c ch b nice limit e1 e).

Lemma lmA_loop : forall (f : nat) (msk cur chain best se1 se : Z) (v5 v6 v10 v14 v15 v16 v19 v25 v29 : word) (m : mem) (j0 : list byte) (j1 j2 : word) (h1 h2 h3 h4 h5 : list byte),
  rw_cells bosegs m (dl_As L) (dsA_cells L (set_match_start d msk) h1 h2 h3 h4 h5) ->
  rw_cells bosegs m (sp + -160) (lmA_frame j0 j1 j2) ->
  stk bosegs m lo (sp + -160) ->
  munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] me m -> wmono bosegs me m -> mem_inv bosegs m ->
  u8arr bosegs m (dl_Aw L) (av8 (ds_window d) (2 * wsG)) -> u8arr bosegs m (dl_Ap L) (u16s (av16 (ds_prev d) wsG)) ->
  f = Z.to_nat chain -> 1 <= chain < 2^31 -> 0 <= best <= 258 -> 1 <= cur + best -> 0 <= se1 < 256 -> 0 <= se < 256 ->
  Forall (fun c => 0 <= c < ds_strstart d) (lm_curs f (set_match_start d msk) cur chain best nice limit se1 se) ->
  evt bosegs (lm_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG
               (fst (longest_match_loop f (set_match_start d msk) cur chain best nice limit se1 se))
               (if snd (longest_match_loop f (set_match_start d msk) cur chain best nice limit se1 se) <=? ds_lookahead d
                then snd (longest_match_loop f (set_match_start d msk) cur chain best nice limit se1 se) else ds_lookahead d) lo me)
    (MS (lmRA v5 v6 (wz se1) (wz chain) v10 (wz cur) (wz best) v14 v15 v16 v19 (wz se) v25 v29) F (wz LM_LOOP) fc None m (seg_rom bosegs)).
Proof using AF AM INs INw INp LAY LOW Hwb Hpb Hss Hla HREST LOsp LOS SPH Bs Hnice Hlimit Hwm GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  induction f as [|f IH]; intros until h5; intros GA FR STK MU WM MI Gwin Gprev Hf Hchain Hbest Hcb Hse1 Hse VIS; [lia|].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).

  pose proof (lag_sw _ _ _ _ _ LAY) as SEPw. pose proof (lag_sp _ _ _ _ _ LAY) as SEPp. unfold apart in SEPw, SEPp.
  pose proof (av8_zlength (ds_window d) (2 * wsG) ltac:(lia)) as LW. pose proof (av16_zlength (ds_prev d) wsG ltac:(lia)) as L16.
  pose proof LM_EU160 as EU160.
  rewrite lm_loop_S. rewrite lm_curs_S in VIS. apply Forall_cons_iff in VIS. destruct VIS as [Hcur VIS].
  remember (lm_tripG (fun s' c ch b e1 e => longest_match_loop f s' c ch b nice limit e1 e) (fun s' b => (s', b))
                     (set_match_start d msk) cur chain best nice limit se1 se) as R eqn:ER.
  unfold lm_tripG in ER, VIS. cbv zeta in ER, VIS.
  change (ds_window (set_match_start d msk)) with (ds_window d) in *. change (ds_strstart (set_match_start d msk)) with (ds_strstart d) in *.
  change (ds_prev (set_match_start d msk)) with (ds_prev d) in *. change (ds_w_mask (set_match_start d msk)) with (ds_w_mask d) in *.
  change (set_match_start (set_match_start d msk) cur) with (set_match_start d cur) in *.
  unfold LM_LOOP, LM_NEXT, LM_MIS, LM_INNER, LM_EXIT, LM_EXIT2 in *.

  assert (HNEXT : forall (msk' best' se1' se' : Z) (w5 w6 w10 w14 w15 w16 w19 w25 w29 : word) (m' : mem) (k1 k2 k3 k4 k5 : list byte),
    rw_cells bosegs m' (dl_As L) (dsA_cells L (set_match_start d msk') k1 k2 k3 k4 k5) ->
    rw_cells bosegs m' (sp + -160) (lmA_frame j0 j1 j2) ->
    stk bosegs m' lo (sp + -160) ->
    munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] me m' -> wmono bosegs me m' -> mem_inv bosegs m' ->
    u8arr bosegs m' (dl_Aw L) (av8 (ds_window d) (2 * wsG)) -> u8arr bosegs m' (dl_Ap L) (u16s (av16 (ds_prev d) wsG)) ->
    0 <= best' <= 258 -> 0 <= se1' < 256 -> 0 <= se' < 256 ->
    R = lm_restG (fun s' c ch b e1 e => longest_match_loop f s' c ch b nice limit e1 e) (fun s' b => (s', b))
                 (ds_prev d) (ds_w_mask d) limit (set_match_start d msk') cur chain best' se1' se' ->
    Forall (fun c => 0 <= c < ds_strstart d)
      (lm_restG (fun s' c ch b e1 e => lm_curs f s' c ch b nice limit e1 e) (fun _ _ => []) (ds_prev d) (ds_w_mask d) limit (set_match_start d msk') cur chain best' se1' se') ->
    evt bosegs (lm_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG R.1 (if R.2 <=? ds_lookahead d then R.2 else ds_lookahead d) lo me)
      (MS (lmRA w5 w6 (wz se1') (wz chain) w10 (wz cur) (wz best') w14 w15 w16 w19 (wz se') w25 w29) F (wz 0x94d34) fc None m' (seg_rom bosegs))).
  { intros until k5. intros GA' FR' STK' MU' WM' MI' Gwin' Gprev' Hb' He1' He' ER' VIS'.
    unfold lmRA. unfold lmA_frame, lmA_saved in FR'. cbn [app] in FR'.
    assert (RL : 0 <= Z.land cur (ds_w_mask d) < wsG).
    { rewrite Hwm. pose proof (LmatchModel.land_upper_both cur (wsG - 1) ltac:(lia) ltac:(lia)). lia. }
    pose proof (Hpb (Z.land cur (ds_w_mask d)) RL) as RPV.
    assert (RWM : 0 <= ds_w_mask d < 2^31) by (rewrite Hwm; lia).
    zstep. zstep. rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. zstep.
    gF. zstep. zstep. zstep. gX. gF. zstep.
    assert (AL : (dl_Ap L + Z.land cur (ds_w_mask d) * 2) mod 2 = 0) by (clear - GRw GRh GRl GRwa GRha GRla Rp RL; Z.div_mod_to_equations; lia).
    rewrite (land1_mod2 _ AL). gF.
    ck3. sl.
    ld16 Gprev' (ds_prev d) wsG (dl_Ap L) (Z.land cur (ds_w_mask d)) ltac:(assumption).
    unfold lm_restG in ER', VIS'. cbv zeta in ER', VIS'.
    zstep. if_cases KX; zify_cond KX; rewrite ?unsigned_lit in KX by lia.
    -
      replace (limit <? arr_get (ds_prev d) (Z.land cur (ds_w_mask d))) with false in ER' by (symmetry; apply Z.ltb_ge; lia).
      rewrite ER'. cbn [fst snd].
      eapply lmA_exit; [exact GA'| exact FR'| exact STK'| exact MU'| exact WM'| exact MI'| lia].
    - replace (limit <? arr_get (ds_prev d) (Z.land cur (ds_w_mask d))) with true in ER', VIS' by (symmetry; apply Z.ltb_lt; lia).
      rewrite wrap32_id in ER', VIS' by lia.
      zs. zstep. if_cases KC; zify_cond KC; rewrite ?unsigned_lit in KC by lia.
      +
        replace (chain - 1 =? 0) with false in ER', VIS' by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in ER', VIS'.
        rewrite ER'. replace (wz (chain + -1)) with (wz (chain - 1)) by (f_equal; lia).
        eapply (IH msk' (arr_get (ds_prev d) (Z.land cur (ds_w_mask d))) (chain - 1) best' se1' se');
          [exact GA'| unfold lmA_frame, lmA_saved; cbn [app]; exact FR'| exact STK'| exact MU'| exact WM'| exact MI'| exact Gwin'| exact Gprev'| lia| lia| lia| lia| lia| lia| exact VIS'].
      + replace (chain - 1 =? 0) with true in ER' by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in ER'.
        rewrite ER'. cbn [fst snd]. zstep.
        eapply lmA_exit; [exact GA'| exact FR'| exact STK'| exact MU'| exact WM'| exact MI'| lia]. }
  assert (LB := lm_len_bound (ds_window d) (ds_strstart d) cur).

  assert (HX : forall w5 w6 w14 w16 w19 w25 w29 : word, lm_early (ds_window d) (ds_strstart d) cur best se1 se = false ->
    evt bosegs (lm_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG R.1 (if R.2 <=? ds_lookahead d then R.2 else ds_lookahead d) lo me)
      (MS (lmRA w5 w6 (wz se1) (wz chain) (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) (wz cur) (wz best) w14 (wz (dl_Aw L + cur)) w16 w19 (wz se) w25 w29)
          F (wz 0x94c8c) fc None m (seg_rom bosegs))).
  { intros w5 w6 w14 w16 w19 w25 w29 HEARLY. unfold lmRA. unfold dsA_cells in GA. unfold lmA_frame, lmA_saved in FR. cbn [app] in FR.
    rewrite HEARLY in ER, VIS.
    remember (lm_len (ds_window d) (ds_strstart d) cur) as len eqn:Elen.
    zs. zstep. zs. zstep.
    replace (wz (258 - (dl_Aw L + ds_strstart d + 258 - (dl_Aw L + ds_strstart d + len)))) with (wz len) by (f_equal; lia).
    gF.
    zstep. gF.
    zstep. if_cases KB; zify_cond KB; rewrite ?signed_wz in KB by lia.
    -
      replace (best <? len) with false in ER, VIS by (symmetry; apply Z.ltb_ge; lia).
      eapply (HNEXT msk best se1 se); [exact GA| unfold lmA_frame, lmA_saved; cbn [app]; exact FR| exact STK| exact MU| exact WM| exact MI| exact Gwin| exact Gprev| lia| lia| lia| exact ER| exact VIS].
    - replace (best <? len) with true in ER, VIS by (symmetry; apply Z.ltb_lt; lia).

      zstep. ck3. sl. zs.
      zstep. zstep. if_cases KN; zify_cond KN; rewrite ?signed_wz in KN by lia.
      +
        replace (nice <=? len) with true in ER by (symmetry; apply Z.leb_le; lia).
        rewrite ER. cbn [fst snd].
        eapply (lmA_exit2 cur len); [exact GA| exact FR| exact STK| exact MU| exact WM| eassumption| lia].
      + replace (nice <=? len) with false in ER, VIS by (symmetry; apply Z.leb_gt; lia).
        pose proof (Hwb (ds_strstart d + len - 1) ltac:(lia)). pose proof (Hwb (ds_strstart d + len) ltac:(lia)).
        zstep. zstep. gF. zstep. zstep. zstep. zstep. gS.
        zstep. gF. zstep. zstep. zstep. zstep. gS.
        ck3. sl. ck3.
        ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) (ds_strstart d + len - 1) ltac:(assumption).
        sl.
        ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) (ds_strstart d + len) ltac:(assumption).
        zstep.
        eapply (HNEXT cur len (arr_get (ds_window d) (ds_strstart d + len - 1)) (arr_get (ds_window d) (ds_strstart d + len)));
          [exact GA| exact FR| exact STK| exact MU| exact WM| eassumption| exact Gwin| exact Gprev| lia| lia| lia| exact ER| exact VIS]. }

  assert (HREJ : forall w5 w6 w10 w14 w15 w16 w19 w25 w29 : word, lm_early (ds_window d) (ds_strstart d) cur best se1 se = true ->
    evt bosegs (lm_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG R.1 (if R.2 <=? ds_lookahead d then R.2 else ds_lookahead d) lo me)
      (MS (lmRA w5 w6 (wz se1) (wz chain) w10 (wz cur) (wz best) w14 w15 w16 w19 (wz se) w25 w29) F (wz 0x94d34) fc None m (seg_rom bosegs))).
  { intros w5 w6 w10 w14 w15 w16 w19 w25 w29 HE. rewrite HE in ER, VIS.
    eapply (HNEXT msk best se1 se); [exact GA| exact FR| exact STK| exact MU| exact WM| exact MI| exact Gwin| exact Gprev| lia| lia| lia| exact ER| exact VIS]. }
  clear HNEXT IH.
  pose proof (Hwb (cur + best) ltac:(lia)). pose proof (Hwb (cur + best - 1) ltac:(lia)).
  pose proof (Hwb (ds_strstart d) ltac:(lia)). pose proof (Hwb cur ltac:(lia)).
  pose proof (Hwb (ds_strstart d + 1) ltac:(lia)). pose proof (Hwb (cur + 1) ltac:(lia)).
  unfold lmRA. unfold lmA_frame, lmA_saved in FR. cbn [app] in FR.

  gF. zstep. zstep. gF. zstep. zstep. zstep. zstep. gS.
  ck3. sl.
  ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) (cur + best) ltac:(assumption).
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) (cur + best) =? se) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }

  zs. gF. zstep. gF. zstep. zstep. zstep. zstep. gS.
  ck3. sl.
  ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) (cur + best - 1) ltac:(assumption).
  zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) (cur + best - 1) =? se1) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite orb_true_r. reflexivity. }

  ck3. sl. zstep.
  ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) cur ltac:(assumption).
  sl.
  ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) (ds_strstart d) ltac:(assumption).
  zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) cur =? arr_get (ds_window d) (ds_strstart d)) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite orb_true_r. reflexivity. }

  gF. gF. zstep.
  ck3. sl. zstep.
  ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) (cur + 1) ltac:(assumption).
  sl.
  ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) (ds_strstart d + 1) ltac:(assumption).
  zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) (cur + 1) =? arr_get (ds_window d) (ds_strstart d + 1)) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite orb_true_r. reflexivity. }
  assert (HE : lm_early (ds_window d) (ds_strstart d) cur best se1 se = false).
  { unfold lm_early. rewrite !(proj2 (Z.eqb_eq _ _)) by lia. reflexivity. }

  gF. gF. zstep.
  eapply (lmA_inner _ cur (wz se1) (wz chain) (wz best) (wz se) m Gwin MU WM MI ltac:(lia)) with (n := 32%nat) (i := 0).
  - intros. eapply HX. exact HE.
  - lia.
  - reflexivity.
  - rewrite !Z.add_0_r. unfold lm_len. lia.
Qed.
End LM.

(** gzio K1: the chain starts at cur (P/Z_lmatch's lm_curs_hd, for the ASan spec: prev_length may be 0, and
    best_len 0 reads window[strstart - 1], in bounds since strstart > cur >= 1) *)
Lemma lmA_curs_hd : forall (P : Z -> Prop) f s c ch b n l e1 e, Forall P (lm_curs f s c ch b n l e1 e) -> P c.
Proof. intros P f s c ch b n l e1 e H. destruct f; cbn [lm_curs] in H; inversion H; assumption. Qed.
