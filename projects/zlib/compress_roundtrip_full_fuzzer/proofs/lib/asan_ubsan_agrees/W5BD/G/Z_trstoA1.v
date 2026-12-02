(* unit-d            B 1.4 (b7 pre-pin view bytes): shz_sc also tries unfold hid in *; lia (HIDIMPL: the shadow side condition of the pending-buffer store needs the hid-wrapped ROOM), as the A 1.4 editions; source md5                                  *)
(* W5BD clone (                         ,                       ): W5BR/G/Z_trstoA1.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trstoA1.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trstoA1.v from live:BOBB/Z_trstoA1.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 67dc3a07ad49457f24b8e2f6e2e264e1 *)
(* [comment removed for export] *)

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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_fbtail.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreesTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BitsModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BitsModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TrSmallModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FlushBlockModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trwuA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trfbA1.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] | solve [ unfold hid in *; lia ] ].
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Lemma lxor16_range : forall len, 0 <= len <= 65536 -> 0 <= Z.lxor len 65535 < 2^31.
Proof.
  intros len H. split; [apply Z.lxor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lxor len 65535) 0) as [->|NZ]; [lia|].
  assert (P0 : 0 <= Z.lxor len 65535) by (apply Z.lxor_nonneg; lia).
  apply Z.log2_lt_pow2; [lia|].
  eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|].
  apply Z.max_lub_lt; [| reflexivity].
  destruct (Z.eq_dec len 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma srliw8 : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 8) = Z.shiftr x 8.
Proof.
  intros x Hx. assert (E : bv_wrap 32 x = x) by (apply bv_wrap_small; unfold bv_modulus; cbn; lia). rewrite E.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
  pose proof (Z.div_pos x 256 ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound x 256 x ltac:(lia) ltac:(lia)). lia.
Qed.

Definition TS_TRAP : Z := 0x97e04.
Definition TS_SEND : Z := 0x97a94.
Definition TS_WU : Z := 0x97c24.
Definition TS_WURET : Z := 0x97c28.
Definition TS_CPY : Z := 0x97d84.
Definition TS_TAIL : Z := 0x97dc4.

Section TSB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Definition tsbA_send_post (s : deflate_state) (len bufp : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp s7 s8 s9 s10 s11 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x11 x12 x13 x15 x16 x17 x28 wbb m',
    ms' = MS (mkR (wz TS_WURET) sp gp tp x5 x6 x7 (wz len) (wz bufp) (wz (dl_As L)) x11 x12 x13 (wz (gsh (dl_As L + 5940))) x15 x16 x17
                  (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz (dl_As L)) (wz SHB) (wz 65535) s7 s8 s9 s10 s11 x28 t4 t5 t6)
             F (wz ZB_BI_WINDUP) fc None m' (seg_rom bosegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tsbA_send : forall (s : deflate_state) (len bufp last : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (sp gp tp x5 x6 x7 x12 x15 x16 x17 x18 x19 x22 s7 s8 s9 s10 s11 x28 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (x1 : word),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bosegs m ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - 3 < BV -> PD + 2 <= 4 * lbG) -> 0 <= last <= 1 ->
  evt bosegs (tsbA_send_post s len bufp (sbF_PB PB PD BB BV last 3) (sbF_PD PD BV 3) (sbF_BB BB BV last 3) (sbF_BV BV 3) sp gp tp s7 s8 s9 s10 s11 t4 t5 t6 F fc m0)
      (MS (mkR x1 sp gp tp x5 x6 x7 (wz len) (wz bufp) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) x12 (wz last) (wz (gsh (dl_As L + 5940))) x15 x16 x17
               x18 x19 (wz (dl_As L)) (wz SHB) x22 s7 s8 s9 s10 s11 x28 t4 t5 t6) F (wz TS_SEND) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until x1. intros EMH HBB MI MU WM AM RBV RPD ROOM RL. unfold TS_SEND.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  zstep. zs. zstep. zstep. zstep. zstep.
  zstep. br_cases K.
  -
    zstep. gF. ck3. sl.
    zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep.
    zstep. sl. zs. zstep. zstep.
    apply evt_done. unfold tsbA_send_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 3) BV)) by lia. exn_12.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. gF. zs2. zstep. zstep.
    rewrite (land16_small last) by lia. shl_g0. gF.
    ck3. sl.
    zs. zs. zstep. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep. zstep. sl. ck3. sl.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TS_TRAP. gF.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV last) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TS_TRAP. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV last) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV last)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zstep. zstep. zs2. gF. zs2. zstep. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range last (16 - BV) ltac:(lia)) as RSH.
    zs2. zs. zstep. br_true.
    reg_as (BV + -13) (BV + 3 - 16).
    zstep. sl. zs. zstep. zstep.
    apply evt_done. unfold tsbA_send_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 3) BV)) by lia. exn_12.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tsbA_len_post (s : deflate_state) (len bufp : Z) (PB : arr) (PD : Z)
    (sp gp tp x5 x6 x7 x16 x17 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x10 x12 x13 x14 x15 m',
    ms' = MS (mkR x1 sp gp tp x5 x6 x7 (wz len) (wz bufp) x10 (wz (gsh (dl_As L + 16))) x12 x13 x14 x15 x16 x17
                  (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz (dl_As L)) (wz SHB) (wz 65535) (wz (gsh (dl_As L + 40))) s8 s9 s10 s11 x28 x29 x30 x31)
             F (wz TS_CPY) fc None m' (seg_rom bosegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s (tsb_lenA PB PD len) (PD + 1 + 1 + 1 + 1) (wz 0) (wz 0).

Lemma tsbA_len : forall (s : deflate_state) (len bufp : Z) (PB : arr) (PD : Z) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD (wz 0) (wz 0) -> mem_inv bosegs m ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  0 <= len <= 65536 -> 0 <= PD -> PD + 4 <= 4 * lbG ->
  evt bosegs (tsbA_len_post s len bufp PB PD sp gp tp x5 x6 x7 x16 x17 s7 s8 s9 s10 s11 x28 x29 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp x5 x6 x7 (wz len) (wz bufp) x10 x11 x12 x13 x14 x15 x16 x17
               (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz (dl_As L)) (wz SHB) (wz 65535) s7 s8 s9 s10 s11 x28 x29 x30 x31) F (wz TS_WURET) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH MI MU WM AM Rlen RPD ROOM. unfold TS_WURET.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  pose proof (lxor16_range len Rlen) as RX.
  open_EM EMH.
  ck3. sl. ck3. sl.
  zstep. zstep. zstep. zstep. zs.
  gF. zstep. zstep. zstep. ustep TS_TRAP. gF.
  ck3. sl.
  pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (wrap16 len) 255)) ltac:(apply lenb0).
  zstep. sl. zstep. sl.
  zstep. zstep. zstep. zstep. zs.
  gF. zstep. zstep. zstep. ustep TS_TRAP. gF.
  ck3. sl. zstep.
  pb_store Gpend (arr_set PB PD (wrap8 (Z.land (wrap16 len) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8)) ltac:(apply lenb1).
  zstep. sl. zstep. sl.
  zstep. zstep. zstep. zstep. zs.
  gF. zstep. zstep. zstep. ustep TS_TRAP. gF.
  ck3. sl. zstep.
  pb_store Gpend (arr_set (arr_set PB PD (wrap8 (Z.land (wrap16 len) 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8))) (4 * lbG) (dl_Ab L) (PD + 1 + 1)
           (wrap8 (Z.land (wrap16 (Z.lnot len)) 255)) ltac:(apply lenb2).
  zstep. sl. zstep. sl.
  zstep. zstep. zstep. zstep. zs.
  gF. zstep. zstep. zstep. ustep TS_TRAP. gF.
  ck3. sl. zs2. rewrite srliw8 by lia.
  pb_store Gpend (arr_set (arr_set (arr_set PB PD (wrap8 (Z.land (wrap16 len) 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8))) (PD + 1 + 1)
                    (wrap8 (Z.land (wrap16 (Z.lnot len)) 255))) (4 * lbG) (dl_Ab L) (PD + 1 + 1 + 1)
           (wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot len))) 8)) ltac:(apply lenb3).
  apply evt_done. unfold tsbA_len_post, tsb_lenA. exn_7.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EM GA GD Gpend.
Qed.

Definition tsbA_tail_post (s : deflate_state) (len : Z) (PB : arr) (PD lo : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom bosegs)
    /\ munch ((bv_unsigned sp - 80, bv_unsigned sp) :: Wem L lbG) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s PB (PD + len) (wz 0) (wz 0) /\ stk bosegs m' lo (bv_unsigned sp).

Lemma tsbA_tail : forall (s : deflate_state) (len lo : Z) (PB : arr) (PD : Z) (m0 : mem) (j : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD (wz 0) (wz 0) -> mem_inv bosegs m ->
  munch ((bv_unsigned sp - 80, bv_unsigned sp) :: Wem L lbG) m0 m -> wmono bosegs m0 m ->
  (forall m', munch ((bv_unsigned sp - 80, bv_unsigned sp) :: Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  rw_cells bosegs m (bv_unsigned sp + -80) [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> stk bosegs m lo (bv_unsigned sp + -80) ->
  0 <= PD -> 0 <= len -> PD + len < 2^63 -> dl_As L + 5968 <= lo -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  evt bosegs (tsbA_tail_post s len PB PD lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0)
      (MS (mkR x1 (wz (bv_unsigned sp + -80)) gp tp x5 x6 x7 (wz len) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_As L + 40))
               x19 x20 x21 x22 (wz (gsh (dl_As L + 40))) s8 s9 s10 s11 x28 x29 x30 x31) F (wz TS_TAIL) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH MI MU WM AM FR STK RPD Rlen Rpl Bs LO TOP. unfold USTACK_TOP in TOP. unfold TS_TAIL.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  open_EM EMH.
  zstep. sl. zstep. zstep. zs.
  do 9 zstep. release_frame FR STK (bv_unsigned sp). zstep. zstep.
  apply evt_done. unfold tsbA_tail_post. exn_16.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact STK].
Qed.

Definition tsbA_tocopy_post (len bufp : Z) (PD : Z)
    (sp gp tp x5 x6 x7 x15 x16 x17 s8 s9 s10 s11 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x13 x14,
    ms' = MS (mkR (wz TS_TAIL) sp gp tp x5 x6 x7 (wz len) (wz bufp) (wz (dl_Ab L + PD)) (wz bufp) (wz len) x13 x14 x15 x16 x17
                  (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz (dl_As L)) (wz SHB) (wz 65535) (wz (gsh (dl_As L + 40))) s8 s9 s10 s11 x28 x29 x30 x31)
             F (wz e_asan_memcpy) fc None m (seg_rom bosegs).

Lemma tsbA_tocopy : forall (s : deflate_state) (len bufp : Z) (PB : arr) (PD : Z) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 s8 s9 s10 s11 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD (wz 0) (wz 0) -> mem_inv bosegs m ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  0 < len < 2^62 -> 0 <= PD < 2^62 ->
  evt bosegs (tsbA_tocopy_post len bufp PD sp gp tp x5 x6 x7 x15 x16 x17 s8 s9 s10 s11 x28 x29 x30 x31 F fc m)
      (MS (mkR x1 sp gp tp x5 x6 x7 (wz len) (wz bufp) x10 (wz (gsh (dl_As L + 16))) x12 x13 x14 x15 x16 x17
               (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz (dl_As L)) (wz SHB) (wz 65535) (wz (gsh (dl_As L + 40))) s8 s9 s10 s11 x28 x29 x30 x31) F (wz TS_CPY) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH MI MU WM AM Rlen RPD. unfold TS_CPY.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  open_EM EMH.
  zstep. br_false. zstep. sl. zstep. sl. zstep. zstep. zstep.
  gF. zstep. zstep. zstep. ustep TS_TRAP.
  zstep. zstep. zstep.
  reg_as (PD + dl_Ab L) (dl_Ab L + PD).
  apply evt_done. unfold tsbA_tocopy_post. exn_2. reflexivity.
Qed.

Lemma tsbA_nocopy : forall (s : deflate_state) (bufp lo : Z) (PB : arr) (PD : Z) (m0 : mem) (j : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD (wz 0) (wz 0) -> mem_inv bosegs m ->
  munch ((bv_unsigned sp - 80, bv_unsigned sp) :: Wem L lbG) m0 m -> wmono bosegs m0 m ->
  (forall m', munch ((bv_unsigned sp - 80, bv_unsigned sp) :: Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  rw_cells bosegs m (bv_unsigned sp + -80) [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> stk bosegs m lo (bv_unsigned sp + -80) ->
  0 <= PD < 2^62 -> dl_As L + 5968 <= lo -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  evt bosegs (tsbA_tail_post s 0 PB PD lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0)
      (MS (mkR x1 (wz (bv_unsigned sp + -80)) gp tp x5 x6 x7 (wz 0) (wz bufp) x10 (wz (gsh (dl_As L + 16))) x12 x13 x14 x15 x16 x17
               (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz (dl_As L)) (wz SHB) (wz 65535) (wz (gsh (dl_As L + 40))) s8 s9 s10 s11 x28 x29 x30 x31)
          F (wz TS_CPY) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH MI MU WM AM FR STK RPD Bs LO TOP. unfold TS_CPY.
  zstep.
  eapply (tsbA_tail s 0 lo PB PD m0 j); try eassumption; lia.
Qed.

Definition tsbA_pro_post (len bufp last lo : Z) (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x12 j m',
    ms' = MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz len) (wz bufp) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) x12 (wz last) (wz (gsh (dl_As L + 5940))) a5 a6 a7
                  s2 s3 (wz (dl_As L)) (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz TS_SEND) fc None m' (seg_rom bosegs)
    /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)] m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ rw_cells bosegs m' (bv_unsigned sp + -80) [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\ stk bosegs m' lo (bv_unsigned sp + -80).

Lemma tsbA_pro : forall (len bufp last lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  mem_inv bosegs m -> client_consts m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk bosegs m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  evt bosegs (tsbA_pro_post len bufp last lo ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) (wz bufp) (wz len) (wz last) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_TR_STORED_BLOCK) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY.
  intros until m. intros MI CC HA LOW STK LO TOP. unfold USTACK_TOP in TOP. unfold ZA_TR_STORED_BLOCK.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks). pose proof (af_sp0_win RT AF Σ m HA) as SPW. pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  unfold STACK_WIN, SEGTOP_A in *.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| apply wclient_nil]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  carve_frame 80%nat STK.

  do 10 zstep.
  gF. zstep. zs2. al8 (dl_As L). gF.
  zstep. zstep. zstep. zstep. clear G1. zstep. zstep. zstep. clear G2. zstep. zstep.
  ck3. sl.
  apply evt_done. unfold tsbA_pro_post. exn_3.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact FR| exact STK].
Qed.
End TSB.
Arguments tsbA_send_post : clear implicits.
Arguments tsbA_len_post : clear implicits.
Arguments tsbA_tail_post : clear implicits.
