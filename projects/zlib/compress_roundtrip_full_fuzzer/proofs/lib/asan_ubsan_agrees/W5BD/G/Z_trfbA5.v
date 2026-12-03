(* unit-d            B 1.4 (b7 pre-pin view bytes): shz_sc also tries unfold hid in *; lia (HIDIMPL: the shadow side condition of the pending-buffer store needs the hid-wrapped ROOM), as the A 1.4 editions; source md5                                  *)
(* W5BD clone (                         ,                       ): W5BR/G/Z_trfbA5.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trfbA5.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trfbA5.v from live:BOBB/Z_trfbA5.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 95e8a63e053501adda8ea9719cf2369d *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_cb3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreesTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BitsModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BitsModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TrSmallModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.CompressModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FlushBlockModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefFlushBlk13.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trinitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Definition TFB_SJ : Z := 0x993f0.

Definition TFB_SC : Z := 0x993fc.

Section SITE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Definition tfb_ssiteA_post (s : deflate_state) (last : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x19 x20 x21 x23 x24 x25 x26 x27 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x11 x12 x13 x14 x15 x17 x28 x29 wbb m',
    ms' = MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) x11 x12 x13 x14 x15 (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                  (wz (dl_As L + 5936)) x19 x20 x21 (wz SHB) x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_SC) fc None m' (seg_rom bosegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_ssiteA : forall (s : deflate_state) (last : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x5 x6 x11 x12 x13 x14 x15 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bosegs m ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  0 <= last <= 1 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * lbG) ->
  evt bosegs (tfb_ssiteA_post s last (sbF_PB PB PD BB BV (2 + last) 3) (sbF_PD PD BV 3) (sbF_BB BB BV (2 + last) 3) (sbF_BV BV 3)
                x1 sp gp tp x19 x20 x21 x23 x24 x25 x26 x27 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp x5 x6 (wz BV) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) x11 x12 x13 x14 x15 (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
               (wz (dl_As L + 5912)) x19 x20 x21 (wz SHB) x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_STA) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI MU WM AM Rl RBV RPD ROOM. unfold TFB_STA.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  zs2. reg_as (last + 2) (2 + last). zstep. zstep.
  zstep. br_cases K.
  -
    ustep TFB_TRAP. zstep. gF.
    zstep. try reg_as (dl_As L + 5912 + 24) (dl_As L + 5936). ck3. sl. zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep.
    zstep. sl. zs.
    apply evt_done. unfold tfb_ssiteA_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 3) BV)) by lia. exn_13.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    ustep TFB_TRAP. zstep. gF.
    zs. zs. rewrite ?(Z.mod_small (2 + last) 65536) by lia.
    zstep. zstep. shl_g0. gF.
    zstep. try reg_as (dl_As L + 5912 + 24) (dl_As L + 5936). ck3. sl.
    zs. zs. zstep. zstep. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep. zstep. gTi.
    zstep. ck3. gTi.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (2 + last)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zstep. gTi. zstep. gTi.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (2 + last)) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (2 + last))) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zstep. zstep. zs2. gF. zs2. zstep. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (2 + last) (16 - BV) ltac:(lia)) as RSH.
    zs2. zs. zstep. br_true.
    reg_as (BV + -13) (BV + 3 - 16).
    zstep. sl. zs.
    apply evt_done. unfold tfb_ssiteA_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 3) BV)) by lia. exn_13.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.
End SITE.
Arguments tfb_ssiteA_post : clear implicits.

Section STAGE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L wsG hsG lbG buf len last lo r me.

Lemma send_bits_flat : forall X V l, send_bits X V l = upd4 X (sbF_PB (ds_pending_buf X) (ds_pending X) (ds_bi_buf X) (ds_bi_valid X) V l) (sbF_PD (ds_pending X) (ds_bi_valid X) l)
                                                        (sbF_BB (ds_bi_buf X) (ds_bi_valid X) V l) (sbF_BV (ds_bi_valid X) l).
Proof. intros. rewrite <- (upd4_self X) at 1. apply send_bits_sbF. Qed.

Lemma tfb_staA : forall Σ c Q X Y,
  RefFlushBlk13.stat_ok (4 * lbG) last X -> BINV (4 * lbG) X ->
  Y = compress_block (send_bits X (2 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl ->
  TK_IB RT Σ0 L wsG hsG lbG buf len last lo r me TFB_RI2 Σ c Q Y -> TK_STA RT Σ0 L wsG hsG lbG buf len last lo r me Σ c Q X.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X Y (ROOM & CBOK & Rsn & Rlb) BI EY K. unfold TK_STA. intros F fc. intros until j. intros m TI0. unfold TFB_STA.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [_ _ _ _ _ BEL' _ _ LV _ _ _ _ BOK RL RLA]. below_openAG BEL'.
  assert (LV' : forall cc, In cc (dchunksAG L wsG hsG lbG) -> In cc (rt_live RT Σ)) by (intros cc Hcc; rewrite LVe; exact (LV cc Hcc)).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV'; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LV'; left; reflexivity).
  destruct DR as [DZ ST]. pose proof BI as (RBV & RBB & RPD). lay_openAG LAY.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SPs. pose proof (lag_Sb _ _ _ _ _ LAY) as SPb. unfold apart in SPs, SPb.
  open_DSTAGs ST. pose proof (lnag_pend _ LENS) as LNP.
  pose proof (@EM_of_groups wsG hsG lbG _ _ _ GA GD Gpend ltac:(geo_facts; lia)) as EMH.
  assert (SUB : sub_fp (Wem L lbG) (tfW L wsG hsG lbG lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (SUB2 : sub_fp [(lo, bv_unsigned (r_sp r) + -128); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] (tfW L wsG hsG lbG lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (AM : forall m', munch (Wem L lbG) m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m' (munch_weaken _ _ _ _ SUB MU') WM'). }
  unfold sb_room, Buf_size in ROOM.
  eapply evt_cut; [eapply (tfb_ssiteA RT AF Σ L LAY INs INb X last _ _ _ _ (wz (ds_bi_buf X)) m);
    [exact EMH| apply lo16_unsigned_wz| exact (deg_mi _ _ _ _ _ _ _ _ _ ENV)| apply munch_refl| apply wmono_refl| exact AM| exact RLA| exact RBV| lia| intros; apply ROOM; lia]|].
  intros ms' (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y17 & y28 & y29 & wbb & m1 & -> & MU1 & WM1 & MI1 & EMf & HBB).
  destruct (EM_to_groups _ _ _ _ _ _ _ _ _ EMf (le2_wz_mod _ _ HBB) eq_refl) as (HA & HD & HP). clear GA GD Gpend EMH.
  tr_groupsAGs MU1.
  assert (ST1 : DSTAGs haI bosegs m1 L (send_bits X (2 + last) 3) wsG hsG lbG).
  { rewrite send_bits_flat. cb_closeA HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY0. close_lens_sbF LENS. }
  clear HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead EMf.
  pose proof (AM m1 MU1 WM1) as HA1.
  assert (STK1 : stk bosegs m1 lo (bv_unsigned (r_sp r) + -128)) by exact (stk_wmono' m m1 _ _ (deg_stk _ _ _ _ _ _ _ _ _ ENV) WM1).
  unfold TFB_SC. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply evt_cut; [eapply (compress_block_specA RT AF Σ L (send_bits X (2 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
                             Z_STATIC_LTREE Z_STATIC_DTREE Z_STATIC_LTREE 1152 Z_STATIC_DTREE 120 lo)|].
  1:{ exact ST1. } 1:{ exact MI1. } 1:{ exact (af_client_consts RT AF Σ m1 HA1). } 1:{ exact HA1. } 1:{ exact (deg_low _ _ _ _ _ _ _ _ _ ENV). } 1:{ exact LV'. }
  1:{ rewrite EU. exact STK1. } 1:{ rewrite EU. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ eapply ct_readable_ro; [apply rod_static_ltree| lia]. } 1:{ eapply ct_readable_ro; [apply rod_static_dtree| lia]. }
  1:{ unfold Z_STATIC_LTREE; lia. } 1:{ unfold Z_STATIC_LTREE; lia. } 1:{ unfold Z_STATIC_DTREE; lia. } 1:{ unfold Z_STATIC_DTREE; lia. }
  1:{ reflexivity. } 1:{ reflexivity. }
  1:{ exact (shz_or_lits RT AF Σ _ _ 1152 acc_lits_static_ltree ltac:(unfold Z_STATIC_LTREE; lia) eq_refl eq_refl ltac:(lia)). } 1:{ lia. } 1:{ lia. }
  1:{ exact (shz_or_lits RT AF Σ _ _ 120 acc_lits_static_dtree ltac:(unfold Z_STATIC_DTREE; lia) eq_refl eq_refl ltac:(lia)). } 1:{ lia. } 1:{ lia. }
  1:{ intros i _. pose proof (TreesTab.static_ltree_fc_bound i). lia. } 1:{ intros i _. pose proof (TreesTab.static_dtree_fc_bound i). lia. }
  1:{ exact CBOK. } 1:{ rewrite send_bits_flat, P.Z_tr_cb3.upd4_lit_bufsize. lia. } 1:{ rewrite send_bits_flat, P.Z_tr_cb3.upd4_sym_next. lia. } 1:{ rewrite send_bits_flat, P.Z_tr_cb3.upd4_sym_next. lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  intros ms2 (u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & ST2).
  rewrite (ret_pc_even TFB_RC1) by (unfold TFB_RC1; lia). unfold TFB_RC1. rewrite EU in MU2, STK2.
  zstep. zstep.
  rewrite <- EY in ST2. eapply K.
  apply (tinvA_silent RT Σ0 L buf len last lo r me AF CTX Σ c X j m m2 Y j TI0).
  - eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB MU1)| exact (munch_weaken _ _ _ _ SUB2 MU2)].
  - exact (wmono_trans _ _ _ _ WM1 WM2).
  - exact MI2.
  - exact STK2.
  - split; [| exact ST2]. rewrite EY, (k_compress_block _ _ _ keeps_strm eq_refl), (k_send_bits _ _ _ keeps_strm eq_refl).
    eapply dzs_munch; [exact DZ| exact MU2| cbn [disjoint_from]; lia].
  - eapply rw_cells_transport; [eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| cbn [cells_size csize Nat.add disjoint_from]; lia]| exact MU2| exact WM2| cbn [cells_size csize Nat.add disjoint_from]; lia].
Qed.
End STAGE.
