(*         1.4 (B,           ): re-composed over g-residue         (        ): SHB in s5 at the stack_malloc call (s9 kept), ipro_wB binders permuted to the 1.4 homes, the frame chunk spb+304 (30 slots) for ipro_wC / wC0, 7160 -> 7176, the descriptor         ->        , 8 junk lists for iframeJ *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                       md5                                 ; global table                    (3 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_proA5.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_proA5.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_proA5.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_proA5.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 97a0615905ed4e5c9b5247c0f97e3e71 *)
(* [comment removed for export] *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeS2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflate_runA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA0.   (* [N6a]         P4: r9b's NEW (unit-d's W5B twin) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVF.  (* kit at zero: stack_malloc_contractF *)
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section IPRO5.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVF.stack_malloc_contractVF RT 0.
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem).
Variables (usp lo flush sf : Z) (sk : nat) (L : ilay) (s : inflate_state) (zc : ZCall) (rest0 : list byte) (hasw : bool).
Variable wb : Z.   (* [N4b-A] the call's window bits (ix_wb): the top's wbX (        P4: r9b's line, the merge skipped it) *)

Definition ipX (spb Fr : Z) : ictx :=
  mkIX L flush lo (arr_of_list (zc_input zc)) rest0 hasw m (wz usp) ra gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
       spb Fr (rt_live RT Σ) (rt_frames RT Σ) (rt_sp0 RT Σ) sf sk wb.   (* [N4a]; [N4b-A] the call's window bits, a parameter *)

Definition FRF (Fr : Z) : Prop :=
  0x5fc840 <= Fr /\ Fr mod 32 = 0 /\ Fr + 64 <= lo /\ (Fr + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr)
  /\ apart Fr 64 (il_As L) ZI_SIZE /\ apart Fr 64 (il_S L) 112 /\ (hasw = true -> apart Fr 64 (il_Aw L) (2 ^ is_wbits s)).   (* [N4a] *)

Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HA0 : ART RT Σ m.
Hypothesis MI0 : mem_inv bsegs m.
Hypothesis STK0 : stk bsegs m lo usp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis LOU : lo + 0x10300 <= usp.
Hypothesis USPH : usp + 16 <= 2^47.
Hypothesis USP16 : usp mod 16 = 0.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis USP0 : usp <= rt_sp0 RT Σ.
Hypothesis FRMAX : (length (rt_frames RT Σ) + 8 <= FRAMES_MAX)%nat.
Hypothesis LAY : ilay_okA haII L s.
Hypothesis ZS0 : izs haII bsegs m L (icall_of_zcall zc).
Hypothesis ST0 : IST haII bsegs m L s.
Hypothesis ZSH0 : zsh bsegs m (il_S L) 14.
Hypothesis IN0 : u8ro bsegs m (il_NI L) (av8 (arr_of_list (zc_input zc)) (arr_len (arr_of_list (zc_input zc)))).
Hypothesis OUT0 : u8arr bsegs m (il_NO L) (iout_bytes rest0 (icall_of_zcall zc) 0).
Hypothesis INAs : In (il_As L, ZI_SIZE) (rt_live RT Σ).
Hypothesis INsf : In (sf, sk) (rt_frames RT Σ).
Hypothesis SF1 : sf <= il_S L.
Hypothesis SF2 : il_S L + 112 <= sf + fs_size sk - 8.
Hypothesis INAw : hasw = true -> In (il_Aw L, 2 ^ is_wbits s) (rt_live RT Σ).   (* [N4a] was ZI_WIN *)
Hypothesis HWN : is_window_blk s <> None -> hasw = true.
Hypothesis HWBL : is_window_blk s <> None -> wb = is_wbits s.   (* [N4b-A] with a window the call bits are the window bits *)
Hypothesis MR : HEAD <= is_mode s <= SYNC.
Hypothesis BR : 0 <= is_bits s < 64.
Hypothesis HR : 0 <= is_hold s < 2^64.
Hypothesis RAI : 0 <= zlength (zc_input zc) < 2^31.
Hypothesis RAO : 0 <= zc_avail_out zc < 2^31.
Hypothesis RR0 : Z.of_nat (length rest0) = zc_avail_out zc.
Hypothesis RF : 0 <= flush <= 6.
Hypothesis XOK : forall spb Fr, (spb = usp - 672 \/ spb = usp - 688) -> spb mod 32 = 0 -> FRF Fr -> ix_ok (ipX spb Fr).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Lemma fresh_frame_apart : forall Σ1 (m1 : mem) Fr x,
  ART RT Σ1 m1 -> rt_frames RT Σ1 = (Fr, 0%nat) :: rt_frames RT Σ -> rt_live RT Σ1 = rt_live RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (Fr <= x < Fr + 64) /\ ~ (shad Fr <= x < shad Fr + 8).
Proof.
  intros Σ1 m1 Fr x HA1 FRS LV SP0 H.
  assert (INF : In (Fr, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS; left; reflexivity).
  pose proof (af_frames_range RT AF Σ1 m1 Fr 0 HA1 INF) as (F0 & F1 & F2 & F3). change (fs_size 0) with 64 in F1, F2, F3.
  pose proof (af_frames_align RT AF Σ1 m1 Fr 0 HA1 INF) as (F64 & FSEG).
  pose proof (af_fshadow_apart RT AF Σ1 m1 Fr 0 HA1 INF) as (S1 & S2). change (fs_size 0) with 64 in S1, S2.
  rewrite (shad_add Fr 64) in S1, S2 by lia. change (64 / 8) with 8 in S1, S2.
  pose proof (shad_range Fr ltac:(ul)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
  - split; ul.
  - pose proof (client_static_range x H). unfold shad, SHB in *. ul.
  - rewrite <- LV in Hin. split; [pose proof (F3 p k Hin); lia| pose proof (S1 p k Hin); lia].
  - assert (Hin1 : In (f, k) ([] ++ rt_frames RT Σ)) by exact Hin.
    pose proof (af_frames_disj RT AF Σ1 m1 Fr 0 f k [] (rt_frames RT Σ) HA1 ltac:(rewrite FRS; reflexivity) Hin1) as D. change (fs_size 0) with 64 in D.
    pose proof (fs_size_nonneg k). split; [lia|].
    pose proof (S2 f k ltac:(rewrite FRS; right; exact Hin)). lia.
  - assert (Hin1 : In (f, k) ([] ++ rt_frames RT Σ)) by exact Hin.
    pose proof (af_frames_disj RT AF Σ1 m1 Fr 0 f k [] (rt_frames RT Σ) HA1 ltac:(rewrite FRS; reflexivity) Hin1) as D. change (fs_size 0) with 64 in D.
    pose proof (fs_size_nonneg k).
    pose proof (af_fshadow_apart RT AF Σ1 m1 f k HA1 ltac:(rewrite FRS; right; exact Hin)) as (_ & T2).
    pose proof (T2 Fr 0%nat INF) as T. change (fs_size 0) with 64 in T. split; [lia|].

    pose proof (af_frames_align RT AF Σ1 m1 f k HA1 ltac:(rewrite FRS; right; exact Hin)) as (K64 & _).
    assert (E : (Fr + 64) / 8 = Fr / 8 + 8) by (replace (Fr + 64) with (Fr + 8 * 8) by lia; rewrite Z.div_add by lia; reflexivity).
    destruct D as [D|D].
    + pose proof (Z.div_le_mono (Fr + 64) f 8 ltac:(lia) D) as M. unfold shad in *. lia.
    + pose proof (Z.div_le_mono (f + fs_size k) Fr 8 ltac:(lia) D) as M. unfold shad in *. lia.
Qed.

Lemma rw_cells_CB0 : forall (m0 : mem) a, 0 <= a -> a <= 2^64 -> rw_cells bsegs m0 a [CB 0 []].
Proof.
  intros m0 a H0 H1. unfold rw_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize app length Z.of_nat Nat.add].
  split; [split; [split; [reflexivity| exact I]|]|].
  - unfold bytes_at. cbn [length Z.of_nat]. split; [lia|]. split; [lia|]. intros i Hi. cbn in Hi. lia.
  - unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

Ltac rw_join H1 H2 :=
  lazymatch type of H1 with rw_cells ?sg ?mm ?A ?cs1 => lazymatch type of H2 with rw_cells _ _ ?B ?cs2 =>
    let H := fresh "J" in
    assert (H : rw_cells sg mm A (cs1 ++ cs2))
      by (apply (proj2 (rw_cells_app mm A cs1 cs2)); split;
          [exact H1| let v := eval cbv in (Z.of_nat (cells_size cs1)) in change (Z.of_nat (cells_size cs1)) with v;
                     replace (A + v) with B by lia; exact H2]);
    clear H1 H2; cbn [app] in H; rename H into H1 end end.

Lemma ipro_cps : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp (wz TP_A) t0 t1 t2 s0 s1 (wz (il_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INFLATE m)))
    (fun cf => exists Σ1 spb Fr, ASTA RT Σ1 PMc (IHEAD RT (ipX spb Fr) (W0 s zc) Σ1) cf
        /\ ix_ok (ipX spb Fr) /\ IΣ RT (ipX spb Fr) Σ1
        /\ rt_frames RT Σ1 = (Fr, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ /\ rt_vsh RT Σ1 = rt_vsh RT Σ
        /\ rt_credit RT Σ1 = rt_credit RT Σ).
Proof.
  intros. intros T c Hc Hk.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & AwR). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R.
  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - USP16; Z.div_mod_to_equations; lia).
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m HA0).

  assert (MID : forall (spb : Z) (m1 : mem) (a1' : word) (js jg : list byte),
    (spb = usp - 672 \/ spb = usp - 688) -> spb mod 32 = 0 ->
    munch [(spb, usp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo spb ->
    rw_cells bsegs m1 spb [CB 568 js] -> rw_cells bsegs m1 (spb + 568) [CB (Z.to_nat (usp + -104 - (spb + 568))) jg] ->
    rw_cells bsegs m1 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    forall cf, ASTA RT Σ PMc (eq (entry_st (wz IPRO_RA1) (wz spb) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spb) (wz 64) a1' (wz 1) a3 a4 a5 a6 a7
                                   (wz (il_S L)) (wz flush) s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (e_stack_malloc 0) m1)) cf ->
    realizes bsegs cf T).
  { intros spb m1 a1' js jg HSPB SPB32 MU1 WM1 MI1 ST1 SL1 GAP1 SAV1 cf Hcf. clear A32.
    assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 spb HA0 ltac:(ul)); [| exact WM1]. intros a Ha. apply MU1. cbn [outside]. split; [| exact I].
      intros R. apply Ha. left. ul. }
    eapply (cps_realizes bsegs _ _ _ cf).
    { eapply (SM0 Σ PMc (wz IPRO_RA1) (wz spb) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spb) (wz 64) a1' (wz 1) a3 a4 a5 a6 a7
                (wz (il_S L)) (wz flush) s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo FDO MST); try reflexivity.
      - left; reflexivity.
      - unfold FRAMES_MAX in *. lia.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUB. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|]. clear - SPB32. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & Fr & Hc2 & FRS1 & LV1 & SP1 & VS1 & CR1 & F0' & F64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2'). clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & ->).
    rewrite EUB in ST2, PR2.
    change (fs_size 0) with 64 in WF2, WS2. change (64 - 8) with 56 in WF2. change (64 / 8) with 8 in WS2.
    assert (INF : In (Fr, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 Fr 0 ART2 INF) as (_ & FR1' & _ & FRA). change (fs_size 0) with 64 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_align RT AF Σ1 m2 Fr 0 ART2 INF) as (_ & FSEG).
    pose proof (af_frames_hi RT AF Σ1 m2 Fr 0 ART2 INF) as FPL. change (fs_size 0) with 64 in FPL.
    pose proof (af_fshadow_apart RT AF Σ1 m2 Fr 0 ART2 INF) as (FSA & FSF). change (fs_size 0) with 64 in FSA, FSF.
    rewrite (shad_add Fr 64) in FSA, FSF by lia. change (64 / 8) with 8 in FSA, FSF.
    pose proof (FSF Fr 0%nat INF) as SEPH. change (fs_size 0) with 64 in SEPH.
    pose proof (shad_range Fr ltac:(ul)) as SRF. pose proof (shad_range (il_S L) ltac:(lia)) as SRS. unfold SHB, K_HIGH_SHADOW_hi in SRF, SRS.

    assert (HF : FRF Fr).
    { split; [ul|]. split; [clear - F64; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [exact FPL|].
      split; [unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart; rewrite <- LV1 in INAs; pose proof (FRA _ _ INAs); lia|].
      split.
      - assert (Hin1 : In (sf, sk) ([] ++ rt_frames RT Σ)) by exact INsf.
        pose proof (af_frames_disj RT AF Σ1 m2 Fr 0 sf sk [] (rt_frames RT Σ) ART2 ltac:(rewrite FRS1; reflexivity) Hin1) as D.
        change (fs_size 0) with 64 in D. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart. lia.
      - intros HW. pose proof (INAw HW) as INW. rewrite <- LV1 in INW. pose proof (FRA _ _ INW). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart. lia. }
    pose proof (XOK spb Fr HSPB SPB32 HF) as XO.
    assert (HS : IΣ RT (ipX spb Fr) Σ1) by (unfold IΣ; cbn [ix_live ix_frames ix_cfr ix_Fr ix_sp0 ipX]; unfold ix_frames; cbn [ix_Fr ix_cfr ipX]; split; [exact LV1| split; [exact FRS1| exact SP1]]).

    set (AC := aclient (rt_live RT Σ) (rt_frames RT Σ) usp).
    assert (ACL : forall x, AC x -> usp <= x \/ x < lo).
    { intros x Hx. exact (aclient_low' RT AF Σ m _ _ usp lo x HA0 LOW (fun e H => H) (fun e H => H) Hx). }
    assert (AG01 : agree_on AC m m1).
    { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [| exact I]. destruct (ACL x Hx); lia. }
    assert (AG12 : agree_on AC m1 m2).
    { apply (agree_of_pres _ _ _ _ _ _ PR2). intros x Hx. apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact Hx| intros e He; exact He| intros e He; exact He| lia]. }

    destruct (wr_at_rw_CB m2 Fr 24 (wr_at_sub m2 Fr 56 Fr 24 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
    destruct (wr_at_rw_CB m2 (Fr + 32) 4 (wr_at_sub m2 Fr 56 (Fr + 32) 4 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (hb & HBUF).
    destruct (wr_at_rw_CB m2 (shad Fr) 8 WS2 ltac:(lia)) as (js8 & SHF).
    change (Z.to_nat 24) with 24%nat in HDR. change (Z.to_nat 4) with 4%nat in HBUF. change (Z.to_nat 8) with 8%nat in SHF.
    assert (STKL : forall y, spb <= y < usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) spb y) by (intros y Hy; left; ul).
    assert (SL2 : rw_cells bsegs m2 spb [CB 568 js]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SL1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL. cbn [cells_size csize Nat.add] in Hy. lia. }
    assert (GAP2 : rw_cells bsegs m2 (spb + 568) [CB (Z.to_nat (usp + -104 - (spb + 568))) jg]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ GAP1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL. cbn [cells_size csize Nat.add] in Hy. lia. }
    assert (SAV2 : rw_cells bsegs m2 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SAV1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL. unfold isaved_regs in Hy. cbn [cells_size csize Nat.add] in Hy. lia. }
    apply (rw_cells_split_CB bsegs _ _ [] 568 _ [] [304; 240; 16; 8]%nat) in SL2; [| reflexivity]. cbn [mk_CB_cells app] in SL2.
    assert (SLx : exists ja jb jc jd, rw_cells bsegs m2 spb [CB 304 ja; CB 240 jb; CB 16 jc; CB 8 jd]) by (do 4 eexists; exact SL2).
    clear SL2. destruct SLx as (ja & jb & jc & jd & SLa).
    change [CB 304 ja; CB 240 jb; CB 16 jc; CB 8 jd] with ([CB 304 ja] ++ ([CB 240 jb] ++ ([CB 16 jc] ++ [CB 8 jd]))) in SLa.
    apply rw_cells_app in SLa as (SLa & SLb). cbn [cells_size csize Nat.add] in SLb. change (Z.of_nat 304) with 304 in SLb.
    apply rw_cells_app in SLb as (SLb & SLc). cbn [cells_size csize Nat.add] in SLc. replace (spb + 304 + Z.of_nat 240) with (spb + 544) in SLc by lia.
    apply rw_cells_app in SLc as (SLc & SLd). cbn [cells_size csize Nat.add] in SLd. replace (spb + 544 + Z.of_nat 16) with (spb + 560) in SLd by lia.
    apply (rw_cells_split_CB bsegs _ _ [] 240 _ [] (repeat 8%nat 30)) in SLb; [| reflexivity]. cbn [mk_CB_cells app repeat] in SLb.

    eapply (cps_realizes bsegs _ _ T cf2). 2: exact Hc2'.
    { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
      exact (ipro_wB usp spb Fr (il_S L) flush jh js8 jd gp (wz TP_A) w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 s8 s4 s10 s9 s7 s6 s11 w3 w4 w5 w6 F2 fc m2
               ltac:(ul) F64 FPL ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) HDR SHF SLd MI2). }
    cbv beta. intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & y12 & y13 & -> & MU3 & WM3 & MI3 & HDR3 & SHF3 & SLd3) & Hc3'). clear Hc3.
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 ltac:(rewrite SP1; exact LOW) MU3 WM3).
      apply wclient_cons; [intros x Hx; right; right; right; left; exists Fr, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
      apply wclient_cons; [intros x Hx; right; right; right; right; exists Fr, 0%nat; split; [exact INF| change (fs_size 0) with 64; rewrite (shad_add Fr 64) by lia; change (64 / 8) with 8; lia]|].
      apply wclient_cons; [intros x Hx; left; ul| apply wclient_nil]. }
    assert (AG23 : agree_on AC m2 m3).
    { apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [outside].
      destruct (fresh_frame_apart Σ1 m2 Fr x ART2 FRS1 LV1 SP1 Hx) as [N1 N2]. destruct (ACL x Hx) as [K|K]; clear - N1 N2 K HSPB LOU; repeat split; lia. }
    assert (AG03 : agree_on AC m m3) by (eapply agree_trans; [eapply agree_trans; [exact AG01| exact AG12]| exact AG23]).
    assert (AGiv : forall lo' hi', (forall y, lo' <= y < hi' -> AC y) -> 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m m3).
    { intros lo' hi' H H0 H1 y Hy. apply AG03. rewrite wa_unsigned by lia. apply H. exact Hy. }

    pose proof XO as XO'. ix_open XO'. clear XO'.
    cbn [ipX ix_lo ix_spb ix_sp ix_sp0 ix_L ix_Fr ix_live ix_input ix_rest0 ix_hasw] in XSt, XAs, XNi, XNo, XLay, XFr.
    destruct XLay as (_ & _ & SLO & _). destruct XFr as (_ & _ & FLO & _). clear FPL.
    rewrite EUSP in XSt.
    destruct (xo_nich _ XO) as (pi & ki & INi & Hi1 & Hi2 & _). destruct (xo_noch _ XO) as (po & ko & INo & Ho1 & Ho2 & _).
    cbn [ipX ix_lo ix_spb ix_sp ix_sp0 ix_L ix_Fr ix_live ix_input ix_rest0 ix_hasw] in INi, Hi1, Hi2, INo, Ho1, Ho2.
    assert (ACi : forall y, il_NI L <= y < il_NI L + arr_len (arr_of_list (zc_input zc)) -> AC y).
    { intros y Hy. unfold AC. right; right; left. exists pi, ki. split; [exact INi| lia]. }
    assert (ACo : forall y, il_NO L <= y < il_NO L + Z.of_nat (length rest0) -> AC y).
    { intros y Hy. unfold AC. destruct INo as [INo | ((fo & kfo & INfo & FO1 & FO2) & _ & _)].   (* n = 0: chunk or frame slot *)
      - right; right; left. exists po, ko. split; [exact INo| lia].
      - right; right; right; left. exists fo, kfo. split; [exact INfo| lia]. }
    assert (ACs : forall y, il_S L <= y < il_S L + 112 -> AC y).
    { intros y Hy. unfold AC. right; right; right; left. exists sf, sk. split; [exact INsf| lia]. }
    assert (ACsh : forall y, shad (il_S L) <= y < shad (il_S L) + 14 -> AC y).
    { intros y Hy. unfold AC. do 4 right. exists sf, sk. split; [exact INsf|].
      pose proof (shad_mono sf (il_S L) SF1). pose proof (shad_mono (il_S L + 112) (sf + fs_size sk) ltac:(lia)).
      rewrite (shad_add (il_S L) 112) in * by lia. change (112 / 8) with 14 in *. lia. }
    assert (ACst : forall y, in_iblocks L s y -> AC y).
    { intros y [Hy|[NE Hy]]; unfold AC; right; right; left;
        [exists (il_As L), ZI_SIZE; split; [exact INAs| exact Hy]| exists (il_Aw L), (2 ^ is_wbits s); split; [exact (INAw (HWN NE))| exact Hy]]. }   (* [N4a] *)

    assert (ZS3 : izs haII bsegs m3 L (icall_of_zcall zc)) by (apply (izs_agree haII bsegs m m3 L _ ZS0); apply AGiv; [exact ACs| lia| lia]).
    assert (ST3 : IST haII bsegs m3 L s).
    { apply (IST_agree haII bsegs m m3 L s ST0). intros y Hy. apply AG03.
      assert (Ry : 0 <= y < 2^64) by (destruct Hy as [Hy|[NE Hy]]; [lia| destruct (AwR NE) as (W1 & _ & W3); lia]).
      rewrite wa_unsigned by exact Ry. exact (ACst y Hy). }
    assert (ZSH3 : zsh bsegs m3 (il_S L) 14).
    { apply (zsh_agree bsegs m m3 _ _ ZSH0). intros y Hy. apply AG03. rewrite wa_unsigned by lia. apply ACsh. exact Hy. }
    assert (IN3 : u8ro bsegs m3 (il_NI L) (av8 (arr_of_list (zc_input zc)) (arr_len (arr_of_list (zc_input zc))))).
    { eapply bytes_at_agree; [exact IN0|]. rewrite av8_length, Z2Nat.id by lia. apply AGiv; [exact ACi| lia| lia]. }
    assert (OUT3 : u8arr bsegs m3 (il_NO L) (iout_bytes rest0 (icall_of_zcall zc) 0)).
    { eapply u8arr_agree; [exact OUT0|]. rewrite (Z_infl_defs.iout_bytes_length rest0 (icall_of_zcall zc) 0) by lia. apply AGiv; [exact ACo| lia| lia]. }
    destruct ZS3 as (p1 & p2 & dt & p3 & resv & CELLS3).
    destruct ST3 as [GA3 GT3 Gl3 Gw3 Gc3 Gwin3 ARRS LAY3]. unfold isA in GA3.
    assert (SAV3 : rw_cells bsegs m3 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact SAV2| exact MU3| exact WM3|]. unfold isaved_regs. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (GAP3 : rw_cells bsegs m3 (spb + 568) [CB (Z.to_nat (usp + -104 - (spb + 568))) jg]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact GAP2| exact MU3| exact WM3|]. cbn [cells_size csize disjoint_from].
      rewrite Nat.add_0_r, Z2Nat.id by lia. lia. }
    assert (HBUF3 : rw_cells bsegs m3 (Fr + 32) [CB 4 hb]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact HBUF| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (SLa3 : rw_cells bsegs m3 spb [CB 304 ja]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact SLa| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    pose proof (rw_cells_transport bsegs _ m2 m3 _ _ SLb MU3 WM3 ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)) as SLb3.
    assert (SLc3 : rw_cells bsegs m3 (spb + 544) [CB 16 jc]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact SLc| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (STK3 : stk bsegs m3 lo spb) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn [disjoint_from]; lia]).

    assert (INAs1 : In (il_As L, 7176) (rt_live RT Σ1)) by (rewrite LV1; exact INAs).
    assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
    eapply (cps_realizes bsegs _ _ T cf3). 2: exact Hc3'.
    { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
      (* [NULL] pc-inflate             next_in = NULL with no input walks OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA0.ipro_wC0 (the beqz on next_in taken
         to the avail_in check); otherwise ipro_wC as before *)
      destruct XNi as [[NIP|(NIZ & NINZ)] XNi'].
      -      eapply (ipro_wC RT AF usp spb Fr lo flush L s (icall_of_zcall zc) p1 p2 p3 dt resv);
        [exact LOS| lia| ul| ul| exact F0'| exact FLO| exact LAY| exact SLO| lia
        | cbn [icall_of_zcall ic_next_in]; ul| cbn [icall_of_zcall ic_next_out]; ul
        | exact MR| exact MI3| exact ART3| exact LOW1| exact INAs1| exact CELLS3| exact ZSH3| exact GA3| exact SLb3]. - eapply (ipro_wC0 RT AF usp spb Fr lo flush L s (icall_of_zcall zc) p1 p2 p3 dt resv);   (* [N6a]         P4: unit-d's W5B ipro_wC0 *)
        [exact LOS| lia| ul| ul| exact F0'| exact FLO| exact LAY| exact SLO| lia
        | cbn [icall_of_zcall ic_next_in]; lia| cbn [icall_of_zcall ic_avail_in]; rewrite arr_len_of_list in NINZ; exact NINZ
        | cbn [icall_of_zcall ic_next_out]; ul
        | exact MR| exact MI3| exact ART3| exact LOW1| exact INAs1| exact CELLS3| exact ZSH3| exact GA3| exact SLb3]. }
    cbv beta. intros cf4 Hc4.
    destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & (m4 & z10 & z11 & z12 & z13 & -> & MU4 & WM4 & MI4 & CELLS4 & ZSH4 & GA4 & SLb4) & Hc4'). clear Hc4.
    assert (ART4 : ART RT Σ1 m4).
    { apply (ART_of_munch RT AF Σ1 m3 m4 _ lo ART3 LOW1 MU4 WM4).
      apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact INAs1| clear - Hx; lia]|].
      apply wclient_cons; [intros x Hx; left; clear - Hx XSt USPH HSPB; unfold USTACK_TOP; lia| apply wclient_nil]. }
    assert (WINF : is_window_blk s <> None -> 0 < il_Aw L /\ il_Aw L + iwsz s <= lo /\ apart (il_As L) ZI_SIZE (il_Aw L) (iwsz s)).   (* [N4a] *)
    { intros NE. pose proof (xo_win _ XO (HWN NE)) as (W1 & _ & W3 & _). pose proof (xo_sw _ XO (HWN NE)) as W4.
      cbn [ipX ix_lo ix_L ix_wb] in W1, W3, W4. rewrite (HWBL NE) in W3, W4. split; [exact W1| split; [exact W3| exact W4]]. }
    assert (GT4 : isT bsegs m4 L s) by (eapply (isT_munch bsegs m3 m4 L s); [exact GT3| exact MU4| cbn [disjoint_from]; lia]).
    assert (Gl4 : ilens bsegs m4 L s) by (eapply (ilens_munch bsegs m3 m4 L s); [exact Gl3| exact MU4| cbn [disjoint_from]; lia]).
    assert (Gw4 : iwork bsegs m4 L s) by (eapply (iwork_munch bsegs m3 m4 L s); [exact Gw3| exact MU4| cbn [disjoint_from]; lia]).
    assert (Gc4 : icodes bsegs m4 L s) by (eapply (icodes_munch bsegs m3 m4 L s); [exact Gc3| exact MU4| cbn [disjoint_from]; lia]).
    assert (Gwin4 : iwin bsegs m4 L s).
    { eapply (iwin_munch bsegs m3 m4 L s); [exact Gwin3| exact MU4|]. intros NE. destruct (WINF NE) as (W1 & W3 & W4). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in W4. cbn [disjoint_from]. lia. }
    assert (IN4 : u8ro bsegs m4 (il_NI L) (av8 (arr_of_list (zc_input zc)) (arr_len (arr_of_list (zc_input zc))))).
    { eapply u8ro_transport; [exact IN3| exact MU4|]. rewrite av8_length, Z2Nat.id by lia. cbn [disjoint_from]. pose proof (xo_is _ XO) as SEP. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in SEP. cbn [ipX ix_L ix_input] in SEP. lia. }
    assert (OUT4 : u8arr bsegs m4 (il_NO L) (iout_bytes rest0 (icall_of_zcall zc) 0)).
    { eapply u8arr_transport; [exact OUT3| exact MU4| exact WM4|]. rewrite (Z_infl_defs.iout_bytes_length rest0 (icall_of_zcall zc) 0) by lia.
      cbn [disjoint_from]. pose proof (xo_os _ XO) as SEP. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in SEP. cbn [ipX ix_L ix_rest0] in SEP. lia. }
    pose proof HF as (_ & _ & _ & _ & SEPA & SEPS & _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in SEPA, SEPS.
    assert (HDR4 : rw_cells bsegs m4 Fr [C8 (wz 1102416563); C8 (wz 0x16ed7); C8 (wz ZA_INFLATE)]).
    { eapply (rw_cells_transport bsegs _ m3 m4); [exact HDR3| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (SHF4 : rw_cells bsegs m4 (shad Fr) ifake_sh).
    { eapply (rw_cells_transport bsegs _ m3 m4); [exact SHF3| exact MU4| exact WM4|]. unfold ifake_sh. cbn [cells_size csize Nat.add disjoint_from].
      pose proof (FSA _ _ INAs1) as K. clear - K SRF XSt LOS. lia. }
    assert (HBUF4 : rw_cells bsegs m4 (Fr + 32) [CB 4 hb]).
    { eapply (rw_cells_transport bsegs _ m3 m4); [exact HBUF3| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (SAV4 : rw_cells bsegs m4 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { eapply (rw_cells_transport bsegs _ m3 m4); [exact SAV3| exact MU4| exact WM4|]. unfold isaved_regs. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (GAP4 : rw_cells bsegs m4 (spb + 568) [CB (Z.to_nat (usp + -104 - (spb + 568))) jg]).
    { eapply (rw_cells_transport bsegs _ m3 m4); [exact GAP3| exact MU4| exact WM4|]. cbn [cells_size csize disjoint_from]. rewrite Nat.add_0_r, Z2Nat.id by lia. lia. }
    assert (SLa4 : rw_cells bsegs m4 spb [CB 304 ja]).
    { eapply (rw_cells_transport bsegs _ m3 m4); [exact SLa3| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (SLc4 : rw_cells bsegs m4 (spb + 544) [CB 16 jc]).
    { eapply (rw_cells_transport bsegs _ m3 m4); [exact SLc3| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (SLd4 : rw_cells bsegs m4 (spb + 560) [C8 (wz Fr)]).
    { eapply (rw_cells_transport bsegs _ m3 m4); [exact SLd3| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (STK4 : stk bsegs m4 lo spb) by (eapply stk_transport_disjoint; [exact STK3| exact MU4| exact WM4| cbn [disjoint_from]; lia]).
    clear GT3 Gl3 Gw3 Gc3 Gwin3 IN3 OUT3 HDR3 SHF3 HBUF3 SAV3 GAP3 SLa3 SLc3 SLd3 STK3 CELLS3 ZSH3 GA3 SLb3.

    apply (rw_cells_split_CB bsegs _ _ [] 304 _ [] (repeat 8%nat 38)) in SLa4; [| reflexivity]. cbn [mk_CB_cells app repeat] in SLa4.
    apply (rw_cells_split_CB bsegs _ _ [] 16 _ [] [8; 8]%nat) in SLc4; [| reflexivity]. cbn [mk_CB_cells app] in SLc4.
    rw_join SLc4 SLd4. rw_join SLb4 SLc4. rw_join SLa4 SLb4. rename SLa4 into FR4.

    eapply (cps_realizes bsegs _ _ T cf4). 2: exact Hc4'.
    { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
      eapply (ipro_wD0 RT AF usp spb Fr lo flush L (iset_mode s (mode_td (is_mode s))) (icall_of_zcall zc) p1 p2 p3 dt resv);   (* [NULL]         P4: r9b's l.379, unit-d's W5B ipro_wD0 *)
        [exact LOS| lia| ul| ul| exact F0'| exact FLO| lia| exact LAY| exact SLO| lia
        | cbn [icall_of_zcall ic_next_in]; ul| cbn [icall_of_zcall ic_next_out]; ul
        | cbn [icall_of_zcall ic_avail_in]; lia| cbn [icall_of_zcall ic_avail_out]; lia| exact BR| exact HR
        | exact MI4| exact ART4| exact LOW1| exact INAs1| exact CELLS4| exact ZSH4| exact GA4| exact FR4]. }
    cbv beta. intros cf5 Hc5.
    destruct (ASTA_unpack RT Σ1 _ _ cf5 Hc5) as (ms5 & (m5 & v10 & v11 & v12 & v13 & v14 & v16 & -> & MU5 & WM5 & MI5 & CELLS5 & ZSH5 & GA5 & FR5) & Hc5'). clear Hc5.
    assert (ART5 : ART RT Σ1 m5).
    { apply (ART_of_munch RT AF Σ1 m4 m5 _ lo ART4 LOW1 MU5 WM5). apply wclient_cons; [intros x Hx; left; clear - Hx XSt USPH HSPB; unfold USTACK_TOP; lia| apply wclient_nil]. }
    assert (GT5 : isT bsegs m5 L s) by (eapply (isT_munch bsegs m4 m5 L s); [exact GT4| exact MU5| cbn [disjoint_from]; lia]).
    assert (Gl5 : ilens bsegs m5 L s) by (eapply (ilens_munch bsegs m4 m5 L s); [exact Gl4| exact MU5| cbn [disjoint_from]; lia]).
    assert (Gw5 : iwork bsegs m5 L s) by (eapply (iwork_munch bsegs m4 m5 L s); [exact Gw4| exact MU5| cbn [disjoint_from]; lia]).
    assert (Gc5 : icodes bsegs m5 L s) by (eapply (icodes_munch bsegs m4 m5 L s); [exact Gc4| exact MU5| cbn [disjoint_from]; lia]).
    assert (Gwin5 : iwin bsegs m5 L s).
    { eapply (iwin_munch bsegs m4 m5 L s); [exact Gwin4| exact MU5|]. intros NE. destruct (WINF NE) as (W1 & W3 & W4). cbn [disjoint_from]. lia. }
    assert (IN5 : u8ro bsegs m5 (il_NI L) (av8 (arr_of_list (zc_input zc)) (arr_len (arr_of_list (zc_input zc))))).
    { eapply u8ro_transport; [exact IN4| exact MU5|]. rewrite av8_length, Z2Nat.id by lia. cbn [disjoint_from]. lia. }
    assert (OUT5 : u8arr bsegs m5 (il_NO L) (iout_bytes rest0 (icall_of_zcall zc) 0)).
    { eapply u8arr_transport; [exact OUT4| exact MU5| exact WM5|]. rewrite (Z_infl_defs.iout_bytes_length rest0 (icall_of_zcall zc) 0) by lia. cbn [disjoint_from]. lia. }
    assert (HDR5 : rw_cells bsegs m5 Fr [C8 (wz 1102416563); C8 (wz 0x16ed7); C8 (wz ZA_INFLATE)]).
    { eapply (rw_cells_transport bsegs _ m4 m5); [exact HDR4| exact MU5| exact WM5|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (SHF5 : rw_cells bsegs m5 (shad Fr) ifake_sh).
    { eapply (rw_cells_transport bsegs _ m4 m5); [exact SHF4| exact MU5| exact WM5|]. unfold ifake_sh. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (HBUF5 : rw_cells bsegs m5 (Fr + 32) [CB 4 hb]).
    { eapply (rw_cells_transport bsegs _ m4 m5); [exact HBUF4| exact MU5| exact WM5|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (SAV5 : rw_cells bsegs m5 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { eapply (rw_cells_transport bsegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. unfold isaved_regs. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (GAP5 : rw_cells bsegs m5 (spb + 568) [CB (Z.to_nat (usp + -104 - (spb + 568))) jg]).
    { eapply (rw_cells_transport bsegs _ m4 m5); [exact GAP4| exact MU5| exact WM5|]. cbn [cells_size csize disjoint_from]. rewrite Nat.add_0_r, Z2Nat.id by lia. lia. }
    assert (STK5 : stk bsegs m5 lo spb) by (eapply stk_transport_disjoint; [exact STK4| exact MU5| exact WM5| cbn [disjoint_from]; lia]).

    apply Hk. exists Σ1, spb, Fr. split; [| split; [exact XO| split; [exact HS| split; [exact FRS1| split; [exact LV1| split; [exact SP1| split; [exact VS1| exact CR1]]]]]]].
    apply (ASTA_conseq RT Σ1 _ _ _ cf5 Hc5'). intros ms <-.
    eapply IHEAD_intro; try reflexivity.
    - apply (IMEMg_intro iframeJ); cbn [ix_spb ix_L ix_flush ix_Fr ix_sp ix_lo ix_rest0 ix_input ix_m0 ix_live ix_cfr ipX w_r w_s w_c W0].
      + do 8 eexists. unfold r_load in FR5. cbn [icall_of_zcall ic_next_in ic_avail_in ic_next_out ic_avail_out] in FR5. ired_in FR5.
        cbn [ir_ret]. unfold Z_OK. exact FR5.
      + unfold isaved. cbn [ix_sp ix_spb ipX]. rewrite EUSP. split; [exact SAV5| exists jg; exact GAP5].
      + unfold ifake. cbn [ix_Fr ipX]. split; [exact HDR5| split; [exists hb; exact HBUF5| exact SHF5]].
      + exact STK5.
      + exists p1, p2, dt, p3, resv. exact CELLS5.
      + unfold s_entry. unfold mode_td in GA5.
        destruct (is_mode s =? TYPE); (constructor; [exact GA5| exact GT5| exact Gl5| exact Gw5| exact Gc5| exact Gwin5| exact ARRS| exact LAY]).
      + exact ZSH5.
      + unfold iin. cbn [ix_L ix_input ipX]. exact IN5.
      + unfold iout. cbn [ir_put]. exact OUT5.
      + exact MI5.
      + assert (OUTS : forall x, AC x -> ~ (il_As L <= x < il_As L + 7176) ->
                   outside [(spb, spb + 568)] x /\ outside [(il_As L + 8, il_As L + 12); (spb + 304, spb + 544)] x).
        { intros x Hx Ho. destruct (ACL x Hx) as [K|K]; clear - K Ho HSPB XSt; cbn [outside]; repeat split; lia. }
        intros a Ha. unfold CP in Ha. cbn [ix_live ix_cfr ix_sp ix_W ix_L ix_rest0 ipX] in Ha. rewrite EUSP in Ha. destruct Ha as [Ha Ho].
        unfold ix_W in Ho. cbn [ix_L ix_rest0 ipX outside] in Ho.
        destruct (OUTS _ Ha ltac:(clear - Ho; lia)) as [O5 O4]. rewrite (MU5 a O5), (MU4 a O4). apply AG03. exact Ha.
      + eapply wmono_trans; [exact WM1|]. eapply wmono_trans; [exact WM2|]. eapply wmono_trans; [exact WM3|]. eapply wmono_trans; [exact WM4| exact WM5].
    - exact ART5. }

  destruct A32 as [A32|A32].
  - pose proof (ipro_wA0 usp lo (il_S L) flush ra gp (wz TP_A) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  STK0 ltac:(lia) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes bsegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hc).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & j & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1 W.
    change (C8 (wz 0) :: CB 560 j :: isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      with (([] ++ [C8 (wz 0); CB 560 j] ++ []) ++ isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in FR1.
    apply rw_cells_app in FR1 as (FRa & SAV1). cbn [cells_size csize Nat.add app] in SAV1. replace (usp + -672 + Z.of_nat 568) with (usp + -104) in SAV1 by lia.
    apply (rw_cells_merge bsegs m1 _ [] [C8 (wz 0); CB 560 j] []) in FRa. cbn [app cells_size csize cells_bytes cbytes Nat.add] in FRa.
    replace (usp - 672) with (usp + -672) in MU1 by lia.
    apply (MID (usp + -672) m1 a1' _ [] ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 FRa); [| exact SAV1| exact Hc1'].
    replace (Z.to_nat (usp + -104 - (usp + -672 + 568))) with 0%nat by lia. apply rw_cells_CB0; ul.
  - pose proof (ipro_wA16 usp lo (il_S L) flush ra gp (wz TP_A) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  STK0 ltac:(lia) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes bsegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hc).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & jg0 & j & jg & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1 W.
    change (CB 16 jg0 :: C8 (wz 0) :: CB 544 j :: CB 16 jg :: isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      with (([] ++ [CB 16 jg0; C8 (wz 0); CB 544 j] ++ []) ++ ([CB 16 jg] ++ isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) in FR1.
    apply rw_cells_app in FR1 as (FRa & FR1). cbn [cells_size csize Nat.add] in FR1. replace (usp + -688 + Z.of_nat 568) with (usp + -688 + 568) in FR1 by lia.
    apply rw_cells_app in FR1 as (GAP1 & SAV1). cbn [cells_size csize Nat.add app] in SAV1. replace (usp + -688 + 568 + Z.of_nat 16) with (usp + -104) in SAV1 by lia.
    apply (rw_cells_merge bsegs m1 _ [] [CB 16 jg0; C8 (wz 0); CB 544 j] []) in FRa. cbn [app cells_size csize cells_bytes cbytes Nat.add] in FRa.
    replace (usp - 688) with (usp + -688) in MU1 by lia.
    apply (MID (usp + -688) m1 a1' _ jg ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 FRa); [| exact SAV1| exact Hc1'].
    replace (Z.to_nat (usp + -104 - (usp + -688 + 568))) with 16%nat by lia. exact GAP1.
Qed.
End IPRO5.
