(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/DAA_Disp.v md5                                 ; global table               (1 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* unit-d            a14 deflate strategy dispatch (gzio route, all 5 strategies) 1.4: frame 336, the 1.4 call posts; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_Disp.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): GzDAA/DAA_Disp.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 9d7358539d8e2149502479dbe21c6935 *)
(** * GzDAA.DAA_Disp: deflate()'s strategy dispatch for every strategy 0..4, on gzio's ASan image (gzio P2a)

    Tier 1's [A.Zg_defl_blocks2A.defl_run1G2] takes strategies 0 and 1 only.  [defl_run1G4] adds the calls of
    deflate_huff at         (Z_HUFFMAN_ONLY, [DKHUG]) and deflate_rle at         (Z_RLE, [DKRLG]); Z_FIXED (4)
    takes the configuration table's function, as strategies 0 and 1 do.  [defl_huffretG] / [defl_rleretG] take
    the two calls' return sites (       ,        ) to the common one at         ([A.Zg_defl_blocksA.DKSRG]).
    The plain twin is [GzDA.DA_Run4]'s dispatch. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_blocksA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_iface2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_blocks2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_Iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_HfModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_RlModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section DISP4.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(** the state at deflate_huff's call (       , back at        ) *)
Definition DKHUG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y9 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz (symaddr (Symbols.Asan.s_deflate + 0x2188)%Z)) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) y12
                         y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_DEFLATE_HUFF) fc None m (seg_rom asegs)).

(** the state at deflate_rle's call (       , back at        ) *)
Definition DKRLG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y9 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz (symaddr (Symbols.Asan.s_deflate + 0x21c8)%Z)) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) y12
                         y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_DEFLATE_RLE) fc None m (seg_rom asegs)).

(** back from deflate_huff at         / from deflate_rle at        , the block state in a0 *)
Definition DKHURG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X1 (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz (symaddr (Symbols.Asan.s_deflate + 0x2188)%Z)) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (bs_code b)) y11 y12
                         y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Asan.s_deflate + 0x2188)%Z)) fc None m (seg_rom asegs)).

Definition DKRLRG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X1 (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz (symaddr (Symbols.Asan.s_deflate + 0x21c8)%Z)) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (bs_code b)) y11 y12
                         y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Asan.s_deflate + 0x21c8)%Z)) fc None m (seg_rom asegs)).

Lemma defl_huffretG : forall Σ c (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state),
  DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X1 b -> DKHURG Σ c Q X1 b.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X1 b K. unfold DKHURG. intros F fc. intros until j152. intros m DI0.
  zstep. unfold DKSRG in K. eapply K. exact DI0.
Qed.

Lemma defl_rleretG : forall Σ c (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state),
  DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X1 b -> DKRLRG Σ c Q X1 b.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X1 b K. unfold DKRLRG. intros F fc. intros until j152. intros m DI0.
  zstep. unfold DKSRG in K. eapply K. exact DI0.
Qed.

(** [defl_run1G2] for every strategy 0..4 *)
Lemma defl_run1G4 : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) (x10 : word),
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  (ds_level X = 0 -> DKSTG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X) ->
  (1 <= ds_level X -> ds_strategy X = 2 -> DKHUG Σ c Q X) ->
  (1 <= ds_level X -> ds_strategy X = 3 -> DKRLG Σ c Q X) ->
  (1 <= ds_level X <= 3 -> ds_strategy X <> 2 -> ds_strategy X <> 3 -> DKFAG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X) ->
  (4 <= ds_level X -> ds_strategy X <> 2 -> ds_strategy X <> 3 -> DKSLG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X) ->
  DKG RT Σ0 L wsG hsG lbG flush rest0 lo r me (symaddr (Symbols.Asan.s_deflate + 0x213c)%Z) Σ c Q x10 X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X x10 LV SG KST KHU KRL KFA KSL. unfold DKG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM.
  pose proof DR as [ZS ST]. pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. ck3. sl. zs. zstep. if_cases KL0; zify_cond KL0; rewrite ?unsigned_lit in KL0 by lia.
  -
    zstep. zstep. unfold DKSTG in KST. eapply (KST ltac:(lia)). exact DI0.
  - destruct (Z.le_gt_cases (ds_level X) 3) as [L3|L4].
    +
      assert (LV13 : 1 <= ds_level X <= 3) by lia. clear LV.
      destruct (cfgA_cell_fast RT AF Σ m (ds_level X) HA LB LV13) as (CFG & ZT). unfold ZA_CFG_TABLE, ZA_DEFLATE_FAST in CFG, ZT.
      zstep. ck3. sl. zs. zstep. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
      * (* Z_RLE *)
        zstep. zstep. unfold DKRLG in KRL. eapply (KRL ltac:(lia) ltac:(lia)). exact DI0.
      * zstep. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
        -- (* strategies 0, 1, 4: the configuration table's deflate_fast *)
           xstep. xstep. xstep. xstep. xstep.
           rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
           match goal with |- context [Z_to_bv 64 (?E + 8)] => replace (E + 8) with (778912 + ds_level X * 16 + 8) by lia end.
           ck3. slT. zstep. zstep. zstep.
           unfold DKFAG, ZA_DEFLATE_FAST in KFA. eapply (KFA ltac:(lia) ltac:(lia) ltac:(lia)). exact DI0.
        -- (* Z_HUFFMAN_ONLY *)
           zstep. zstep. unfold DKHUG in KHU. eapply (KHU ltac:(lia) ltac:(lia)). exact DI0.
    +
      assert (LV49 : 4 <= ds_level X <= 9) by lia. clear LV.
      destruct (cfgA_cell RT AF Σ m (ds_level X) HA LB LV49) as (CFG & ZT). unfold ZA_CFG_TABLE, ZA_DEFLATE_SLOW in CFG, ZT.
      zstep. ck3. sl. zs. zstep. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
      * (* Z_RLE *)
        zstep. zstep. unfold DKRLG in KRL. eapply (KRL ltac:(lia) ltac:(lia)). exact DI0.
      * zstep. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
        -- (* strategies 0, 1, 4: the configuration table's deflate_slow *)
           xstep. xstep. xstep. xstep. xstep.
           rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
           match goal with |- context [Z_to_bv 64 (?E + 8)] => replace (E + 8) with (778912 + ds_level X * 16 + 8) by lia end.
           ck3. slT. zstep. zstep. zstep.
           unfold DKSLG in KSL. eapply (KSL ltac:(lia) ltac:(lia) ltac:(lia)). exact DI0.
        -- (* Z_HUFFMAN_ONLY *)
           zstep. zstep. unfold DKHUG in KHU. eapply (KHU ltac:(lia) ltac:(lia)). exact DI0.
Qed.
End DISP4.
Arguments DKHUG : clear implicits.
Arguments DKRLG : clear implicits.
Arguments DKHURG : clear implicits.
Arguments DKRLRG : clear implicits.
