(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Zg_defl_hdr2A.v md5                                 ; global table               (9 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_defl_hdr2A.v md5                                  *)
(* w5a-carry (            ): A/Zg_defl_hdr2A.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta bd965f32b5a260ea37c99fdf2b7a4246 *)
(* [comment removed for export] *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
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

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import RefDeflFast1 RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_defl_model asan_agrees.P.Zg_defl_hdr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_armsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_hdrA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_l0 := solve [ sp_c1; Zify.zify; xlia Lia.zchecker ].
Local Ltac sp_d1 :=
  first [ sp_l0
        | match goal with
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              lazymatch G with context [B] => lazymatch G with context [D] =>
                solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ] end end
          end
        | match goal with
          | H : _ \/ _ \/ _ |- _ => solve [ let K := fresh "spK" in destruct H as [K|[K|K]]; sp_l0 ]
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              first [ lazymatch G with context [B] => idtac end | lazymatch G with context [D] => idtac end ];
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          | H : _ \/ _ |- _ =>
              lazymatch type of H with _ <= _ \/ _ <= _ => fail | _ => idtac end;
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          end ].
Local Ltac sp_cj :=
  idtac;
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; [ sp_d1 | sp_cj ]
  | |- _ => sp_d1
  end.
Local Ltac sp_orig :=
  first [ zify_prune; (first [ zify_noeuclid; Z.euclidean_division_equations_cleanup; (xlia zchecker) | Zify.zify; (xlia zchecker) ]) | Zify.zify; (xlia zchecker) ].
Local Ltac sp_on := idtac.
Local Ltac Lia.lia ::=
  idtac;
  tryif sp_on then
    lazymatch goal with
    | |- (_ \/ _) /\ _ => solve [ sp_cj ]
    | |- _ <= _ \/ _ <= _ => solve [ sp_cj ]
    | |- _ => first [ solve [ sp_cj ]
                    | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                    | sp_orig ]
    end
  else sp_orig.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_clear_big;
  tryif sp_on then
    lazymatch goal with
    | |- (_ \/ _) /\ _ => first [ solve [ sp_cj ] | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
    | |- _ <= _ \/ _ <= _ => first [ solve [ sp_cj ] | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
    | |- _ =>
    first [ solve [ sp_cj ]
          | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
          | Zify.zify; xlia Lia.zchecker
          | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide;
            first [ solve [ sp_cj ]
                  | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_neg; Zify.zify; xlia Lia.zchecker
                  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_plain; Zify.zify; xlia Lia.zchecker
                  | Zify.zify; xlia Lia.zchecker ] ]
    end
  else first [ Zify.zify; xlia Lia.zchecker
             | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide;
               first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_neg; Zify.zify; xlia Lia.zchecker
                     | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_plain; Zify.zify; xlia Lia.zchecker
                     | Zify.zify; xlia Lia.zchecker ] ].
Local Ltac sp_sub1 O :=
  lazymatch type of O with
  | _ /\ _ => first [ solve [ let G := fresh "G" in intro G; apply (proj1 O); sp_l0 ] | sp_sub1 constr:(proj2 O) ]
  end.
Local Ltac sp_subfp :=
  unfold sub_fp; cbn [outside];
  let x := fresh "x" in let O := fresh "O" in intros x O;
  repeat lazymatch goal with |- _ /\ _ => split end;
  first [ exact I | sp_sub1 O ].
Local Ltac sp_munch m m' MU :=
  repeat match goal with
  | H : munch ?Wq ?mq m |- _ =>
      apply (munch_trans Wq mq m m') in H;
      [ | lazymatch type of MU with munch ?W _ _ => apply (munch_weaken W Wq m m'); [ sp_subfp | exact MU ] end ]
  end.
Local Ltac transport_after_call segs m m' MU WM ::= (tryif sp_on then sp_munch m m' MU else idtac); transport_after_call_fast segs m m' MU WM.
Local Ltac shz_sc ::=
  tryif sp_on then
    first [ reflexivity
          | solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
          | solve [ geo_facts; sp_c1; Zify.zify; xlia Lia.zchecker ] ]
  else first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Ltac brFs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brTs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section HDR2G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Ltac decide_closed := vm_compute; repeat split; first [ reflexivity | discriminate | intro; discriminate | congruence ].
Ltac unhide_sym := repeat match goal with H : Box (?v = _) |- _ => apply unbox in H; subst v end.
Ltac clear_sym := repeat match goal with H : Box (_ = _) |- _ => clear H end.

Ltac by_flags X EF :=
  unhide_sym; destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF; cbn [Z.mul] in EF;
  lazymatch type of EF with ?f = ?c => subst f end; decide_closed.

Ltac hide_q X EF RF16 Eh14 h :=
  lazymatch goal with |- context [Some (Z_to_bv 64 (Z.shiftr ?a 4))] =>
    remember (Z.shiftr a 4) as jq eqn:Ejq in |- *; apply box in Ejq;
    assert (Qd : 31 * jq <= h < 31 * jq + 31) by (generalize Ejq Eh14; clear - GR EF RF16; intros Ejq Eh14; by_flags X EF) end.

Ltac hide_r X EF RF16 Eh14 Ejq h14 jq :=
  match goal with |- context [Some (Z_to_bv 64 ?t)] =>
    lazymatch t with context [h14] => lazymatch t with context [jq] =>
      remember t as jr eqn:Ejr in |- *; apply box in Ejr;
      assert (Rd : 0 <= jr < 31) by (generalize Ejr Eh14 Ejq; clear - GR EF RF16; intros Ejr Eh14 Ejq; by_flags X EF) end end end.

Ltac pb_store_h ARR a n A idx v HB :=
  let SOK := fresh "SOK" in
  pose proof (u8arr_store_ok asegs _ A (av8 a n) idx (wa (A + idx)) ARR ltac:(lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av8_write_le1 m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(exact (unbox _ HB))) as ARR';
      replace (A + idx) with E in ARR' by lia;
      let LN := fresh "LPB" in pose proof (av8_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNP" in pose proof (arr_len_set a idx v) as LA;
      clear ARR HB; store_done; rename ARR' into ARR
  end.

Lemma defl_hbytes0G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) (f16 : Z) F (fc : fcsr0)
    (y1 y5 y6 y7 y8 y9 y10 y11 y12 y15 y17 y19 y20 y23 y24 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
  f16 = 64 * hflags X -> ds_strstart X = 0 ->
  ds_wrap X = 1 -> ds_w_bits X = 15 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 1 ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_pending X -> ds_pending X + 6 <= 4 * lbG -> ds_lit_bufsize X = lbG ->
  0 <= cs_adler (ds_strm X) < 2^64 ->
  DI Σ c X (spF L flush j0 j128 j136 j152) m ->
  DKFPG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (zhdr_st X) ->
  evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 (wz (dl_S L)) (wz (ds_w_bits X)) y15 (wz f16)
                   y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
              F (wz (symaddr (Symbols.Asan.s_deflate + 0x56c)%Z)) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EF SS0 WR WB LV SG RSS RP0 RP6 LBS RAD DI0 KFP.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs, SEPzb, SEPsb, SEPSb.
  pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (zhdr_eqg X WB SG) as EH. cbv zeta in EH.
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as Lpend.
  pose proof (unbox _ ROOM) as RM0. unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) RM0) as OL.
  assert (RW : - 2^31 <= ds_wrap X < 2^31) by lia. assert (RWB : - 2^31 <= ds_w_bits X < 2^31) by lia.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (RF16 : 0 <= f16 <= 192) by (pose proof (hflags_range X) as HF; clear - GRw GRh GRl GRwa GRha GRla EF HF; lia).
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.

  assert (DI2 : forall (b2 : Z) (mB : mem),
    munch (deflA_W L wsG hsG lbG rest0 lo r) m mB -> wmono asegs m mB -> mem_inv asegs mB -> stk asegs mB lo (sp + -336) -> zsh asegs mB (dl_S L) 14 ->
    rw_cells asegs mB (sp + -336) (spF L flush j0 j128 j136 j152 ++ deflA_saved r) ->
    rw_cells asegs mB (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) ->
    rw_cells asegs mB (dl_As L) (dsA_cells L (put_byte (put_byte X 120) b2) hA1 hA2 hA3 hA4 hA5) ->
    u8arr asegs mB (dl_Ab L) (av8 (arr_set (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 120)) (ds_pending X + 1) (wrap8 b2)) (4 * lbG)) ->
    u8arr asegs mB (dl_NO L) (outv rest0 (ds_strm X)) ->
    munch [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] m mB ->
    DI Σ c (put_byte (put_byte X 120) b2) (spF L flush j0 j128 j136 j152) mB).
  { intros b2 mB MU' WM' MI' STK' ZSH' FR' ZS' GA' PB' OUT' MUf'.
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU' WM' MI' STK' ZSH'); [| unfold dout, put_byte; dsred; exact OUT'| unfold put_byte; dsred; exact ROOM| unfold spF, deflA_saved; cbn [app]; exact FR'].
    split; [exists zp1, zp2, zp3, zresv; unfold put_byte; dsred; exact ZS'|].
    clear GA Gpend. pose proof ST0 as ST1. open_DSTAGs ST1. clear GA Gpend. tr_groupsAGs MUf'. unfold put_byte.
    constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA'| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs; dsred; exact PB'| close_lens_set LENS0 | exact LAY1| assumption| assumption]. }
  replace (ds_strstart X =? 0) with true in EH by (symmetry; apply Z.eqb_eq; exact SS0).
  zstep. ck3. slT.
  zstep. ck3. slT.
  zstep. slT.
  zstep. zstep. zstep. zstep. zs. ck3. zs. slT.
  rewrite WB. zstep. zstep. zstep. zstep. zstep. zstep.

  lazymatch goal with |- context [Some (Z_to_bv 64 (bv_swrap 32 ?a))] =>
    replace (bv_swrap 32 a) with 120 by (clear - GRw GRh GRl GRwa GRha GRla EF RF16; destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF; cbn [Z.mul] in EF; subst f16; vm_compute; reflexivity) end.
  remember (Z.lor f16 30720) as h14 eqn:Eh14 in |- *.
  assert (R14 : 30720 <= h14 < 30976)
    by (clear - GRw GRh GRl GRwa GRha GRla Eh14 EF RF16; subst h14; destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF; cbn [Z.mul] in EF; subst f16; decide_closed).
  apply box in Eh14.
  pb_store Gpend (ds_pending_buf X) (4 * lbG) (dl_Ab L) (ds_pending X) (wrap8 120) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  rewrite SS0. zstep. change (Z.b2z (0 <? 0)) with 0. do 4 xstep.
  try match goal with |- context [Some (Z_to_bv 64 (Z.lor ?a ?b))] =>
    replace (Z.lor a b) with h14 by (generalize Eh14; clear - GRw GRh GRl GRwa GRha GRla EF RF16; intros Eh14; by_flags X EF) end.
  Local Ltac sp_on ::= fail. do 8 xstep. Local Ltac sp_on ::= idtac. hide_q X EF RF16 Eh14 h14. Local Ltac sp_on ::= fail. do 3 xstep. Local Ltac sp_on ::= idtac. hide_r X EF RF16 Eh14 Ejq h14 jq. do 2 xstep.

  lazymatch goal with |- context [Some (Z_to_bv 64 (Z.lxor ?a 31))] =>
    assert (HB2 : Box (bv_unsigned (Z_to_bv 64 (Z.lxor a 31)) mod 2^8 = wrap8 (hb0 (hflags X)) mod 2^8))
      by (apply box; generalize Eh14 Ejq Ejr; clear - GRw GRh GRl GRwa GRha GRla EF RF16; intros Eh14 Ejq Ejr; unhide_sym; destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF |- *; cbn [Z.mul] in EF; subst f16; unfold hb0; cbn [Z.eqb Pos.eqb]; vm_compute; reflexivity);
    remember (Z.lxor a 31) as v14 eqn:Ev14 in HB2 |- *; apply box in Ev14;
    assert (Rv14 : 0 <= v14 < 2^32) by (generalize Ev14 Ejr Ejq Eh14; clear - GRw GRh GRl GRwa GRha GRla EF RF16; intros Ev14 Ejr Ejq Eh14; by_flags X EF) end.
  clear Eh14 Ejq Ejr Ev14 Qd Rd R14.
  pb_store_h Gpend (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 120)) (4 * lbG) (dl_Ab L) (ds_pending X + 1) (wrap8 (hb0 (hflags X))) HB2.
  zs. rewrite SS0. zstep. closed_br. name_mem mB.
  eapply (defl_hdr_tailG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X (put_byte (put_byte X 120) (hb0 (hflags X)))); [exact EH| reflexivity| | exact KFP].
  apply (DI2 (hb0 (hflags X)) mB MU WM); [assumption| exact STK| assumption| exact FR| exact ZS| unfold dsA_cells, put_byte; dsred; close_cells GA| exact Gpend| exact DOUT| exact MUf].
Qed.

(*                    (1.4): flush_pending's return into the header arm at        ; the callee-saved roles of DKFPG. *)
Definition DKFRG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y23 y24 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz (symaddr (Symbols.Asan.s_deflate + 0x7b4)%Z)) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Asan.s_deflate + 0x7b4)%Z)) fc None m (seg_rom asegs)).

Lemma defl_hdr_retG : forall Σ c (Q : machine_state -> Prop) (X2 : deflate_state),
  0 <= ds_pending X2 < 2^64 -> 0 <= ds_status X2 < 1000 ->
  (ds_pending X2 <> 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_last_flush X2 (-1))) ->
  (ds_pending X2 = 0 -> DKC RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X2) ->
  DKFRG Σ c Q X2.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X2 RPF RST KLF K113. unfold DKFRG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X2 _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  assert (RST' : - 2^31 <= ds_status X2 < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. slT. zstep. zstep. zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
  -
    (* 1.4                       ; lb; beqz; ld a0,184(sp); lw status; ld a3,224(sp) -> CHAIN *)
    zstep. zstep. slT. zstep. zs. zstep.
    unfold DKC, DKG in K113. eapply (K113 ltac:(lia)). exact DI0.
  -
    (* 1.4: ld a0,112(sp); lb; bnez;          ; li a0,0; li a1,-1; sw a1,0(s5) (s5 = As+76) -> EPI *)
    zstep. zstep. sl. zstep.
    zstep. zstep. zs. name_mem m4.
    unfold DKE in KLF. eapply (KLF ltac:(lia)) with (spc := spF L flush j0 j128 j136 j152); [| reflexivity].
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X2 _ m m4 _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
    + split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      Local Ltac sp_on ::= fail. tr_groupsAGs MUg. Local Ltac sp_on ::= idtac.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    + dsred. apply (dout_agree asegs m m4 L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m m4 _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
    + dsred. exact ROOM.
    + unfold spF, deflA_saved. cbn [app]. exact FR.
Qed.
End HDR2G.
Arguments DKFRG : clear implicits.
