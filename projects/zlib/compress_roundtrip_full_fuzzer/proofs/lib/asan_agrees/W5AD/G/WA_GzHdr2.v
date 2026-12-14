(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/WA_GzHdr2.v md5                                 ; global table               (10 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/GzWA/WA_GzHdr2.v md5                                  *)
(* w5a-carry (            ): GzWA/WA_GzHdr2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 53d18a1b508ad76a4a3be6088417580a *)
(** * GzWA.WA_GzHdr2: deflate()'s GZIP_STATE arm on gzio_fuzzer's ASan image, part 2 (gzio P2a)

    [defl_gzhdr2G]: from the XFL code (       , [WA_GzHdr.DKGZ2]) through XFL, OS_CODE and status = BUSY_STATE to
    the call of flush_pending ([DKFPGZ]).  [defl_gzhdrG]: the whole arm, WA_GzHdr's [defl_gzhdr1G] then this, from the
    status chain's first test to that call at [gzhdr_st].  [defl_gzhdr_retG]: from flush_pending's return
    ([DKFRGZ]): pending <> 0 returns Z_OK with last_flush = -1 ([DKE]); pending = 0 falls through the EXTRA / NAME /
    COMMENT / HCRC tests to the blocks ([DK90]).  [cut_fpGZ]: the call between, as A.Zg_deflA's [cut_fpG]. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzCrcA.CrcA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_blocksA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_deflA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.WA_GzHdr.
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

Local Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Local Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

(** the machine's XFL computation at level <> 9: ((level < 2) | (strategy >= 2)) << 2 (GzW.DeflGzHdr's) *)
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
  first [ LiaTuning.zify_prune_relevant; LiaTuning.zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; (xlia zchecker) | LiaTuning.zify_prune; LiaTuning.zify_noeuclid; Z.euclidean_division_equations_cleanup; (xlia zchecker) | LiaTuning.zify_prune; Zify.zify; (xlia zchecker) | Zify.zify; (xlia zchecker) ].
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
Lemma xfl_byte_ne9 : forall X, 0 <= ds_level X <= 9 -> ds_level X <> 9 -> 0 <= ds_strategy X <= 4 ->
  bv_unsigned (wz (Z.shiftl (Z.lor (Z.b2z (Z.lxor (ds_level X) 9223372036854775808 <? 9223372036854775810))
                               (Z.lxor (Z.b2z (Z.lxor (ds_strategy X) 9223372036854775808 <? 9223372036854775810)) 1))
                       2)) mod 2^8
  = wrap8 (gz_xfl X) mod 2^8.
Proof.
  intros X HL HN HS. unfold gz_xfl.
  remember (ds_level X) as lv eqn:Elv. remember (ds_strategy X) as st eqn:Est. clear Elv Est X.
  assert (Cl : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8) by lia.
  assert (Cs : st = 0 \/ st = 1 \/ st = 2 \/ st = 3 \/ st = 4) by lia.
  destruct Cl as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]];
    destruct Cs as [->|[->|[->|[->| ->]]]]; vm_compute; reflexivity.
Qed.

(** [join_xfl X PC]: the walk continues at PC for any a1 / a5 and any a2 whose low byte is XFL (both level cases end
    there); CrcA_kit's [join] with the stored value's fact *)
Local Ltac join_xfl X PC :=
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      let R := fresh "REST" in
      enough (R : forall y11 y12 y15 : word, bv_unsigned y12 mod 2^8 = wrap8 (gz_xfl X) mod 2^8 ->
                  evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y11 y12 x13 x14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                                    x28 x29 x30 x31) F (Z_to_bv 64 PC) fc rv mm ro));
      [ | intros ? ? ? XFL ] end).

Section GZHDR2G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Lemma defl_gzhdr2G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_pending X -> ds_pending X + 2 <= 4 * lbG ->
  DKFPGZ RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (gzhdr2_st X) ->
  DKGZ2 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X LV SG RP0 RP2 KFP. unfold DKGZ2. intros F fc. intros until j152. intros m DI0.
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
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS.
  unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb, SEPzS.
  pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof DR as [ZS ST]. destruct ZS as (q1 & q2 & q3 & q4 & ZS). unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST'. open_DSTAGs ST. open_A GA. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as Lpend.
  unfold spF32, deflA_saved in FR. cbn [app] in FR.
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (unbox _ ROOM) as RM0.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  unfold ZA_GZH_XFL.
  zhide.
  (* XFL: level 9 gives 2, else ((level < 2) | (strategy >= 2)) << 2 *)
  zstep. ck3. slT. zstep. zstep.
  (*         1.4: both level cases meet at         (1.3.1's join         reloaded s1 / s10 first; 1.4 does not) *)
  join_xfl X (symaddr (Symbols.Asan.s_deflate + 0xff8)%Z).
  { zstep. Local Ltac sp_on ::= fail. if_cases KL9; zify_cond KL9; rewrite ?unsigned_lit in KL9 by lia; rewrite sx32_wz, unsigned_lit in KL9 by lia. Local Ltac sp_on ::= idtac.
    - zstep. ck3. slT. zstep. zstep. zstep. zstep. zstep. zstep.
      apply REST.
      assert (E1 : bv_unsigned (sx32 (wz (ds_level X))) = ds_level X) by (rewrite sx32_wz, unsigned_lit by lia; reflexivity).
      assert (E2 : bv_unsigned (sx32 (wz (ds_strategy X))) = ds_strategy X) by (rewrite sx32_wz, unsigned_lit by lia; reflexivity).
      rewrite E1, E2. exact (xfl_byte_ne9 X LV KL9 SG).
    - zstep. zstep.
      apply REST. unfold gz_xfl. rewrite KL9. vm_compute. reflexivity. }
  zstep. slT. zstep. slT.
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 (gz_xfl X)) ltac:(exact XFL).
  (* OS_CODE, status = BUSY_STATE, flush_pending(strm) *)
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 OS_CODE) ltac:(vm_compute; reflexivity).
  (* 1.4: ld a0,176(sp); lb; beqz; li 113; ld a1,184(sp); sw; mv a0,a3; jal flush_pending *)
  zstep. zstep. slT. zstep. zstep. zs. zstep. zstep.
  name_mem mC.
  (* the state is gzhdr2_st X: the call of flush_pending *)
  unfold DKFPGZ in KFP; eapply (KFP F fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j0 j40 j128 j136 j152).
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mC _ _ DI0 MU WM); [assumption| assumption| assumption| | | |].
  all: lazymatch goal with
       | |- DREPAGs _ _ _ _ _ _ _ _ =>
           split;
           [ exists q1, q2, q3, q4; unfold zs_call_cells, zs_priv_cells, gzhdr2_st;
             cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; dsred; close_cells ZS
           | tr_groupsAGs MUf; unfold gzhdr2_st;
             constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA
                          | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                          | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs; dsred; exact Gpend| close_lens_set LENS
                          | exact LAY0| assumption| assumption] ]
       | |- dout _ _ _ _ _ =>
           unfold gzhdr2_st; dsred;
           apply (dout_agree asegs m mC L rest0 _ DOUT RM0); apply (agree_iv_of_munch _ m mC _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]
       | |- Box _ => unfold gzhdr2_st; dsred; exact ROOM
       | |- rw_cells _ _ _ _ => unfold spF32, deflA_saved; cbn [app]; exact FR
       end.
Qed.

(** the whole arm, from the status chain's first test to the call of flush_pending at [gzhdr_st] *)
Lemma defl_gzhdrG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_status X = 57 -> ds_gzhead X = 0 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  0 <= ds_pending X -> ds_pending X + 10 <= 4 * lbG ->
  DKFPGZ RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (gzhdr_st X) ->
  DKGZG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X EST GZH LV SG RP0 RP10 KFP.
  apply (defl_gzhdr1G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X EST GZH RP0 ltac:(lia)).
  apply (defl_gzhdr2G Σ c Q (gzh8_st X)); [unfold gzh8_st; dsred; lia ..| rewrite gzhdr2_gzh8; exact KFP].
Qed.

Lemma defl_gzhdr_retG : forall Σ c (Q : machine_state -> Prop) (X2 : deflate_state),
  0 <= ds_pending X2 < 2^64 -> ds_status X2 = 113 ->
  (ds_pending X2 <> 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_last_flush X2 (-1))) ->
  (ds_pending X2 = 0 -> DK90 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X2) ->
  DKFRGZ RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X2.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X2 RPF ST113 KLF K90. unfold DKFRGZ. intros F fc. intros until j152. intros m DI0.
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
  unfold spF32, deflA_saved in FR. cbn [app] in FR.
  rewrite ST113 in GA.
  unfold ZA_GZH_RET.
  zhide.
  zstep. slT. zstep. zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
  - (* pending = 0: status 113 falls through the EXTRA / NAME / COMMENT / HCRC tests to the blocks.  1.4 (       ):
       ld a0,176(sp); lb; beqz; ld a0,184(sp); lw status; reloads a3 / a1 / s11 / s10 / s3 / s8; li 69; bne *)
    zstep. zstep. slT. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. closed_br.
    (*                       ; lb; beqz; ld a0,184(sp); lw; 103 / 91 / 73 tests, with `ld s5,32(sp)` before the last *)
    zstep. zstep. slT. zstep. zs. zstep. zstep. closed_br. zstep. zstep. closed_br. zstep. zstep. zstep. closed_br.
    unfold DK90, DKG in K90. eapply (K90 ltac:(lia) _ F fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j128 j136 j152).
    apply (DI_spF32_spF RT Σ0 L flush rest0 lo r me). exact DI0.
  - (* pending <> 0: last_flush = -1, return Z_OK.  1.4: ld a0,112(sp); lb; bnez;          ; li 0; li -1; sw a1,0(s5) *)
    zstep. zstep. sl. zstep.
    zstep. zstep. zs. name_mem m4.
    unfold DKE in KLF. eapply (KLF ltac:(lia)) with (spc := spF32 L flush j0 j40 j128 j136 j152); [| reflexivity].
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X2 _ m m4 _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
    + split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      Local Ltac sp_on ::= fail. tr_groupsAGs MUg. Local Ltac sp_on ::= idtac.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite ST113; close_cells GA| exact GB| exact GC| exact GD| exact Glt
                   | exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    + dsred. apply (dout_agree asegs m m4 L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m m4 _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
    + dsred. exact ROOM.
    + unfold spF32, deflA_saved. cbn [app]. exact FR.
Qed.
End GZHDR2G.

(** the flush_pending call between the two arms, as A.Zg_deflA's [cut_fpG] for the zlib header *)
Section CUTGZ.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variable POST : config -> Prop.

Lemma cut_fpGZ : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFRGZ RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK RT PMc POST Σ') (flush_pending X)) ->
  DKFPGZ RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK RT PMc POST Σ) X.
Proof using AF HFP FDO MST CTX CRB GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFPGZ. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  (*         1.4: unit-d's call_fpG (generic in the 12 callee-saved registers) takes spF; the arm's frame is spF32, so
     merge its slot 32 into the junk bytes for the call and split it back on the return (flush_pending keeps them) *)
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.WA_GzHdr.DI_spF32_lens RT Σ0 L flush rest0 lo r me Σ c X j0 j40 j128 j136 j152 m DI0) as (L0 & L40).
  apply (call_fpG RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST Σ c X ZA_GZH_RET
           y8 y9 (wz SHB) y19 y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) y26 (wz (dl_As L))
           F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           (cells_bytes [CB 32 j0; C8 (wz (dl_As L + 76)); CB 56 j40]) j128 j136 j152 m
           ltac:(unfold ZA_GZH_RET; lia) eq_refl FPOK LBS RAO ROOM HC
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.WA_GzHdr.DI_spF32_spF RT Σ0 L flush rest0 lo r me Σ c X j0 j40 j128 j136 j152 m DI0)).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply (CK_evt RT AF PMc MST POST).
  exact (KR Σ' F' fc' u0 u1 u2 y8 y9 v b1 b2 b3 b4 b5 b6 b7 y19 y20 y23 y24 y26 u3 u4 u5 u6 j0 j40 j128 j136 j152 m'
            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.WA_GzHdr.DI_spF_spF32 RT Σ0 L flush rest0 lo r me Σ' c (flush_pending X) j0 j40 j128 j136 j152 m' L0 L40 DI1)).
Qed.
End CUTGZ.
