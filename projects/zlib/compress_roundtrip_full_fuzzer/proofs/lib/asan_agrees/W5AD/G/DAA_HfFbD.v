(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/DAA_HfFbD.v md5                                 ; global table               (12 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_HfFbD.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_HfFbD.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 91c06ca8c6db376de85686cb22f02d5f *)
(** * GzDAA.DAA_HfFbD: deflate_huff's FLUSH_BLOCK(s, 0) in the tail up to flush_pending's copy, on gzio's ASan
    image (gzio P2a)

            ..        , as [DAA_HfFbA] for the loop's block, with last = 0 and the tail's registers:
    [hfbD_w1] (on to _tr_flush_block, back at        ), [hfbD_w2] (block_start, _tr_flush_bits, the length in
    s5 at        ; the slot at sp+176 now holds the shadow address of s), [hfbD_w2z] (length 0, on to the join
    at        ), [hfbD_w2m] (on to __asan_memcpy, back at        ). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.P.Z_defl_iface asan_agrees.P.Z_slow_kit plain_halts.P.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateOverlay RefFlushBlk13.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_HfDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_HfKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_HfKit2.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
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
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.

Section FD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVH L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation WI2 := (WINVH2 L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma HD_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma HD_INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRH, FRMH, hufA_slots, slowA_saved in FRL; cbn [app] in FRL.
Local Ltac winv2_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRH2, FRMH2, hufA_slots2, slowA_saved in FRL; cbn [app] in FRL.

Variable X : deflate_state.
Hypothesis FOK : flush_ok X 0.
Hypothesis LBS : ds_lit_bufsize X = lbG.
Hypothesis WSX : ds_w_size X = wsG.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis ROOMF : (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat.
Let X1 := P.Z_slow_model.fbo1 X 0.
Let X2 := P.Z_slow_model.fbo2 X 0.
Let d1 := P.Z_slow_model.fbo3 X 0.
Let flen := fp_len d1.
Let bufv : Z := match DeflateOverlay.fb_buf X with Some off => dl_Aw L + off | None => 0 end.
Let J8 : list byte := le8 (wz (dl_As L + 5904)).

(**         ..        : buf, len, last = 0, the call of _tr_flush_block *)
Lemma hfbD_w1 : forall (mb : mem) (j0 j128 : list byte) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv j0 j128 ->
  evt asegs (eq (MS (mkR (wz HA_FBD_RA) (wz (sp + -288)) gp tp x5 x6 x7 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 96) 3 + SHB))
                         (wz (dl_As L)) (wz bufv) (wz (DeflateOverlay.fb_len X)) (wz 0) x14 (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x16 x17
                         (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 160)) (wz (dl_As L + 96)) (wz (dl_As L + 172)) (wz SHB) (wz (dl_As L + 152))
                         (wz (dl_As L + 5888)) (wz (dl_As L + 180)) (wz (dl_As L + 5900)) (wz (dl_As L)) (wz (dl_As L + 5904)) x29 x30 x31)
                    F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom asegs)))
    (MS (hufRA L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31) F (wz HA_FBD) fc None m (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W. winv_intro W. unfold hufRA, HA_FBD, HA_FBD_RA, ZA_TR_FLUSH_BLOCK in *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.fbo_buf_okG X 0 wsG FOK WSX ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.flush_ok_fboG X 0 lbG FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof HD_INs as INs. pose proof HD_INb as INb.
  unfold slow_W in MU, AM |- *.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. sl. zstep.
  eapply (evt_cut asegs (fun ms' => exists y12 y13 : word, ms' =
     MS (mkR x1 (wz (sp + -288)) gp tp x5 x6 x7 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 96) 3 + SHB))
             (wz (ds_block_start X)) (wz bufv) y12 y13 x14 (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x16 x17
             (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 160)) (wz (dl_As L + 96)) (wz (dl_As L + 172)) (wz SHB) (wz (dl_As L + 152))
             (wz (dl_As L + 5888)) (wz (dl_As L + 180)) (wz (dl_As L + 5900)) (wz (dl_As L)) (wz (dl_As L + 5904)) x29 x30 x31)
        F (wz (symaddr (Symbols.Asan.s_deflate_huff + 0x820)%Z)) fc None m (seg_rom asegs))).
  { zstep. Local Ltac sp_on ::= fail. if_cases KB; zify_cond KB; rewrite ?signed_wz, ?unsigned_lit in KB by lia. Local Ltac sp_on ::= idtac.
    -
      assert (NEG : ds_block_start X < 0)
        by (clear - GRw GRh GRl GRwa GRha GRla KB RBS; change 18446744073709551615 with (Z.ones 64) in KB; rewrite Z.land_ones in KB by lia; Z.div_mod_to_equations; lia).
      zstep. zstep. sl.
      replace (wz 0) with (wz bufv) at 1 by (subst bufv; rewrite (EBN NEG); reflexivity).
      apply evt_done. do 2 eexists. reflexivity.
    - assert (POS : 0 <= ds_block_start X)
        by (clear - GRw GRh GRl GRwa GRha GRla KB RBS; change 18446744073709551615 with (Z.ones 64) in KB; rewrite Z.land_ones in KB by lia; Z.div_mod_to_equations; lia).
      zstep. sl. zstep. zstep. zstep. zstep. zstep. slT.
      replace (wz (dl_Aw L + Z.land (ds_block_start X) 4294967295)) with (wz bufv)
        by (subst bufv; rewrite (EBP POS); change 4294967295 with (Z.ones 32); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
      apply evt_done. do 2 eexists. reflexivity. }
  intros ms' (y12 & y13 & ->).
  zs. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) => lazymatch R with context [wz (?pre + - ?e)] =>
    replace (wz (pre + - e)) with (wz (DeflateOverlay.fb_len X))
      by (apply Z_to_bv_eqm; rewrite ELEN; change 4294967295 with (Z.ones 32); change 18446744073709551615 with (Z.ones 64);
          rewrite ?Z.land_ones by lia; Z.div_mod_to_equations; lia) end end.
  apply evt_done. reflexivity.
Qed.

(**         ..        : back from _tr_flush_block; block_start = strstart; flush_pending's start, its _tr_flush_bits
    call, the slot at sp+176 = the shadow address of s, the length in s5 *)
Lemma hfbD_w2 : forall (mb : mem) (j0 j128 : list byte) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X1 m zp1 zp2 zp3 zresv j0 j128 ->
  evt asegs (fun ms => exists (m2 : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F' : bvmap 5 word) (fc' : fcsr0),
      ms = MS (mkR (wz HA_BITD_RA) (wz (sp + -288)) gp tp y5 y6 y7 (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_As L))
                   (wz (cs_avail_out (ds_strm X1))) y11 y12 y13 y14 y15 y16 y17
                   (wz (dl_As L + 40)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz flen) (wz (dl_As L + 172)) (wz SHB) (wz (dl_S L))
                   (wz (dl_S L + 32)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L)) y28 y29 y30 y31)
              F' (wz (symaddr (Symbols.Asan.s_deflate_huff + 0x8b8)%Z)) fc' None m2 (seg_rom asegs)
      /\ WI2 mb d1 m2 zp1 zp2 zp3 zresv j0 j128 J8)
    (MS (mkR (wz HA_FBD_RA) (wz (sp + -288)) gp tp x5 x6 x7 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 96) 3 + SHB))
             x10 x11 x12 x13 x14 x15 x16 x17
             (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 160)) (wz (dl_As L + 96)) (wz (dl_As L + 172)) (wz SHB) (wz (dl_As L + 152))
             (wz (dl_As L + 5888)) (wz (dl_As L + 180)) (wz (dl_As L + 5900)) (wz (dl_As L)) x28 x29 x30 x31)
        F (wz HA_FBD_RA) fc None m (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W. winv_intro W. unfold HA_FBD_RA, HA_BITD_RA in *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.fbo_buf_okG X 0 wsG FOK WSX ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.flush_ok_fboG X 0 lbG FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  destruct (P.Z_slow_model.tfb_keep X 0) as (E1 & E1' & EO & EAO). pose proof (P.Z_slow_model.fbo3_strm X 0) as ES.
  fold X1 in E1, E1', EO, EAO, ES. fold d1 in ES, PB10, RP10, RPO10, RPOL, RTO. fold X2 in BI9.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof HD_INs as INs. pose proof HD_INb as INb.
  assert (EU : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear OUT.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. pose proof (lag_Sb _ _ _ _ _ LAY) as QSb. pose proof (lag_zb _ _ _ _ _ LAY) as Qzb.
  unfold apart, sh_apart in Qzs, QSs, QzS, QSb, Qzb.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf1.
  open_DSTAGs ST. open_A GA.

  zstep. sl. zstep. sl. zs. zstep. Local Ltac sp_on ::= fail. zs. Local Ltac sp_on ::= idtac. zstep. zstep. sl.
  zstep. zstep. ck3. sl.
  zstep. zstep. zstep.
  Local Ltac sp_on ::= fail. tr_groupsAGs MUf1. Local Ltac sp_on ::= idtac. clear MUf1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST2 : DSTAGs haI asegs mm L X2 wsG hsG lbG) end.
  { subst X2. unfold P.Z_slow_model.fbo2. fold X1.
    constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption]. }
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  call (TRFB Σ L wsG hsG lbG X2 lo).
  1:{ exact ST2. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. } 1:{ exact LV. }
  1:{ rewrite EU. assumption. } 1:{ rewrite EU. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ exact BI9. } 1:{ exact PB10. } 1:{ reflexivity. }
  change (tr_flush_bits X2) with d1 in POST. rewrite EU in PC. name_mem mC.
  pose proof POST as STd. open_DSTAGs POST. open_A GA.
  pose proof (munch_refl [(sp + -288 + 176, sp + -288 + 184)] mC) as MUs.

  (*         1.4: no store of shad(s) to sp+176 (s3 keeps it); pending is read whole (ld s4,0(s2)), avail_out by
     lwu a0,0(s8); then bltu s4,a0 / mv s4,a0: s4 = min(pending, avail_out) *)
  zstep. ck3. sl.
  zstep. ck3.
  zs.
  sl.
  zs.
  assert (EL : flen = if cs_avail_out (ds_strm X1) <? ds_pending d1 then cs_avail_out (ds_strm X1) else ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. reflexivity. }
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1) by (rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia).
  eapply (evt_cut asegs (fun ms' => ms' = _)).
  { zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (cs_avail_out (ds_strm X1) <? ds_pending d1) with false in EL by (symmetry; apply Z.ltb_ge; lia).
      replace (wz (ds_pending d1)) with (wz flen) by (f_equal; rewrite EL; reflexivity). apply evt_done. reflexivity.
    - zstep. apply evt_done.
      replace (wz flen) with (wz (cs_avail_out (ds_strm X1)))
        by (f_equal; rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia).
      reflexivity. }
  intros ms' ->. clear EL.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (OUT2 : dout asegs mm L rest0 (ds_strm X1))
      by (eapply dout_agree; [exact (unbox _ BOUT)| exact (unbox _ ROOM)|]; eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia]) end.
  tr_groupsAGs MUs.
  apply evt_done. do 17 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact PC|]. split; [assumption|].
  split; [unfold FRH2, FRMH2, hufA_slots2, slowA_saved, J8; cbn [app];
          exact (hC8_to_CB8 _ _ [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _] _ _ FRL)|].
  split; [constructor; [do 5 eexists; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                       | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact (stg_lens _ _ _ _ _ _ _ _ _ STd) | exact (stg_lay _ _ _ _ _ _ _ _ _ STd)| assumption| assumption]|].
  split; [rewrite ES; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact ZS|].
  split; [rewrite ES; exact OUT2| rewrite ES; exact ROOM].
Qed.

(** length 0: straight to the join at         *)
Lemma hfbD_w2z : forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (m2 : mem),
  flen = 0 ->
  evt asegs (eq (MS (mkR (wz HA_BITD_RA) (wz (sp + -288)) gp tp y5 y6 y7 (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_As L))
                         (wz (cs_avail_out (ds_strm X1))) y11 y12 y13 y14 y15 y16 y17
                         (wz (dl_As L + 40)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz flen) (wz (dl_As L + 172)) (wz SHB) (wz (dl_S L))
                         (wz (dl_S L + 32)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz HA_FBD_J) fc None m2 (seg_rom asegs)))
    (MS (mkR (wz HA_BITD_RA) (wz (sp + -288)) gp tp y5 y6 y7 (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_As L))
             (wz (cs_avail_out (ds_strm X1))) y11 y12 y13 y14 y15 y16 y17
             (wz (dl_As L + 40)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz flen) (wz (dl_As L + 172)) (wz SHB) (wz (dl_S L))
             (wz (dl_S L + 32)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L)) y28 y29 y30 y31)
        F (wz (symaddr (Symbols.Asan.s_deflate_huff + 0x8b8)%Z)) fc None m2 (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF.
  intros until m2. intros F0. unfold HA_FBD_J, HA_BITD_RA in *. rewrite F0. zstep. if_true. apply evt_done. reflexivity.
Qed.

(** length > 0: next_out, pending_out, len, on to __asan_memcpy (back at        ) *)
Lemma hfbD_w2m : forall (mb : mem) (j0 j128 : list byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (m2 : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  0 < flen ->
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI2 mb d1 m2 zp1 zp2 zp3 zresv j0 j128 J8 ->
  evt asegs (eq (MS (mkR (wz HA_MCD_RA) (wz (sp + -288)) gp tp y5 y6 y7 (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_As L))
                         (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X1))))) (wz (dl_Ab L + ds_pending_out d1)) (wz flen) y13 y14 y15 y16 y17
                         (wz (dl_As L + 40)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz flen) (wz SHB) (wz (dl_As L + 32)) (wz (dl_S L))
                         (wz (dl_S L + 32)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz e_asan_memcpy) fc None m2 (seg_rom asegs)))
    (MS (mkR (wz HA_BITD_RA) (wz (sp + -288)) gp tp y5 y6 y7 (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_As L))
             (wz (cs_avail_out (ds_strm X1))) y11 y12 y13 y14 y15 y16 y17
             (wz (dl_As L + 40)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz flen) (wz (dl_As L + 172)) (wz SHB) (wz (dl_S L))
             (wz (dl_S L + 32)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L)) y28 y29 y30 y31)
        F (wz (symaddr (Symbols.Asan.s_deflate_huff + 0x8b8)%Z)) fc None m2 (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros FP AM W. winv2_intro W. unfold HA_MCD_RA, HA_BITD_RA, e_asan_memcpy in *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.flush_ok_fboG X 0 lbG FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (P.Z_slow_model.tfb_keep X 0) as (E1 & E1' & EO & EAO). pose proof (P.Z_slow_model.fbo3_strm X 0) as ES.
  fold X1 in E1, E1', EO, EAO, ES. fold d1 in ES, PB10, RP10, RPO10, RPOL, RTO.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof HD_INs as INs. pose proof HD_INb as INb.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia. }
  assert (EU : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  rewrite ES in ZS. unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (u8arr_bound asegs m2 _ _ OUT) as OB. rewrite (outv_length rest0 (ds_strm d1) (unbox _ ROOM)) in OB. rewrite ES in ROOM, OUT.
  open_DSTAGs ST. open_A GA.
  zstep. brF.
  zstep. zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. sl.
  zs. zs.
  zstep. zstep.
  change 4294967295 with (Z.ones 32). rewrite ?Z.land_ones by lia. rewrite ?Z.mod_small by lia.
  apply evt_done. reflexivity.
Qed.
End FD.
