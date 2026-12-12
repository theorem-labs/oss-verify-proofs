(* W5AR geo mover (mmap-port           ): W5A/A/Z_slowA_fbA.v md5                                  *)
(* w5a-carry (            ): A/Z_slowA_fbA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 022faa38c5a70fdd291e314dbdcc6507 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.P.Z_defl_iface asan_agrees.P.Z_slow_kit plain_halts.P.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 RefDeflSafeW LmatchModel.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_slowA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_slowA_kit2.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_flushpend Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateOverlay RefFlushBlk13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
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
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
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

Ltac ck3 := zstep; zstep; zstep.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.

Section FA.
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
Hypothesis LAY : dlay_okAG haR L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haR L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINV L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma A_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma A_INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMA, slowA_slots, slowA_saved in FRL; cbn [app] in FRL.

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

Lemma fbA_w1 : forall (mb : mem) (x6 x7 x11 x13 x14 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => exists y15 : word, ms = MS (mkR (wz SL_FBA_RA) (wz (sp + -368)) gp tp (wz (dl_As L + 164)) x6 x7
                                (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 172))
                                (wz (dl_As L)) (wz bufv) (wz (DeflateOverlay.fb_len X)) (wz 0) x14 y15
                                (wz (dl_As L + 176)) (wz (dl_As L + 160)) (wz (dl_As L + 180))
                                (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
                                (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3)) x28
                                (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)))
                           F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom asegs))
    (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp (wz (dl_As L + 164)) x6 x7 (wz (dl_As L + 168)) (wz (dl_As L + 172))
             (wz 0) x11 (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) x13 x14 (wz (ds_strstart X))
             (wz (dl_As L + 176)) (wz (dl_As L + 160)) (wz (dl_As L + 180))
             (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
             (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3)) x28
             (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)))
        F (wz SL_FBA) fc None m (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W. winv_intro W. unfold SL_FBA, SL_FBA_RA, ZA_TR_FLUSH_BLOCK, SH96 in *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.fbo_buf_okG X 0 wsG FOK WSX ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.flush_ok_fboG X 0 lbG FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  pose proof (dlayAG_ranges haR L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INb as INb.
  unfold slow_W in MU, AM |- *.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  open_DSTAGs ST. open_A GA.
  zstep. Local Ltac sp_on ::= fail. ck3. Local Ltac sp_on ::= idtac. slT. zstep.
  eapply (evt_cut asegs (fun ms' => ms' = _)).
  { zstep. Local Ltac sp_on ::= fail. if_cases KB; zify_cond KB; rewrite ?signed_wz, ?unsigned_lit in KB by lia. Local Ltac sp_on ::= idtac.
    -
      assert (NEG : ds_block_start X < 0) by (clear - GRw GRh GRl GRwa GRha GRla KB RBS; Z.div_mod_to_equations; lia).
      zstep. zstep. zstep.
      replace (wz 0) with (wz bufv) at 1 by (subst bufv; rewrite (EBN NEG); reflexivity).
      apply evt_done. reflexivity.
    - assert (POS : 0 <= ds_block_start X) by (clear - GRw GRh GRl GRwa GRha GRla KB RBS; Z.div_mod_to_equations; lia).
      zstep. zstep. zstep. slT. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      replace (wz (dl_Aw L + Z.land (ds_block_start X) 4294967295)) with (wz bufv)
        by (subst bufv; rewrite (EBP POS); change 4294967295 with (Z.ones 32); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
      apply evt_done. reflexivity. }
  intros ms' ->.
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) => lazymatch R with context [wz (?pre + - ?e)] =>
    replace (wz (pre + - e)) with (wz (DeflateOverlay.fb_len X)) by (apply Z_to_bv_eqm; rewrite ELEN; change 4294967295 with (Z.ones 32); rewrite ?Z.shiftr_shiftl_l, ?Z.land_ones by lia; Z.div_mod_to_equations; lia) end end.
  apply evt_done. eexists. reflexivity.
Qed.

Definition fbAR (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x24 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -368)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 172)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) x19 (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) (wz (dl_S L)) (wz (dl_S L + 32)) (wz SHB) x24 (wz (dl_As L + 40))
      (wz (dl_As L + 184)) x27 x28 x29 x30 x31.
Definition SHA : word := wz (Z.shiftr (dl_As L) 3 + SHB).
Definition SH32 : word := wz (Z.shiftr (dl_As L + 32) 3 + SHB).

Lemma fbA_w2 : forall (mb : mem) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X1 m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => exists (m2 : mem) (y6 y7 y11 y12 y13 y14 y15 y28 : word) (F' : bvmap 5 word) (fc' : fcsr0),
      ms = MS (fbAR (wz (dl_As L + 5888)) (wz (dl_As L + 164)) y6 y7 (wz (cs_avail_out (ds_strm X1))) y11 y12 y13 y14 y15 (wz (dl_As L + 176)) (wz (dl_As L + 160))
              (wz flen) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 120) 3)) y28
                    (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)))
              F' (wz 0x93d78) fc' None m2 (seg_rom asegs)
      /\ WI mb d1 m2 j16 j24 j32 SHA zp1 zp2 zp3 zresv)
    (MS (mkR (wz SL_FBA_RA) (wz (sp + -368)) gp tp x5 x6 x7 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 172)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (dl_As L + 180)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
             (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3)) x28 x29 x30 x31)
        F (wz SL_FBA_RA) fc None m (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W. winv_intro W. unfold SL_FBA_RA, fbAR, SHA, SH96 in *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.fbo_buf_okG X 0 wsG FOK WSX ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.flush_ok_fboG X 0 lbG FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  destruct (P.Z_slow_model.tfb_keep X 0) as (E1 & E1' & EO & EAO). pose proof (P.Z_slow_model.fbo3_strm X 0) as ES.
  fold X1 in E1, E1', EO, EAO, ES. fold d1 in ES, PB10, RP10, RPO10, RPOL, RTO. fold X2 in BI9.
  pose proof (dlayAG_ranges haR L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INb as INb.
  assert (EU : bv_unsigned (wz (sp + -368)) = sp + -368) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear OUT.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haR] in ZS. unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry in ZS.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. pose proof (lag_Sb _ _ _ _ _ LAY) as QSb. pose proof (lag_zb _ _ _ _ _ LAY) as Qzb.
  unfold apart, sh_apart in Qzs, QSs, QzS, QSb, Qzb.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf1.
  open_DSTAGs ST. open_A GA.

  zstep. sl. zstep. sl. zs. zstep. zstep. Local Ltac sp_on ::= fail. zs. Local Ltac sp_on ::= idtac. zstep. zstep. sl.

  zstep. zstep. ck3. sl. zstep. zstep. zstep.
  Local Ltac sp_on ::= fail. tr_groupsAGs MUf1. Local Ltac sp_on ::= idtac. clear MUf1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST2 : DSTAGs haR asegs mm L X2 wsG hsG lbG) end.
  { subst X2. unfold P.Z_slow_model.fbo2. fold X1.
    constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption]. }
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  call (TRFB Σ L wsG hsG lbG X2 lo).
  1:{ exact ST2. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. } 1:{ exact LV. }
  1:{ rewrite EU. assumption. } 1:{ rewrite EU. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ exact BI9. } 1:{ exact PB10. } 1:{ reflexivity. }
  change (tr_flush_bits X2) with d1 in POST. rewrite EU in PC. name_mem mC.
  pose proof POST as STd. open_DSTAGs POST. open_A GA. pose proof (munch_refl [(lo, sp)] mC) as MUf2.

  zstep. ck3. sl.
  Local Ltac sp_on ::= fail. zs. Local Ltac sp_on ::= idtac.
  zstep. zstep. zstep. zstep.
  zs.
  zstep. zstep. zstep. zstep. zstep. zstep. sl.
  zs. zstep.
  assert (EL : flen = if cs_avail_out (ds_strm X1) <? ds_pending d1 then cs_avail_out (ds_strm X1) else ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. reflexivity. }
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1) by (rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia).
  eapply (evt_cut asegs (fun ms' => ms' = _)).
  { (* 1.4 (       ): `bltu s3,a0` (s3 = pending, a0 = avail_out); taken: len = pending; else `mv s3,a0` *)
    zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (cs_avail_out (ds_strm X1) <? ds_pending d1) with false in EL by (symmetry; apply Z.ltb_ge; lia).
      replace (wz (ds_pending d1)) with (wz flen) by (f_equal; lia). apply evt_done. reflexivity.
    - assert (EF : flen = cs_avail_out (ds_strm X1)) by (rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia).
      zstep. apply evt_done. rewrite EF. reflexivity. }
  intros ms' ->. clear EL.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  tr_groupsAGs MUf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (OUT2 : dout asegs mm L rest0 (ds_strm X1))
      by (eapply dout_agree; [exact (unbox _ BOUT)| exact (unbox _ ROOM)|]; eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia]) end.
  apply evt_done. do 11 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact PC|]. split; [assumption|]. split; [exact FRL|].
  split. { lazymatch goal with |- DSTAGs _ _ ?mm _ _ _ _ _ => apply (DSTAGs_agree haR asegs mC mm L d1 STd) end. eapply (ag_blocksAGs_munch haR); [exact LAY| exact MUf2| ..]; cbn [disjoint_from]; lia. }
  split; [rewrite ES; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haR]; unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry; exact ZS|].
  split; [rewrite ES; exact OUT2| rewrite ES; exact ROOM].
Qed.

Lemma fbA_w2z : forall (y6 y7 y11 y12 y13 y14 y15 y28 : word) (F : bvmap 5 word) (fc : fcsr0) (m2 : mem),
  flen = 0 ->
  evt asegs (fun ms => ms = MS (fbAR (wz (dl_As L + 5888)) (wz (dl_As L + 164)) y6 y7 (wz (cs_avail_out (ds_strm X1))) y11 y12 y13 y14 y15 (wz (dl_As L + 176)) (wz (dl_As L + 160))
              (wz flen) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 120) 3)) y28
                                 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900))) F (wz 0x93e58) fc None m2 (seg_rom asegs))
    (MS (fbAR (wz (dl_As L + 5888)) (wz (dl_As L + 164)) y6 y7 (wz (cs_avail_out (ds_strm X1))) y11 y12 y13 y14 y15 (wz (dl_As L + 176)) (wz (dl_As L + 160))
              (wz flen) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 120) 3)) y28
              (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900))) F (wz 0x93d78) fc None m2 (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF.
  intros until m2. intros F0. unfold fbAR in *. rewrite F0. zstep. if_true. apply evt_done. reflexivity.
Qed.

Lemma fbA_w2m : forall (mb : mem) (y6 y7 y11 y12 y13 y14 y15 y28 : word) (F : bvmap 5 word) (fc : fcsr0) (m2 : mem)
    (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  0 < flen ->
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb d1 m2 j16 j24 j32 SHA zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => exists m3, ms = MS (fbAR (wz SL_MCA_RA) (wz (dl_As L + 164)) y6 y7
                                     (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X1))))) (wz (dl_Ab L + ds_pending_out d1)) (wz flen) y13 y14 y15
                                     (wz (dl_As L + 176)) (wz (dl_As L + 160)) (wz flen) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) (wz (dl_As L + 32)) y28
                                     (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900))) F (wz e_asan_memcpy) fc None m3 (seg_rom asegs)
                         /\ WI mb d1 m3 j16 j24 j32 SHA zp1 zp2 zp3 zresv)
    (MS (fbAR (wz (dl_As L + 5888)) (wz (dl_As L + 164)) y6 y7 (wz (cs_avail_out (ds_strm X1))) y11 y12 y13 y14 y15 (wz (dl_As L + 176)) (wz (dl_As L + 160))
              (wz flen) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 120) 3)) y28
              (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900))) F (wz 0x93d78) fc None m2 (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros FP AM W. winv_intro W. unfold fbAR, SL_MCA_RA, e_asan_memcpy, SHA, SH32 in *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.flush_ok_fboG X 0 lbG FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (P.Z_slow_model.tfb_keep X 0) as (E1 & E1' & EO & EAO). pose proof (P.Z_slow_model.fbo3_strm X 0) as ES.
  fold X1 in E1, E1', EO, EAO, ES. fold d1 in ES, PB10, RP10, RPO10, RPOL, RTO.
  pose proof (dlayAG_ranges haR L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INb as INb.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia. }
  assert (EU : bv_unsigned (wz (sp + -368)) = sp + -368) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  rewrite ES in ZS. unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haR] in ZS. unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry in ZS.
  pose proof (u8arr_bound asegs m2 _ _ OUT) as OB. rewrite (outv_length rest0 (ds_strm d1) (unbox _ ROOM)) in OB. rewrite ES in ROOM, OUT.
  pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear OUT.
  pose proof (munch_refl [(lo, sp)] m2) as MUf.
  open_DSTAGs ST. open_A GA.
  zstep. brF.
  zstep. ck3. sl. zstep. zstep. zstep. zstep. sl.
  zs. zs. zstep. zstep. rewrite ?Z.mod_small by lia.
  tr_groupsAGs MUf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (OUT3 : dout asegs mm L rest0 (ds_strm X1))
      by (eapply dout_agree; [exact (unbox _ BOUT)| exact (unbox _ ROOM)|]; eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia]) end.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [unfold FRMA, slowA_slots, slowA_saved; cbn [app]; exact FRL|].
  split. { constructor; [do 5 eexists; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
           | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY0| assumption| assumption]. }
  split; [rewrite ES; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haR]; unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry; exact ZS|].
  split; [rewrite ES; exact OUT3| rewrite ES; exact ROOM].
Qed.

Lemma fbA_w3 : forall (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (me2 : mem)
    (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (h1 h2 h3 h4 h5 : list byte),
  0 < flen -> mem_inv asegs me2 -> (forall m', munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m' -> wmono asegs me2 m' -> ART RT Σ m') ->
  rw_cells asegs me2 (sp + -368) (FRMA L flush ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j16 j24 j32 SHA) ->
  rw_cells asegs me2 (dl_S L) (zs_call_cells haR L (ds_strm X1) zp1 zp2 zp3 zresv) -> zsh asegs me2 (dl_S L) 14 ->
  rw_cells asegs me2 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists (m3 : mem) (z6 z7 z10 z11 z12 z13 z14 z15 z28 : word),
      ms = MS (fbAR (wz (dl_As L + 5888)) (wz (dl_As L + 164)) z6 z7 z10 z11 z12 z13 z14 z15 (wz (dl_As L + 176)) (wz (dl_As L + 160)) (wz flen) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) (wz (dl_As L + 32)) z28
                    (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900))) F (wz 0x93e58) fc None m3 (seg_rom asegs)
      /\ munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3
      /\ rw_cells asegs m3 (sp + -368) (FRMA L flush ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j16 j24 j32 SHA)
      /\ rw_cells asegs m3 (dl_S L) (zs_call_cells haR L (ds_strm (fp_tail d1 flen)) zp1 zp2 zp3 zresv) /\ zsh asegs m3 (dl_S L) 14
      /\ (exists k1 k2 k3 k4 k5, rw_cells asegs m3 (dl_As L) (dsA_cells L (fp_tail d1 flen) k1 k2 k3 k4 k5)))
    (MS (fbAR (wz SL_MCA_RA) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz flen) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) (wz (dl_As L + 32)) y28 y29 y30 y31)
        F (wz SL_MCA_RA) fc None me2 (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF.
  intros until h5. intros FP MI AM2 FRL ZS ZSH GA. unfold fbAR, SL_MCA_RA, FRMA, slowA_slots, slowA_saved, SHA, SH32 in *. cbn [app] in FRL.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.flush_ok_fboG X 0 lbG FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (P.Z_slow_model.tfb_keep X 0) as (E1 & E1' & EO & EAO). pose proof (P.Z_slow_model.fbo3_strm X 0) as ES.
  fold X1 in E1, E1', EO, EAO, ES. fold d1 in ES, PB10, RP10, RPO10, RPOL, RTO.
  pose proof (dlayAG_ranges haR L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INb as INb.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. unfold apart, sh_apart in Qzs, QSs, QzS.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia. }
  assert (EU : bv_unsigned (wz (sp + -368)) = sp + -368) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MU. pose proof (wmono_refl asegs me2) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haR] in ZS. unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry in ZS. unfold dsA_cells in GA.
  zhide.
  zs. zs. zs. zs. zs. zs. zs.
  ck3. sl. zs. zs. zs.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. sl.
  zs. zs. zs.
  zstep. sl. zs. zs. zs.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    apply evt_done. do 10 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite ES.
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haR]. unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry, cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
  -
    zstep. ck3. sl. zstep. sl. zs. zs.
    apply evt_done. do 10 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia). rewrite ES.
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haR]. unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry, cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
Qed.

Lemma fbA_wx : forall (mb : mem) (Y : deflate_state) (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb Y m j16 j24 j32 SHA zp1 zp2 zp3 zresv -> 0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  evt asegs (fun ms => exists y11 : word,
      ms = MS (mkR x1 (wz (sp + -368)) gp tp x5 x6 x7 (wz (dl_As L + 168)) x9 (wz (cs_avail_out (ds_strm Y))) y11 x12 x13 x14 x15 x16 x17 (wz (dl_As L + 180))
                   x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 (wz (dl_As L)) x30 x31)
              F (wz (if cs_avail_out (ds_strm Y) =? 0 then SL_EPI else SL_HEAD)) fc None m (seg_rom asegs))
    (MS (mkR x1 (wz (sp + -368)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 (wz (dl_As L)) x30 x31)
        F (wz 0x93e58) fc None m (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W RAOY. winv_intro W. unfold SHA, SL_EPI, SL_HEAD in *.
  pose proof (dlayAG_ranges haR L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INb as INb.
  assert (EU : bv_unsigned (wz (sp + -368)) = sp + -368) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haR] in ZS. unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry in ZS.
  open_DSTAGs ST. open_A GA.
  zstep. zstep. sl. zstep. zstep. ck3. zstep. zstep. slT.
  unfold SL_AVJ. zs. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (cs_avail_out (ds_strm Y) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). apply evt_done. eexists. reflexivity.
  - replace (cs_avail_out (ds_strm Y) =? 0) with true by (symmetry; apply Z.eqb_eq; lia). zstep. apply evt_done. eexists. reflexivity.
Qed.
End FA.
