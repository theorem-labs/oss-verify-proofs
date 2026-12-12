(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Zg_stoA_emit.v md5                                 ; global table               (8 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_emit.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_emit.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_defl_iface Z_slow_kit Zg_sto_head Zg_sto_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS BitsModel.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_kit.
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
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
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
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.

Lemma srliw8' : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 8) = Z.shiftr x 8.
Proof.
  intros x Hx. assert (E : bv_wrap 32 x = x) by (apply bv_wrap_small; unfold bv_modulus; cbn; lia). rewrite E.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
  pose proof (Z.div_pos x 256 ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound x 256 x ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma patbA1 : forall len, 0 <= len < 2^31 -> bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 len) 8))) mod 2^8 = wrap8 (Z.shiftr len 8) mod 2^8.
Proof. intros len H. rewrite srliw8' by lia. apply P.Zg_sto_emit.patb1. lia. Qed.
Lemma wrap32_lxor_ones : forall len, 0 <= len -> bv_wrap 32 (Z.lxor len 18446744073709551615) = wrap32 (Z.lnot len).
Proof.
  intros len H. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. rewrite wrap32_mod.
  change 4294967296 with (2^32). rewrite <- !Z.land_ones by lia. change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'; intros n Hn.
  rewrite !Z.land_spec, Z.lxor_spec, Z.lnot_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 32); destruct (Z.ltb_spec n 64); cbn [andb]; rewrite ?andb_false_r, ?andb_true_r, ?xorb_true_r; try reflexivity; lia.
Qed.
Lemma patbA3 : forall len, 0 <= len ->
  bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.lxor len 18446744073709551615)) 8))) mod 2^8 = wrap8 (Z.shiftr (wrap32 (Z.lnot len)) 8) mod 2^8.
Proof.
  intros len H. rewrite wrap32_lxor_ones by lia.
  assert (R : 0 <= wrap32 (Z.lnot len) < 2^32) by (rewrite wrap32_mod; apply Z.mod_pos_bound; lia).
  assert (E : bv_swrap 32 (Z.shiftr (wrap32 (Z.lnot len)) 8) = Z.shiftr (wrap32 (Z.lnot len)) 8).
  { apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
    change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
    pose proof (Z.div_pos (wrap32 (Z.lnot len)) 256 ltac:(lia) ltac:(lia)). pose proof (Z.div_lt_upper_bound (wrap32 (Z.lnot len)) 256 (2^24) ltac:(lia) ltac:(lia)). lia. }
  rewrite E. rewrite lo8_wz_wrap8; [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.div_pos (wrap32 (Z.lnot len)) (2^8) ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound (wrap32 (Z.lnot len)) (2^8) (wrap32 (Z.lnot len)) ltac:(lia) ltac:(lia)). lia.
Qed.

Section EM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 1024 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis HFL : 0 <= flush <= 5.
Local Notation WI := (WINVS L wsG hsG lbG flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma E_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma E_INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.
Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

Variables (mb : mem) (X1 : deflate_state) (len left bs ss last : Z).
Let X2 := sb_patch X1 len.
Let X3 := tr_flush_bits X2.
Hypothesis RLEN : 0 <= len <= 65535.
Hypothesis RP1 : 4 <= ds_pending X1 <= 4 * lbG.
Hypothesis BI2 : BINV (4 * lbG) X2.
Hypothesis RPB3 : ds_pending X3 <= 4 * lbG.
Hypothesis RP3 : 0 <= ds_pending X3 /\ ds_pending X3 + 1 < 2^31.
Hypothesis RPO3 : 0 <= ds_pending_out X3 /\ ds_pending_out X3 + fp_len X3 <= 4 * lbG.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X1) < 2^31.

(* mmap-port             the 1.4 re-walk (TSB1_RA         .. FB1_RA        ;                     ). The pre-state
   is head's KEMT register file after _tr_stored_block returns (s0 = last, s2 = len, s3 = left, s4 = flush,
   s5 = strstart, s6 = block_start, frame sp - 320). The four pending-byte stores go through slots 72 (s + 16) and
   64 (s + 40); the fourth one also saves len to slot 192. Before the flush_pending call (       , TRFB) the code
   saves left to 168 and last to 200, moves s7 := s6 (block_start) and s2 := s5 (strstart), and loads s6 :=
   strm->state. *)
Lemma stoA_emitA1 : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X1 m j168 j192 j200 zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => exists (m' : mem) (F' : bvmap 5 word) (fc' : fcsr0) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 (wz last) (wz (dl_As L + 96)) y10 y11 y12 y13 y14 y15 y16 y17 (wz ss) (wz left) (wz flush) (wz ss)
                   (wz (dl_As L)) (wz bs) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_S L)) y28 y29 y30 y31)
              F' (wz STA_FB1_RA) fc' None m' (seg_rom asegs)
      /\ WI mb X3 m' (wz left) (wz len) (wz last) zp1 zp2 zp3 zresv)
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz last) (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz len) (wz left) (wz flush) (wz ss) (wz bs)
             (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31)
        F (wz STA_TSB1_RA) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros AM W. winv_intro W. unfold STA_TSB1_RA, STA_FB1_RA in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E_INs as INs. pose proof E_INb as INb.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  pose proof (sb_patch_keep X1 len) as KK2. cbv zeta in KK2. fold X2 in KK2. destruct KK2 as (K2s & _ & _ & _ & _ & _ & _ & K2p & _ & _).
  pose proof (bits_keep X2) as KK3. cbv zeta in KK3. fold X3 in KK3. destruct KK3 as (K3s & _ & _ & _ & _ & _ & _ & _ & K3po).
  assert (ES : ds_strm X3 = ds_strm X1) by (rewrite K3s; exact K2s).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear OUT.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. pose proof (lag_Sb _ _ _ _ _ LAY) as QSb. pose proof (lag_zb _ _ _ _ _ LAY) as Qzb.
  pose proof (lag_sb _ _ _ _ _ LAY) as Qsb. unfold apart, sh_apart in Qzs, QSs, QzS, QSb, Qzb, Qsb.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  pose proof (munch_refl [(lo, sp); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUfP.
  open_DSTAGs ST. open_A GA. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as LNP.

  (*                       (s + 16) + its shadow check; ld a4,64(sp) (s + 40) + its shadow check *)
  zstep. ck3. slT. zstep. ck3. slT.
  zstep. zstep. zstep. zstep. ck3. sl.
  Local Ltac sp_on ::= fail. pb_store Gpend (ds_pending_buf X1) (4 * lbG) (dl_Ab L) (ds_pending X1 - 4) (wrap8 len) ltac:(apply P.Zg_sto_emit.patb0). Local Ltac sp_on ::= idtac.
  zstep. zstep. zstep. zstep. ck3. sl. zstep.
  Local Ltac sp_on ::= fail. pb_store Gpend (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 len)) (4 * lbG) (dl_Ab L) (ds_pending X1 - 3) (wrap8 (Z.shiftr len 8)) ltac:(apply patbA1; lia). Local Ltac sp_on ::= idtac.
  zstep. zstep. zstep. zstep. ck3. sl. zstep.
  Local Ltac sp_on ::= fail. pb_store Gpend (arr_set (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 len)) (ds_pending X1 - 3) (wrap8 (Z.shiftr len 8))) (4 * lbG) (dl_Ab L) (ds_pending X1 - 2)
    (wrap8 (Z.lnot len)) ltac:(apply P.Zg_sto_emit.patb2; lia). Local Ltac sp_on ::= idtac.
  (* 1.4: sd s2,192(sp) (len to slot 192) sits between the check and srlw *)
  zstep. zstep. zstep. zstep. ck3. sl. Local Ltac sp_on ::= fail. zstep. Local Ltac sp_on ::= idtac. zstep.
  Local Ltac sp_on ::= fail. pb_store Gpend (arr_set (arr_set (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 len)) (ds_pending X1 - 3) (wrap8 (Z.shiftr len 8))) (ds_pending X1 - 2) (wrap8 (Z.lnot len)))
    (4 * lbG) (dl_Ab L) (ds_pending X1 - 1) (wrap8 (Z.shiftr (wrap32 (Z.lnot len)) 8)) ltac:(apply patbA3; lia). Local Ltac sp_on ::= idtac.

  zstep. slT. zstep.
  (* 1.4: add a0,s11,56 + its shadow check; mv s7,s6; mv s2,s5; sd s3,168(sp); sd s0,200(sp); ld s6,0(a0); mv a0,s6;
     jal. The two slot stores come after the pending stores, so the groups are carried to the call's memory. *)
  zstep. ck3. slT. zstep. zstep. Local Ltac sp_on ::= fail. zstep. Local Ltac sp_on ::= idtac. Local Ltac sp_on ::= fail. zstep. Local Ltac sp_on ::= idtac. zstep. zstep. zstep.
  Local Ltac sp_on ::= fail. tr_groupsAGs MUfP. Local Ltac sp_on ::= idtac. clear MUfP.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST2 : DSTAGs haI asegs mm L X2 wsG hsG lbG) end.
  { subst X2. unfold sb_patch. cbv zeta.
    constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs; dsred; exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption]. }
  clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend. clear GA.
  call (TRFB Σ L wsG hsG lbG X2 lo).
  1:{ exact ST2. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. } 1:{ exact LV. }
  1:{ rewrite EU. assumption. } 1:{ rewrite EU. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ exact BI2. } 1:{ exact RPB3. } 1:{ reflexivity. }
  fold X3 in POST. rewrite EU in PC. name_mem mC.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  assert (OUT2 : dout asegs mC L rest0 (ds_strm X1))
    by (eapply dout_agree; [exact (unbox _ BOUT)| exact (unbox _ ROOM)|]; eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia]).
  apply evt_done. do 19 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact PC|]. split; [assumption|]. split; [exact FRL|].
  split; [exact POST|]. split; [rewrite ES; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact ZS|].
  split; [rewrite ES; exact OUT2| rewrite ES; exact ROOM].
Qed.
End EM.
