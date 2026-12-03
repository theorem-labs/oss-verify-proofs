(* W5BD clone (                         ,                       ): W5BR/G/DAB_RlFillw.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_RlFillw.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_RlFillw.v from live:BOBGzDAB/DAB_RlFillw.v, source md5                                  *)
(** * GzDAB.DAB_RlFillw: deflate_rle's loop head around its fill_window call, on gzio's both image (gzio 2b, B rle arm)

            ..        : [rleB_head_lo] (lookahead <= 258: on to fill_window's call, back at        ), [rleB_head_hi]
    (lookahead >= 259: match_length = 0, on to the scan at        ); after the call, from [rleRT]'s registers (the
    callee kept s0 .. s11): [rleB_f2ret] (Z_NO_FLUSH and still <= 258: need_more, a0 = 0 at        , to the
    epilogue), [rleB_f2brk] (0 left and another flush: the break to the tail at        ) and [rleB_f2go] (t3, t1, t2
    back from the frame, match_length = 0, on to the scan, or to the literal         under 3).  As
    [GzDAA.DAA_RlFillw], on B's frame. *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_iface2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.DAB_RlDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.DAB_RlKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.DAB_RlKit2.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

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

Section FW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis HFL : 0 <= flush <= 5.
Local Notation WI := (WINVR L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Lemma RF_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRR, FRMR, rleB_slots, slowA_saved in FRL; cbn [app] in FRL.

(** lookahead <= 258: the shadow of lookahead, lookahead, s9 = (s + 96) >> 3, the test, a0 = s, the call *)
Lemma rleB_head_lo : forall (X : deflate_state) (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -208) (FRMR L flush j0 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  0 <= ds_lookahead X <= 258 ->
  evt bosegs (eq (MS (rleRB L sp gp tp (wz RB_FILL_RA) x5 (wz (dl_As L)) x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17 x26 x29 x30 x31)
                    F (wz ZA_FILL_WINDOW) fc None m (seg_rom bosegs)))
    (MS (rleRA L sp gp tp x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31) F (wz RB_HEAD) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros HA ST FRL LA. unfold FRMR, rleRB, rleRA, rleB_slots, slowA_saved, RB_HEAD, RB_FILL_RA, ZA_FILL_WINDOW, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. zstep. zstep. brF.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** lookahead >= 259: the test taken, the shadow of match_length (t3), match_length = 0, on to the scan *)
Lemma rleB_head_hi : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state)
    (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv -> 259 <= ds_lookahead X < 2^31 ->
  ERS L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 Q mb (set_match_length X 0) ->
  evt bosegs Q (MS (rleRA L sp gp tp x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31) F (wz RB_HEAD) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W LA KS. winv_intro W.
  replace (ds_lookahead (set_match_length X 0)) with (ds_lookahead X) in KS by reflexivity.
  unfold ERS, rleRB, rleRA, RB_SCAN in KS. unfold rleRA, RB_HEAD.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart, sh_apart in Qzs, QSs.
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. zstep. zstep. brT.
  zstep. zstep. if_false. zs.
  tr_groupsAGs MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (set_match_length X 0) mm zp1 zp2 zp3 zresv) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRR, FRMR, rleB_slots, slowA_saved; cbn [app]; exact FRL|]. split.
    - constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply KS. exact W2.
Qed.

(** Z_NO_FLUSH and lookahead still <= 258: need_more, a0 = 0 at the epilogue *)
Lemma rleB_f2ret : forall (X : deflate_state) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -208) (FRMR L flush j0 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  0 <= ds_lookahead X <= 258 -> flush = 0 ->
  evt bosegs (fun ms => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -208)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz RB_EPI) fc None m (seg_rom bosegs))
    (MS (rleRT L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz RB_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros HA ST FRL LA F0. unfold FRMR, rleRT, rleB_slots, slowA_saved, RB_FILL_RA, RB_EPI, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. rewrite F0.
  zstep. if_false.
  zstep. zstep. brT.
  zstep. zstep.
  apply evt_done. exn_27. reflexivity.
Qed.

(** lookahead 0 and another flush: the loop's break, on to the tail at         *)
Lemma rleB_f2brk : forall (X : deflate_state) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -208) (FRMR L flush j0 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  ds_lookahead X = 0 -> flush <> 0 ->
  evt bosegs (eq (MS (rleRT L sp gp tp x1 x5 x6 x7 (wz flush) x11 (wz 0) x13 x14 x15 x16 x17 x26 x28 x29 x30 x31)
                    F (wz RB_TAIL) fc None m (seg_rom bosegs)))
    (MS (rleRT L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz RB_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV HFL GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros HA ST FRL LA F1. unfold FRMR, rleRT, rleB_slots, slowA_saved, RB_FILL_RA, RB_TAIL, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs. rewrite LA.
  zstep.
  zstep. brT.
  zstep. brT.
  apply evt_done. reflexivity.
Qed.

(** lookahead > 0 and (another flush, or > 258): t3 from the frame, match_length = 0, t1 = -1, t2 from the frame,
    then the scan (>= 3) or the literal *)
Lemma rleB_f2go : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv -> 1 <= ds_lookahead X < 2^31 -> (flush <> 0 \/ 259 <= ds_lookahead X) ->
  (3 <= ds_lookahead X -> ERS L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 Q mb (set_match_length X 0)) ->
  (ds_lookahead X < 3 -> ERB L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 Q mb RB_LIT (set_match_length X 0)) ->
  evt bosegs Q (MS (rleRT L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz RB_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW HFL GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W LA GO KS KL. winv_intro W.
  replace (ds_lookahead (set_match_length X 0)) with (ds_lookahead X) in KS by reflexivity.
  unfold ERS, ERB, rleRB, rleRA, RB_SCAN, RB_LIT in KS, KL. unfold rleRT, RB_FILL_RA.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart, sh_apart in Qzs, QSs.
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep.
  (*        : the two ways in (flush <> 0, or Z_NO_FLUSH with lookahead >= 259) join *)
  assert (C4 : forall (y10 : word),
    evt bosegs Q (MS (mkR x1 (wz (sp + -208)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 172)) y10 x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17
                         (wz SHB) (wz (dl_As L + 96)) (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) (wz (dl_As L + 160)) (wz (dl_As L + 180))
                         (wz (dl_As L + 5900)) (wz (dl_As L + 5888)) (wz (Z.shiftr (dl_As L + 96) 3)) x26
                         (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x28 x29 x30 x31)
                    F (wz 0x9014c) fc None m (seg_rom bosegs))).
  { intros y10.
    zstep. brF.
    zstep. zstep. zstep. if_false. zs.
    zstep. zstep. zstep.
    tr_groupsAGs MUf.
    fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (W2 : WI mb (set_match_length X 0) mm zp1 zp2 zp3 zresv) end.
    { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
      split; [unfold FRR, FRMR, rleB_slots, slowA_saved; cbn [app]; exact FRL|]. split.
      - constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
      - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
    zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
    - eapply (KS ltac:(lia)). exact W2.
    - zstep. eapply (KL ltac:(lia)). exact W2. }
  zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - apply C4.
  - zstep. zstep. brF. apply C4.
Qed.
End FW.
