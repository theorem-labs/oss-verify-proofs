(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_RlMatch.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_RlMatch.v from live:BOBGzDAB/DAB_RlMatch.v, source md5                                  *)
(** * GzDAB.DAB_RlMatch: deflate_rle's distance-1 match on gzio's both image (gzio 2b, B rle arm)

            ..        , _tr_tally_dist(s, 1, match_length - 3), every access behind its shadow check and every pointer
    step / table index behind UBSan's checks (to the trap        ):
    - [rleB_dist1] (to        ): the three sym_buf bytes 1, 0, len and dyn_ltree[_length_code[len] + 257].Freq++
      (_length_code's address from the GOT, its index bound at        , the tree index bound at        ), the state
      [GzDAA.DAA_RlModel.rdist1 Y]; a2 = &_dist_code (from the GOT, loaded between the count's load and store);
    - [rleB_dist2] (from        ): dyn_dtree[_dist_code[0]].Freq++ (the code's bound 60 at        , the index bound
      at        ), lookahead - match_length, strstart + match_length, match_length = 0, the state [rdist2];
      sym_next == sym_end goes on to the loop's FLUSH_BLOCK at        , anything else back to the loop head.
    [GzDAA.DAA_RlMatch]'s walk with [B.Zg_fastA_dist1] / [dist2]'s table reads and the UBSan steps. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM
  ubsan_halts.Z.RefDeflFast2 ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSafeW
  ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model
  Asan.GzDAA.DAA_RlModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlKit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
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
(* a shadow read at a table's first byte, its address folded to a literal (_dist_code[0]: (       >> 3) + SHB) *)
Ltac solve_load_shzk :=
  match goal with
  | |- context [ov_read_bytes bosegs ?m (Z_to_bv 64 (?K + SHB)) 1] =>
      match goal with
      | OR : shz_or ?RT ?Σ ?T ?n, AM : forall m', munch ?W ?m0 m' -> wmono bosegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono bosegs ?m0 m |- _ =>
          rewrite (OR m T (Z_to_bv 64 (K + SHB)) (AM m MU WM) ltac:(lia) eq_refl)
      end; fold_lit_load; load_post
  end.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo | solve_load_shzk ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac shck := zstep; zstep; zstep; zstep; if_false.
Ltac utr := ustep RB_TRAP.
Ltac uptr := utr; zstep; zstep; zstep; utr; utr.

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

Section M.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVR L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Local Notation ERA' := (ERA L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Local Notation ERB' := (ERB L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Lemma M_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma M_INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.
Lemma M_ORlc : shz_or RT Σ Z_LENGTH_CODE 256. Proof. apply (shz_or_lits RT AF Σ _ 256 _ acc_lits_length_code); unfold Z_LENGTH_CODE; lia. Qed.
Lemma M_ORdc : shz_or RT Σ Z_DIST_CODE 512. Proof. apply (shz_or_lits RT AF Σ _ 512 _ acc_lits_dist_code); unfold Z_DIST_CODE; lia. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRR, FRMR, rleB_slots, slowA_saved in FRL; cbn [app] in FRL.

Definition RB_D2 : Z := 0x90540.

(** the continuation at        : a2 = &_dist_code.          1.4 (B,        ): a0 = &_dist_code, a1 = sym_next's
    shadow (as at 1.3.1), a2 free *)
Definition KD1 (Q : machine_state -> Prop) (mb : mem) (Z1 : deflate_state) : Prop :=
  forall (x1 x5 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Z1 m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (rleRB L sp gp tp x1 x5 (wz Z_DIST_CODE) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) x12 x13 x14 x15 x16 x17 x26 x29 x30 x31)
                    F (wz RB_D2) fc None m (seg_rom bosegs)).

Lemma rleB_dist1 : forall (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state)
    (x1 x5 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb Y m zp1 zp2 zp3 zresv ->
  trip_inv Y -> 3 <= ds_match_length Y -> ds_w_size Y = wsG -> ds_lit_bufsize Y = lbG ->
  KD1 Q mb (rdist1 Y) ->
  evt bosegs Q (MS (rleRB L sp gp tp x1 x5 (wz 2) x11 x12 (wz (ds_match_length Y)) x14 x15 x16 x17 x26 x29 x30 x31) F (wz RB_MATCH) fc None m
                  (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W SV ML3 WS LBS HK. winv_intro W. unfold KD1, rleRB, rleRA, RB_D2 in HK. unfold rleRB, rleRA, RB_MATCH.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite LBS in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayAG_ranges haG L _ _ _ LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _
    & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof M_INs as INs. pose proof M_INb as INb. pose proof M_ORlc as ORlc. unfold Z_LENGTH_CODE in ORlc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  open_DSTAGs ST. open_A GA. open_D GD. open_pendGs Gpend. open_ct Glt.
  pose proof (lnag_pend _ LENS) as Lpend. pose proof (lnag_ltf _ LENS) as Lltf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_sb _ _ _ _ _ LAY) as Qsb. pose proof (lag_zb _ _ _ _ _ LAY) as Qzb. unfold apart, sh_apart in Qsb, Qzb.

  (* the shadows of &sym_buf and &sym_next, sym_buf, sym_next, sym_next + 1 stored, the pointer checks, the byte's
     shadow; sym_buf[sym_next++] = 1 *)
  shck.
  ck3. zs. zstep. if_false.
  zs. zstep. zstep. zs. uptr. shck.
  zstep.
  pb_store Gpend (ds_pending_buf Y) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next Y) (wrap8 (wrap16 1)) ltac:(reflexivity).
  (* sym_buf[sym_next++] = 0 *)
  zstep. zstep. if_false.
  zstep. zs. zstep. if_false.
  zs. zstep. zstep. zs. uptr. shck.
  pb_store Gpend (arr_set (ds_pending_buf Y) (lbG + ds_sym_next Y) (wrap8 (wrap16 1))) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next Y + 1)
    (wrap8 (Z.shiftr (wrap16 1) 8)) ltac:(reflexivity).
  (* sym_buf[sym_next++] = len: len - 3, &_length_code, its low byte, the bound's complement, the store.
             1.4 (B): the GOT load of _length_code is GONE (1.3.1 auipc + ld at         /        );                     ;
                     ;                     ;                       (=         = Z_LENGTH_CODE);                   *)
  zstep. zstep. if_false.
  zstep. zs. zstep. if_false.
  zs. zstep. zstep. zs. uptr. shck.
  zstep. zstep. zstep. zstep. zstep.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf Y) (lbG + ds_sym_next Y) (wrap8 (wrap16 1))) (lbG + ds_sym_next Y + 1) (wrap8 (Z.shiftr (wrap16 1) 8)))
    (4 * lbG) (dl_Ab L) (lbG + ds_sym_next Y + 2) (wrap8 (wrap8 (ds_match_length Y - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; change (2^8) with 256; Z.div_mod_to_equations; lia).
  (* _length_code[len]: the index bound, the address, its shadow, the byte *)
  replace (Z.land (ds_match_length Y + -3) 255) with (wrap8 (ds_match_length Y - 3)) by (unfold wrap8; f_equal; lia).
  assert (Rlc : 0 <= wrap8 (ds_match_length Y - 3) < 256) by (apply wrap8_range).
  utr. zstep.
  shck.
  match goal with MIx : mem_inv bosegs _ |- _ =>
    pose proof (u8ro_read bosegs _ Z_LENGTH_CODE (av8 length_code_a 256) (wrap8 (ds_match_length Y - 3)) _ (wa (Z_LENGTH_CODE + wrap8 (ds_match_length Y - 3))) (rod_length_code _ MIx)
                  (av8_nth length_code_a 256 (wrap8 (ds_match_length Y - 3)) ltac:(lia)) ltac:(lia) eq_refl) as RDlc end.
  unfold Z_LENGTH_CODE in RDlc.
  pose proof (length_code_range (wrap8 (ds_match_length Y - 3)) Rlc) as Rcode.
  remember (arr_get length_code_a (wrap8 (ds_match_length Y - 3))) as lcode eqn:Elcode.
  zs. clear RDlc. cbv beta. rewrite (bv8_small lcode) by lia.
  (* dyn_ltree[lcode + 257].Freq++: (lcode + 257) << 2, its bound against ~(s + 212) (sp+96), &dyn_ltree (sp+88),
     the shadow, the count, &_dist_code from the GOT, the count + 1 stored *)
  zstep. zstep. rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
  zstep. unfold wnot. utr. zstep. zstep.
  replace (wz (dl_As L + 212 + (lcode + 257) * 4)) with (wz (dl_As L + 212 + 4 * lcode + 1028)) by (f_equal; lia).
  shck.
  pose proof (u16arr_read bosegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc Y) (ds_dyn_ltree_dl Y) 573) (2 * (lcode + 257))
                (wz (arr_get (ds_dyn_ltree_fc Y) (lcode + 257))) (wa (dl_As L + 212 + 4 * lcode + 1028)) Glt
                (avct_nth_fc _ _ 573 (lcode + 257) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  (*         1.4 (B): no GOT load of _dist_code (1.3.1         /        ); the count + 1 (       ), its store
     (       ), then a0 = &_dist_code pc-relative (                ;                       =         = Z_DIST_CODE),
     as the ASan 1.4 DAA_RlMatch *)
  zstep.
  ct_store_fc Glt (ds_dyn_ltree_fc Y) (ds_dyn_ltree_dl Y) 573 (dl_As L + 212) (lcode + 257) (wrap16 (arr_get (ds_dyn_ltree_fc Y) (lcode + 257) + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rlfc; lia).
  zstep. zstep.

  tr_groupsAGs MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (rdist1 Y) mm zp1 zp2 zp3 zresv) end.
  { subst lcode. unfold rdist1. cbv zeta. rewrite LBS.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRR, FRMR, rleB_slots, slowA_saved; cbn [app]; exact FRL|]. split.
    - constructor; [exn_5; exact GA | exact GB| exact GC| exn_5; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply HK. exact W2.
Qed.

Lemma rleB_dist2 : forall (Q : machine_state -> Prop) (mb : mem) (Z1 : deflate_state)
    (x1 x5 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb Z1 m zp1 zp2 zp3 zresv ->
  3 <= ds_match_length Z1 <= 258 -> 0 <= ds_lookahead Z1 <= 65536 -> ds_match_length Z1 <= ds_lookahead Z1 ->
  0 <= ds_strstart Z1 -> ds_strstart Z1 + ds_match_length Z1 <= 65536 ->
  0 <= ds_sym_next Z1 < 2^18 -> 0 <= ds_sym_end Z1 < 2^18 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc Z1) i < 65536) ->
  (ds_sym_next Z1 <> ds_sym_end Z1 -> ERA' Q mb RB_HEAD (rdist2 Z1)) ->
  (ds_sym_next Z1 = ds_sym_end Z1 -> ERB' Q mb RB_FBA (rdist2 Z1)) ->
  evt bosegs Q (MS (rleRB L sp gp tp x1 x5 (wz Z_DIST_CODE) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) x12 x13 x14 x15 x16 x17 x26 x29 x30 x31)
                  F (wz RB_D2) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rml Rla MLLA Rss Rssml Rsn Rse Rdfc KH KF. winv_intro W.
  unfold ERA, ERB, rleRB, rleRA, RB_HEAD, RB_FBA in KH, KF. unfold rleRB, rleRA, RB_D2.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayAG_ranges haG L _ _ _ LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _
    & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof M_INs as INs. pose proof M_ORdc as ORdc. unfold Z_DIST_CODE in ORdc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 2504, dl_As L + 2748)] m) as MUf.
  open_DSTAGs ST. open_A GA. open_D GD. open_ct Gdt.
  pose proof (lnag_dtf _ LENS) as Ldtf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart in QSs.
  unfold Z_DIST_CODE.

  (* _dist_code[0]: its shadow (ORdc in context for solve_load_shz), the byte dc *)
  shck.
  match goal with MIx : mem_inv bosegs _ |- _ =>
    pose proof (u8ro_read bosegs _ Z_DIST_CODE (av8 dist_code_a 512) 0 _ (wa (Z_DIST_CODE + 0)) (rod_dist_code _ MIx)
                  (av8_nth dist_code_a 512 0 ltac:(lia)) ltac:(lia) eq_refl) as RDdc end.
  unfold Z_DIST_CODE in RDdc.
  pose proof (dist_code_range 0 ltac:(lia)) as Rdc30.
  remember (arr_get dist_code_a 0) as dc eqn:Edc.
  zs. clear RDdc. cbv beta. rewrite (bv8_small dc) by lia.
  (* dc <= 60 (UBSan), dc << 2, its bound against ~(s + 2504) (sp+48), &dyn_dtree (sp+40), the shadow, the count + 1 *)
  zstep. utr. zstep. rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
  zstep. unfold wnot. utr. zstep. zstep.
  replace (wz (dl_As L + 2504 + dc * 4)) with (wz (dl_As L + 2504 + 4 * dc)) by (f_equal; lia).
  shck.
  pose proof (u16arr_read bosegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc Z1) (ds_dyn_dtree_dl Z1) 61) (2 * dc)
                (wz (arr_get (ds_dyn_dtree_fc Z1) dc)) (wa (dl_As L + 2504 + 4 * dc)) Gdt
                (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD. zstep.
  ct_store_fc Gdt (ds_dyn_dtree_fc Z1) (ds_dyn_dtree_dl Z1) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc Z1) dc + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rdfc; lia).
  (* the sym_end test's loads (sym_next, sym_end, match_length, lookahead, each behind its shadow); lookahead -
     match_length, match_length = 0, strstart + match_length *)
  zstep. zstep. if_false.
  ck3. zs. zstep. if_false.
  zstep. zs. zstep. if_false.
  zstep. zs. zstep. if_false.
  zs. zstep. rewrite (swrap32_small (ds_lookahead Z1 - ds_match_length Z1)) by lia. zs.
  zstep. zstep. if_false.
  zs. zstep. zs. zs.

  tr_groupsAGs MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (rdist2 Z1) mm zp1 zp2 zp3 zresv) end.
  { subst dc. unfold rdist2. cbv zeta.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRR, FRMR, rleB_slots, slowA_saved; cbn [app]; exact FRL|]. split.
    - constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exn_5; exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH ltac:(lia)). exact W2.
  - zstep. eapply (KF ltac:(lia)). exact W2.
Qed.
End M.
Arguments KD1 : clear implicits. Arguments KD1 {ALLOC}.
