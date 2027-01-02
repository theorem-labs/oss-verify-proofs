(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_bdfullB.v md5                                  *)
(*              (       , RT-both carry share): W5B/BOBB/Zg_bdfullB.v from live:BOBB/Zg_bdfullB.v, source md5                                  *)
(** * B.Zg_bdfullB: Z_FULL_FLUSH's CLEAR_HASH and the lookahead reset, on gzio's patched both image (gzio B2)

    The B twin of [GzDAA.DAA_BdFull1] / [DAA_BdFull2] / [DAA_BdFull3]:
    - [defl_clh1GB]: from         (B.Zg_defl_blocksA's [DKG] at that pc, after the empty stored block):
      head[hash_size - 1] = NIL (the 2-byte store at        ), then the call memset(head, 0, (2 * hsG - 2)) at        
      ([DKMSG_B]) on [set_head X (arr_set (ds_head X) (hsG - 1) 0)];
    - [cut_msetGB]: the call through [memset_icontract], back at         ([DKMSRG_B]) on [clear_hash X] ([DST_CHB]
      rebuilds the state: the head is zero, everything else is untouched);
    - [defl_clh3GB]:         ..        , the lookahead test, the three resets and flush_pending's call
      ([W5BC.G.Zg_defl_blocksA.DKFP3G]). *)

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
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_pendA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_deflA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_bdstoredB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.D_rlkit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_daaKitG.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac pick_inside :=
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

Local Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bosegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write bosegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.

(**        [head[hash_size - 1]]'s byte offset on B: add -1; slli 32; srli 31 (no addiw) *)
Lemma idx2_normB : forall h, 1 <= h <= 2 ^ 31 ->
  Z.shiftr (Z.land (Z.shiftl (h + -1) 32) 18446744073709551615) 31 = 2 * (h - 1).
Proof.
  intros h Hh. rewrite <- (idx2_norm h Hh). f_equal. f_equal. f_equal.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 31) with 2147483648 in Hh. change (2 ^ 64) with 18446744073709551616.
  rewrite Z.mod_small; [reflexivity| lia].
Qed.

(** ** the head's last entry, then the call of memset *)
Section BDFULL1.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(** the state at CLEAR_HASH's memset call (       , back at        ): memset(head, 0, (2 * hsG - 2)) *)
Definition DKMSG_B (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  (* mmap-port 1.4 DEV: the return is         (the jal at        ; the shape map's         is 1.3.1's continuation,
     after 1.4's new slid store), and s2 = As+5932 (1.4 forms it before the store, `lui; addw; add`, and keeps it
     across the call for CLEAR_HASH's slid = 0 and the insert reset), as unit-d's ASan 1.4 DAA_BdFull1 / 2 *)
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y13 y14 y15 y16 y17 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bosegs Q (MS (mkR (wz 0x8ccdc) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_Ah L))
                         (wz 0) (wz (2 * hsG - 2)) y13 y14 y15 y16 y17 (wz (dl_As L + 5932))
                         (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz e_asan_memset) fc None m (seg_rom bosegs)).

Lemma defl_clh1GB : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_hash_size X = hsG ->
  DKMSG_B Σ c Q (set_head X (arr_set (ds_head X) (hsG - 1) 0)) ->
  forall x10, DKG RT Σ0 L wsG hsG lbG flush rest0 lo r me 0x8cc50 Σ c Q x10 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X EHX KMS x10. unfold DKG. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  pose proof (lag_Sh _ _ _ _ _ LAY) as QSh. pose proof (lag_zh _ _ _ _ _ LAY) as Qzh. pose proof (lag_sh _ _ _ _ _ LAY) as Qsh. pose proof (lag_wh _ _ _ _ _ LAY) as Qwh.
  unfold apart, sh_apart in QSh, Qzh, Qsh, Qwh.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ)) by (apply LVf; right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (unbox _ ROOM) as RM0.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 ?GEOd ?SZd]; geo_facts. open_A GA.
  pose proof (lnag_head _ LENS) as Lhead. try rewrite EHX in GA.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  (*                = &head; its shadow (lbu);         beqz ->         *)
  zstep. ck3. slT.
  (*                = &hash_size; its shadow (lb a2);         ld head;         bnez;         lw hash_size *)
  zstep. ck3. zstep. sl. zs.
  (*         add -1; sll 32; srl 31 (2 * (hash_size - 1));                = &head[hash_size - 1] *)
  zstep. zstep. zstep. zstep.
  rewrite (idx2_normB hsG) by lia.
  (*         bltu; snez; seqz; xor; beqz;                  ;         and 1;         bnez *)
  gF. zstep. zstep. zstep. gX. gF.
  zstep. al2 (dl_Ah L + 2 * (hsG - 1)). gF.
  ck3. sl.
  (* head[hash_size - 1] = NIL *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(dl_Ah L, dl_Ah L + 2 * hsG)] mm) as MUh end.
  open_u16Gs Ghead.
  (* 1.4: lui a3, 1; addw s2, a3, 1836; add s2, s3, s2 (s2 = As+5932), before the store *)
  zstep. zstep. zstep.
  st16 Ghead (ds_head X) hsG (dl_Ah L) (hsG - 1) 0 ltac:(reflexivity).
  (*                 ;                           *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Ghead3 : dheadGs bosegs mm L (set_head X (arr_set (ds_head X) (hsG - 1) 0)) hsG) by (unfold dheadGs, u16arr; dsred; exact Ghead) end.
  clear Ghead.
  tr_groupsAGs MUh.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mC end.
  assert (DI2 : DI Σ c (set_head X (arr_set (ds_head X) (hsG - 1) 0)) (spF L flush j0 j128) mC).
  { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mC _ _ DI0 MU WM); [assumption| assumption| assumption| | | |].
    - split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead3| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY1| assumption| assumption].
    - dsred. apply (dout_agree bosegs m mC L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mC _ _ MUh); [lia| lia| cbn [disjoint_from]; slia].
    - dsred. exact ROOM.
    - unfold spF, deflA_saved. cbn [app]. exact FR. }
  try replace (2 * (hsG - 1)) with (2 * hsG - 2) by lia.
  unfold DKMSG_B in KMS. eapply KMS. exact DI2.
Qed.
End BDFULL1.
Arguments DKMSG_B : clear implicits. Arguments DKMSG_B {ALLOC}.

(** ** the memset call *)

(** the head before the memset: its first (2 * hsG - 2) bytes are writable and its last entry is NIL *)
Lemma head_split_lastB : forall (m : mem) A (a : arr) n, 1 <= n ->
  arr_len a = n -> u16arr bosegs m A (av16 (arr_set a (n - 1) 0) n) ->
  wr_at bosegs m A (2 * n - 2) /\ rw_cells bosegs m (A + (2 * n - 2)) [C2 (wz 0)].
Proof.
  intros m A a n Hn LA H.
  pose proof (av16_nth (arr_set a (n - 1) 0) n (n - 1) ltac:(lia)) as NT.
  rewrite arr_get_set_same in NT by lia.
  destruct (u16s_split _ _ _ NT) as (pre & post & EW & LP & _ & LU).
  assert (EP : post = []).
  { pose proof (av16_length (arr_set a (n - 1) 0) n) as LL. rewrite EW, length_app in LL. cbn [length] in LL.
    destruct post as [|p post]; [reflexivity| cbn [length] in LL; lia]. }
  subst post.
  unfold u16arr in H. rewrite EW, u16s_app in H. apply u8arr_app in H. destruct H as [[_ H1] H2].
  rewrite LU in H1, H2. replace (Z.of_nat (2 * Z.to_nat (n - 1))) with (2 * n - 2) in H1, H2 by lia.
  split; [exact H1|].
  exact (ZA_trkit.u16arr_to_cells m (A + (2 * n - 2)) [wz 0] H2).
Qed.

(** the bytes of the state that CLEAR_HASH's memset leaves alone *)
Definition ch_keepB (L : dlay) (wsG hsG lbG : Z) (x : Z) : Prop :=
  dl_As L <= x < dl_As L + DS_SIZE \/ dl_Aw L <= x < dl_Aw L + (2 * wsG) \/ dl_Ap L <= x < dl_Ap L + (2 * wsG)
  \/ dl_Ab L <= x < dl_Ab L + (4 * lbG).

Lemma DST_CHB {ALLOC : allocator} : forall {wsG hsG lbG : Z} (m m' : mem) L X h,
  DSTAGs haG bosegs m L (set_head X h) wsG hsG lbG -> arr_len (ds_head X) = ds_hash_size X -> ds_hash_size X = hsG ->
  1 <= hsG ->
  (forall x, ch_keepB L wsG hsG lbG x -> m' (wa x) = m (wa x)) ->
  u8arr bosegs m' (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat (2 * hsG - 2))) -> rw_cells bosegs m' (dl_Ah L + (2 * hsG - 2)) [C2 (wz 0)] ->
  DSTAGs haG bosegs m' L (clear_hash X) wsG hsG lbG.
Proof.
  intros wsG hsG lbG m m' L X h ST LHX EHX H1 AG HZ HC. open_DSTAGs ST.
  assert (G : forall lo hi, (forall x, lo <= x < hi -> ch_keepB L wsG hsG lbG x) -> agree_iv lo hi m m') by (intros lo hi H a Ha; apply AG, H, Ha).
  constructor.
  - apply (dsA_agree bosegs m m' L); [exact GA| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dsB_agree haG bosegs m m' L); [exact GB| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dsC_agree bosegs m m' L); [exact GC| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dsD_agree bosegs m m' L); [exact GD| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dlt_agree bosegs m m' L); [exact Glt| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (ddt_agree bosegs m m' L); [exact Gdt| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dbt_agree bosegs m m' L); [exact Gbt| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dblc_agree bosegs m m' L); [exact Gblc| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dheap_agree bosegs m m' L); [exact Gheap| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (ddep_agree bosegs m m' L); [exact Gdep| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dwinGs_agree bosegs m m' L); [exact Gwin| apply G; intros x Hx; unfold ch_keepB; lia| first [lia | geo_facts; lia]].
  - apply (dprevGs_agree bosegs m m' L); [exact Gprev| apply G; intros x Hx; unfold ch_keepB; lia| first [lia | geo_facts; lia]].
  - unfold dheadGs, clear_hash. dsred. rewrite EHX. apply (head_clearedG bosegs); [exact H1| exact HZ| exact HC| rewrite LHX; exact EHX].
  - apply (dpendGs_agree bosegs m m' L); [exact Gpend| apply G; intros x Hx; unfold ch_keepB; lia| first [lia | geo_facts; lia]].
  - unfold clear_hash. destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; dsred; rewrite ?arr_len_fill, ?arr_len_set;
      [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact LHX| exact l13].
  - exact LAY.
  - assumption.
  - assumption.
Qed.

Section RET.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(** back from CLEAR_HASH's memset at         (the callee kept s0..s11) *)
Definition DKMSRG_B (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  (* mmap-port 1.4 DEV: back at         with s2 = As+5932 (see [DKMSG_B]) *)
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bosegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 y10 y11 y12
                         y13 y14 y15 y16 y17 (wz (dl_As L + 5932)) (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz 0x8ccdc) fc None m (seg_rom bosegs)).
End RET.
Arguments DKMSRG_B : clear implicits. Arguments DKMSRG_B {ALLOC}.

Section MSCALL.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -256)).
Local Notation CK' := (CK RT PMc POST).

(** the call at        : memset(head, 0, (hash_size - 1) * 2), back at         on [clear_hash X] *)
Lemma cut_msetGB : forall Σ c X,
  ds_hash_size X = hsG ->
  (forall Σ', DKMSRG_B RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK' Σ') (clear_hash X)) ->
  DKMSG_B RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) (set_head X (arr_set (ds_head X) (hsG - 1) 0)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X EHX KR. unfold DKMSG_B. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof DR as [ZSc ST].
  pose proof ENV as [HAe MIe STKe LOWe TOPe ALe _ LVf _ _ _ _].
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). cbn [di_top haG] in RS. unfold ZA_SEGTOP
    in RS.
  pose proof BEL as BEL'. below_openAG BEL'.
  assert (INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ)) by (apply LVf; right; left; reflexivity).
  assert (LHX : arr_len (ds_head X) = ds_hash_size X).
  { pose proof (lnag_head _ (stg_lens _ _ _ _ _ _ _ _ _ ST)) as LN. change (arr_len (arr_set (ds_head X) (hsG - 1) 0) = ds_hash_size X) in LN.
    rewrite arr_len_set in LN. exact LN. }
  assert (GH : u16arr bosegs m (dl_Ah L) (av16 (arr_set (ds_head X) (hsG - 1) 0) hsG)) by exact (stg_head _ _ _ _ _ _ _ _ _ ST).
  destruct (head_split_lastB m (dl_Ah L) (ds_head X) hsG ltac:(lia) (eq_trans LHX EHX) GH) as (WRH & HC0).
  apply (MSET Σ PMc (wz 0x8ccdc) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_Ah L)) (wz 0) (wz (2 * hsG - 2)) y13 y14 y15 y16 y17
           (wz (dl_As L + 5932)) (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31 F fc m
           (dl_Ah L) (2 * hsG - 2) (Z_to_bv 8 0) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - lia.
  - lia.
  - exact (D_rlkit.checked_dst_live RT AF Σ m fbw (dl_Ah L) (2 * hsG) (dl_Ah L) (2 * hsG - 2) HAe INh ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact HAe.
  - exact MIe.
  - unfold call_ok. rewrite EU. split; [exact STKe|]. split; [exact LOWe|]. unfold RT_STACK, USTACK_TOP in *.
    split; [lia|]. split; [lia|]. exact ALe.
  - exact Hc.
  - intros c4 Hc4. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m4 & RS4 & RA4 & PRES4 & BZ4) & Hc4'). clear Hc4.
    destruct RS4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & ->).
    rewrite EU in RA4, PRES4. rewrite (ret_pc_even 0x8ccdc) in Hc4' by lia.
    assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x
                                           /\ ~ (dl_Ah L <= x < dl_Ah L + (2 * hsG - 2))) (bv_unsigned a) -> m4 a = m a)
      by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
    assert (HZ4 : u8arr bosegs m4 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat (2 * hsG - 2)))).
    { split; [exact BZ4|]. rewrite repeat_length. replace (Z.of_nat (Z.to_nat (2 * hsG - 2))) with (2 * hsG - 2) by lia.
      destruct RA4 as (_ & _ & WM4 & _). exact (wr_at_transport bosegs m m4 _ _ WRH WM4). }
    assert (HC4 : rw_cells bosegs m4 (dl_Ah L + (2 * hsG - 2)) [C2 (wz 0)]).
    { apply (rw_cells_agree bosegs m m4 _ _ HC0). apply (agree_iv_of_pw _ m m4 _ _ PW4); [lia| cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_Ah L), (2 * hsG); split; [exact INh| lia]| lia]. }
    assert (KEEP : forall x, ch_keepB L wsG hsG lbG x -> m4 (wa x) = m (wa x)).
    { intros x Hx. unfold ch_keepB in Hx.
      pose proof (lag_sh _ _ _ _ _ LAY) as A1. pose proof (lag_wh _ _ _ _ _ LAY) as A2. pose proof (lag_ph _ _ _ _ _ LAY) as A3. pose proof (lag_hb _ _ _ _ _ LAY) as A4.
      unfold apart in A1, A2, A3, A4.
      assert (EX : bv_unsigned (wa x) = x) by (unfold wa; apply unsigned_lit; lia).
      apply PW4. rewrite EX. split; [| lia]. right; right; left.
      destruct Hx as [Hx|[Hx|[Hx|Hx]]].
      - exists (dl_As L), 5968. split; [apply LVf; do 4 right; left; reflexivity| lia].
      - exists (dl_Aw L), (2 * wsG). split; [apply LVf; do 3 right; left; reflexivity| lia].
      - exists (dl_Ap L), (2 * wsG). split; [apply LVf; do 2 right; left; reflexivity| lia].
      - exists (dl_Ab L), (4 * lbG). split; [apply LVf; left; reflexivity| lia]. }
    pose proof (DST_CHB (ALLOC := ALLOC) m m4 L X (arr_set (ds_head X) (hsG - 1) 0) ST LHX EHX ltac:(lia) KEEP HZ4 HC4)
      as DST4.
    pose proof (dinvG_tcallB (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo r me CTX Σ Σ c 0 _ _ m m4 (clear_hash X)
                  [(dl_Ah L, dl_Ah L + (2 * hsG - 2))] DI0 eq_refl RA4 ltac:(unfold za_same; repeat split; first [lia | exact (fun _ h => h)])
                  ltac:(intros a Ha Ho; apply PRES4; [exact Ha| cbn [outside] in Ho; lia])) as DI1.
    rewrite Z.add_0_r in DI1.
    specialize (DI1 ltac:(intros x Hx; unfold deflA_W, slow_W in Hx; cbn [outside] in Hx |- *;
                          destruct Hx as (_ & _ & _ & _ & _ & H6 & _); refine (conj _ I); lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; refine (conj _ I); clear - GRw GRh GRl GRwa GRha GRla Hx LO Bh; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; pose proof (lag_Sh _ _ _ _ _ LAY) as QSh; unfold apart in QSh;
                          refine (conj _ I); clear - GRw GRh GRl GRwa GRha GRla Hx QSh; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; pose proof (iog_oh _ _ _ _ _ _ _ _ _ IO) as SEPoh; unfold apart in SEPoh;
                          refine (conj _ I); clear - GRw GRh GRl GRwa GRha GRla Hx SEPoh; lia)).
    specialize (DI1 DST4 eq_refl).
    pose proof (KR Σ F4 fc (wz 0x8ccdc) w0 w1 w2 y9 (wz (dl_Ah L)) d1 d2 d3 d4 d5 d6 d7 y25 y26 y27 w3 w4 w5 w6
                   j0 j128 m4 DI1) as W.
    exact (cps_of_evtK RT AF Σ PMc POST _ MST W T c4 Hc4' Hk).
Qed.
End MSCALL.

(** ** after the memset: the lookahead reset and flush_pending's call *)
Section BDFULL3.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(**         ..        : the lookahead test, the three resets, the call of flush_pending *)
Lemma defl_clh3GB : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_lookahead X < 2^31 ->
  DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q
    (if Z.eqb (ds_lookahead X) 0 then set_insert (set_block_start (set_strstart X 0) 0) 0 else X) ->
  DKMSRG_B RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X RLA KFP. unfold DKMSRG_B. intros F fc. intros until m. intros DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (RLA' : - 2^31 <= ds_lookahead X < 2^31) by lia.
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5932, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  open_DSTAGs ST. open_A GA. open_D GD.
  pose proof (unbox _ ROOM) as RM0.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  (* mmap-port 1.4 DEV (as unit-d's ASan 1.4 DAA_BdFull3): CLEAR_HASH's new s->slid = 0 at         ..        :
     a0 = s2 + 28 = As+5960 (the slid junk cell of the 5-hole dsD), its shadow check, the store *)
  zstep. ck3. sl. zs.
  (*                = &lookahead; its shadow; lw lookahead; ld a2 (strm); ld s4; ld s6 (reloads); bnez *)
  zstep. ck3. sl. zs.
  zstep. zstep. zstep. zstep.
  if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
  - (* lookahead <> 0: straight to flush_pending (the slid store stays) *)
    zstep. zstep.
    name_mem mB.
    replace (ds_lookahead X =? 0) with false in KFP by (symmetry; apply Z.eqb_neq; lia). cbv beta iota in KFP.
    unfold DKFP3G in KFP. eapply KFP.
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU WM); [assumption| assumption| assumption| | | |].
    + split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      tr_groupsAGs MUg.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC
                   | exists hD0, hD1, hD2, hD3; eexists; unfold dsD_cells; dsred; eapply rw_cells_sim; [exact GD| cells_sim_tac]
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    + dsred. apply (dout_agree bosegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
    + dsred. exact ROOM.
    + unfold spF, deflA_saved. cbn [app]. exact FR.
  - (* lookahead = 0: strstart = 0, block_start = 0, insert = 0 (1.4: insert's address is s2 = As+5932) *)
    zstep. ck3. sl. zs.
    zstep. ck3. slT. zs.
    ck3. sl. zs.
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mB end.
    replace (ds_lookahead X =? 0) with true in KFP by (symmetry; apply Z.eqb_eq; lia). cbv beta iota in KFP.
    unfold DKFP3G in KFP. eapply KFP.
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU WM); [assumption| assumption| assumption| | | |].
    + split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      tr_groupsAGs MUg.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC
                   | exists hD0, hD1, hD2, hD3; eexists; unfold dsD_cells; dsred; eapply rw_cells_sim; [exact GD| cells_sim_tac]
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    + dsred. apply (dout_agree bosegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
    + dsred. exact ROOM.
    + unfold spF, deflA_saved. cbn [app]. exact FR.
Qed.
End BDFULL3.
