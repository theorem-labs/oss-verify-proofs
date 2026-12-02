(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                             md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(*                           (          s1b): this text's conflict blocks resolved by                        (B steps kept, A's n = 0 lines placed; block 1 = OURS), for hand-back to               *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                           md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy2.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy2.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy2.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy2.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 8687a50d130fb03573f6fdf304ae9a7d *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_tab.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastCtx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastMem.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_adler32_kitA.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27).
Import Zg_inffast_copy (srcn, srcn_succ, srcn_le, OBT, obt_step, icset_outbuf_twice, ic_outbuf_set).
Import Z_infl_c_pure.

Section RTS2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Section DO3.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).

Local Ltac w3_open HS HSg XO :=
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV); ix_openk XO; pose proof HSg as (LV & FRS & SP0).
Local Ltac w3_fin MU WM OUT HOBT :=
  apply evt_done; unfold w3_postB; do 12 eexists;
  split; [eapply FFCB_intro; fnorm; unfold ff_spB; ffregB|];
  split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [unfold FOUTB; exact OUT| exact HOBT].

Local Ltac src_acc ACC HS HSg AMU SR :=
  pose proof (src_acc1B RT AF X Σ s _ _ _ _ HS HSg AMU SR ltac:(lia) ltac:(lia)) as ACC; unfold ffromB in ACC; cbn [faddr] in ACC.

Lemma ffB_do3t : forall ob out0 j len dist hold bits fin obF outF (x6 x7 x10 x11 x14 x24 x28 x29 : word) (me m : mem),
  CPSB X s -> IΣ RT X Σ -> ART RT Σ me -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c ob (out0 + j) m -> mem_inv bsegs m ->
  0 <= out0 -> 0 <= j -> out0 + j + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len <= 2 -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob (out0 + j) -> 1 <= dist <= out0 -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out0 + j - dist)) ob (out0 + j) (Z.to_nat len) -> outF = out0 + j + len ->
  evt bsegs (w3_postB X s c r F fc hold bits fin obF outF me)
    (FFCC X s c r F fc fin hold bits 0xa962c (wz j) x6 x7 x10 x11 x14 (wz len) (wz (il_NO (ix_L X) + out0)) x24 x28 x29 (wz (il_NO (ix_L X) + out0 - dist)) m).
Proof.
  intros ob out0 j len dist hold bits fin obF outF x6 x7 x10 x11 x14 x24 x28 x29 me m HS HSg HA Gwin MU WM OUT MI Ho Hj Hol Hlen Lob HOBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  w3_open HS HSg XO.
  unfold FFCC, FOUTB in *. unfold ff_spB in *.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) (out0 + j) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (AM : forall m', munch (ffWlB X) me m' -> wmono bsegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_of_ffWlB RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWlB in MU, AM.
  assert (SR : srcn s (out0 + j) (FOut (out0 + j - dist)) len) by (cbn; lia).
  subst obF outF.

  zs. zs. br_cases K0.
  { assert (E0 : len = 0) by lia. subst len.
    change (Z.to_nat 0) with 0%nat. cbn [cblit]. rewrite Z.add_0_r. w3_fin MU WM OUT HOBT. }

  zs. ustep 0xa9c90. ustep 0xa9c90.
  src_acc ACC HS HSg (AM _ MU WM) SR.
  sh_reg 11 ACC RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 14 0xa9650.
  zs.
  pose proof (out_acc1B RT AF X Σ _ (out0 + j) OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_reg 5 ACC RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM HOBT SR (FOut (out0 + j - dist)) ob (out0 + j) len (il_NO (ix_L X) + out0 - dist + j) RD RV. cp_ld RD RV.
  sh_br OK BB 7 0xa9668.
  set (v0 := fval (is_window s) ob (FOut (out0 + j - dist))) in *.
  zs. cp_st OUT LOB ob (out0 + j) v0 RV.
  pose proof (obt_step ob (out0 + j) v0 HOBT ltac:(lia) RV) as OBT1.
  zs. br_cases K1.
  -
    assert (E1 : len = 1) by lia. subst len. zs. zs.
    subst v0. change (Z.to_nat 1) with 1%nat. cbn [cblit]. w3_fin MU WM OUT OBT1.
  - assert (E2 : len = 2) by lia. subst len.
    pose proof (srcn_succ s (out0 + j) (FOut (out0 + j - dist)) 2 SR ltac:(lia)) as SR1. cbn [from_succ] in SR1.

    zs. ustep 0xa9c90. ustep 0xa9c90.
    src_acc ACC HS HSg (AM _ MU WM) SR1.
    sh_reg 7 ACC RS OK BB. clear ACC.
    sh_load RS. sh_br OK BB 14 0xa9690.
    zs.
    pose proof (out_acc1B RT AF X Σ _ (out0 + j + 1) OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
    sh_reg 7 ACC RS OK BB. clear ACC.
    sh_load RS.
    cp_rd HS OUT Gwin MU WM OBT1 SR1 (FOut (out0 + j - dist + 1)) (arr_set ob (out0 + j) v0) (out0 + j + 1) 1 (il_NO (ix_L X) + out0 - dist + j + 1) RD RV0. cp_ld RD RV0.
    sh_br OK BB 11 0xa96a8.
    set (v1 := fval (is_window s) (arr_set ob (out0 + j) v0) (FOut (out0 + j - dist + 1))) in *.
    zs. cp_st OUT LOB (arr_set ob (out0 + j) v0) (out0 + j + 1) v1 RV0.
    pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
    zs. zs.
    change (Z.to_nat 2) with 2%nat. cbn [cblit from_succ]. subst v0 v1.
    replace (out0 + j + 2) with (out0 + j + 1 + 1) by lia.
    w3_fin MU WM OUT OBT2.
Qed.

Lemma ffB_do3l : forall k ob out0 j len dist hold bits fin obF outF (x6 x7 x10 x11 x14 x24 x28 x29 : word) (me m : mem),
  CPSB X s -> IΣ RT X Σ -> ART RT Σ me -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c ob (out0 + j) m -> mem_inv bsegs m ->
  0 <= out0 -> 0 <= j -> out0 + j + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> len <= 3 * Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob (out0 + j) -> 1 <= dist <= out0 -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out0 + j - dist)) ob (out0 + j) (Z.to_nat len) -> outF = out0 + j + len ->
  evt bsegs (w3_postB X s c r F fc hold bits fin obF outF me)
    (FFCC X s c r F fc fin hold bits 0xa952c (wz j) x6 x7 x10 x11 x14 (wz len) (wz (il_NO (ix_L X) + out0)) x24 x28 x29 (wz (il_NO (ix_L X) + out0 - dist)) m).
Proof.
  intros k; induction k as [|k IH]; [intros; lia|].
  intros ob out0 j len dist hold bits fin obF outF x6 x7 x10 x11 x14 x24 x28 x29 me m HS HSg HA Gwin MU WM OUT MI Ho Hj Hol H3 Hk Lob HOBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  w3_open HS HSg XO.
  unfold FFCC, FOUTB in *. unfold ff_spB in *.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) (out0 + j) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (AM : forall m', munch (ffWlB X) me m' -> wmono bsegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_of_ffWlB RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWlB in MU, AM.
  assert (SR : srcn s (out0 + j) (FOut (out0 + j - dist)) len) by (cbn; lia).

  zs. zs. ustep 0xa9c90. zs. zs. ustep 0xa9c90.

  src_acc ACC HS HSg (AM _ MU WM) SR.
  sh_reg 6 ACC RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 14 0xa9554.
  pose proof (out_acc1B RT AF X Σ _ (out0 + j) OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_reg 11 ACC RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM HOBT SR (FOut (out0 + j - dist)) ob (out0 + j) len (il_NO (ix_L X) + out0 - dist + j) RD RV. cp_ld RD RV.
  sh_br OK BB 29 0xa9568.
  set (v0 := fval (is_window s) ob (FOut (out0 + j - dist))) in *.
  cp_st OUT LOB ob (out0 + j) v0 RV.
  pose proof (obt_step ob (out0 + j) v0 HOBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s (out0 + j) (FOut (out0 + j - dist)) len SR ltac:(lia)) as SR1. cbn [from_succ] in SR1.

  ustep 0xa9c90. ustep 0xa9c90.
  src_acc ACC HS HSg (AM _ MU WM) SR1.
  sh_reg 28 ACC RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 14 0xa9584.
  pose proof (out_acc1B RT AF X Σ _ (out0 + j + 1) OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_reg 7 ACC RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM OBT1 SR1 (FOut (out0 + j - dist + 1)) (arr_set ob (out0 + j) v0) (out0 + j + 1) (len - 1) (il_NO (ix_L X) + out0 - dist + j + 1) RD RV0. cp_ld RD RV0.
  sh_br OK BB 28 0xa9598.
  set (v1 := fval (is_window s) (arr_set ob (out0 + j) v0) (FOut (out0 + j - dist + 1))) in *.
  zs. cp_st OUT LOB (arr_set ob (out0 + j) v0) (out0 + j + 1) v1 RV0.
  pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
  pose proof (srcn_succ s (out0 + j + 1) (FOut (out0 + j - dist + 1)) (len - 1) SR1 ltac:(lia)) as SR2. cbn [from_succ] in SR2.
  replace (out0 + j - dist + 1 + 1) with (out0 + j - dist + 2) in SR2 by lia.

  ustep 0xa9c90. zs. ustep 0xa9c90.
  src_acc ACC HS HSg (AM _ MU WM) SR2.
  sh_reg 6 ACC RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 14 0xa95bc.
  pose proof (out_acc1B RT AF X Σ _ (out0 + j + 1 + 1) OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_reg 11 ACC RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM OBT2 SR2 (FOut (out0 + j - dist + 2)) (arr_set (arr_set ob (out0 + j) v0) (out0 + j + 1) v1) (out0 + j + 1 + 1) (len - 1 - 1)
        (il_NO (ix_L X) + out0 - dist + j + 2) RD RV1. cp_ld RD RV1.
  sh_br OK BB 6 0xa95d0.
  set (v2 := fval (is_window s) (arr_set (arr_set ob (out0 + j) v0) (out0 + j + 1) v1) (FOut (out0 + j - dist + 2))) in *.
  cp_st OUT LOB (arr_set (arr_set ob (out0 + j) v0) (out0 + j + 1) v1) (out0 + j + 1 + 1) v2 RV1.
  pose proof (obt_step _ _ v2 OBT2 ltac:(rewrite !arr_len_set; lia) RV1) as OBT3.
  set (ob3 := arr_set (arr_set (arr_set ob (out0 + j) v0) (out0 + j + 1) v1) (out0 + j + 1 + 1) v2) in *.
  assert (EobF3 : obF = cblit (is_window s) (FOut (out0 + (j + 3) - dist)) ob3 (out0 + (j + 3)) (Z.to_nat (len - 3))).
  { subst obF ob3 v0 v1 v2. replace (Z.to_nat len) with (S (S (S (Z.to_nat (len - 3))))) by lia. cbn [cblit from_succ].
    replace (out0 + j - dist + 1 + 1 + 1) with (out0 + (j + 3) - dist) by lia. replace (out0 + j - dist + 1 + 1) with (out0 + j - dist + 2) by lia.
    replace (out0 + j + 1 + 1 + 1) with (out0 + (j + 3)) by lia. reflexivity. }
  assert (Lob3 : arr_len ob3 = Z.of_nat (length (ix_rest0 X))) by (subst ob3; rewrite !arr_len_set; exact Lob).
  replace (out0 + j + 1 + 1) with (out0 + (j + 3) - 1) in OUT by lia.
  assert (OUT3 : u8arr bsegs _ (il_NO (ix_L X)) (Z_infl_defs.iout_bytes (ix_rest0 X) (icset_outbuf c ob3) (out0 + (j + 3))))
    by (replace (out0 + (j + 3)) with (out0 + (j + 3) - 1 + 1) by lia; exact OUT).
  replace (out0 + j + 1 + 1 + 1) with (out0 + (j + 3)) in OBT3 by lia.
  clearbody ob3. clear HOBT OBT1 OBT2 SR SR1 SR2 EobF RV RV0.

  zs. rewrite ?ZG_dkit.bv_swrap32_id by lia. zs. zs. br_cases K.
  - eapply evt_eq; [| eapply (IH ob3 out0 (j + 3) (len - 3) dist);
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT3 | exact EobF3 | exact OBT3 | exact Lob3 | assumption | lia] ].
    eapply FFCC_intro; ffregB.
  - zs. eapply evt_eq; [| eapply (ffB_do3t ob3 out0 (j + 3) (len - 3) dist);
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT3 | exact EobF3 | exact OBT3 | exact Lob3 | assumption | lia] ].
    eapply FFCC_intro; ffregB.
Qed.

Lemma ffB_do3 : forall ob out len dist hold bits fin obF outF (x5 x6 x7 x10 x11 x14 x24 x28 x29 : word) (me m : mem),
  CPSB X s -> IΣ RT X Σ -> ART RT Σ me -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c ob out m -> mem_inv bsegs m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> 1 <= dist <= out -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out - dist)) ob out (Z.to_nat len) -> outF = out + len ->
  evt bsegs (w3_postB X s c r F fc hold bits fin obF outF me)
    (FFCC X s c r F fc fin hold bits PB_FF_OUT x5 x6 x7 x10 x11 x14 (wz len) (wz (il_NO (ix_L X) + out)) x24 x28 x29 (wz dist) m).
Proof.
  intros ob out len dist hold bits fin obF outF x5 x6 x7 x10 x11 x14 x24 x28 x29 me m HS HSg HA Gwin MU WM OUT MI Ho Hol H3 Lob HOBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_openk XO.
  unfold FFCC, PB_FF_OUT in *. unfold ff_spB in *.
  ustep 0xa9c90. do 4 zs. ustep 0xa9c90. zs. zs.
  eapply evt_eq; [| eapply (ffB_do3l (Z.to_nat len) ob out 0 len dist);
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | rewrite Z.add_0_r; exact OUT | rewrite Z.add_0_r; exact EobF | rewrite Z.add_0_r; exact HOBT | exact Lob | assumption | lia] ].
  eapply FFCC_intro; ffregB.
Qed.
End DO3.
End RTS2.
