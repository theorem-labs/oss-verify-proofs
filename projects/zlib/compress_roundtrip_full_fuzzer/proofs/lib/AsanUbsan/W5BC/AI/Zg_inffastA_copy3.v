(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                             md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(*                           (          s1b): this text's conflict blocks resolved by                        (B steps kept, A's n = 0 lines placed; block 1 = OURS), for hand-back to               *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inffastA_copy3.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inffastA_copy3.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inffastA_copy3.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inffastA_copy3.v, source md5
  , moved md5                                  *)
(* reloc-p4cfb 49c1b61217610c59659e7d7439df2fee *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastCtx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.B.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27).
Import Zg_inffast_copy (srcn, srcn_succ, srcn_le, OBT, obt_step, icset_outbuf_twice, ic_outbuf_set).
Import Z_infl_c_pure.

Ltac sh_brh OK BB n := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?p) _ _ _ _) => let q := eval vm_compute in (p + 4) in sh_br OK BB n q end.

Section RTS2.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Section OPC.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).

Local Ltac w3_open HS HSg XO :=
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV); ix_openk XO; pose proof HSg as (LV & FRS & SP0).

Definition opc_postB (hold bits fin : Z) (frF : fromptr) (obF : arr) (outF : Z) (x15 x30 : word) (me : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x14 x29 m',
    ms' = FFCC X s c r F fc fin hold bits 0xa982c (wz (ffromB X frF)) (wz (il_NO (ix_L X) + outF)) (wz (il_NO (ix_L X) + outF)) x10 (wz (il_NO (ix_L X) + outF)) x14 x15
            (wz (il_NO (ix_L X) + outF)) (wz (ffromB X frF)) (wz 0) x29 x30 m'
    /\ munch (ffWlB X) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m'
    /\ FOUTB X c obF outF m' /\ OBT obF outF.

Lemma ffB_opcd : forall pce k fr ob out cnt hold bits fin frF obF outF (x6 x7 x10 x14 x15 x29 x30 : word) (me m : mem),
  (pce = 0xa96f8 \/ pce = 0xa97ac) ->
  CPSB X s -> IΣ RT X Σ -> ART RT Σ me -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c ob out m -> mem_inv bsegs m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> cnt < 2^31 -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt bsegs (opc_postB hold bits fin frF obF outF x15 x30 me)
    (FFCC X s c r F fc fin hold bits pce (wz (ffromB X fr)) x6 x7 x10 (wz (il_NO (ix_L X) + out)) x14 x15 (wz (il_NO (ix_L X) + out)) (wz (ffromB X fr)) (wz cnt) x29 x30 m).
Proof.
  intros pce k. induction k as [|k IH]; intros fr ob out cnt hold bits fin frF obF outF x6 x7 x10 x14 x15 x29 x30 me m
    HPC HS HSg HA Gwin MU WM OUT MI Ho Hol Hc Hk Hc31 Lob HOBT SR Rh Rb Rfin EfrF EobF EoutF; [lia|].
  w3_open HS HSg XO.
  unfold FFCC, FOUTB in *. unfold ff_spB in *.
  pose proof (ffromB_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (AM : forall m', munch (ffWlB X) me m' -> wmono bsegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_of_ffWlB RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWlB in MU, AM.
  assert (Lob1 : arr_len (arr_set ob out (fval (is_window s) ob fr)) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
  assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out (fval (is_window s) ob fr)) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
    by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  pose proof (src_acc1B RT AF X Σ s _ out fr cnt HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACCs.
  pose proof (out_acc1B RT AF X Σ _ out OLV HSg (AM _ MU WM) ltac:(lia)) as ACCd.
  destruct HPC as [-> | ->].
  all: zs; ustep 0xa9c90; zs; ustep 0xa9c90.

  all: sh_reg 24 ACCs RS OK BB; clear ACCs; sh_load RS; sh_brh OK BB 6.
  all: sh_reg 11 ACCd RS OK BB; clear ACCd; sh_load RS.
  all: cp_rd HS OUT Gwin MU WM HOBT SR fr ob out cnt (ffromB X fr) RD RV; cp_ld RD RV.
  all: sh_brh OK BB 29.
  all: set (v0 := fval (is_window s) ob fr) in *.

  all: zs; zs; zs; rewrite ?ZG_dkit.bv_swrap32_id by lia.
  all: cp_st OUT LOB ob out v0 RV.
  all: pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1.
  all: pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
  all: zs; zs; zs; zs; br_cases K.
  1,3: eapply evt_eq; [| eapply (IH (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
         first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | tauto | assumption | lia] ];
       eapply FFCC_intro; ffregB.
  all: assert (E1 : cnt = 1) by lia.
  all: zs.
  all: apply evt_done; unfold opc_postB; do 4 eexists;
       split; [eapply FFCC_intro;
               first [ffregB | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffregB ] |];
       split; [exact MU|]; split; [exact WM|]; split; [assumption|];
       rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit];
       split; [exact OUT| exact OBT1].
Qed.

Definition opa_postB (hold bits fin : Z) (frF : fromptr) (obF : arr) (outF : Z) (x15 x30 : word) (me : mem) : machine_state -> Prop :=
  fun ms' => exists x14 m',
    ms' = FFCC X s c r F fc fin hold bits 0xa99d0 (wz (il_NO (ix_L X) + outF)) (wz 0) (wz (ffromB X frF)) (wz (il_NO (ix_L X) + outF)) (wz (il_NO (ix_L X) + outF)) x14 x15
            (wz (il_NO (ix_L X) + outF)) (wz (ffromB X frF)) (wz (il_NO (ix_L X) + outF + 1)) (wz (il_NO (ix_L X) + outF)) x30 m'
    /\ munch (ffWlB X) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m'
    /\ FOUTB X c obF outF m' /\ OBT obF outF.

Lemma ffB_opa : forall k fr ob out cnt hold bits fin frF obF outF (x5 x11 x14 x15 x29 x30 : word) (me m : mem),
  CPSB X s -> IΣ RT X Σ -> ART RT Σ me -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c ob out m -> mem_inv bsegs m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> cnt < 2^31 -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt bsegs (opa_postB hold bits fin frF obF outF x15 x30 me)
    (FFCC X s c r F fc fin hold bits 0xa9494 x5 (wz cnt) (wz (ffromB X fr)) (wz (il_NO (ix_L X) + out)) x11 x14 x15 (wz (il_NO (ix_L X) + out))
          (wz (ffromB X fr)) (wz (il_NO (ix_L X) + out + 1)) x29 x30 m).
Proof.
  intros k. induction k as [|k IH]; intros fr ob out cnt hold bits fin frF obF outF x5 x11 x14 x15 x29 x30 me m
    HS HSg HA Gwin MU WM OUT MI Ho Hol Hc Hk Hc31 Lob HOBT SR Rh Rb Rfin EfrF EobF EoutF; [lia|].
  w3_open HS HSg XO.
  unfold FFCC, FOUTB in *. unfold ff_spB in *.
  pose proof (ffromB_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (AM : forall m', munch (ffWlB X) me m' -> wmono bsegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_of_ffWlB RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWlB in MU, AM.
  assert (Lob1 : arr_len (arr_set ob out (fval (is_window s) ob fr)) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
  assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out (fval (is_window s) ob fr)) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
    by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  pose proof (src_acc1B RT AF X Σ s _ out fr cnt HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACCs.
  pose proof (out_acc1B RT AF X Σ _ out OLV HSg (AM _ MU WM) ltac:(lia)) as ACCd.

  zs. ustep 0xa9c90. zs. ustep 0xa9c90. zs.

  sh_reg 24 ACCs RS OK BB. clear ACCs. sh_load RS. sh_brh OK BB 28.
  sh_reg 10 ACCd RS OK BB. clear ACCd. sh_load RS.
  cp_rd HS OUT Gwin MU WM HOBT SR fr ob out cnt (ffromB X fr) RD RV. cp_ld RD RV.
  sh_brh OK BB 24.
  set (v0 := fval (is_window s) ob fr) in *.

  zs. zs.
  cp_st OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
  zs. rewrite ?ZG_dkit.bv_swrap32_id by lia. zs. zs. zs. zs. zs. br_cases K.
  - eapply evt_eq; [| eapply (IH (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | assumption | lia] ].
    eapply FFCC_intro; ffregB.
  - assert (E1 : cnt = 1) by lia.
    zs.
    apply evt_done; unfold opa_postB; do 2 eexists;
    split; [eapply FFCC_intro;
            first [ffregB | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffregB ] |].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit].
    split; [exact OUT| exact OBT1].
Qed.

Definition opb_postB (hold bits fin : Z) (frF : fromptr) (obF : arr) (outF : Z) (x15 x19 x24 x30 : word) (me : mem) : machine_state -> Prop :=
  fun ms' => exists x28 m',
    ms' = FFCC X s c r F fc fin hold bits 0xa9a64 (wz (il_NO (ix_L X) + outF)) (wz (il_NO (ix_L X) + outF)) (wz (ffromB X frF)) (wz 0) (wz (ffromB X frF)) (wz (ffromB X frF)) x15
            x19 x24 x28 (wz (il_NO (ix_L X) + outF)) x30 m'
    /\ munch (ffWlB X) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m'
    /\ FOUTB X c obF outF m' /\ OBT obF outF.

Lemma ffB_opb : forall k fr ob out cnt hold bits fin frF obF outF (x6 x7 x15 x19 x24 x28 x30 : word) (me m : mem),
  CPSB X s -> IΣ RT X Σ -> ART RT Σ me -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c ob out m -> mem_inv bsegs m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> cnt < 2^31 -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt bsegs (opb_postB hold bits fin frF obF outF x15 x19 x24 x30 me)
    (FFCC X s c r F fc fin hold bits 0xa99e4 (wz (il_NO (ix_L X) + out)) x6 x7 (wz cnt) (wz (ffromB X fr)) (wz (ffromB X fr)) x15
          x19 x24 x28 (wz (il_NO (ix_L X) + out)) x30 m).
Proof.
  intros k. induction k as [|k IH]; intros fr ob out cnt hold bits fin frF obF outF x6 x7 x15 x19 x24 x28 x30 me m
    HS HSg HA Gwin MU WM OUT MI Ho Hol Hc Hk Hc31 Lob HOBT SR Rh Rb Rfin EfrF EobF EoutF; [lia|].
  w3_open HS HSg XO.
  unfold FFCC, FOUTB in *. unfold ff_spB in *.
  pose proof (ffromB_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (AM : forall m', munch (ffWlB X) me m' -> wmono bsegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_of_ffWlB RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWlB in MU, AM.
  assert (Lob1 : arr_len (arr_set ob out (fval (is_window s) ob fr)) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
  assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out (fval (is_window s) ob fr)) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
    by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  pose proof (src_acc1B RT AF X Σ s _ out fr cnt HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACCs.
  pose proof (out_acc1B RT AF X Σ _ out OLV HSg (AM _ MU WM) ltac:(lia)) as ACCd.

  zs. ustep 0xa9c90. ustep 0xa9c90.

  sh_reg 11 ACCs RS OK BB. clear ACCs. sh_load RS. sh_brh OK BB 28.
  sh_reg 29 ACCd RS OK BB. clear ACCd. sh_load RS.
  cp_rd HS OUT Gwin MU WM HOBT SR fr ob out cnt (ffromB X fr) RD RV. cp_ld RD RV.
  sh_brh OK BB 28.
  set (v0 := fval (is_window s) ob fr) in *.

  zs. zs.
  cp_st OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
  zs. rewrite ?ZG_dkit.bv_swrap32_id by lia. zs. zs. zs. zs. br_cases K.
  - eapply evt_eq; [| eapply (IH (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | assumption | lia] ].
    eapply FFCC_intro; ffregB.
  - assert (E1 : cnt = 1) by lia.
    zs.
    apply evt_done; unfold opb_postB; do 2 eexists;
    split; [eapply FFCC_intro;
            first [ffregB | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffregB ] |].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit].
    split; [exact OUT| exact OBT1].
Qed.
End OPC.
End RTS2.
