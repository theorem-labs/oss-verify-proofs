(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_ifaceA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (2) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_ifaceA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (2) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_ifaceA.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_ifaceA.v, source md5
  , moved md5                                  *)
(* reloc-p4cfb ac2bde8fe04041bcb7c0eaa8040e218b *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ItableModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation ity_code := W5N.P.Z_infl_iface.ity_code.
Notation it_bits_get := W5N.P.Z_infl_iface.it_bits_get.
Notation it_bits_set := W5N.P.Z_infl_iface.it_bits_set.
Notation it_result := W5N.P.Z_infl_iface.it_result.

Definition ZA_INFLATE_TABLE : Z := 0xa7c38.   (* [B14         ] g-residue             1.4 B inflate_table's entry (`addi sp,sp,-256`; the jal at        ).  The B stage already held        , and transplant14b moved it a SECOND time as if it were a 1.3.1 inflate_table pc (pcmap-bitab row         ->        ) *)

Definition ZA_ITAB_STACK : Z := 272 + RT_STACK.
(* kit at zero (pc-inflate           ,           s2): inflate_table's fake frame costs no credit *)
Definition ZA_ITAB_COST : Z := 0.

Definition itab_W (L : ilay) (lo sp : Z) : list (Z * Z) := [(lo, sp); (il_As L, il_As L + ZI_SIZE)].

Section Stmts.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition inflate_table_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : ilay) (s : inflate_state) (ty : codetype) (dsel : bool) (lens_ofs codes lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> tp = wz TP_A ->
  a0 = wz (ity_code ty) -> a1 = wz (il_As L + 168 + 2 * lens_ofs) -> a2 = wz codes -> a3 = wz (il_As L + 160) ->
  a4 = wz (il_As L + (if dsel then 140 else 136)) -> a5 = wz (il_As L + 808) ->
  IST haII bsegs m L s ->
  ienvA RT Σ m L s (bv_unsigned sp) lo -> lo + ZA_ITAB_STACK <= bv_unsigned sp -> ZA_ITAB_COST <= rt_credit RT Σ ->
  ilay_below L s lo (bv_unsigned sp) ->
  0 <= lens_ofs -> 0 <= codes -> lens_ofs + codes <= 320 -> 0 <= is_next s <= 1444 -> 0 <= it_bits_get dsel s <= 15 ->
  it_safe ty (is_lens s) lens_ofs codes (is_codes s) (is_next s) (it_bits_get dsel s) (is_work s) = true ->
  (* [A14] g-residue 11-11 (          s1, lext        (B)): a LENS table is built from at most 286 lengths, so the
     walk reads 1.4's lext only below entry 29; a CODES table from at most 19, so it never reaches 1.4's CODES
     base = extra = 0 read (W5A/A/ZA_itab_safe29) *)
  ((ty = LENS -> codes <= 286) /\ (ty = CODES -> codes <= 19) /\ (ty <> DISTS -> 1 <= it_bits_get dsel s <= 15)) ->
  ATY s -> (forall i, 0 <= i < codes -> arr_get (is_lens s) (lens_ofs + i) <= 15) ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INFLATE_TABLE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (itab_W L lo (bv_unsigned sp)) ZA_ITAB_COST m
            (fun v m' => ReturnFrame.table (IST haII bsegs m' L) v (it_result ty dsel lens_ofs codes s))).
End Stmts.
