(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ZdLiftKit3A to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/CkA/CrcA_zkit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require ZdEnvA.    
Import ListNotations.
Open Scope Z_scope.

 

Lemma zx32_lit : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma swrap32_small : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma rw_cells_eq_onA : forall (m m' : word -> option byte) A cs,
  rw_cells psegsAUS m A cs ->
  (forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m' x = m x) ->
  rw_cells psegsAUS m' A cs.
Proof.
  intros m m' A cs [[Hwf (Ha & Hl & Hb)] (Ha' & Hl' & Hw)] E.
  rewrite cells_bytes_length in Hl, Hb by exact Hwf.
  split; [split; [exact Hwf|] | ].
  - split; [lia|]. split; [rewrite cells_bytes_length by exact Hwf; lia|].
    intros i Hi. rewrite cells_bytes_length in Hi by exact Hwf. rewrite <- (Hb i Hi).
    unfold mrd. rewrite E; [reflexivity|]. rewrite wa_unsigned by lia. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. unfold wview. rewrite E.
    + exact (Hw i Hi).
    + rewrite wa_unsigned by lia. lia.
Qed.



Lemma rt_cellsA_eq_on : forall (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
  (forall x : word, AddrAUS.img_lo <= bv_unsigned x < AddrAUS.img_hi -> m' x = m x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m'.
Proof.
  intros m m' (SB & UA & UG & RT & LY) NI.
  set (Fo := [(0, AddrAUS.img_lo); (AddrAUS.img_hi, 2 ^ 64)]).
  assert (Hag : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out Fo m m').
  { intros x Hx. apply NI. pose proof (bv_unsigned_in_range 64 x) as HB. unfold bv_modulus in HB.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HB.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges Fo] in Hx. lia. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *.
  split; [|split; [|split; [|split]]].
  - destruct SB as [G V]. split; eapply rw_cells_eq_onA; [exact G | | exact V | ];
      intros x Hx; apply NI; cbn [cells_size csize] in Hx; unfold A_SHGOT, A_SHVAR in *; lia.
  - unfold uar_on in *. eapply rw_cells_eq_onA; [exact UA|].
    intros x Hx; apply NI; cbn [cells_size csize] in Hx; unfold A_UAR in *; lia.
  - eapply rw_cells_eq_onA; [exact UG|].
    intros x Hx; apply NI; cbn [cells_size csize] in Hx;
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT in *; lia.
  - destruct RT as (R1 & R2 & R3 & R4). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_asan_mem.
    repeat split; (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_agree_out; [exact Hag | | | | eassumption]);
      try (intros x Hx Hin; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges Fo] in Hin; lia); cbn; lia.
  - destruct LY as [L1 L2]. split; eapply rw_cells_eq_onA; [exact L1 | | exact L2 | ];
      intros x Hx; apply NI; cbn [cells_size csize] in Hx; lia.
Qed.
