(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DecodeTable Require Spec.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import Rod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import Callee6ia.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Variable AHEAPa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate ->
                  list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock -> (word -> option byte) -> Prop.

Definition itable_run6aF : Prop :=
  forall L RNG st LB (M : word -> option byte) (R : bvmap 5 word) (ty : codetype)
         (S lo codes nx bits pb usp : Z) (ra : word) (lens tbl work : arr),

    getr R 10 = zw (Callee6i.cty6 ty) -> getr R 11 = zw (S + 168 + 2 * lo) -> getr R 12 = zw codes ->
    getr R 13 = zw (S + 160) -> getr R 14 = zw pb -> getr R 15 = zw (S + 808) ->
    getr R 2 = zw usp -> getr R 1 = ra -> ret_ok ra ->
    (pb = S + 136 \/ pb = S + 140) ->
    0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> offimg_a S 7176 ->
    mapped M S 7176 -> rod6a_clear M ->

    getr R 4 = zw RATP_A ->
    ATOP + 4096 + ITSTK_a <= usp -> usp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L -> usp mod 16 = 0 ->
    S + 7176 <= usp - ITSTK_a -> mapped M (usp - ITSTK_a) ITSTK_a ->

    AHEAPa L RNG st LB M -> rt_cellsA M ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs M ->
    shz0 s6a_segs M S 7176 -> stk_shz0 s6a_segs M usp ITSTK_a -> stk_shw s6a_segs M usp ITSTK_a ->
    amem_rng S 7176 -> amem_rng (usp - ITSTK_a) ITSTK_a ->

    shz s6a_segs M AddrAS.d_inflate_table__lbase 62 -> shz s6a_segs M AddrAS.d_inflate_table__lext 62 -> shz0 s6a_segs M AddrAS.d_inflate_table__dbase 64 -> shz0 s6a_segs M AddrAS.d_inflate_table__dext 64 ->

    (forall b, In b LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b)
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                             + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= S
               /\ S + 7176 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b) ->
    S + 7176 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ <= S ->

    DecodeTable.Spec.call s6a_segs M S pb ty lens lo codes tbl nx bits work (fun r =>
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.afake_rng L RNG ->
    rng RNG (usp - ITSTK_a) ITSTK_a ->
    rng RNG (shadow_of (usp - ITSTK_a)) (Z.of_nat (nshz (usp - ITSTK_a) ITSTK_a)) ->
    rng RNG S 7176 ->
    rng RNG (shadow_of S) (Z.of_nat (nshz S 7176)) ->
    rng RNG (shadow_of AddrAS.d_inflate_table__lbase) (Z.of_nat (nshz AddrAS.d_inflate_table__lbase 352)) ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw A6a_ITABLE) M s6a_rom) (mkst R' ra M' s6a_rom)
      /\ getr R' 10 = zw (Callee6i.it_ret r) /\ (Callee6i.it_ret r = 0 \/ Callee6i.it_ret r = 1 \/ Callee6i.it_ret r = -1)
      /\ getr R' 2 = zw usp
      /\ (forall rg : reg, reg_in rg it_clob_a = false -> getr R' rg = getr R rg)
      /\ DecodeTable.Spec.post s6a_segs S pb ty nx lens
           (Callee6i.it_ret r) (Callee6i.it_tbl r) (Callee6i.it_table r) (Callee6i.it_bits r) (Callee6i.it_work r) M M'
           (fake_out L ++ stk_out usp ITSTK_a ++ DecodeTable.Spec.fields S pb)
           (Some (fk_keep_out (DecodeTable.Spec.fields S pb) LB M M'

             /\ AHEAPa L RNG st LB M' /\ rt_cellsA M'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs M'
             /\ shz0 s6a_segs M' S 7176 /\ stk_shz0 s6a_segs M' usp ITSTK_a /\ stk_shw s6a_segs M' usp ITSTK_a
             /\ shz s6a_segs M' AddrAS.d_inflate_table__lbase 62 /\ shz s6a_segs M' AddrAS.d_inflate_table__lext 62 /\ shz0 s6a_segs M' AddrAS.d_inflate_table__dbase 64
             /\ shz0 s6a_segs M' AddrAS.d_inflate_table__dext 64))).
End FXG.
