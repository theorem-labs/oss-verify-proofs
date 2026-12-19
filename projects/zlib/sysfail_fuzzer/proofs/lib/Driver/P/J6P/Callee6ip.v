(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Callee6ip to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/Callee6i.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12. Link the shared inflate_table interface. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DecodeTable Require Spec.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees InftreesCoverage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p InflCtx6p.
Import ListNotations.
Local Open Scope Z_scope.
 
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition A6P_ITABLE : Z := AddrPS.f_inflate_table.
 
Definition ITFR6p : Z := 192.

 
Definition cty6p (ty : codetype) : Z := match ty with CODES => 0 | LENS => 1 | DISTS => 2 end.

 
Definition it_ret   (r : Z * arr * Z * Z * arr) : Z   := fst (fst (fst (fst r))).
Definition it_tbl   (r : Z * arr * Z * Z * arr) : arr := snd (fst (fst (fst r))).
Definition it_table (r : Z * arr * Z * Z * arr) : Z   := snd (fst (fst r)).
Definition it_bits  (r : Z * arr * Z * Z * arr) : Z   := snd (fst r).
Definition it_work  (r : Z * arr * Z * Z * arr) : arr := snd r.

 
Definition it_clob6p : list reg := (1 :: c_clob)%bv.

Definition itable_run6p : Prop :=
  forall (M : word -> option byte) (R : bvmap 5 word) (ty : codetype)
         (S lo codes nx bits pb usp : Z) (ra : word) (lens tbl work : arr),
     
    getr R 10 = zw (cty6p ty) -> getr R 11 = zw (S + 168 + 2 * lo) -> getr R 12 = zw codes ->
    getr R 13 = zw (S + 160) -> getr R 14 = zw pb -> getr R 15 = zw (S + 808) ->
    getr R 2 = zw usp -> getr R 1 = ra -> ret_ok ra ->
    (pb = S + 136 \/ pb = S + 140) ->
     
    0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> offimg S 7176 ->
    IMG6P_TOP + ITFR6p <= usp -> usp < 2 ^ 63 -> usp <= 2 ^ 47 -> usp mod 16 = 0 -> S + 7176 <= usp - ITFR6p ->    
     
    mapped M (usp - ITFR6p) ITFR6p -> mapped M S 7176 -> rod6p_clear M ->
    DecodeTable.Spec.call DPSImg.psegsS M S pb ty lens lo codes tbl nx bits work (fun r =>
    exists R' M',
      msteps DPSImg.psegsS (mkst R (zw A6P_ITABLE) M s6p_rom) (mkst R' ra M' s6p_rom)
      /\ getr R' 10 = zw (it_ret r) /\ (it_ret r = 0 \/ it_ret r = 1 \/ it_ret r = -1)
      /\ getr R' 2 = zw usp
      /\ (forall rg : reg, reg_in rg it_clob6p = false -> getr R' rg = getr R rg)
      /\ DecodeTable.Spec.post DPSImg.psegsS S pb ty nx lens
           (it_ret r) (it_tbl r) (it_table r) (it_bits r) (it_work r) M M'
           ((usp - ITFR6p, ITFR6p) :: DecodeTable.Spec.fields S pb) None).
End FXG.
