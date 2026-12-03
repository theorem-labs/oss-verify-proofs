(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState Inftrees InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbCtx6a IbA_FrSa.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition it_clob_ib : list reg := (1 :: Callee6a.asan_mem_clob)%bv.
Section ItCall.
  Variable v : ibcv.
  Variable HP : (word -> option byte) -> Prop.
  Variable RNG : footprint.
  Variable F : franges.
  Local Abbreviation S := (bc_S v).
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Definition itcall_ib : Prop :=
    forall (b : ibst) (I0 : Z) (M : word -> option byte) (R : bvmap 5 word) (ty : codetype)
           (lo codes nx bits pb : Z) (ra : word),
      IBMEM v b I0 M -> HP M -> IBFIX v R -> is_mode (w_s (b_w b)) = TABLE ->
      getr R 10 = zw (Callee6i.cty6 ty) -> getr R 11 = zw (S + 168 + 2 * lo) -> getr R 12 = zw codes ->
      getr R 13 = zw (S + 160) -> getr R 14 = zw pb -> getr R 15 = zw (S + 808) -> getr R 1 = ra -> ret_ok ra ->
      (pb = S + 136 \/ pb = S + 140) ->
      cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * nx) -> cell s6a_segs M pb 4 bits ->
      0 <= lo -> lo + codes <= 320 -> 0 <= codes <= 288 ->
      (forall s, 0 <= s < codes -> arr_get (is_lens (w_s (b_w b))) (lo + s) <= 15) ->
      (ty = CODES -> codes <= 19 /\ bits = 7 /\
                     (forall s, 0 <= s < codes -> arr_get (is_lens (w_s (b_w b))) (lo + s) <= 7)) ->
      (ty = DISTS -> codes <= 32) ->
      1 <= bits <= 15 -> 0 <= nx -> nx + InftreesCoverage.it_room ty <= 1444 ->
      let s := w_s (b_w b) in
      let r := inflate_table ty (is_lens s) lo codes (is_codes s) nx bits (is_work s) in
      exists R' M',
        mstepsF s6a_segs RNG (mkst R (zw AddrAS.f_inflate_table) M s6a_rom) (mkst R' ra M' s6a_rom)
        /\ getr R' 10 = zw (Callee6i.it_ret r)
        /\ (Callee6i.it_ret r = 0 \/ Callee6i.it_ret r = 1 \/ Callee6i.it_ret r = -1)
        /\ (forall rg : reg, reg_in rg it_clob_ib = false -> getr R' rg = getr R rg)
        /\ IBMEM v (bset_w b (wset_s (b_w b) (iset_work (iset_codes s (Callee6i.it_tbl r)) (Callee6i.it_work r)))) I0 M'
        /\ HP M'
        /\ cell s6a_segs M' (S + 160) 8 (S + 1384 + 4 * Callee6i.it_table r)
        /\ cell s6a_segs M' pb 4 (Callee6i.it_bits r)
        /\ (Callee6i.it_ret r = 0 ->
            1 <= Callee6i.it_bits r <= 15 /\ nx + 2 <= Callee6i.it_table r <= nx + InftreesCoverage.it_room ty)
        /\ ib_mframeS v F M M'
        /\ (forall x : word, (FA <= bv_unsigned x < bc_sp v \/ S <= bv_unsigned x < S + 7176) ->
              ~ in_franges [(S + 808, 6352); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x).
End ItCall.
End FXG.
