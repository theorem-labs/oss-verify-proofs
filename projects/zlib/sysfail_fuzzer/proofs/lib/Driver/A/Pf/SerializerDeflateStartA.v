(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerBytesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vnvA A_dnoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Segments.
  Variables (RNG : footprint) (m : word -> option byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32).

  Variables (f q rsp v r off flag cx S QS : Z).
  Variables (old4 old6 old8 old10 old12 old14 old18 old20 : byte) (oldoff oldfl oldcx oldp oldq oldr : word).
  Variables (hash count : Z).
  Local Ltac srd H k a :=
    lazymatch type of H with bytes_at ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) a H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) ltac:(f_equal; lia)) as RD
    end.

  Local Ltac load_shadow S QS n :=
    first [match goal with | MU : munch _ _ ?mc, H : bytes_at psegsAS ?mc QS (repeat (Z_to_bv 8 0) 3) |- _ => lazymatch n with O => srd H 0 (wa QS) | _ => srd H 1 (wa (QS+1)) end end |
    match goal with
    | MU : munch ?D ?mi ?mc, ORIG : id (bytes_at psegsAS ?mi QS (repeat (Z_to_bv 8 0) 3)) |- _ =>
      let ZR:=fresh "shadow" in assert (ZR:bytes_at psegsAS mc QS (repeat (Z_to_bv 8 0) 3))
        by (eapply bytes_at_transport;[exact ORIG|exact MU|change (disjoint_from D QS 3);cbn [disjoint_from];repeat split;try exact I;lia]);
      lazymatch n with O => srd ZR 0 (wa QS) | _ => srd ZR 1 (wa (QS+1)) end
    end].
  Variables (j4 j6 j8 j10 j12:byte)(j32 j48 j64 j80 j96 j16 j24:word).
  Lemma locals :
    mem_inv psegsAS m ->
    0<=q ->
    q+24<2^64 ->
    0<=f ->
    f+192<2^64 ->
    0<=rsp ->
    rsp+160<2^64 ->
    q+24<=f \/ f+192<=q ->
    q+24<=rsp \/ rsp+160<=q ->
    f+192<=rsp \/ rsp+160<=f ->
    rng RNG (q) 24 ->
    rng RNG (f) 192 ->
    rng RNG (rsp) 160 ->
    0<=S ->
    S+20<2^64 ->
    rw_cells psegsAS m (q+4) [C1 j4] ->
    rw_cells psegsAS m (f+32) [C4 j32] ->
    rw_cells psegsAS m (q+6) [C1 j6] ->
    rw_cells psegsAS m (f+48) [C4 j48] ->
    rw_cells psegsAS m (q+8) [C1 j8] ->
    rw_cells psegsAS m (rsp+24) [C8 j24] ->
    rw_cells psegsAS m (f+64) [C4 j64] ->
    evtF psegsAS RNG (fun ms => exists mn, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) (wz (4)) (wz (f+64)) a2 a3 a4 a5 a6 a7 s2 (wz (S)) s4 s5 (wz (S+8)) s7 (wz (f+48)) (wz (f+32)) (wz (q)) (wz (f)) t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x2b4))) fc None mn (seg_rom psegsAS)) /\
      munch [(f+64,f+68);(rsp+24,rsp+32);(q+8,q+9);(f+48,f+52);(q+6,q+7);(f+32,f+36);(q+4,q+5)] m mn /\
      wmono psegsAS m mn /\
      mem_inv psegsAS mn /\
      rw_cells psegsAS mn (q+4) [C1 (Z_to_bv 8 (4))] /\
      rw_cells psegsAS mn (f+32) [C4 (wz (0))] /\
      rw_cells psegsAS mn (q+6) [C1 (Z_to_bv 8 (4))] /\
      rw_cells psegsAS mn (f+48) [C4 (wz (0))] /\
      rw_cells psegsAS mn (q+8) [C1 (Z_to_bv 8 (4))] /\
      rw_cells psegsAS mn (rsp+24) [C8 (wz (f+64))] /\
      rw_cells psegsAS mn (f+64) [C4 (wz (0))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (S)) s4 s5 s6 s7 s8 s9 (wz (q)) (wz (f)) t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x284))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    pose proof (munch_refl [(f+64,f+68);(rsp+24,rsp+32);(q+8,q+9);(f+48,f+52);(q+6,q+7);(f+32,f+36);(q+4,q+5)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 12 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

  Lemma tag :
    0<=hash<2^64 ->
    mem_inv psegsAS m ->
    0<=S ->
    S+20<2^64 ->
    S mod 8=0 ->
    0<=QS ->
    QS+3<=S ->
    QS=Z.shiftr S 3+SHB ->
    rng RNG (S) 20 ->
    rng RNG (QS) 3 ->
    bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3) ->
    rw_cells psegsAS m (S) [C8 (wz (hash))] ->
    rw_cells psegsAS m (S+8) [C8 (wz (0))] ->
    0<=rsp ->
    rsp+160<2^64 ->
    QS+3<=rsp ->
    rsp+160<=S ->
    rng RNG (rsp) 160 ->
    rw_cells psegsAS m (rsp+16) [C8 j16] ->
    evtF psegsAS RNG (fun ms => exists mn ret_a2 ret_a3 ret_a4 ret_a5 ret_a6 ret_a7, ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x690))) sp gp tp t0 t1 t2 s0 (wz (rsp)) (wz (S)) (wz (bv_swrap 32 (v mod 2^64+0))) ret_a2 ret_a3 ret_a4 ret_a5 ret_a6 ret_a7 s2 (wz (S)) s4 (wz (v)) (wz (S+8)) (wz (SHB)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None mn (seg_rom psegsAS)) /\
      munch [(S+8,S+16);(S,S+8);(rsp+16,rsp+24)] m mn /\
      wmono psegsAS m mn /\
      mem_inv psegsAS mn /\
      rw_cells psegsAS mn (rsp+16) [C8 (wz (QS+1))] /\
      rw_cells psegsAS mn (S) [C8 (wz (Z.lxor hash 68*1099511628211))] /\
      rw_cells psegsAS mn (S+8) [C8 (wz (1))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (S)) s4 (wz (v)) (wz (S+8)) (wz (SHB)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x2b4))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    pose proof (munch_refl [(S+8,S+16);(S,S+8);(rsp+16,rsp+24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    match goal with H : bytes_at psegsAS m QS _ |- _ => pose proof H as SHADOW; change (id (bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3))) in SHADOW end. do 2 zstep. rewrite (SerializerBytesA.shr_off S 8 1) by lia. match goal with E : QS=Z.shiftr S 3+SHB |- _ => rewrite <-E end. load_shadow S QS (Datatypes.S O). zstep. zstep. if_false. do 4 (zstep;try mem_after_store). try if_true. do 2 zstep. match goal with E : QS=Z.shiftr S 3+SHB |- _ => rewrite <-E end. load_shadow S QS O. zstep. zstep. if_false. do 7 (zstep;try mem_after_store). load_shadow S QS (Datatypes.S O). zstep. zstep. if_false. do 5 (zstep;try mem_after_store). try (change 18446744073709551615 with (Z.ones 64);rewrite ?Z.land_ones by lia).
    assert (MASK:Z.land hash 18446744073709551615=hash) by (change 18446744073709551615 with (Z.ones 64);rewrite Z.land_ones,Z.mod_small by lia;reflexivity). rewrite ?MASK in *.
    apply evtF_done. do 7 eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

End Segments.
