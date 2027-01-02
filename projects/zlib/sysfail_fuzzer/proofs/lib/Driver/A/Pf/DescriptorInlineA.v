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
    0<=rsp ->
    rsp+160<2^64 ->
    QS+3<=rsp ->
    rsp+160<=S ->
    rng RNG (rsp) 160 ->
    rw_cells psegsAS m (rsp+24) [C8 oldr] ->
    rw_cells psegsAS m (S) [C8 (wz (hash))] ->
    rw_cells psegsAS m (S+8) [C8 (wz (0))] ->
    evtF psegsAS RNG (fun ms => exists mn ret_a2 ret_a3 ret_a4 ret_a5 ret_a6 ret_a7, ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x934))) sp gp tp t0 t1 t2 s0 (wz (rsp)) (wz (S)) s9 ret_a2 ret_a3 ret_a4 ret_a5 ret_a6 ret_a7 s2 (wz (S)) (wz (S+8)) (wz (QS+1)) (wz (r)) (wz (SHB)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None mn (seg_rom psegsAS)) /\
      munch [(S+8,S+16);(S,S+8);(rsp+24,rsp+32)] m mn /\
      wmono psegsAS m mn /\
      mem_inv psegsAS mn /\
      rw_cells psegsAS mn (rsp+24) [C8 (wz (1099511628211))] /\
      rw_cells psegsAS mn (S) [C8 (wz (Z.lxor hash 70*1099511628211))] /\
      rw_cells psegsAS mn (S+8) [C8 (wz (1))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) (wz (r)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (S)) s4 s5 s6 (wz (SHB)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x334))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    pose proof (munch_refl [(S+8,S+16);(S,S+8);(rsp+24,rsp+32)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    match goal with H : bytes_at psegsAS m QS _ |- _ => pose proof H as SHADOW; change (id (bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3))) in SHADOW end. do 3 zstep. rewrite (SerializerBytesA.shr_off S 8 1) by lia.
    match goal with E : QS=Z.shiftr S 3+SHB |- _ => rewrite <-E; load_shadow S QS O end.
    load_shadow S QS (Datatypes.S O). zstep. zstep. if_false.
    do 8 (zstep;try mem_after_store). try if_true.
    do 2 zstep. match goal with E : QS=Z.shiftr S 3+SHB |- _ => rewrite <-E end.
    load_shadow S QS O. zstep. zstep. if_false.
    do 5 (zstep;try mem_after_store).
    load_shadow S QS (Datatypes.S O). zstep. zstep. if_false.
    do 5 (zstep;try mem_after_store).
    try (change 18446744073709551615 with (Z.ones 64);rewrite ?Z.land_ones by lia).
    assert (MASK:Z.land hash 18446744073709551615=hash) by (change 18446744073709551615 with (Z.ones 64);rewrite Z.land_ones,Z.mod_small by lia;reflexivity). rewrite ?MASK in *.
    apply evtF_done. do 7 eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

  Lemma present :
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
    0<=rsp ->
    rsp+160<2^64 ->
    QS+3<=rsp ->
    rsp+160<=S ->
    rng RNG (rsp) 160 ->
    rw_cells psegsAS m (rsp+24) [C8 (wz (1099511628211))] ->
    rw_cells psegsAS m (S) [C8 (wz (hash))] ->
    rw_cells psegsAS m (S+8) [C8 (wz (5))] ->
    evtF psegsAS RNG (fun ms => exists mn ret_a0 ret_a1 ret_a2 ret_a3 ret_a4 ret_a5 ret_a6 ret_a7, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) ret_a0 ret_a1 ret_a2 ret_a3 ret_a4 ret_a5 ret_a6 ret_a7 s2 (wz (S)) (wz (S+8)) (wz (QS+1)) (wz (0)) (wz (SHB)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xa80))) fc None mn (seg_rom psegsAS)) /\
      munch [(S+8,S+16);(S,S+8)] m mn /\
      wmono psegsAS m mn /\
      mem_inv psegsAS mn /\
      rw_cells psegsAS mn (S) [C8 (wz (Z.lxor hash (1)*1099511628211))] /\
      rw_cells psegsAS mn (S+8) [C8 (wz (6))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (S)) (wz (S+8)) (wz (QS+1)) (wz (0)) (wz (SHB)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x934))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    pose proof (munch_refl [(S+8,S+16);(S,S+8)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    match goal with H : bytes_at psegsAS m QS _ |- _ => pose proof H as SHADOW; change (id (bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3))) in SHADOW end. load_shadow S QS (Datatypes.S O). zstep. zstep. if_false. do 3 zstep. try if_true. do 2 zstep. match goal with E : QS=Z.shiftr S 3+SHB |- _ => rewrite <-E end. load_shadow S QS O. zstep. zstep. if_false. do 6 (zstep;try mem_after_store). load_shadow S QS (Datatypes.S O). zstep. zstep. if_false. do 3 (zstep;try mem_after_store). try if_false. try if_true. assert (MASK:Z.land hash 18446744073709551615=hash) by (change 18446744073709551615 with (Z.ones 64);rewrite Z.land_ones,Z.mod_small by lia;reflexivity). rewrite ?MASK in *.
    apply evtF_done. do 9 eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

  Lemma absent :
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
    0<=rsp ->
    rsp+160<2^64 ->
    QS+3<=rsp ->
    rsp+160<=S ->
    rng RNG (rsp) 160 ->
    rw_cells psegsAS m (rsp+24) [C8 (wz (1099511628211))] ->
    rw_cells psegsAS m (S) [C8 (wz (hash))] ->
    rw_cells psegsAS m (S+8) [C8 (wz (5))] ->
    evtF psegsAS RNG (fun ms => exists mn ret_a0 ret_a1 ret_a2 ret_a3 ret_a4 ret_a5 ret_a6 ret_a7, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) ret_a0 ret_a1 ret_a2 ret_a3 ret_a4 ret_a5 ret_a6 ret_a7 s2 (wz (S)) (wz (S+8)) (wz (QS+1)) (wz (-1)) (wz (SHB)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xb1c))) fc None mn (seg_rom psegsAS)) /\
      munch [(S+8,S+16);(S,S+8)] m mn /\
      wmono psegsAS m mn /\
      mem_inv psegsAS mn /\
      rw_cells psegsAS mn (S) [C8 (wz (Z.lxor hash (0)*1099511628211))] /\
      rw_cells psegsAS mn (S+8) [C8 (wz (6))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (S)) (wz (S+8)) (wz (QS+1)) (wz (-1)) (wz (SHB)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x934))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    pose proof (munch_refl [(S+8,S+16);(S,S+8)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    match goal with H : bytes_at psegsAS m QS _ |- _ => pose proof H as SHADOW; change (id (bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3))) in SHADOW end. load_shadow S QS (Datatypes.S O). zstep. zstep. if_false. do 3 zstep. try if_true. do 2 zstep. match goal with E : QS=Z.shiftr S 3+SHB |- _ => rewrite <-E end. load_shadow S QS O. zstep. zstep. if_false. do 6 (zstep;try mem_after_store). load_shadow S QS (Datatypes.S O). zstep. zstep. if_false. do 3 (zstep;try mem_after_store). try if_false. try if_true. assert (MASK:Z.land hash 18446744073709551615=hash) by (change 18446744073709551615 with (Z.ones 64);rewrite Z.land_ones,Z.mod_small by lia;reflexivity). rewrite ?MASK in *.
    apply evtF_done. do 9 eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

  Lemma cloexec :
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
    0<=rsp ->
    rsp+160<2^64 ->
    QS+3<=rsp ->
    rsp+160<=S ->
    rng RNG (rsp) 160 ->
    rw_cells psegsAS m (rsp+24) [C8 (wz (1099511628211))] ->
    rw_cells psegsAS m (S) [C8 (wz (hash))] ->
    0<=f ->
    f+192<2^64 ->
    rng RNG (f) 192 ->
    rw_cells psegsAS m (S+8) [C8 (wz (18))] ->
    rw_cells psegsAS m (f+160) [C1 (Z_to_bv 8 cx)] ->
    rw_cells psegsAS m (rsp+8) [C8 (wz (f+160))] ->
    evtF psegsAS RNG (fun ms => exists mn ret_a0 ret_a1 ret_a2 ret_a3 ret_a4 ret_a5 ret_a6 ret_a7, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) ret_a0 ret_a1 ret_a2 ret_a3 ret_a4 ret_a5 ret_a6 ret_a7 s2 (wz (S)) (wz (S+8)) (wz (QS+1)) s6 (wz (SHB)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xb1c))) fc None mn (seg_rom psegsAS)) /\
      munch [(S+8,S+16);(S,S+8)] m mn /\
      wmono psegsAS m mn /\
      mem_inv psegsAS mn /\
      rw_cells psegsAS mn (S) [C8 (wz (Z.lxor hash (bv_unsigned(Z_to_bv 8 cx))*1099511628211))] /\
      rw_cells psegsAS mn (S+8) [C8 (wz (19))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (S)) (wz (S+8)) (wz (QS+1)) s6 (wz (SHB)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xaac))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    pose proof (munch_refl [(S+8,S+16);(S,S+8)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    match goal with H : bytes_at psegsAS m QS _ |- _ => pose proof H as SHADOW; change (id (bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3))) in SHADOW end. load_shadow S QS (Datatypes.S O). zstep. zstep. if_false. do 3 zstep. try if_true. do 2 zstep. match goal with E : QS=Z.shiftr S 3+SHB |- _ => rewrite <-E end. load_shadow S QS O. zstep. zstep. if_false. do 7 (zstep;try mem_after_store). load_shadow S QS (Datatypes.S O). zstep. zstep. if_false. do 2 (zstep;try mem_after_store). assert (MASK:Z.land hash 18446744073709551615=hash) by (change 18446744073709551615 with (Z.ones 64);rewrite Z.land_ones,Z.mod_small by lia;reflexivity). rewrite ?MASK in *.
    apply evtF_done. do 9 eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

End Segments.
