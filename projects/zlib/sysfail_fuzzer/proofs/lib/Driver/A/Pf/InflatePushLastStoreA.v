(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflatePushFlagLoadA InflatePushGuardA InflatePushFlushTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Pf Require AU_A20_walk1.
Import ListNotations.
Local Open Scope Z_scope.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushGuardA.
Module Table := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushFlushTableA.
Local Lemma capacity16 x (range:0<=x<65536) :
  let mask:=Z.ones 64 in
  let q:=Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl x 48) mask*4294770688) 64) mask) 30 in
  Z.land (Z.land (x + -Z.lor (Z.land (Z.shiftl q 14) mask) q) mask) 65535=x mod 16385.
Proof.
  cbv zeta. change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
  rewrite !Z.shiftl_mul_pow2, !Z.shiftr_div_pow2 by lia.
  assert (quot:(x*2^48) mod 2^64*4294770688/2^64 mod 2^64/2^30=x*65533/1073741824)
    by (Z.div_mod_to_equations;lia).
  pose proof (AU_A20_walk1.u16mod_core x range) as (bounded & joined & remainder & fits).
  rewrite quot. change (2^14) with 16384. rewrite (Z.mod_small (x*65533/1073741824*16384) (2^64)) by lia.
  rewrite joined. replace (x + -(x*65533/1073741824*16385)) with (x mod 16385) by lia.
  rewrite (Z.mod_small (x mod 16385) (2^64)), (Z.mod_small (x mod 16385) (2^16)) by (Z.div_mod_to_equations;lia).
  reflexivity.
Qed.

Local Ltac byte_index x range :=
  lazymatch goal with |- context [Z.shiftl (Z.land ?e 255) 2] =>
    let off:=fresh "offset" in
    assert (off:Z.shiftl (Z.land e 255) 2=4*(x mod 5)) by
      (apply Z.eqb_eq; lazymatch goal with |- ?t=true =>
        let g:=eval pattern x in t in lazymatch g with ?p x => apply (byte_cases p);[vm_compute;reflexivity|exact range] end end);
    rewrite !off
  end.
Section Last.
Context (F:actxA) (R:footprint) (Q:machine_state->Prop) (m:mem) (pv:Z) (cap fl:N)
  (s0 s2 s3 s4 s5 ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F. Let vm:=V_A F. Let count:=Z.of_N cap. Let elem:=Table.element fl. Let a1:=wz count.
Definition before_store :=
  MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz sp) a0 (wz elem) (wz (Z.shiftr elem 3)) a3 a4 a5 a6 a7 s2 s3
    (wz vm) (wz count) (wz pv) (wz (pv+32)) (wz Guard.output_base) (wz (shadow_of (pv+8))) (wz (shadow_of (pv+32))) (wz SHB) t3 t4 t5 t6)
    fr (wz (addr! (AddrAS.f_dsl_step+0x468c))) fc None m (seg_rom psegsAS).
Theorem to_table old :
  0<=pv -> pv+36<2^47 -> (fl<5)%N -> Z.of_N cap<=16384 ->
  rw_cells psegsAS m (pv+32) [C4 old] -> rng R (pv+32) 4 ->
  evtFA psegsAS R Q (InflatePushFlagLoadA.at_table F (write_to_mem m (wa (pv+32)) (cbytes (C4 (wz count))))
    pv cap fl s0 s2 s3 ra t0 t1 t2 a0 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc) ->
  evtFA psegsAS R Q before_store.
Proof.
  intros low high small capacity cell footprint next.
  assert (element:0<=4*Z.of_N fl<=elem /\ elem+4<2^47) by (unfold elem,Table.element,Table.table;lia).
  unfold before_store,InflatePushFlagLoadA.at_table in *. unfold shadow_of in next.
  replace (wa (pv+32)) with (wa (pv+32+0)) in next by now rewrite Z.add_0_r.
  zstep. zstep. exact next.
Qed.
End Last.

Section Calculate.
Context (F:actxA) (R:footprint) (Q:machine_state->Prop) (m:mem) (pv x:Z) (cap fl:N)
  (s0 s2 s3 s4 s5 s8 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F. Let vm:=V_A F. Let elem:=Table.element fl.
Definition before_calculation :=
  MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz sp) (wz x) (wz (Z.of_N fl)) a2 a3 a4 a5 a6 a7 s2 s3
    (wz vm) s5 (wz pv) (wz (pv+32)) (wz Guard.output_base) (wz (shadow_of (pv+8))) (wz (shadow_of (pv+32))) (wz SHB) t3 t4 t5 t6)
    fr (wz (addr! (AddrAS.f_dsl_step+0x464c))) fc None m (seg_rom psegsAS).

Theorem calculate :
  0<=x<65536 -> Z.of_N cap=x mod 16385 -> (fl<5)%N -> 
  (forall y0 y3,evtFA psegsAS R Q
    (before_store F m pv cap fl s0 s2 s3 ra t0 t1 t2 y0 y3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc)) ->
  evtFA psegsAS R Q before_calculation.
Proof.
  intros range relation small  next.
  assert (table:0<=4*Z.of_N fl<=elem /\ elem+4<2^47) by (unfold elem,Table.element,Table.table;lia).
  unfold before_calculation,before_store in *. do 16 zstep.
  rewrite (capacity16 x range),<-relation. replace (Z.shiftl (Z.of_N fl) 2) with (4*Z.of_N fl) by (rewrite Z.shiftl_mul_pow2 by lia;lia).
  change 142496 with Table.table. fold elem. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia;rewrite (Z.mod_small elem (2^64)) by lia.
  apply next.
Qed.
End Calculate.
