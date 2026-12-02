(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflatePushFlushTableA InflatePushGuardA InflatePushReportJoinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Pf Require AU_A20_walk1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_ncntWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushGuardA.
Module Table := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushFlushTableA.
Section Load.
Context (F:actxA) (R:footprint) (Q:machine_state->Prop) (m:mem) (pv:Z) (cap fl:N)
    (s0 s2 s3 s4 s5 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F. Let vm:=V_A F. Let elem:=Table.element fl. Let shade:=shadow_of elem.
Definition at_table :=
  MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz sp) a0 (wz elem) (wz shade) a3 a4 a5 a6 a7 s2 s3
    (wz vm) (wz (Z.of_N cap)) (wz pv) (wz (pv+32)) (wz Guard.output_base) (wz (shadow_of (pv+8))) (wz (shadow_of (pv+32))) (wz SHB) t3 t4 t5 t6)
    fr (wz (addr! (AddrAS.f_dsl_step+0x4694))) fc None m (seg_rom psegsAS).
Theorem enter :
  (fl<5)%N -> Table.argument R m fl ->
  (forall x12, evtFA psegsAS R Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushReportJoinA.at_inflate F m pv cap fl s0 s2 s3 (wz SHB)
     t0 t1 t2 x12 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc)) ->
  evtFA psegsAS R Q at_table.
Proof.
  intros small (value & elem_range & sh_range & k & byte & allowed) next.
  fold elem in value,elem_range,sh_range,byte,allowed. fold shade in sh_range,byte.
  assert (positive:0<=elem /\ elem+4<2^47) by (unfold elem,Table.element,Table.table;lia).
  assert (shadow_bound:0<=shade<2^47) by (unfold shade,shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  assert (read:ov_read_bytes psegsAS m (wa shade) 1=Some [Z_to_bv 8 k]) by
    (rewrite ov_rdn,rdn_unfold,byte;reflexivity).
  assert (flag:0<=ZArmsGen.inf_flushes fl<=6).
  { assert (fl=0%N \/ fl=1%N \/ fl=2%N \/ fl=3%N \/ fl=4%N) by lia.
    destruct H as [e|[e|[e|[e|e]]]];subst fl;vm_compute;easy. }
  unfold at_table,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushReportJoinA.at_inflate,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushReportWalkA.native_return,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_infwStmt.A_INFLATE in *.
  zstep. zstep. destruct allowed as [zero|[[lo hi] room]];
    [subst k;AU_A20_walk1.brF_t0 cond
    |rewrite ?(AU_A20_walk1.sxb_small k) by lia;brF_f cond;do 4 zstep;
     rewrite ?(AU_A20_walk1.lts_land7p3_20 elem k) by lia;cbn [negb];zstep].
  all: do 4 zstep;rewrite !(A_ncntWA.ncA_sx32 (ZArmsGen.inf_flushes fl)) by lia;apply next.
Qed.
End Load.
