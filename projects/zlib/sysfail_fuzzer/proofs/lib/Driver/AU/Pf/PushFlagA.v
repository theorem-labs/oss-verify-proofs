(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushCalculateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Pf Require AU_A20_walk1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_ncntWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations. Local Open Scope Z_scope.
Module Calc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushCalculateA.
Module Guard := Calc.Guard.
Module Table := Calc.Table.
Definition native_return := (addr! (AddrAUS.f_dsl_step+0x1f5c)).
Section Call.
Context (F:actxA) (FB:Z) (m:mem) (pv:Z) (bytes:list Z) (cap fl:N) (s8:word)
  (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let size:=zlength bytes. Let count:=Z.of_N cap. Let elem:=Table.element fl. Let shade:=shadow_of elem. Let flag:=ZArmsGen.def_flushes fl.
Definition native (y2 y3 y4:word) := MS (arm_regsSAU F FB (wz flag) (wz native_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
 (wz pv) (wz flag) y2 y3 y4 a5 a6 a7 (wz pv) (wz (pv+8)) (wz elem) (wz Guard.output_page) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_deflate) fc None m (seg_rom psegsAUS).
Theorem enter R Q : (fl<7)%N -> Table.argument R m fl ->
  (forall y2 y3 y4,evtFA psegsAUS R Q (native y2 y3 y4)) ->
  evtFA psegsAUS R Q (Calc.table_read F FB m pv bytes fl ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros small (value & elem_range & sh_range & k & byte & allowed) next.
  fold elem in value,elem_range,sh_range,byte,allowed. fold shade in sh_range,byte.
  assert (positive:0<=elem /\ elem+4<2^47) by (unfold elem,Table.element,Table.table;lia).
  assert (shadow_bound:0<=shade<2^47) by (unfold shade,shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  assert (read:ov_read_bytes psegsAUS m (wa shade) 1=Some [Z_to_bv 8 k]) by (rewrite ov_rdn,rdn_unfold,byte;reflexivity).
  assert (bounded:0<=flag<=6).
  { unfold flag;clear -small. assert (fl=0%N \/ fl=1%N \/ fl=2%N \/ fl=3%N \/ fl=4%N \/ fl=5%N \/ fl=6%N) by lia.
    destruct H as [e|[e|[e|[e|[e|[e|e]]]]]];subst fl;vm_compute;easy. }
  unfold Calc.table_read,native,arm_regsSAU,native_return in *. do 2 zstep. change (Z.shiftr (Calc.Table.element fl) 3+SHB) with shade. change (Calc.Table.element fl) with elem.
  do 2 zstep. destruct allowed as [zero|[[lo hi] room]];
    [subst k;AU_A20_walk1.brF_t0 cond
    |rewrite ?(AU_A20_walk1.sxb_small k) by lia;brF_f cond;do 4 zstep;
     rewrite ?(AU_A20_walk1.lts_land7p3_20 elem k) by lia;cbn [negb];zstep].
  all: do 4 zstep;rewrite !(A_ncntWA.ncA_sx32 (ZArmsGen.def_flushes fl)) by lia;apply next.
Qed.
End Call.
