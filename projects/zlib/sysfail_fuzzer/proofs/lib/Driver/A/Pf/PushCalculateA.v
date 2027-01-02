(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushSelectA PushFlushTableA PushCursorLayoutA InflatePushLastStoreA.
Import ListNotations. Local Open Scope Z_scope.
Module Table := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushFlushTableA.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushSelectA.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushCursorLayoutA.
Section Calculate.
Context (F:actxA) (FB:Z) (m:mem) (pv x:Z) (bytes:list Z) (cap fl:N) (s9 s10:word)
  (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F. Let size:=zlength bytes. Let count:=Z.of_N cap. Let elem:=Table.element fl.
Definition before := MS (arm_regsSA F FB (wz size) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
  (wz x) (wz (Z.of_N fl)) a2 a3 (wz (pv+32)) a5 a6 a7 (wz pv) (wz Guard.output_page) (wz (pv+8)) s9 s10 (wz SHB) t3 t4 t5 t6) fr
  (wz (addr! (AddrAS.f_dsl_step+0x48c8))) fc None m (seg_rom psegsAS).
End Calculate.

Section Store.
Context (F:actxA) (FB:Z) (m:mem) (pv:Z) (bytes:list Z) (cap fl:N) (s9 s10:word)
  (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F. Let size:=zlength bytes. Let count:=Z.of_N cap. Let elem:=Table.element fl.
Definition table_read := MS (arm_regsSA F FB (wz size) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
  a0 (wz elem) (wz (Z.shiftr elem 3)) a3 (wz (pv+32)) a5 a6 a7 (wz pv) (wz Guard.output_page) (wz (pv+8)) (wz count) s10 (wz SHB) t3 t4 t5 t6) fr
  (wz (addr! (AddrAS.f_dsl_step+0x4910))) fc None m (seg_rom psegsAS).
End Store.
Section Walk.
Context (F:actxA) (FB:Z) (m:mem) (pv x:Z) (bytes:list Z) (cap fl:N) (s9 s10:word)
  (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F. Let elem:=Table.element fl.
Local Ltac byte_index x range :=
  lazymatch goal with |- context [Z.shiftl (Z.land ?e 255) 2] =>
    let off:=fresh "offset" in
    assert (off:Z.shiftl (Z.land e 255) 2=4*(x mod 7)) by
      (apply Z.eqb_eq; lazymatch goal with |- ?t=true =>
        let g:=eval pattern x in t in lazymatch g with ?p x => apply (byte_cases p);[vm_compute;reflexivity|exact range] end end);
    rewrite !off
  end.
Lemma advance (R:footprint) (Q:machine_state->Prop) old slot :
  0<=x<65536 -> Z.of_N cap=x mod 16385 -> (fl<7)%N -> Z.of_N cap<=16384 ->
  0<=pv -> pv+112<=sp -> sp+120<2^47 -> mem_inv psegsAS m -> rng R pv 112 -> rng R sp 120 ->
  rw_cells psegsAS m (pv+32) [C4 old] -> rw_cells psegsAS m (sp+80) [C8 slot] -> 
  (forall y0 y3 y5 y6 y7, evtFA psegsAS R Q (table_read F FB (Layout.Frame.write_fields (Layout.last F pv cap) m) pv bytes cap fl s10
       ra t0 t1 t2 y0 y3 y5 y6 y7 t3 t4 t5 t6 fr fc)) ->
  evtFA psegsAS R Q (before F FB m pv x bytes fl s9 s10 ra t0 t1 t2 a2 a3 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros range rel small cap_ok low below high mi region stack cell saved  next.
  assert (table:0<=4*Z.of_N fl<=elem /\ elem+4<2^47) by (unfold elem,Table.element,Table.table;lia).
  unfold before,table_read,arm_regsSA in *.
  unfold Layout.last in next;cbn [Layout.Frame.write_fields] in next.
  replace (wa (sp+80)) with (wa ((sp+80)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+32)) with (wa ((pv+32)+0)) in next by now rewrite Z.add_0_r.
  unfold sp in *. do 16 zstep. rewrite (InflatePushLastStoreA.capacity16 x range),<-rel. replace (Z.shiftl (Z.of_N fl) 2) with (4*Z.of_N fl) by (rewrite Z.shiftl_mul_pow2 by lia;lia).
  change 141696 with Table.table. fold elem. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia;rewrite (Z.mod_small elem (2^64)) by lia.
  do 2 zstep. apply next.
Qed.
End Walk.
