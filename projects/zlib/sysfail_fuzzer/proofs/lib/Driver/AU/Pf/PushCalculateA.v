(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushSelectA PushFlushTableA PushCursorLayoutA InflatePushLastStoreA.
Import ListNotations. Local Open Scope Z_scope.
Module Table := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushFlushTableA.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushSelectA.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushCursorLayoutA.
Section Calculate.
Context (F:actxA) (FB:Z) (m:mem) (pv x:Z) (bytes:list Z) (cap fl:N) (s8:word)
  (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F. Let size:=zlength bytes. Let count:=Z.of_N cap. Let elem:=Table.element fl.
Definition before := MS (arm_regsSAU F FB (wz size) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
  (wz x) a1 a2 (wz (pv+32)) a4 a5 a6 a7 (wz pv) (wz (pv+8)) s8 (wz Guard.output_page) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr
  (wz (addr! (AddrAUS.f_dsl_step+0x1ee0))) fc None m (seg_rom psegsAUS).
End Calculate.

Section Store.
Context (F:actxA) (FB:Z) (m:mem) (pv:Z) (bytes:list Z) (cap fl:N) (s8:word)
  (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F. Let size:=zlength bytes. Let count:=Z.of_N cap. Let elem:=Table.element fl.
Definition table_read := MS (arm_regsSAU F FB (wz size) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
  a0 a1 a2 (wz (pv+32)) a4 a5 a6 a7 (wz pv) (wz (pv+8)) (wz elem) (wz Guard.output_page) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr
  (wz (addr! (AddrAUS.f_dsl_step+0x1f38))) fc None m (seg_rom psegsAUS).
End Store.
Section Walk.
Context (F:actxA) (FB:Z) (m:mem) (pv x:Z) (bytes:list Z) (cap fl:N) (s8:word)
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
  0<=x<256 -> Z.of_N fl=x mod 7 -> (fl<7)%N -> Z.of_N cap<=16384 ->
  0<=pv -> pv+112<=sp -> sp+120<2^47 -> mem_inv psegsAUS m -> rng R pv 112 -> rng R sp 120 ->
  rw_cells psegsAUS m (pv+32) [C4 old] -> rw_cells psegsAUS m (sp+72) [C8 slot] -> rw_cells psegsAUS m (sp+80) [C8 (wz (Z.of_N cap))] ->
  (forall y0 y1 y2 y4 y5 y6 y7, evtFA psegsAUS R Q (table_read F FB (Layout.Frame.write_fields (Layout.last F pv cap) m) pv bytes fl
       ra t0 t1 t2 y0 y1 y2 y4 y5 y6 y7 t3 t4 t5 t6 fr fc)) ->
  evtFA psegsAUS R Q (before F FB m pv x bytes s8 ra t0 t1 t2 a1 a2 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros range rel small cap_ok low below high mi region stack cell saved input_cap next.
  assert (table:0<=4*Z.of_N fl<=elem /\ elem+4<2^47) by (unfold elem,Table.element,Table.table;lia).
  unfold before,table_read,arm_regsSAU in *.
  unfold Layout.last in next;cbn [Layout.Frame.write_fields] in next.
  replace (wa (sp+72)) with (wa ((sp+72)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+32)) with (wa ((pv+32)+0)) in next by now rewrite Z.add_0_r.
  unfold sp in *. do 18 zstep. byte_index x range. rewrite <-rel. change 141760 with Table.table.
  replace (4*Z.of_N fl+Table.table) with elem by (unfold elem,Table.element;lia).
  zstep. zstep. try brF_t test. zstep. apply next.
Qed.
End Walk.
