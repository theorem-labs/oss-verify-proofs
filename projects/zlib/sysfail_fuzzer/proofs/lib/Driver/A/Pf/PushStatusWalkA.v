(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushMarkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Pf Require AU_A20_walk2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations. Local Open Scope Z_scope.
Module Mark:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushMarkA.
Definition note_return:=addr! (AddrAS.f_dsl_step+0x4c14).
Definition format:=0x229c0:Z.
Section Status.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (pv hn size left produced code:Z) (cap fl:N).
Let sp:=ac_s1 F. Let vm:=V_A F. Let count:=Z.of_N cap. Let flush:=ZArmsGen.def_flushes fl.
Let lo:=hn mod 256. Let shi:=shadow_of (pv+8). Let sho:=shadow_of (pv+32).
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Definition at_note mx:=MS (arm_regsSA F FB (wz flush) (wz note_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
 (wz vm) (wz format) (wz (lo-64)) (wz flush) (wz size) (wz count) (wz code) (wz left) (wz pv) (wz Mark.Flag.Guard.output_page) (wz produced) (wz count) (wz code) (wz SHB) t3 t4 t5 t6)
 fr (wz AddrAS.f_dsl_note) fc None mx (seg_rom psegsAS).
Definition writes: list (Z*Z):=[(sp+56,sp+64)].
Lemma run m old K : 0<=hn<2^64 -> 0<=left<=8192 -> 0<=produced<=count -> count<=16384 -> 0<=sp -> sp+120<=2^64 -> 0<=pv -> pv+112<=sp ->
 0<=shi<sp -> 0<=sho<sp -> a1=wz hn -> mem_inv psegsAS m -> rng R sp 120 -> rng R pv 112 -> rng R shi 1 -> rng R sho 1 ->
 rw_cells psegsAS m (pv+8) [C4 (wz left)] -> rw_cells psegsAS m (pv+32) [C4 (wz (count-produced))] ->
 rw_cells psegsAS m shi [C1 (Z_to_bv 8 0)] -> rw_cells psegsAS m sho [C1 (Z_to_bv 8 0)] ->
 rw_cells psegsAS m (sp+72) [C8 (wz shi)] -> rw_cells psegsAS m (sp+64) [C8 (wz sho)] ->
 rw_cells psegsAS m (sp+80) [C8 (wz (pv+32))] -> rw_cells psegsAS m (sp+24) [C8 (wz size)] ->
 rw_cells psegsAS m (sp+56) [C8 old] ->
 (forall mx, munch writes m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx -> rw_cells psegsAS mx (sp+56) [C8 (wz (pv+8))] ->
 evtFA psegsAS R K (at_note mx)) -> evtFA psegsAS R K (Mark.after F FB pv cap fl code ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
 intros handle rem prod cap_ok low high pv_lo below sh_i sh_o -> valid frame stream rin rout avin avout shadow_i shadow_o spill_i spill_o spill_avail input_size previous next.
 pose proof (munch_refl writes m) as changed. pose proof (wmono_refl psegsAS m) as mono.
 assert (byte:0<=lo<256) by (unfold lo;apply Z.mod_pos_bound;lia).
 unfold Mark.after,at_note,arm_regsSA,Mark.join_pc,note_return,format,writes in *. fold sp vm flush count shi sho.
 do 4 zstep. try brF_t cond. do 5 zstep. try brF_t cond2. do 14 zstep.
 change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
 rewrite ?Z.land_ones by lia.
 rewrite ?(AU_A20_walk2.zx32_small20 left), ?(AU_A20_walk2.produced20 count (count-produced)),
   ?(swrap32_id (count-(count-produced))), ?(Z.mod_small (count-(count-produced)) (2^64)), ?(AU_A20_walk2.u8_unsigned20 lo) by lia.
 replace (count-(count-produced)) with produced by lia. change 255 with (Z.ones 8). rewrite ?Z.land_ones,?(Mem.wa_unsigned hn) by lia. fold lo. eapply next;eassumption.
Qed.
End Status.
