(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderAbsentA DefHeaderCrcA DefHeaderLayoutA HeaderCellsA DefHeaderReportMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition spill : Z:=addr! (AddrAUS.f_dsl_step+0x23a4).
Section Load.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R:footprint)(s:PStateA)(m:mem)(key:aptrA)(hb:Z)(la lb:list(aptrA*Z*Z)).
Let sp:=ac_s1 F. Let G:=arm_ctxA F FB.
Variables (text crc:bool)(time:Z)(os xf:N)(low rcval rewind pv:Z).
Variables (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Definition start :=
 MS (mkR (wz DefHeaderAbsentA.returned) (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz sp)
  (wz rcval) a1 a2 a3 a4 a5 a6 a7
  (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (wz(hb+40)) (wz pv) (wz hb) (wz(V_A F)) (wz SHB) (wz(hb+56))
  t3 t4 t5 t6) fr (wz DefHeaderAbsentA.returned) fc None m (seg_rom psegsAUS).
Definition loaded_fields xl np nm cm :=
 MS (mkR (wz DefHeaderAbsentA.returned) (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz sp)
  (wz np) (wz low) (wz(low-64)) (wz xl) (wz nm) (wz cm) (wz(Z.b2z crc)) a7
  (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (wz(hb+40)) (wz rcval) (wz hb) (wz(V_A F)) (wz SHB) (wz(hb+56))
  t3 t4 t5 t6) fr (wz spill) fc None m (seg_rom psegsAUS).
Definition loaded := loaded_fields 0 0 0 0.
Lemma read_fields ex xl np cp :
 0<=xl<=256 -> 0<=np<2^47 -> 0<=cp<2^47 ->
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> mem_inv psegsAUS m ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G ((key,hb-16,96)::la) lb) m ->
 rw_cells psegsAUS m hb (DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) ex xl np cp (Z.b2z crc)) ->
 rw_cells psegsAUS m (sp+80) [C8(wz(hb+32))] ->
 rw_cells psegsAUS m (sp+DefHeaderCrcA.shadow_slot) [C8(wz(shadow_of(hb+68)))] ->
 0<=low<256 -> ov_read_bytes psegsAUS m (wa(sp+112)) 1=Some [Z_to_bv 8 low] ->
 (forall off n,0<=off -> 0<=n -> off+n<=120 -> rng R (sp+off) n) ->
 evtFA psegsAUS R (fun ms=>ms=loaded_fields xl np (Z.b2z(0<?np)) (Z.b2z(0<?cp))) start.
Proof.
 intros len_rng name_rng comment_rng ctx top valid heap layout extra crc_shadow byte_range byte locals.
 pose proof ctx as (s32 & floor & depth & upper & bound & _).
 assert (s8:sp mod 8=0) by (unfold SAU_DS_FRAME in top;Z.div_mod_to_equations;lia).
 assert (stack_bounds:0<sp /\ sp+120<2^64) by (pose proof (@ATOP_lo rc);unfold ATOP_MIN,SAU_DS_FRAME,ARM_STACK_A in *;lia).
 pose proof (locals 80 8 ltac:(lia) ltac:(lia) ltac:(lia)) as r80.
 pose proof (locals DefHeaderCrcA.shadow_slot 8 ltac:(unfold DefHeaderCrcA.shadow_slot;lia) ltac:(lia) ltac:(unfold DefHeaderCrcA.shadow_slot;lia)) as rsh.
 pose proof (locals 112 1 ltac:(lia) ltac:(lia) ltac:(lia)) as r112.
 pose proof (HeaderCellsA.rw_cells_atA _ _ _ layout 6 _ _ eq_refl) as c32.
 pose proof (HeaderCellsA.rw_cells_atA _ _ _ layout 8 _ _ eq_refl) as c40.
 pose proof (HeaderCellsA.rw_cells_atA _ _ _ layout 11 _ _ eq_refl) as c56.
 pose proof (HeaderCellsA.rw_cells_atA _ _ _ layout 13 _ _ eq_refl) as c68.
 change (rw_cells psegsAUS m (hb+32) [C4(wz xl)]) in c32.
 change (rw_cells psegsAUS m (hb+40) [C8(wz np)]) in c40.
 change (rw_cells psegsAUS m (hb+56) [C8(wz cp)]) in c56.
 change (rw_cells psegsAUS m (hb+68) [C4(wz(Z.b2z crc))]) in c68.
 pose proof (DefHeaderReportMemoryA.readable G R s m key hb la lb heap 32 4 ltac:(lia) ltac:(lia) ltac:(lia)) as (hpos & htop & align & s32b & read32 & sh32 & r32).
 pose proof (DefHeaderReportMemoryA.readable G R s m key hb la lb heap 40 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & _ & s40b & read40 & sh40 & r40).
 pose proof (DefHeaderReportMemoryA.readable G R s m key hb la lb heap 56 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & _ & s56b & read56 & sh56 & r56).
 pose proof (DefHeaderReportMemoryA.readable G R s m key hb la lb heap 68 4 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & _ & s68b & read68 & sh68 & r68).
 pose proof (@ATOP_hi rc) as max. unfold ATOP_MAX in max. unfold DefHeaderCrcA.shadow_slot in *.
 unfold shadow_of in read32,sh32,s32b,read40,sh40,s40b,read56,sh56,s56b,read68,sh68,s68b,crc_shadow.
 assert (value:bv_unsigned (Z_to_bv 8 low)=low) by (rewrite Z_to_bv_unsigned;apply bv_wrap_small;exact byte_range).
 unfold start,loaded_fields,spill,DefHeaderAbsentA.returned. fold sp.
 do 7 zstep. try brF_t0 B. try clear B.
 do 4 zstep. try brF_t0 B. try clear B. do 4 zstep. try brF_t0 B. try clear B.
 do 6 zstep. try brF_t0 B. try clear B. destruct crc;do 4 zstep;apply ExecF.evtF_done;rewrite value.
 all:change 18446744073709551615 with (Z.ones 64);repeat rewrite Z.land_ones by lia;
   repeat rewrite (Z.mod_small np) by lia;repeat rewrite (Z.mod_small cp) by lia.
 all:replace (sx32 (wz xl)) with (wz xl) by (unfold sx32;rewrite MState.unsigned_lit,SysStep.swrap32_small by lia;reflexivity);reflexivity.
Qed.
Lemma read :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> mem_inv psegsAUS m ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G ((key,hb-16,96)::la) lb) m ->
 rw_cells psegsAUS m hb (DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 (Z.b2z crc)) ->
 rw_cells psegsAUS m (sp+80) [C8(wz(hb+32))] ->
 rw_cells psegsAUS m (sp+DefHeaderCrcA.shadow_slot) [C8(wz(shadow_of(hb+68)))] ->
 0<=low<256 -> ov_read_bytes psegsAUS m (wa(sp+112)) 1=Some [Z_to_bv 8 low] ->
 (forall off n,0<=off -> 0<=n -> off+n<=120 -> rng R (sp+off) n) ->
 evtFA psegsAUS R (fun ms=>ms=loaded) start.
Proof. exact (read_fields 0 0 0 0 ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
End Load.
