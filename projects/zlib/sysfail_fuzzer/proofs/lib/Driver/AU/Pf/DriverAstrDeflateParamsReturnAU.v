(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateParamsSlotAU DeflateParamsRepresentationA DeflateParamsNativeA
  DeflateParamsBufferA DeflateParamsAfterA DeflateParamsUpdateA DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA ZdParamsStmtA ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
Local Open Scope Z_scope. Import ListNotations.

Theorem restore {rc:runConstT} (F:actxA) R d s m m' c LA LBL er HA idx pv so oc sp hn lvl strategy z ds ds' zr :
  actx_siteA F -> MemInvAo LR HP AI F R d s m c LA LBL er -> dinv d ->
  LibRepFullA.librepFullAH HA m d (pws c) LA LBL -> DeflateParamsSlotAU.held04 d idx z ds (Z.lor hn 256) ->
  nthN idx (pws c) 0=pv -> 0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] ->
  0<=oc<=16384 -> ac_lo F<=sp<=ac_sp F ->
  DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strategy=(ds',zr) ->
  munch (DeflateParamsAfterA.writes F d LBL pv so oc sp ds) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' -> stk psegsAUS m' (ac_lo F) sp -> DeflateParamsNativeA.returned F R d s m LA LBL HA pv so oc ds ds' zr m' ->
  MemInvAc LR HP AI F R (DeflateParamsSlotAU.hsd04 idx (zr_strm zr) ds' (Z.lor hn 256) d) s m' c /\
  presFA AI F (winVA F) m m' /\ (forall a,sp<=a<2^64 -> m' (Mem.wa a)=m (Mem.wa a)).
Proof.
  intros site opened di table held ptr positive global capacity stack model mu mono inv rt stk native.
  assert (base_open:MemInvAo LibRepFullA.librepFullA HP AI F R d s m c LA LBL er /\ KeepDefsSAU.astr_okSAU m).
  { destruct opened as (vat & rel & wf & chain & scratch & heap & (obj & astr) & rest).
    exact (conj (conj vat (conj rel (conj wf (conj chain (conj scratch (conj heap (conj obj rest))))))) astr). }
  destruct base_open as (ordinary & astr).
  pose proof ordinary as (_ & _ & _ & _ & _ & heap & _).
  destruct (DeflateParamsBufferA.buffer F R d s m c LA LBL er so oc ordinary positive global capacity)
    as (op & _ & _ & scratch & _).
  pose proof table as (_ & (_ & slots) & _). pose proof (slots (N.to_nat idx) ltac:(destruct held;lia)) as hit.
  rewrite <-!KitFacts.nthN_nth,(proj2 held),ptr in hit. destruct hit as (_ & _ & (b & member & pv_base & extent) & _).
  assert (placed:In b LA) by (apply In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact member).
  assert (bounds:ab3_addr b+16<=pv /\ pv+112<=ab3_addr b+ab3_size b) by lia. destruct bounds as (lo & hi).
  split.
  - apply DriverAstrRepAU.cells. split.
    + exact (DeflateParamsRepresentationA.restore F R d s m m' c LA LBL er HA idx pv so oc sp hn lvl strategy z ds ds' zr
        site ordinary table di held ptr positive global capacity stack model mu mono inv rt stk native).
    + destruct astr as (bytes & saved & valid). exists bytes;split;[|exact valid].
      eapply (DeflateParamsAfterA.image_cells F R d s m m' LA LBL pv so oc sp ds b op site heap placed lo hi scratch capacity stack mu mono);
        [vm_compute;easy|exact saved].
  - destruct native as (_ & _ & _ & _ & _ & _ & post & fake). split.
    + exact (DeflateParamsAfterA.frame F R d s m m' LA LBL pv so oc sp ds b op site heap placed lo hi scratch capacity stack mu mono post fake).
    + exact (DeflateParamsAfterA.real_stack F R d s m m' LA LBL pv so oc sp ds b op site heap placed lo hi scratch capacity stack mu).
Qed.

Section Call.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d0 d:DS) (s:PStateA) (m:mem) (c:vmc) (LA LBL:list (aptrA*Z*Z))
  (er:word) (HA:Z->option Z) (idx:N) (pv so oc hn lvl strategy k:Z) (z:zstrm) (ds ds':deflate_state) (zr:ZRet).
Let n := Z.lor hn 256.
Let next := DeflateParamsSlotAU.hsd04 idx (zr_strm zr) ds' n d.
Let L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL.
Let result := DeflateParamsNativeA.returned F R d s m LA LBL HA pv so oc ds ds' zr.
Theorem call fr fc ra gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sp :
  actx_siteA F -> fpA F R -> MemInvAo LR HP AI F R d s m c LA LBL er ->
  LibRepFullA.librepFullAH HA m d (pws c) LA LBL -> DeflateParamsSlotAU.room04 d0 k d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d ->
  DeflateParamsSlotAU.held04 d idx z ds n -> nthN idx (pws c) 0=pv -> 0<so<2^64 ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] -> 0<=oc<=16384 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.zs_cursorsA m pv 0 0 so oc ->
  -1<=lvl<=9 -> 0<=strategy<=4 -> sp<=ac_sp F-32 -> sp mod 16=0 -> ac_sp F-ARM_STACK_A+65536<=sp ->
  bv_unsigned ra mod 2=0 -> frm0 fc -> DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds
    (mkZCall [] oc z) lvl strategy=(ds',zr) ->
  evtFA psegsAUS R (fun ms => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_retA fr ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (ac_lo F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA L pv ds++[(so,so+oc)]++OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdParamsStmtA.fake_ivlsA (ac_L F)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdParamsStmtA.PARAMS_STACK_A m (zr_rc zr) result ms /\
    MemInvAc LR HP AI F R next s (ms_mem ms) c /\ presFA AI F (winVA F) m (ms_mem ms) /\
    (forall a,sp<=a<2^64 -> ms_mem ms (Mem.wa a)=m (Mem.wa a)) /\
    DeflateParamsSlotAU.room04 d0 k next /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk next /\ DeflateParamsSlotAU.held04 next idx (zr_strm zr) ds' n)
    (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz lvl) (wz strategy) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_deflateParams) fc None m (seg_rom psegsAUS)).
Proof.
  intros site fp opened table room block held ptr positive global capacity cursors level strategy_range high aligned reserve even f0 model.
  assert (ordinary:MemInvAo LibRepFullA.librepFullA HP AI F R d s m c LA LBL er).
  { destruct opened as (vat & rel & wf & chain & scratch & heap & (obj & _) & rest).
    exact (conj vat (conj rel (conj wf (conj chain (conj scratch (conj heap (conj obj rest))))))). }
  pose proof site as (_ & floor & depth & hi & upper & _). pose proof (@ATOP_lo rc).
  assert (stack:ac_lo F<=sp<=ac_sp F) by (unfold ARM_STACK_A in *;lia).
  assert (unsigned:bv_unsigned (wz sp)=sp) by (apply MState.unsigned_lit;unfold ARM_STACK_A in *;lia).
  pose proof (DeflateParamsUpdateA.state F R d d0 s m c LA LBL er HA idx pv oc n lvl strategy k z ds ds' zr
    ordinary table held ptr ltac:(lia) room block model) as updated.
  eapply ExecF.evtF_mono.
  - exact (DeflateParamsNativeA.run F R d s m c LA LBL er HA idx pv so oc n lvl strategy z ds ds' zr
      fr fc ra gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sp
      site fp ordinary table block (proj1 held) (proj2 held) ptr positive global capacity cursors level strategy_range high aligned reserve even f0 model).
  - intros ms post. split;[exact post|].
    destruct post as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & fc' & m' & -> & _ & _ &
      mu & mono & inv & rt & stk & _ & returned). rewrite unsigned in mu,stk. rewrite app_assoc in mu.
    destruct (restore F R d s m m' c LA LBL er HA idx pv so oc sp hn lvl strategy z ds ds' zr
      site opened (proj2 (proj2 (proj2 room))) table held ptr positive global capacity stack model mu mono inv rt stk returned)
      as (state & keep & saved). exact (conj state (conj keep (conj saved updated))).
Qed.
End Call.
