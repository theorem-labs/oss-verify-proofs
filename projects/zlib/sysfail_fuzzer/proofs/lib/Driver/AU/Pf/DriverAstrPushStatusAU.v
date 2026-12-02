(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateBackFormatsA DriverAstrInflateBackNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A10_topTA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A10_zlines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation fmt_addr := AddrAUS.d___str__53.
#[local] Abbreviation line := A10_topTA.dpush_lineA.

Section Report.
Context {rc:runConstT} (n:Z) (fl cap:N) (input:list Z) (zr:ZRet).
Let wb:=DslZlib.WB_OF n. Let flush:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.def_flushes fl.
Let size:=zlength input. Let count:=Z.of_N cap. Let code:=zr_rc zr.
Let left:=size-zr_consumed zr.
Let args:=[PA_i wb;PA_i flush;PA_lu size;PA_lu count;PA_i code;PA_lu left].
Hypotheses (capacity:count<=16384) (flag:Z_NO_FLUSH<=flush<=Z_TREES) (staged:size<=8192)
  (status: -2^31<=code<2^31) (consumed: 0<=zr_consumed zr<=size).

Local Lemma arguments :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackFormatsA.format fmt_addr ZF_def_push_wb (line wb flush size count code left) args
    [wz wb;wz flush;wz size;wz count;wz code;wz left].
Proof.
  assert (window: -2^31<=wb<2^31).
  { unfold wb,DslZlib.WB_OF,DslZlib.WB_BIAS. change 255 with (Z.ones 8).
    rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound n (2^8) ltac:(lia));lia. }
  assert (bit: -2^31<=flush<2^31) by (unfold Z_NO_FLUSH,Z_TREES in flag;lia).
  assert (ilen:0<=size<2^64) by (unfold size,zlength in *;lia).
  assert (olen:0<=count<2^64) by (unfold count in *;lia).
  assert (remain:0<=left<2^64) by (unfold left;lia).
  split;[vm_compute;reflexivity|]. split.
  - split;[exact (SA_A15_lib.arg_i_ofSA wb window)|]. split;[exact (SA_A15_lib.arg_i_ofSA flush bit)|].
    split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackFormatsA.unsigned size ilen)|]. split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackFormatsA.unsigned count olen)|].
    split;[exact (SA_A15_lib.arg_i_ofSA code status)|exact (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackFormatsA.unsigned left remain) I)].
  - split;[exact (A10_zlines.zline_def_push _ _ _ _ _ _ window bit ilen olen status remain)|].
    split;[vm_compute;reflexivity|exact (conj (A10_topTA.dpush_line_lenA _ _ _ _ _ _) (A10_topTA.dpush_line_bytesA _ _ _ _ _ _))].
Qed.

Theorem note F R d s m c sp ra t0 t1 t2 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 fr fc :
  actx_siteA F -> fpA F R -> MemInvAc LR HP AI F R d s m c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
  ac_sp F-ARM_STACK_A+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A<=sp -> 0<=sp<=ac_sp F-32 -> sp<=2^64 -> sp mod 16=0 ->
  d_out_bytes d+239<2^63 -> frm0 fc ->
  let l:=line wb flush size count code left in
  implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote psa_so set_so_psa l d) s
    (fun r s' R' ms'=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_postA LR HP AI F d c l m sp ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' R' ms')
    (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz (V_A F)) (wz fmt_addr)
      (wz wb) (wz flush) (wz size) (wz count) (wz code) (wz left)
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) fr (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.A_DSL_NOTE) fc None m (seg_rom psegsAUS)).
Proof.
  intros site footprint opened free0 free3 stack available high aligned room f0 l.
  destruct arguments as (fmt & words & rendered & calls & length & bytes).
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflateBackNoteAU.native F R d s m c ZF_def_push_wb l args fmt_addr sp []);
    first [exact site|exact footprint|exact opened|exact free0|exact free3|exact stack|exact aligned|
      exact fmt|exact words|exact rendered|exact calls|exact length|exact bytes|exact room|exact f0|
      solve [change (sp+8*0<=ac_sp F-32);lia]|apply Mem.bytes_at_nil;lia].
Qed.
End Report.
