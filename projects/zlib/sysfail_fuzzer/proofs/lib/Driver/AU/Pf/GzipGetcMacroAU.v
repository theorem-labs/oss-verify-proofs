(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzWriteSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcMacroStepsAU GzipGetcRepresentationAU
  GzipGetcBufferAU CharNativeRepresentationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation stores := GzipGetcBufferAU.stores.
Local Notation value g := (GzRdOpsM.gz_out_at g (gz_next g)).
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation sh := shadow_of.
Section Macro.
Context {rc:runConstT}.
Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m:word->option byte)
  (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
  (p:Z).
Local Notation regs r x0 x1 x2 x3 x4 x5 x7 x9 := (mkR r sp gp tp t0 t1 t2 s0 s1 x0 x1 x2 x3 x4 a5 a6 a7
  s2 s3 s4 x5 (wz p) x7 s8 x9 (wz SHB) s11 t3 t4 t5 t6).
Local Notation ev mm ip rs := (evtF image R Q (MS rs F ip fc None mm (seg_rom image))).
Local Notation reach mm off rs := (ev mm (pc off) rs).
Local Notation rs x0 x1 x2 x3 x4 := (regs ra x0 x1 x2 x3 x4 s5 s7 s9).
Local Notation cr have := (rs (wz 0) (wz (sh p)) (wz have) a3 a4).
Local Notation pr have := (rs (wz (p+16)) (wz 0) (wz (have-1)) a3 a4).
Local Notation nr x0 x2 x3 := (rs x0 (wz (p+8)) x2 x3 a4).
Local Ltac apart := cbn [disjoint_from cells_size csize stores fst snd];intuition lia.

Theorem pending L st lb lib fk d g :
  AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R st (blocks lb lib fk) m ->
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<gz_have g -> 0<p -> mem_inv image m ->
  (forall mm addr x1 x2 x3 x4, mem_inv image mm -> wmono image m mm -> munch (stores p) m mm ->
    handle mm d lib p (GzRdOpsM.gz_take1 g) ->
    reach mm 0x3954 (regs ra (wz addr) x1 x2 x3 x4 s5 (wz (value g)) s11)) ->
  reach m 0x17d8 (rs a0 a1 a2 a3 a4).
Proof.
  intros hp hand read have pos inv next.
  destruct (GzipGetcRepresentationAU.pending L R st lb lib fk m d p g hp hand read have) as
    (count_ok & pos_ok & byte_ok & blk & count & offset & addr & marker & ptr & byte_cell &
     addr_ok & different & marker_ok & accessible & shadow & data_rng & sh_rng & update).
  pose proof (CharNativeRepresentationAU.footprint L R st m d lb lib fk p g hand hp) as fp.
  pose proof (proj2 (proj2 blk)) as geo.
  assert (band:forall x, SHB<=x<HIGHMEM_LO -> x<p \/ p+248<=x)
    by (unfold amem_rng in geo;intros x range;lia).
  eapply GzipGetcMacroStepsAU.select with (have:=gz_have g);try solve [eassumption|lia|intros;lia].
  intros _. eapply GzipGetcMacroStepsAU.decrement;try eassumption.
  intros m1 cnt1 mu1 wm1 inv1.
  assert (blk1:gz_blkA m1 p).
  { eapply gz_blkA_munch;[lia| |exact blk|exact mu1].
    intros x range;specialize (band x range);cbn [outside fst snd];intuition lia. }
  eapply GzipGetcMacroStepsAU.position with (offset:=gz_pos g);try eassumption.
  { eapply rw_cells_transport;[exact offset|exact mu1|exact wm1|apart]. }
  intros m2 x0 x2 x3 off2 mu2 wm2 inv2.
  assert (blk2:gz_blkA m2 p).
  { eapply gz_blkA_munch;[lia| |exact blk1|exact mu2].
    intros x range;specialize (band x range);cbn [outside fst snd];intuition lia. }
  eapply GzipGetcMacroStepsAU.cursor with (addr:=addr);try eassumption.
  { eapply rw_cells_transport;[|exact mu2|exact wm2|apart].
    eapply rw_cells_transport;[exact ptr|exact mu1|exact wm1|apart]. }
  intros mm j1 j2 j3 j4 ptr3 mu3 wm3 inv3.
  assert (wm:wmono image m mm) by (eapply wmono_trans;[exact wm1|eapply wmono_trans;eassumption]).
  assert (mu:munch (stores p) m mm).
  { intros x away. cbn [stores outside fst snd] in away. rewrite mu3,mu2,mu1;cbn [outside fst snd];intuition lia. }
  eapply GzipGetcMacroStepsAU.byte_value with (marker:=marker) (b:=Z_to_bv 8 (value g));try solve [eassumption|lia].
  { eapply rw_cells_transport;[exact byte_cell|exact mu|exact wm|apart]. }
  { assert (sr:SHB<=sh addr<HIGHMEM_LO)
      by (unfold sh,shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    cbn [ov_read_bytes] in shadow |- *. rewrite mu;[exact shadow|].
    rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in sr;lia).
    specialize (band _ sr);cbn [stores outside fst snd];intuition lia. }
  intros v1 v2. rewrite Stdio_pure.unsigned_lit8 by lia. apply next;try eassumption.
  apply update;try eassumption.
  - eapply rw_cells_transport;[|exact mu3|exact wm3|apart].
    eapply rw_cells_transport;[exact cnt1|exact mu2|exact wm2|apart].
  - eapply rw_cells_transport;[exact off2|exact mu3|exact wm3|apart].
Qed.
End Macro.
