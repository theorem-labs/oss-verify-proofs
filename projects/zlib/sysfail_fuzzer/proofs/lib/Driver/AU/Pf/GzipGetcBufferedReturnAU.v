(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcFastAU GzipGetcReadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzWriteSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcRepresentationAU GzipGetcBufferAU CharNativeRepresentationAU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).

Module C := GzCallInstSAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation value g := (GzRdOpsM.gz_out_at g (gz_next g)).

Section BufferedReturn.
Context {rc:runConstT}.
Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m:word->option byte)
  (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
  (p fb:Z).
Local Notation regs r v0 v1 v2 v3 v4 v8 := (mkR r sp gp tp t0 t1 t2 s0 s1 v0 v1 v2 v3 a4 a5 a6 a7
  s2 (wz p) v4 (wz fb) (wz SHB) s7 v8 s9 s10 s11 t3 t4 t5 t6).
Local Notation ev mm ip rs := (evtF image R Q (MS rs F ip fc None mm (seg_rom image))).
Local Notation reach mm off rs := (ev mm (pc off) rs).
Local Notation rs v0 v1 v2 v3 v4 v8 := (regs ra v0 v1 v2 v3 v4 v8).
Local Notation index := (wz (Z.shiftr p 3)).
Local Notation data_shadow := (wz (shadow_of p)).
Local Notation sr v0 v1 v2 v3 x := (rs v0 v1 v2 v3 s4 x).
Local Notation fetch := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).

Theorem read_byte L st lb lib fk d g :
  AMalloc_iface.AHEAP AI L R st (blocks lb lib fk) m ->
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<gz_have g -> 0<p ->
  mem_inv image m ->
  (forall mm addr i1 i2 i3, mem_inv image mm -> wmono image m mm ->
     munch (GzipGetcBufferAU.stores p) m mm -> handle mm d lib p (GzRdOpsM.gz_take1 g) ->
     rw_cells image mm p [C4 (wz (gz_have g-1))] -> rw_cells image mm (p+8) [C8 (wz (addr+1))] ->
     rw_cells image mm (p+16) [C8 (wz (gz_pos g+1))] ->
     reach mm 0x264 (rs (wz (value g)) i1 i2 i3 (wz addr) data_shadow)) ->
  reach m 0x1ac (sr a0 a1 a2 a3 index).
Proof.
  intros hp hand read have pos inv next.
  destruct (GzipGetcRepresentationAU.pending L R st lb lib fk m d p g hp hand read have) as
    (count_ok & pos_ok & byte_ok & blk & count & offset & addr & marker & ptr & byte_cell &
     addr_ok & apart & marker_ok & accessible & sh & data_rng & sh_rng & update).
  pose proof (CharNativeRepresentationAU.footprint L R st m d lb lib fk p g hand hp) as fp.
  eapply GzipGetcReadAU.pending with (have:=gz_have g);try solve [eassumption|lia|intros;lia].
  intros _. eapply GzipGetcBufferAU.take with (offset:=gz_pos g) (addr:=addr)
    (marker:=marker) (b:=Z_to_bv 8 (value g));try eassumption.
  intros mm i1 i2 i3 blk' inv' wm mu count' ptr' offset'.
  rewrite Stdio_pure.unsigned_lit8 by lia. apply next;try eassumption.
  apply update;assumption.
Qed.
End BufferedReturn.
