(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsLineCopyAU GzipReadFrameAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Module Body := GzipGetsLineCopyAU.
Module Native := GzRdOpsNrLeafPfAU.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation zero := (Z_to_bv 8 0).

Lemma finish_regs {rc:runConstT} R m p top lo len k junk old r5 r6 r7 r8 r10 left link ra gp tp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :
  0<k<len -> len<=32768 -> Native.nrl_geoA 144 top lo -> Native.nrl_fpA R 144 top ->
  rw_cells psegsAUS m (top-144)
    ([CB 8 junk;C8 (wz 3);C8 (wz len);C8 (wz io);C8 (wz SHB)]++
     GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells psegsAUS m (io+k) [C1 old] -> rng R (io+k) 1 ->
  u8ro psegsAUS m (shadow_of (io+k)) [zero] -> rng R (shadow_of (io+k)) 1 ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (top-144) ->
  evtF psegsAUS R (fun ms=>exists v1 v2 mf, ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz io) v1 v2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAUS) /\
    rw_cells psegsAUS mf (io+k) [C1 zero] /\ munch [(io+k,io+k+1)] m mf /\ wmono psegsAUS m mf /\
    mem_inv psegsAUS mf /\ stk psegsAUS mf lo top)
    (MS (mkR link (wz (top-144)) gp tp t0 t1 t2 (wz left) (wz (shadow_of (p+16))) (wz (io+k)) a1 a2 a3 a4 a5 a6 a7
      (wz p) (wz (p+8)) (wz (p+16)) r5 r6 r7 r8 (wz (shadow_of p)) r10 (wz (shadow_of (p+8)))
      t3 t4 t5 t6) fr (wz (AddrAUS.f_gzgets+732)) fc None m (seg_rom psegsAUS)).
Proof.
  intros amount capacity (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) FR DST WD SH WS MI ST.
  pose proof (munch_refl [(io+k,io+k+1)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (region:0<io /\ io+32769<=AddrAUS.img_hi /\ AddrAUS.img_hi<HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  unfold GzipReadFrameAU.grd_savedA in *;cbn [app] in FR.
  zstep. zstep. zstep. brF_f distinct_len;clear distinct_len. zstep. zstep. zstep. brF_t different_ptr;clear different_ptr.
  zstep. zstep. unfold shadow_of in SH,WS.
  pose proof (u8ro_read psegsAUS _ _ _ 0 zero (wa (Z.shiftr (io+k) 3+SHB)) SH eq_refl ltac:(lia) ltac:(f_equal;lia)) as shadow.
  zstep. zstep. if_false. clear SH WS shadow. unfold HIGHMEM_LO in SPL,region.
  set (out:=io+k) in *. assert (out_bounds:0<out<AddrAUS.img_hi) by (unfold out;lia). clearbody out.
  zstep. zstep. do 14 zstep. release_frame FR ST top;zstep.
  replace (top-144+144) with top by lia. apply evtF_done;do 3 eexists;split;[reflexivity|].
  exact (conj DST (conj MU (conj WM (conj MI ST)))).
Qed.

Lemma finish {rc:runConstT} R m p top lo len k junk old mark cursor left saved_dest link ra gp tp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :
  0<k<len -> len<=32768 -> Native.nrl_geoA 144 top lo -> Native.nrl_fpA R 144 top ->
  rw_cells psegsAUS m (top-144)
    ([CB 8 junk;C8 (wz 3);C8 (wz len);C8 (wz io);C8 (wz SHB)]++
     GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells psegsAUS m (io+k) [C1 old] -> rng R (io+k) 1 ->
  u8ro psegsAUS m (shadow_of (io+k)) [zero] -> rng R (shadow_of (io+k)) 1 ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (top-144) ->
  evtF psegsAUS R (fun ms=>exists v1 v2 mf, ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz io) v1 v2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAUS) /\
    rw_cells psegsAUS mf (io+k) [C1 zero] /\ munch [(io+k,io+k+1)] m mf /\ wmono psegsAUS m mf /\
    mem_inv psegsAUS mf /\ stk psegsAUS mf lo top)
    (Body.fields (wz (AddrAUS.f_gzgets+732)) p top link gp tp t0 t1 t2 (wz (io+k)) a1 a2 a3 a4 a5 a6 a7
      saved_dest mark k cursor left t3 t4 t5 t6 fr fc m).
Proof.
  exact (finish_regs R m p top lo len k junk old (wz saved_dest) (wz mark) (wz k) (wz cursor) (wz k) left link ra gp tp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc).
Qed.
