(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsLineCopyA GzipReadFrameA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Module Body := GzipGetsLineCopyA.
Module Native := GzRdOpsNrLeafPfA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation zero := (Z_to_bv 8 0).

Lemma finish_regs {rc:runConstT} R m p top lo len total junk old r6 r7 r8 r10 left link ra gp tp
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :
  0<total<len -> len<=32768 -> Native.nrl_geoA 176 top lo -> Native.nrl_fpA R 176 top ->
  rw_cells psegsAS m (top-176)
    ([CB 32 junk;C8 (wz (shadow_of (p+120)));C8 (wz 3);C8 (wz len);C8 (wz io);C8 (wz SHB)]++
     GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells psegsAS m (io+total) [C1 old] -> rng R (io+total) 1 ->
  u8ro psegsAS m (shadow_of (io+total)) [zero] -> rng R (shadow_of (io+total)) 1 ->
  mem_inv psegsAS m -> stk psegsAS m lo (top-176) ->
  evtF psegsAS R (fun ms=>exists v1 v2 mf, ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz io) v1 v2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf (io+total) [C1 zero] /\ munch [(io+total,io+total+1)] m mf /\ wmono psegsAS m mf /\
    mem_inv psegsAS mf /\ stk psegsAS mf lo top)
    (MS (mkR link (wz (top-176)) gp tp t0 t1 t2 (wz (shadow_of (p+16))) (wz (shadow_of (p+8)))
      a0 a1 a2 a3 a4 a5 a6 a7 (wz p) (wz (p+8)) (wz (p+16)) (wz (io+total)) r6 r7 r8 (wz (shadow_of p)) r10 (wz left)
      t3 t4 t5 t6) fr (wz (AddrAS.f_gzgets+1148)) fc None m (seg_rom psegsAS)).
Proof.
  intros amount capacity (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) FR DST WD SH WS MI ST.
  pose proof (munch_refl [(io+total,io+total+1)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (region:0<io /\ io+32769<=AddrAS.img_hi /\ AddrAS.img_hi<HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  unfold GzipReadFrameA.grd_savedA in *;cbn [app] in FR.
  zstep. zstep. zstep. brF_f distinct_len;clear distinct_len. zstep. zstep. brF_t different_ptr;clear different_ptr.
  zstep. zstep. zstep. unfold shadow_of in SH,WS.
  pose proof (u8ro_read psegsAS _ _ _ 0 zero (wa (Z.shiftr (io+total) 3+SHB)) SH eq_refl ltac:(lia) ltac:(f_equal;lia)) as shadow.
  zstep. zstep. if_false. clear SH WS shadow. unfold HIGHMEM_LO in SPL,region.
  set (out:=io+total) in *. assert (out_bounds:0<out<AddrAS.img_hi) by (unfold out;lia). clearbody out.
  zstep. zstep. do 14 zstep. release_frame FR ST top;zstep.
  replace (top-176+176) with top by lia. apply evtF_done;do 3 eexists;split;[reflexivity|].
  exact (conj DST (conj MU (conj WM (conj MI ST)))).
Qed.

Lemma finish_at {rc:runConstT} R m p top lo len total chunk junk old mark cursor left link ra gp tp
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :
  0<total<len -> len<=32768 -> Native.nrl_geoA 176 top lo -> Native.nrl_fpA R 176 top ->
  rw_cells psegsAS m (top-176)
    ([CB 32 junk;C8 (wz (shadow_of (p+120)));C8 (wz 3);C8 (wz len);C8 (wz io);C8 (wz SHB)]++
     GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells psegsAS m (io+total) [C1 old] -> rng R (io+total) 1 ->
  u8ro psegsAS m (shadow_of (io+total)) [zero] -> rng R (shadow_of (io+total)) 1 ->
  mem_inv psegsAS m -> stk psegsAS m lo (top-176) ->
  evtF psegsAS R (fun ms=>exists v1 v2 mf, ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz io) v1 v2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf (io+total) [C1 zero] /\ munch [(io+total,io+total+1)] m mf /\ wmono psegsAS m mf /\
    mem_inv psegsAS mf /\ stk psegsAS mf lo top)
    (Body.fields (wz (AddrAS.f_gzgets+1148)) p top link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (io+total) mark chunk cursor left t3 t4 t5 t6 fr fc m).
Proof.
  exact (finish_regs R m p top lo len total junk old (wz mark) (wz chunk) (wz cursor) (wz chunk) left link ra gp tp
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc).
Qed.

Lemma finish {rc:runConstT} R m p top lo len k junk old mark cursor left link ra gp tp
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :
  0<k<len -> len<=32768 -> Native.nrl_geoA 176 top lo -> Native.nrl_fpA R 176 top ->
  rw_cells psegsAS m (top-176)
    ([CB 32 junk;C8 (wz (shadow_of (p+120)));C8 (wz 3);C8 (wz len);C8 (wz io);C8 (wz SHB)]++
     GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells psegsAS m (io+k) [C1 old] -> rng R (io+k) 1 ->
  u8ro psegsAS m (shadow_of (io+k)) [zero] -> rng R (shadow_of (io+k)) 1 ->
  mem_inv psegsAS m -> stk psegsAS m lo (top-176) ->
  evtF psegsAS R (fun ms=>exists v1 v2 mf, ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz io) v1 v2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf (io+k) [C1 zero] /\ munch [(io+k,io+k+1)] m mf /\ wmono psegsAS m mf /\
    mem_inv psegsAS mf /\ stk psegsAS mf lo top)
    (Body.fields (wz (AddrAS.f_gzgets+1148)) p top link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (io+k) mark k cursor left t3 t4 t5 t6 fr fc m).
Proof.
  apply (finish_at R m p top lo len k k junk old mark cursor left link ra gp tp
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc).
Qed.
