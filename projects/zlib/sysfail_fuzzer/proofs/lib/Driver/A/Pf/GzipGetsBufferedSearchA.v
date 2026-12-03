(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzRdOpsKNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Module ByteRead := GzRdOpsKNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadWrapperStatusA GzipGetsBufferedEntryA.
Module Gr := GzipReadFrameA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAS.d_sc_io.
Local Notation frame_size := 176 (only parsing).


Module E := GzipGetsBufferedEntryA.
Local Notation link := (wz (AddrAS.f_gzgets+956)).
Definition search_state p len cursor n sp gp tp t0 t1 t2 s7 a5 a6 a7 t3 t4 t5 t6 fr fc m :=
  MS (mkR link sp gp tp t0 t1 t2 (wz (shadow_of p+2)) (wz (shadow_of p+1)) (wz cursor) (wz 10) (wz n)
    (wz io) (wz (-5)) a5 a6 a7 (wz p) (wz (p+8)) (wz (p+16)) (wz io) (wz (p+112)) s7
    (wz cursor) (wz (shadow_of p)) (wz n) (wz (len-1)) t3 t4 t5 t6) fr
    (wz AddrAS.f___interceptor_trampoline_memchr) fc None m (seg_rom psegsAS).

Theorem search R m SP lo p len cursor have junk caller_ra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ra gp tp t0 t1 t2 s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let sp:=SP + -176 in let regs:=Gr.grd_savedA c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 caller_ra in
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfA.nrl_geoA 176 SP lo -> GzRdOpsNrLeafPfA.nrl_fpA R 176 SP ->
  p+248<=SP-176 -> mem_inv psegsAS m -> stk psegsAS m lo sp ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS m sp (E.slots junk p len (p+120)++regs) -> 1<len<=32768 -> 0<have<2^31 ->
  evtF psegsAS R (fun cut=>exists mx,
    cut=search_state p len cursor (Z.min have (len-1)) (wz sp) gp tp t0 t1 t2 s7 a5 a6 a7 t3 t4 t5 t6 fr fc mx /\
    rw_cells psegsAS mx sp (E.slots junk p len 3++regs) /\ munch [(SP-176,SP)] m mx /\
    mem_inv psegsAS mx /\ stk psegsAS mx lo sp /\ wmono psegsAS m mx)
    (E.loop_state p len ra (wz sp) gp tp t0 t1 t2 s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp regs (AL & SZ & RV) (FPB & FPS) (LO & aligned & ceiling & floor & img) (RIMG & RSTK)
    APART MI ST HU NX FR width occupied.
  pose proof (munch_refl [(SP-176,SP)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=SP-176)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold HIGHMEM_LO in floor. Gr.gr_sv p AL SZ RV FPS. unfold E.loop_state,E.slots in *. unfold regs,Gr.grd_savedA in FR. cbn [app] in FR.
  unfold sp in *;clear sp.
  zstep. zstep. rewrite Gr.swrap32_smallL by lia. zstep. zstep. zstep. brF_f left0;clear left0.
  zstep. zstep. rewrite Gr.land7_al8L by (first [exact AL|unfold amem_rng in RV;lia]).
  zstep. zstep. zstep. zstep.
  replace (Z.shiftr p 3+SHB) with SV by (unfold id in ESV;lia).
  zstep. zstep. zstep. Gr.vsh p 8 SV ESV. zstep. Gr.vsh p 16 SV ESV.
  zstep. Gr.shz_rd0 SZ SV. zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep. brF_t nonempty;clear nonempty.
  destruct (Z_lt_dec have (len-1)) as [short|full];
    [rewrite Z.min_l by lia;zstep;brF_t shorter;clear shorter|rewrite Z.min_r by lia;zstep;brF_f shorter;clear shorter;zstep].
  all: Gr.shz_rd SZ 1;zstep;zstep;if_false;zstep;zstep;zstep;Gr.zx32_id;do 3 zstep.
  all: unfold id in ESV;subst SV;apply evtF_done;eexists;split;[reflexivity|];exact (conj FR (conj MU (conj MI (conj ST WM)))).
Qed.
