(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzRdOpsKNrLeafPfAU.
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

Module ByteRead := GzRdOpsKNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWKitAU GzipReadFieldsAU GzipReadWrapperStatusAU GzipGetsBufferedEntryAU.
Module Gr := GzipReadFrameA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAUS.d_sc_io.
Local Notation frame_size := 144 (only parsing).


Module E := GzipGetsBufferedEntryAU.
Local Notation link := (wz (AddrAUS.f_gzgets+476)).
Definition search_state p len cursor n sp gp tp t0 t1 t2 s7 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m :=
  MS (mkR link sp gp tp t0 t1 t2 (wz (len-1)) (wz (shadow_of p+2)) (wz cursor) (wz 10) (wz n)
    a3 a4 a5 a6 a7 (wz p) (wz (p+8)) (wz (p+16)) (wz io) (wz SHB) s7
    (wz cursor) (wz (shadow_of p)) (wz n) (wz (shadow_of p+1)) t3 t4 t5 t6) fr
    (wz AddrAUS.f___interceptor_trampoline_memchr) fc None m (seg_rom psegsAUS).

Definition entry top p cursor cap left mark s6 s7 return_link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m :=
  MS (mkR return_link (wz (top-144)) gp tp t0 t1 t2 (wz left) (wz (shadow_of (p+16))) (wz mark) a1 a2 a3 a4 a5 a6 a7
    (wz p) (wz (p+8)) (wz (p+16)) (wz io) s6 s7 (wz cursor) (wz (shadow_of p)) (wz cap) (wz (shadow_of (p+8)))
    t3 t4 t5 t6) fr link fc None m (seg_rom psegsAUS).

Theorem search R m SP lo p len cursor have junk caller_ra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ra gp tp t0 t1 t2 s7 s8 s10 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let sp:=SP + -144 in let regs:=Gr.grd_savedA c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 caller_ra in
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfAU.nrl_geoA 144 SP lo -> GzRdOpsNrLeafPfAU.nrl_fpA R 144 SP ->
  p+248<=SP-144 -> mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
  rw_cells psegsAUS m p [C4 (wz have)] -> rw_cells psegsAUS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAUS m sp (E.slots junk p len 3++regs) -> 1<len<=32768 -> 0<have<2^31 ->
  evtF psegsAUS R (fun cut=>exists mx,
    cut=search_state p len cursor (Z.min have (len-1)) (wz sp) gp tp t0 t1 t2 s7 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx /\
    rw_cells psegsAUS mx sp (E.slots junk p len 3++regs) /\ munch [(SP-144,SP)] m mx /\
    mem_inv psegsAUS mx /\ stk psegsAUS mx lo sp /\ wmono psegsAUS m mx)
    (E.loop_state p len ra (wz sp) gp tp t0 t1 t2 s7 s8 s10 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp regs (AL & SZ & RV) (FPB & FPS) (LO & aligned & ceiling & floor & img) (RIMG & RSTK)
    APART MI ST HU NX FR width occupied.
  pose proof (munch_refl [(SP-144,SP)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=SP-144)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold HIGHMEM_LO in floor. GzipReadFieldsAU.gr_sv p AL SZ RV FPS. unfold E.loop_state,E.slots in *. unfold regs,Gr.grd_savedA in FR. cbn [app] in FR.
  unfold sp in *;clear sp.
  change (shadow_of p) with (Z.shiftr p 3+SHB). replace (Z.shiftr p 3+SHB) with SV by (unfold id in ESV;lia).
  GzWKitAU.shz_rd SZ 0. zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep. brF_t nonempty;clear nonempty.
  destruct (Z_lt_dec have (len-1)) as [short|full];
    [rewrite Z.min_l by lia;zstep;brF_t shorter;clear shorter|rewrite Z.min_r by lia;zstep;brF_f shorter;clear shorter;zstep].
  all: GzWKitAU.shz_rd SZ 1;zstep;zstep;if_false;zstep;zstep;zstep;Gr.zx32_id;do 3 zstep.
  all: unfold id in ESV;subst SV;apply evtF_done;eexists;split;[reflexivity|];exact (conj FR (conj MU (conj MI (conj ST WM)))).
Qed.
