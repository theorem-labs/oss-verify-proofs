(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzipReadFrameAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadFrameAU.
Module F:=GzipBulkReadFrameAU.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAUS.
Local Notation pc n:=(wz (AddrAUS.f_gz_read+n)).
Lemma start p n top lo R m ra0 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 pad ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 s9 s10 dest t3 t4 t5 t6 fr fc :
  let q:=top-240 in let saved:=grd_savedA v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 ra0 in 0<=p -> p+248<2^47 -> p mod 8=0 -> 0<n<=32768 ->
  grd_midA m R top lo (CB 136 pad::saved) ->
  evtF img R (fun ms=>exists mf b0 b1 b2 c0 c1 c2 c3 c4 c5 c6 c7 j1 j2,
    ms=MS (F.registers ra (wz q) gp tp b0 b1 b2 p 0 n c0 c1 c2 c3 c4 c5 c6 c7 s10 dest t3 t4 t5 t6)
      fr (pc 376) fc None mf (seg_rom img) /\ rw_cells img mf q (F.fixed p++CB 4 j1::CB 4 j2::saved) /\
    munch [(q,q+128)] m mf /\ wmono img m mf /\ mem_inv img mf /\ stk img mf lo q)
    (MS (mkR ra (wz q) gp tp t0 t1 t2 (wz p) s1 a0 a1 a2 a3 a4 a5 a6 a7
      (wz 0) (wz n) s4 s5 s6 (wz SHB) s8 s9 s10 dest t3 t4 t5 t6)
      fr (pc 136) fc None m (seg_rom img)).
Proof.
  intros q saved low high AL width (FR & ST & MI & (LO & SP16 & SPH & SPL & IL) & (RIMG & RSTK)).
  pose proof (munch_refl [(q,q+128)] m) as MU. pose proof (wmono_refl img m) as WM.
  apply (rw_cells_split_CB img _ _ [] 136 _ saved [8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;4;4]%nat) in FR;[|reflexivity].
  unfold saved,grd_savedA in FR. cbn [mk_CB_cells app] in FR. unfold q,HIGHMEM_LO in *. replace (top + -240) with (top-240) in FR,ST by ring. do 52 zstep.
  repeat rewrite (GzipReadFrameA.land7_offL p _ AL) in *.
  apply evtF_done. unfold F.registers,F.fixed,shadow_of. do 14 eexists;split;[reflexivity|].
  exact (conj FR (conj MU (conj WM (conj MI ST)))).
Qed.
