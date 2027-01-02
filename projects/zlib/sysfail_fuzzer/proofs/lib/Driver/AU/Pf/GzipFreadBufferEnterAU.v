(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_gzfread+off)).

Module Native := GzRdOpsNrLeafPfAU.
Local Ltac false_branch :=
  lazymatch goal with |- context [if ?test then _ else _]=>replace test with false by (vm_compute;reflexivity) end.
Local Ltac true_branch :=
  lazymatch goal with |- context [if ?test then _ else _]=>replace test with true by (vm_compute;reflexivity) end.
Definition saved ra s0 s1 s2 s3 s4 s5 junk := [CB 8 junk;C8 s5;C8 s4;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra].
Lemma high_zero size items : 0<size<=16 -> 0<items<=4096 ->
  Z.shiftr (size*items) 64=0.
Proof.
  intros sw iw. rewrite Z.shiftr_div_pow2 by lia.
  apply Z.div_small;nia.
Qed.
Definition enter_domain err have := 0<=have<2^31 /\ (err= -5 \/ err=0 \/ 0<have).
Section Leaf.
Context {rc:runConstT}.
Theorem call (R:footprint) (Q:machine_state->Prop) (fr:bvmap 5 word) (fc:bv 32) (m:word->option byte)
    (p sp lo dest err have size items:Z)
    (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) :
  0<p -> gz_blkA m p -> gz_fpA R p -> shbase_ok image m ->
  rw_cells image m (p+24) [C4 (wz GZ_READ)] -> rw_cells image m (p+120) [C4 (wz err)] ->
  rw_cells image m (p+76) [C4 (wz 0)] -> rw_cells image m p [C4 (wz have)] ->
  -2^31<=err<2^31 -> enter_domain err have -> 0<size<=16 -> 0<items<=4096 -> size*items<=32768 -> mem_inv image m -> stk image m lo sp ->
  Native.nrl_geoA 64 sp lo -> Native.nrl_fpA R 64 sp -> (p+248<=sp-64 \/ sp<=p) ->
  (forall mm junk b5 b6 b7 y0, rw_cells image mm (sp-64) (saved ra s0 s1 s2 s3 s4 s5 junk) ->
    munch [(sp-64,sp)] m mm -> mem_inv image mm -> stk image mm lo (sp-64) -> wmono image m mm ->
    Q (MS (mkR (pc 0x150) (wz (sp-64)) gp tp y0 t1 t2 (wz size) (wz (shadow_of (p+120))) (wz p) (wz dest) (wz (size*items))
       (wz p) (wz dest) b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_read) fc None mm (seg_rom image))) ->
  evtF image R Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz dest) (wz size) (wz items) (wz p) a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gzfread) fc None m (seg_rom image)).
Proof.
  intros pos (al & sz & rv) (fp & fps) (got & shv) mode err_cell again_cell have_cell er (hr & live) sr ir cap mi ST
     (low & aligned & high & floor & img) (imagefp & stackfp) apart next.
  pose proof (munch_refl [(sp-64,sp)] m) as MU. pose proof (wmono_refl image m) as WM.
  unfold A_SHGOT,A_SHVAR in got,shv. gz_blk_open p pos al sz rv fps.
  assert (shadow_below:Z.shiftr p 3 + SHB+31<=sp-64) by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  assert (shadow_low:0<=Z.shiftr p 3+SHB) by (unfold SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  assert (shadow_apart:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB) by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  set (sv:=Z.shiftr p 3+SHB) in *. assert (esv:id (sv=Z.shiftr p 3+SHB)) by reflexivity;clearbody sv.
  unfold HIGHMEM_LO in floor. unfold GZ_READ in mode.
  zstep. carve_frame 64%nat ST. do 8 zstep. brF_f nonnull. clear nonnull.
  zstep. replace (Z.land p 7) with 0 by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;change (0=p mod 8);lia). zstep. if_false.
  do 6 zstep. vsh p 24 sv esv. shz_rd sz 3. do 2 zstep. if_false. zstep. rewrite sx32_small by lia.
  do 3 zstep. if_false.
  do 3 zstep. vsh p 120 sv esv. shz_rd sz 15. do 2 zstep. if_false. zstep. rewrite sx32_small by lia.
  do 3 zstep.
  assert (product:0<size*items<2^64) by nia.
  assert (shadow_id:shadow_of (p+120)=sv+15) by (unfold shadow_of;vsh p 120 sv esv;reflexivity).
  rewrite shadow_id in next.
  let invoke := ltac:(do 2 zstep;vsh p 76 sv esv;shz_rd sz 9;do 2 zstep;false_branch;do 2 zstep;true_branch;
    zstep;rewrite (high_zero size items sr ir);zstep;true_branch;
    do 2 zstep;let live:=fresh in brF_f live;do 5 zstep;apply evtF_done;eapply next;[exact FR|exact MU|exact mi|exact ST|exact WM]) in
  destruct (Z.eq_dec err (-5)) as [->|ne5];[true_branch;invoke|];
  pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err (-5) er ltac:(lia) ne5) as n5;
  rewrite sx32_small in n5 by lia;rewrite n5;zstep;destruct (Z.eq_dec err 0) as [->|ne0];[true_branch;invoke|];
  pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err 0 er ltac:(lia) ne0) as n0;rewrite sx32_small in n0 by lia;rewrite n0;
  do 2 zstep;vsh p 76 sv esv;shz_rd sz 9;do 2 zstep;false_branch;do 2 zstep;false_branch;
  do 2 zstep;unfold id in esv;rewrite <-esv;shz_rd sz 0;match goal with h:context [sv+0] |- _=>rewrite Z.add_0_r in h end;
  do 2 zstep;false_branch;zstep;rewrite sx32_small by lia;zstep;let nonzero:=fresh in brF_f nonzero;invoke.
Qed.
Theorem enter : ltac:(let T:=type of call in let U:=eval pattern enter_domain in T in
  lazymatch U with ?arm _=>let statement:=eval cbv beta in (arm (fun (_:Z) (have:Z)=>0<have<2^31)) in exact statement end).
Proof. intros. eapply call;try eassumption. unfold enter_domain;lia. Qed.
End Leaf.
