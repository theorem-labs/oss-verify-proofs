(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz:=(Z_to_bv 64).
Local Notation walk:=GzLookWalkPfAU.glk_msAU.
Local Notation image:=psegsAUS.

Definition destination (matched:bool) p ain s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a6 a7 t3 t4 t5 t6 fr fc m top last :=
  exists v0 v1 v34 v5,
    last=walk (if matched then AddrAUS.f_inflateReset else AddrAUS.f_gz_look+1136) p s2 s3 s4 s5 s7 s8 s9 s10 s11
      (if matched then wz (AddrAUS.f_gz_look+1068) else ra) gp tp t0 t1 t2
      (if matched then wz (p+136) else v0) v1 (wz ain) (wz (Z.shiftr p 3+17)) v34 v5 a6 a7 t3 t4 t5 t6 fr fc m top.

Theorem small p ain R top s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m :
  GzLookWalkPfAU.glk_rd_preAU p m R top -> 0<=ain<4 ->
  evtF image R (destination false p ain s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a6 a7 t3 t4 t5 t6 fr fc m top)
    (walk (AddrAUS.f_gz_look+880) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 (wz ain) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros ready few. eapply evtF_mono;[eapply GzLookWalkPfAU.gz_look_sniff_few_walkAU with (a2:=wz ain);eassumption|].
  intros last ->;do 4 eexists;reflexivity.
Qed.

Theorem four p ain ni base bs b0 b1 b2 b3 R top s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m :
  GzLookWalkPfAU.glk_rd_preAU p m R top -> 4<=ain<2^32 -> rw_cells image m (p+136) [C8 (wz ni)] ->
  GzLookWalkPfAU.glk_in_factsAU m R base bs -> 0<base<=ni -> ni+3<base+Z.of_nat (length bs) ->
  nth_error bs (Z.to_nat (ni-base))=Some b0 -> nth_error bs (Z.to_nat (ni+1-base))=Some b1 ->
  nth_error bs (Z.to_nat (ni+2-base))=Some b2 -> nth_error bs (Z.to_nat (ni+3-base))=Some b3 ->
  evtF image R (destination (GzReadM.gz_magic4 [bv_unsigned b0;bv_unsigned b1;bv_unsigned b2;bv_unsigned b3])
      p ain s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a6 a7 t3 t4 t5 t6 fr fc m top)
    (walk (AddrAUS.f_gz_look+880) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 (wz ain) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros ready width next input lo hi first second third fourth. pose proof (proj1 (proj2 ready)) as fp.
  pose proof (proj1 (proj2 (proj2 input))) as placed. assert (ptr:0<ni<2^64) by (unfold amem_rng,HIGHMEM_LO,SHB in placed;lia).
  eapply evtF_cut;[eapply GzLookWalkPfAU.gz_look_sniff_head_walkAU with (a2:=wz ain);first [exact ready|exact next|exact width|exact ptr]|].
  intros u ->;eapply evtF_cut;[eapply GzLookWalkPfAU.gz_look_sniff_byte0_walkAU with (a0:=wz ni)(b:=b0);[exact fp|exact input|lia|exact first]|].
  intros u (u1 & ->);unfold GzReadM.gz_magic4;destruct (Z.eq_dec (bv_unsigned b0) 31) as [yes0|no0].
  2:rewrite (proj2 (Z.eqb_neq _ _) no0);apply evtF_done;do 4 eexists;reflexivity.
  rewrite (proj2 (Z.eqb_eq _ _) yes0);cbn [andb].
  eapply evtF_cut;[eapply GzLookWalkPfAU.gz_look_sniff_byte1_walkAU with (a0:=wz ni)(b:=b1);[exact fp|exact input|lia|exact second]|].
  intros u (u1' & u5 & ->);destruct (Z.eq_dec (bv_unsigned b1) 139) as [yes1|no1].
  2:rewrite (proj2 (Z.eqb_neq _ _) no1);apply evtF_done;do 4 eexists;reflexivity.
  rewrite (proj2 (Z.eqb_eq _ _) yes1);cbn [andb].
  eapply evtF_cut;[eapply GzLookWalkPfAU.gz_look_sniff_byte2_walkAU with (a0:=wz ni)(b:=b2);[exact fp|exact input|lia|exact third]|].
  rename u5 into prev5. try rename u1' into prev1. intros u (u1' & u5 & ->);destruct (Z.eq_dec (bv_unsigned b2) 8) as [yes2|no2].
  2:rewrite (proj2 (Z.eqb_neq _ _) no2);apply evtF_done;do 4 eexists;reflexivity.
  rewrite (proj2 (Z.eqb_eq _ _) yes2);cbn [andb]. destruct (Z.ltb_spec (bv_unsigned b3) 32) as [fits|reserved].
  - eapply evtF_mono;[eapply GzLookWalkPfAU.gz_look_sniff_byte3_yes_walkAU with (a0:=wz ni)(b:=b3);[exact fp|exact input|lia|exact fourth|lia]|].
    intros u (flag & ->);exists (wz 0);do 3 eexists;reflexivity.
  - eapply evtF_mono;[eapply GzLookWalkPfAU.gz_look_sniff_byte3_no_walkAU with (a0:=wz ni)(b:=b3);[exact fp|exact input|lia|exact fourth|lia]|].
    intros u (flag & ->);do 4 eexists;reflexivity.
Qed.
