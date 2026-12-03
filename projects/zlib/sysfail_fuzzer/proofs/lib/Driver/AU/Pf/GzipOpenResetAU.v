(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk Arr Frame Mem ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenInitializeAU GzipModeStartAU.
Import ListNotations.
Local Open Scope Z_scope.
Module U := GzOpenWalkU.
Module Init := GzipOpenInitializeAU.
Module Start := GzipModeStartAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation slice J i n := (CB n (U.jsl i n J)).

Definition cells (read done : bool) gm fd path offset J :=
  [C4 (wz 0); slice J 4 4; slice J 8 8; if done then C8 (wz 0) else slice J 16 8;
   C4 (wz (if read then GZ_READ else GZ_WRITE)); C4 (wz fd); C8 (wz path); C4 (wz 0); C4 (wz 8192);
   slice J 48 8; slice J 56 8; C4 (wz (gm_direct gm));
   if andb read done then C4 (wz (-1)) else slice J 68 4;
   if andb read done then C4 (wz 0) else slice J 72 4; if done then C4 (wz 0) else slice J 76 4;
   if read then C8 (wz offset) else slice J 80 8; if read then C4 (wz 0) else slice J 88 4; C4 (wz 0);
   C4 (wz (gm_level gm)); C4 (wz (gm_strategy gm));
   if andb (negb read) done then C4 (wz 0) else slice J 104 4;
   if andb (negb read) done then C4 (wz 0) else slice J 108 4; if done then C8 (wz 0) else slice J 112 8;
   C4 (wz 0); slice J 124 4; C8 (wz 0); slice J 136 8; if done then C4 (wz 0) else slice J 144 4;
   slice J 148 12; slice J 160 8; slice J 168 4; slice J 172 76].

Definition regs (read : bool) link q gp tp p s0 s2 s3 s5 s7 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 :=
  mkR link (wz q) gp tp t0 t1 t2 (wz (shadow_of (p+120))) (wz (p+128)) (wz p)
    (wz (if read then 72 else 104)) (wz (if read then -1 else 0)) (wz (if read then 68 else 108)) a4 a5 a6 a7
    (wz (shadow_of (p+128))) s3 s0 s5 s2 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6.
Definition restored ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 p r :=
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    r=mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Lemma shadow m R p : 0<p -> p+248<=2^47 -> gz_blkA m p -> gz_fpA R p ->
  forall mx i, munch [(p,p+248)] m mx -> 0<=i<248 ->
    ov_read_bytes psegsAUS mx (wa (shadow_of (p+i))) 1=Some [Z_to_bv 8 0] /\ rng R (shadow_of (p+i)) 1.
Proof.
  intros pos high block [alloc shade] mx i writes range. pose proof block as (alg & _ & legal). split.
  - apply Init.shadow_byte; [lia|exact alg|exact range|].
    exact (proj1 (proj2 (gz_blkA_munch [(p,p+248)] m mx p ltac:(lia)
      ltac:(intros x band;cbn [outside];unfold amem_rng in legal;lia) block writes))).
  - rewrite nshz_248 in shade by lia. eapply rng_sub; [exact shade| |].
    all: unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;cbn;Z.div_mod_to_equations;lia.
Qed.
Ltac at_shadow read i :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    let B:=fresh "byte" in let A:=fresh "access" in
    destruct (read mx i ltac:(eassumption) ltac:(lia)) as [B A];
    unfold shadow_of in B,A;zstep;clear B A
  end.

Section Reset.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop).
Lemma run m sp p gm fd path offset J read l0
    ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link gp tp x0 x2 x3 x5 x7 x9 x10 x11
    t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc :
  let q:=sp-176 in
  0<p -> p+248<=q -> AddrAUS.img_hi<=q -> sp<=2^47 -> mem_inv psegsAUS m ->
  gz_blkA m p -> gz_fpA R p -> rng R q 176 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m p (cells read false gm fd path offset J) ->
  rw_cells psegsAUS m q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  (forall mx r, rw_cells psegsAUS mx p (cells read true gm fd path offset J) ->
    munch [(p,p+248)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    restored ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 p r ->
    Q (MS r F (ret_pc ra) fc None mx (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (regs read link q gp tp p x0 x2 x3 x5 x7 x9 x10 x11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6)
    F (wz (AddrAUS.f_gz_open+1740)) fc None m (seg_rom psegsAUS)).
Proof.
  intros q pos below bound high MI block fp stack image state frame next.
  pose proof (shadow m R p pos ltac:(unfold q in below;lia) block fp) as zero.
  pose proof (proj1 fp) as alloc. pose proof (munch_refl [(p,p+248)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold Start.loopframe in frame. unfold regs. unfold shadow_of in frame |- *.
  unfold cells in state,next. destruct read;cbn [andb negb] in state,next |- *.
  all: do 3 zstep.
  1: at_shadow zero 72. 2: at_shadow zero 104.
  all: zstep; try if_false.
  all: zstep;do 3 zstep.
  1: at_shadow zero 68. 2: at_shadow zero 108.
  all: zstep;try if_false.
  all: zstep;do 3 zstep.
  all: at_shadow zero 76;zstep;try if_false.
  all: zstep;do 3 zstep.
  all: at_shadow zero 112;zstep;try if_false.
  all: zstep.
  all: at_shadow zero 128;zstep;try if_false.
  all: zstep;zstep;try if_true.
  all: at_shadow zero 120;zstep;try if_false.
  all: zstep;do 3 zstep.
  all: at_shadow zero 16;zstep;try if_false.
  all: zstep;do 3 zstep.
  all: at_shadow zero 144;zstep;try if_false.
  all: zstep;zstep.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (saved : rw_cells psegsAUS mx q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)) by
      (first [exact frame|eapply rw_cells_transport with (W:=[(p,p+248)]) (m:=m);[exact frame|exact MU|exact WM|cbn [disjoint_from];lia]]) end.
  all: unfold Start.loopframe in saved;do 15 zstep;replace (q+176) with sp by (unfold q;lia);
    apply evtF_done;eapply next; first [eassumption|unfold restored;repeat eexists].
Qed.
End Reset.
