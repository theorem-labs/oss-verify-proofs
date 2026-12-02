(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation mem := (word -> option byte).

Definition saved bytes ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  [CB 72 bytes; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section Entry.
Context {rc : runConstT}.
Lemma wrapper R (Q : machine_state -> Prop) (m : mem)
    (ra sp gp tp t0 t1 t2 s0 s1 path mode a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc :
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  evtF psegsAUS R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 path (wz (-1)) mode a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f_gz_open) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 path mode a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f_gzopen) fc None m (seg_rom psegsAUS)).
Proof. intros image next. do 3 zstep. exact next. Qed.

Lemma allocate R (Q : machine_state -> Prop) sp lo (m : mem)
  (ra gp tp t0 t1 t2 s0 s1 path fd mode a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc :
  bv_unsigned path <> 0 -> bv_unsigned mode <> 0 ->
  mem_inv psegsAUS m -> stk psegsAUS m lo sp -> lo+176 <= sp -> sp<=2^47 -> AddrAUS.img_hi <= lo ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (sp-176) 176 -> shbase_ok psegsAUS m ->
  (forall m' bytes, munch [(sp-176,sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    stk psegsAUS m' lo (sp-176) -> rw_cells psegsAUS m' (sp-176) (saved bytes ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    evtF psegsAUS R Q
      (MS (mkR (wz (AddrAUS.f_gz_open+100)) (wz (sp-176)) gp tp t0 t1 t2 s0 s1 (wz 248) fd mode a3 a4 a5 a6 a7
          s2 fd path mode s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_tramp_malloc) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 path fd mode a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f_gz_open) fc None m (seg_rom psegsAUS)).
Proof.
  intros path_ok mode_ok MI ST room ceiling image_floor image stack (got & value) next.
  unfold A_SHGOT,A_SHVAR in got,value. unfold saved in next.
  pose proof (munch_refl [(sp-176,sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  zstep. carve_frame 176%nat ST. do 13 zstep. do 3 zstep. brF_f B.
  do 2 zstep. brF_f B2. do 6 zstep.
  replace (sp + -176) with (sp-176) in * by lia. eapply next; eassumption.
Qed.

Lemma denied R (Q : machine_state -> Prop) sp lo (m : mem) bytes
  (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link gp tp t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7
      y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 : word) F fc :
  rw_cells psegsAUS m (sp-176) (saved bytes ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  stk psegsAUS m lo (sp-176) -> AddrAUS.img_hi <= lo -> lo+176<=sp -> sp<=2^47 ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (sp-176) 176 ->
  (stk psegsAUS m lo sp -> evtF psegsAUS R Q
     (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR link (wz (sp-176)) gp tp t0 t1 t2 y0 y1 (wz 0) a1 a2 a3 a4 a5 a6 a7
      y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6) F (wz (AddrAUS.f_gz_open+100)) fc None m (seg_rom psegsAUS)).
Proof.
  intros FR ST floor room bound image stack next. unfold saved in FR.
  zstep. brF_t branch. do 14 zstep. release_frame FR ST sp. zstep. replace (sp-176+176) with sp by ring. now apply next.
Qed.
Lemma descriptor_denied R (Q : machine_state -> Prop) sp lo (m : mem)
  (ra s0 s1 s2 link gp tp t0 t1 t2 mode fd a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc :
  rw_cells psegsAUS m (sp-32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegsAUS m lo (sp-32) -> AddrAUS.img_hi <= lo -> lo+32<=sp -> sp<=2^47 ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (sp-32) 32 ->
  (stk psegsAUS m lo sp -> evtF psegsAUS R Q
     (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR link (wz (sp-32)) gp tp t0 t1 t2 mode fd (wz 0) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (AddrAUS.f_gzdopen+40)) fc None m (seg_rom psegsAUS)).
Proof.
  intros FR ST floor room bound image stack next. zstep. brF_t branch. do 6 zstep. release_frame FR ST sp.
  zstep. replace (sp-32+32) with sp by ring. now apply next.
Qed.
End Entry.
