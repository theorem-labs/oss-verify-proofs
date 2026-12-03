(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfCallFrameAU GzipGetcReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation at_pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module Calls := GzipPrintfCallFrameAU.

Section Release.
Context {rc : runConstT}.
Variables (R : footprint) (Q : machine_state -> Prop) (top fb shadow flag : Z) (F : bvmap 5 word) (fc : bv 32).
Variables rax spx s1x s3x s4x gp tp t0 t1 t2 value a1 a2 a3 a4 a5 a6 a7 s8x s9 s10 s11 t3 t4 t5 t6 : word.
Local Notation regs x := (mkR rax spx gp tp t0 t1 t2 (wz top) s1x value
  x a2 a3 a4 a5 a6 a7 (wz fb) s3x s4x (wz fb) (wz ShadowA.SHB) (wz shadow) s8x s9 s10 s11 t3 t4 t5 t6).
Local Notation ev m pc x := (evtF image R Q (MS (regs x) F (at_pc pc) fc None m (seg_rom image))).
Local Notation fetch := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
Local Notation data b0 b1 b2 b3 b4 b5 b6 b7 := [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7].
Local Notation bytev := (Z_to_bv 8).

Lemma end_lifetime m b0 b1 b2 b3 b4 b5 b6 b7 :
  0<=shadow -> shadow+8<2^47 -> mem_inv image m -> rw_cells image m shadow (data b0 b1 b2 b3 b4 b5 b6 b7) ->
  rng R shadow 8 -> fetch ->
  (forall m', munch [(shadow,shadow+8)] m m' -> wmono image m m' -> mem_inv image m' ->
    rw_cells image m' shadow (data b0 b1 b2 b3 (bytev 248) b5 b6 b7) -> ev m' 0x26c (wz (-8))) ->
  ev m 0x264 a1.
Proof.
  intros low high mi bytes rs ri next. pose proof (munch_refl [(shadow,shadow+8)] m) as MU.
  pose proof (wmono_refl image m) as WM. zstep. Calls.write_shadow_byte bytes shadow (-8) 4%nat.
  replace (bytev (bv_unsigned (wz (-8)))) with (bytev 248) in bytes by (apply bv_eq;reflexivity).
  eapply next;eassumption.
Qed.

Lemma mark_frame m old :
  0<fb -> fb+64<2^47 -> fb mod 8=0 -> mem_inv image m -> rw_cells image m fb [C8 old] ->
  rng R fb 8 -> fetch ->
  (forall m', munch [(fb,fb+8)] m m' -> wmono image m m' -> mem_inv image m' -> ev m' 0x27c (wz 0x45e0360e)) ->
  ev m 0x26c (wz (-8)).
Proof.
  intros low high align mi bytes rf ri next. pose proof (munch_refl [(fb,fb+8)] m) as MU.
  pose proof (wmono_refl image m) as WM. do 4 zstep. let outcome := fresh "nonzero" in brF_f outcome. eapply next;eassumption.
Qed.

Lemma release_shadow m b0 b1 b2 b3 b4 b5 b6 b7 :
  0<=shadow -> shadow+8<2^47 -> mem_inv image m -> rw_cells image m shadow (data b0 b1 b2 b3 b4 b5 b6 b7) ->
  rng R shadow 8 -> fetch ->
  (forall m', munch [(shadow,shadow+8)] m m' -> wmono image m m' -> mem_inv image m' -> ev m' 0x2a0 (wz (-11))) ->
  ev m 0x27c (wz 0x45e0360e).
Proof.
  intros low high mi bytes rs ri next. pose proof (munch_refl [(shadow,shadow+8)] m) as MU.
  pose proof (wmono_refl image m) as WM. zstep.
  let put := Calls.write_shadow_byte bytes shadow (-11) in
    put 4%nat; put 5%nat; put 6%nat; put 7%nat; put 0%nat; put 1%nat; put 2%nat; put 3%nat.
  eapply next;eassumption.
Qed.

Lemma release_slot m b :
  0<=fb -> fb+64<2^47 -> fb mod 8=0 -> 0<=flag<2^47 -> mem_inv image m ->
  rw_cells image m (fb+56) [C8 (wz flag)] -> rw_cells image m flag [C1 b] ->
  rng R (fb+56) 8 -> rng R flag 1 -> fetch ->
  (forall m', munch [(flag,flag+1)] m m' -> wmono image m m' -> mem_inv image m' ->
    rw_cells image m' flag [C1 (bytev 0)] -> ev m' 0x2cc (wz flag)) ->
  ev m 0x2a0 (wz (-11)).
Proof.
  intros low high align fbounds mi ptr bytes rf rg ri next. pose proof (munch_refl [(flag,flag+1)] m) as MU.
  pose proof (wmono_refl image m) as WM. do 3 zstep. eapply next;eassumption.
Qed.

Definition retired := [(fb,fb+8);(shadow,shadow+8);(flag,flag+1)].

Theorem run m old b0 b1 b2 b3 b4 b5 b6 b7 old_flag ra s0 s1 s2 s3 s4 s5 s6 s7 s8 :
  0<fb -> fb+64<2^47 -> fb mod 8=0 -> AddrAUS.img_hi<=fb -> AddrAUS.img_hi<=flag ->
  AddrAUS.img_hi<=shadow -> shadow+8<2^47 -> flag+1<=fb -> (flag+1<=shadow \/ shadow+8<=flag) ->
  (fb+64<=shadow \/ shadow+8<=fb) -> fb+64<=top-96 -> shadow+8<=top-96 -> 96<=top<=2^47 ->
  mem_inv image m -> rw_cells image m fb [C8 old] -> rw_cells image m shadow (data b0 b1 b2 b3 b4 b5 b6 b7) ->
  rw_cells image m (fb+56) [C8 (wz flag)] -> rw_cells image m flag [C1 old_flag] ->
  rw_cells image m (top-80) [C8 s8; C8 s7;C8 s6;C8 s5;C8 s4;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra] ->
  rng R (top-96) 96 -> rng R fb 64 -> rng R shadow 8 -> rng R flag 1 -> fetch ->
  (forall mf, munch retired m mf -> wmono image m mf -> mem_inv image mf ->
    (forall x, m x<>None -> mf x<>None) -> MemRel.agree_out [(fb,64);(shadow,8);(flag,1)] m mf ->
    mf (wz flag) = Some (bytev 0) ->
    evtF image R Q (MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 value (wz flag) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None mf (seg_rom image))) ->
  ev m 0x264 a1.
Proof.
  intros pos limit aligned appfb appflag appsh shlim flag_away fs sep fstack sstack top_range
    inv head shadow_value ptr flag_value saved rr rf rs rg ri next.
  assert (slo : 0<=shadow) by lia. assert (flim : 0<=flag<2^47) by lia.
  eapply end_lifetime;try eassumption.
  intros m1 mu1 wm1 mi1 marked.
  assert (head1 : rw_cells image m1 fb [C8 old]).
  { eapply rw_cells_transport; [exact head|exact mu1|exact wm1|cbn [disjoint_from fst snd cells_size csize];lia]. }
  eapply mark_frame; try solve [eassumption|eapply rng_sub;[exact rf|lia|lia]].
  intros m2 mu2 wm2 mi2.
  assert (shadow2 : rw_cells image m2 shadow (data b0 b1 b2 b3 (bytev 248) b5 b6 b7)).
  { eapply rw_cells_transport; [exact marked|exact mu2|exact wm2|cbn [disjoint_from fst snd cells_size csize];lia]. }
  eapply release_shadow;try eassumption.
  intros m3 mu3 wm3 mi3.
  assert (wm123 : wmono image m m3) by exact (wmono_trans image _ _ _ (wmono_trans image _ _ _ wm1 wm2) wm3).
  assert (mu123 : munch [(fb,fb+8);(shadow,shadow+8)] m m3).
  { intros x outside_all. cbn [outside fst snd] in outside_all. rewrite mu3,mu2,mu1; cbn [outside fst snd];tauto. }
  assert (ptr3 : rw_cells image m3 (fb+56) [C8 (wz flag)]).
  { eapply rw_cells_transport; [exact ptr|exact mu123|exact wm123|cbn [disjoint_from fst snd cells_size csize];intuition lia]. }
  assert (flag3 : rw_cells image m3 flag [C1 old_flag]).
  { eapply rw_cells_transport; [exact flag_value|exact mu123|exact wm123|cbn [disjoint_from fst snd cells_size csize];intuition lia]. }
  eapply release_slot;try solve [eassumption|lia|eapply rng_sub;[exact rf|lia|lia]].
  intros mf mu4 wm4 mi4 cleared.
  assert (wm : wmono image m mf) by exact (wmono_trans image _ _ _ wm123 wm4).
  assert (mu : munch retired m mf).
  { intros x outside_all. unfold retired in outside_all. cbn [outside fst snd] in outside_all.
    rewrite mu4,mu123;cbn [outside fst snd];tauto. }
  assert (saved' : rw_cells image mf (top-80) [C8 s8; C8 s7;C8 s6;C8 s5;C8 s4;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra]).
  { eapply rw_cells_transport; [exact saved|exact mu|exact wm|unfold retired;cbn [disjoint_from fst snd cells_size csize];intuition lia]. }
  eapply GzipGetcReturnAU.restore; try eassumption.
  apply next;try assumption.
  - intros x mapped. destruct (Z_le_dec AddrAUS.img_hi (bv_unsigned x)) as [hi|lo].
    + pose proof (wm x) as keep. rewrite !ref_wview_overlay in keep by lia. exact (keep mapped).
    + rewrite mu;[exact mapped|unfold retired;cbn [outside fst snd];intuition lia].
  - intros x untouched. apply mu. change (~MemRel.in_franges [(fb,64);(shadow,8);(flag,1)] (bv_unsigned x)) in untouched.
    unfold retired. cbn [outside fst snd MemRel.in_franges] in *;intuition lia.
  - destruct (rw_cells_bytes_at _ _ _ _ cleared) as (_ & _ & byte_at).
    specialize (byte_at 0%nat ltac:(cbn;lia)). cbn in byte_at. rewrite Z.add_0_r in byte_at.
    rewrite ref_mrd_overlay in byte_at by (rewrite wa_unsigned by lia;lia). exact byte_at.
Qed.
End Release.
