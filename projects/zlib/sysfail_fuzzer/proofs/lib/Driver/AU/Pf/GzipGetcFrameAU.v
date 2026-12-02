(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipStackCells.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation at_pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfCallFrameAU.
Module Stores := GzipPrintfCallFrameAU.

Section Frame.
Context {rc:runConstT}.
Variables (R:footprint) (Q:machine_state -> Prop) (q fb:Z) (top gp tp t0 t1 t2 handle
  a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (F:bvmap 5 word) (fc:bv 32).
Local Notation sh := (ShadowA.shadow_of fb).
Local Notation desc := (wz AddrAUS.a_gzgetc_3).
Local Notation func := (wz AddrAUS.f_gzgetc).
Local Notation regs c0 c1 c2 c3 x2 x5 x7 := (mkR (at_pc 0x64) (wz q) gp tp t0 t1 t2 top (wz q)
   c0 c1 c2 c3 a4 a5 a6 a7 x2 handle s4 x5 (wz ShadowA.SHB) x7 s8 s9 s10 s11 t3 t4 t5 t6).
Local Notation ev m cut r := (evtF image R Q (MS r F (at_pc cut) fc None m (seg_rom image))).
Local Notation fetch := (rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
Local Notation live := (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]).
Definition writes := [(q+8, q+8+8);(fb,fb+24);(sh,sh+8)].

Lemma record m slot : 0<=q -> q+32<2^47 -> q mod 8=0 -> 0<fb<2^47 ->
  mem_inv image m -> rw_cells image m (q+8) [CB 8 slot] -> rng R (q+8) 8 -> fetch ->
  (forall m', munch [(q+8,q+8+8)] m m' -> wmono image m m' -> mem_inv image m' ->
    rw_cells image m' (q+8) [C8 (wz fb)] ->
    ev m' 0xc0 (regs (wz 0x41b58ab3) desc func (wz (-13)) (wz fb) (wz fb) (wz (Z.shiftr fb 3)))) ->
  ev m 0x64 (regs (wz fb) a1 a2 a3 s2 s5 s7).
Proof.
  intros low upper align bounds MI cell rs ri next. pose proof (munch_refl [(q+8,q+8+8)] m) as MU.
  pose proof (wmono_refl image m) as WM. do 3 zstep. brF_t granted. clear granted. do 9 zstep.
  eapply next; eassumption.
Qed.

Lemma header m w0 w1 w2 : 0<fb -> fb+64<=2^47 -> fb mod 8=0 -> mem_inv image m ->
  rw_cells image m fb [C8 w0;C8 w1;C8 w2] -> rng R fb 24 -> fetch ->
  (forall m', munch [(fb,fb+24)] m m' -> wmono image m m' -> mem_inv image m' ->
    rw_cells image m' fb [C8 (wz 0x41b58ab3);C8 desc;C8 func] ->
    ev m' 0xd4 (regs (wz 1) desc func (wz (-13)) (wz fb) (wz fb) (wz sh))) ->
  ev m 0xc0 (regs (wz 0x41b58ab3) desc func (wz (-13)) (wz fb) (wz fb) (wz (Z.shiftr fb 3))).
Proof.
  intros low upper align MI cell rf ri next. pose proof (munch_refl [(fb,fb+24)] m) as MU.
  pose proof (wmono_refl image m) as WM. do 5 zstep. change (Z.shiftr fb 3+ShadowA.SHB) with sh. eapply next;eassumption.
Qed.

Lemma mark_byte m b0 b1 b2 b3 b4 b5 b6 b7 : 0<=sh -> sh+8<2^47 -> mem_inv image m ->
  rw_cells image m sh [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7] -> rng R sh 8 -> fetch ->
  (forall m', munch [(sh,sh+8)] m m' -> wmono image m m' -> mem_inv image m' -> rw_cells image m' sh live ->
    ev m' 0xfc (regs (wz (-1)) desc func (wz (-13)) (wz fb) (wz fb) (wz sh))) ->
  ev m 0xd4 (regs (wz 1) desc func (wz (-13)) (wz fb) (wz fb) (wz sh)).
Proof.
  intros low upper MI bytes rs ri next. set (shadow:=sh) in *.
  pose proof (munch_refl [(shadow,shadow+8)] m) as MU. pose proof (wmono_refl image m) as WM.
  zstep.
  let put := Stores.write_shadow_byte bytes shadow (-13) in put 5%nat; put 6%nat; put 7%nat.
  zstep. let put := Stores.write_shadow_byte bytes shadow (-15) in put 0%nat;put 1%nat;put 2%nat;put 3%nat. zstep.
  change (Z_to_bv 8 (bv_unsigned (wz 1))) with (Z_to_bv 8 1) in bytes.
  replace (Z_to_bv 8 (bv_unsigned (wz (-13)))) with (Z_to_bv 8 243) in bytes by (apply bv_eq;reflexivity).
  replace (Z_to_bv 8 (bv_unsigned (wz (-15)))) with (Z_to_bv 8 241) in bytes by (apply bv_eq;reflexivity).
  eapply next; eassumption.
Qed.

Theorem run m : 0<=q -> q+32<2^47 -> q mod 8=0 -> 0<fb -> fb+64<=2^47 -> fb mod 8=0 ->
  0<=sh -> sh+8<2^47 -> fb+64<=q -> sh+8<=q -> (sh+8<=fb \/ fb+64<=sh) ->
  mem_inv image m -> stk image m (q+8) (q+8+8) -> stk image m fb (fb+64) -> stk image m sh (sh+8) ->
  rng R (q+8) 8 -> rng R fb 64 -> rng R sh 8 -> fetch ->
  (forall m', munch writes m m' -> wmono image m m' -> mem_inv image m' ->
    rw_cells image m' (q+8) [C8 (wz fb)] -> rw_cells image m' fb [C8 (wz 0x41b58ab3);C8 desc;C8 func] ->
    rw_cells image m' sh live -> ev m' 0xfc (regs (wz (-1)) desc func (wz (-13)) (wz fb) (wz fb) (wz sh))) ->
  ev m 0x64 (regs (wz fb) a1 a2 a3 s2 s5 s7).
Proof.
  intros qlo qhi qa flo fhi fa slo shi fq sq sf MI real fake shadow rr rf rs ri next.
  destruct (GzipStackCells.range_bytes image m _ _ (q+8) 8 real ltac:(lia) ltac:(lia)) as [slot initial].
  eapply record;try solve [eassumption|lia].
  intros m1 mu1 wm1 mi1 recorded.
  destruct (GzipStackCells.range_header image m _ _ fb fake ltac:(lia) ltac:(lia)) as (w0 & w1 & w2 & hdr).
  eapply (header m1 w0 w1 w2);try solve [eassumption|lia|eapply rng_sub; [exact rf|lia|lia]].
  { eapply rw_cells_transport; [exact hdr|exact mu1|exact wm1|cbn [disjoint_from fst snd cells_size csize];lia]. }
  intros m2 mu2 wm2 mi2 marked.
  destruct (GzipStackCells.shadow_bytes image m _ _ sh shadow ltac:(lia) ltac:(lia))
    as (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & h).
  eapply (mark_byte m2 b0 b1 b2 b3 b4 b5 b6 b7);try eassumption.
  { eapply rw_cells_transport; [|exact mu2|exact wm2|cbn [disjoint_from fst snd cells_size csize];lia].
    eapply rw_cells_transport; [exact h|exact mu1|exact wm1|cbn [disjoint_from fst snd cells_size csize];lia]. }
  intros m3 mu3 wm3 mi3 bytes. eapply next;try eassumption.
  - intros a apart. unfold writes in apart. cbn [outside fst snd] in apart.
    rewrite mu3,mu2,mu1;cbn [outside fst snd];tauto.
  - exact (wmono_trans image _ _ _ (wmono_trans image _ _ _ wm1 wm2) wm3).
  - eapply rw_cells_transport; [|exact mu3|exact wm3|cbn [disjoint_from fst snd cells_size csize];lia].
    eapply rw_cells_transport; [exact recorded|exact mu2|exact wm2|cbn [disjoint_from fst snd cells_size csize];lia].
  - eapply rw_cells_transport; [exact marked|exact mu3|exact wm3|cbn [disjoint_from fst snd cells_size csize];lia].
Qed.
End Frame.
